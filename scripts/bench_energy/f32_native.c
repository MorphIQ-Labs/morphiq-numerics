/* Native, single-process F32/reference worker. All input objects are owned and
 * fully initialized here; Rust receives valid nonaliasing C-ABI references.
 * Constructors, public calls, all outputs, and reference scratch passes are timed.
 */
#define _DARWIN_C_SOURCE
#define _GNU_SOURCE
#include <stdint.h>
#include <inttypes.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <fenv.h>
#include <dlfcn.h>
#ifdef __APPLE__
#include <pthread/qos.h>
#endif

#define MAX_ROWS 32
#define MAX_COLUMNS 4096
#define STORAGE (3 * MAX_ROWS * MAX_COLUMNS + 32)
typedef struct { double x[STORAGE], y[STORAGE]; size_t rows, columns, layout; } bank_t;
typedef struct { double values[MAX_ROWS]; size_t count; } output_t;
typedef struct {
    size_t bank_size, output_size, x_offset, y_offset, rows_offset, output_count_offset;
} layout_t;
typedef struct { unsigned char bytes[16]; size_t len; } backend_t;
/* The admitted reference backend; the ARM default is unchanged. */
#ifndef REFERENCE_CORE
#define REFERENCE_CORE "VORTEXM4"
#endif
/* x86: round-to-nearest, every exception masked, FTZ and DAZ off (MXCSR
 * control bits; the low six bits are sticky status flags). */
#define MXCSR_CONTROL_MASK UINT32_C(0xffc0)
#define MXCSR_REQUIRED UINT32_C(0x1f80)
#include "f32_symbols.h"

extern double cblas_ddot(int, const double *, int, const double *, int);
extern const char *openblas_get_config(void);
extern const char *openblas_get_corename(void);
extern int openblas_get_num_threads(void);
typedef void (*method_t)(const bank_t *, output_t *);

static bank_t *banks[8];
static double scratch[MAX_COLUMNS];
static int operation;
static int qos_result;
static volatile uint64_t sink;

static void fail(const char *message) { fprintf(stderr, "%s\n", message); exit(2); }
static uint64_t word(double v) { uint64_t b; memcpy(&b, &v, sizeof b); return b; }
static double number(uint64_t b) { double v; memcpy(&v, &b, sizeof v); return v; }
static int nan_word(double v) {
    uint64_t b=word(v);
    return (b & UINT64_C(0x7ff0000000000000)) == UINT64_C(0x7ff0000000000000)
        && (b & UINT64_C(0x000fffffffffffff));
}
static uint64_t control_word(void) {
    uint64_t value=0;
#if defined(__aarch64__)
    __asm__ volatile("mrs %0, fpcr" : "=r"(value));
#elif defined(__x86_64__)
    uint32_t mxcsr;
    __asm__ volatile("stmxcsr %0" : "=m"(mxcsr));
    value=mxcsr;
#endif
    return value;
}
static uint64_t now_ns(void) {
    struct timespec t;
    if(clock_gettime(CLOCK_MONOTONIC,&t)) fail("clock_gettime");
    return (uint64_t)t.tv_sec*UINT64_C(1000000000)+(uint64_t)t.tv_nsec;
}
static void barrier(const bank_t *b, output_t *o) {
    __asm__ volatile("" : : "r"(b), "r"(o) : "memory");
}
static void validate(const bank_t *b) {
    if(b->rows>MAX_ROWS || b->columns>MAX_COLUMNS || b->layout>3)
        fail("invalid bank dimensions");
}
static const double *real_row(const bank_t *b, size_t r, int *stride) {
    *stride=b->layout==1 || b->layout==3 ? 2 : b->layout==2 ? (int)b->rows : 1;
    return b->x+(b->layout==2 ? r : r*b->columns*(size_t)*stride);
}
static const double *imaginary_row(const bank_t *b, size_t r, int *stride) {
    if(b->layout==1) { *stride=2; return b->x+2*r*b->columns+1; }
    *stride=b->layout==3 ? 3 : b->layout==2 ? (int)b->rows : 1;
    return b->y+(b->layout==2 ? r : r*b->columns*(size_t)*stride);
}
static double restore_pair_nan(double result, const double *x, int sx,
                               const double *y, int sy, size_t n) {
    if(!nan_word(result)) return result;
    for(size_t i=0;i<n;i++) {
        if(nan_word(x[i*(size_t)sx])) return x[i*(size_t)sx];
        if(nan_word(y[i*(size_t)sy])) return y[i*(size_t)sy];
    }
    return number(UINT64_C(0x7ff8000000000000));
}
static double restore_y_nan(double result, const double *y, size_t n) {
    if(!nan_word(result)) return result;
    for(size_t i=0;i<n;i++) if(nan_word(y[i])) return y[i];
    return number(UINT64_C(0x7ff8000000000000));
}

__attribute__((noinline))
static void native_pair(const bank_t *b, output_t *out) {
    validate(b);
    if(b->rows!=1 || b->layout!=0) fail("distance requires one split row");
    for(size_t i=0;i<b->columns;i++) scratch[i]=b->x[i]-b->y[i];
    double d=cblas_ddot((int)b->columns,scratch,1,scratch,1);
    double e=cblas_ddot((int)b->columns,b->y,1,b->y,1);
    out->values[0]=restore_pair_nan(d,b->x,1,b->y,1,b->columns);
    out->values[1]=restore_y_nan(e,b->y,b->columns);
    out->count=2;
}

__attribute__((noinline))
static void native_complex(const bank_t *b, output_t *out) {
    validate(b);
    for(size_t r=0;r<b->rows;r++) {
        int sx,sy;
        const double *x=real_row(b,r,&sx), *y=imaginary_row(b,r,&sy);
        double result;
        if(b->layout==1) {
            /* Genuine native pairs, not a free pack of split storage. */
            result=cblas_ddot((int)(2*b->columns),x,1,x,1);
        } else {
            double re=cblas_ddot((int)b->columns,x,sx,x,sx);
            double im=cblas_ddot((int)b->columns,y,sy,y,sy);
            result=re+im;
        }
        out->values[r]=restore_pair_nan(result,x,sx,y,sy,b->columns);
    }
    out->count=b->rows;
}

static method_t method(const char *name) {
    if(!strcmp(name,"candidate")) return operation == 2 ? bench_f32_complex_vector :
        (operation ? bench_f32_complex : bench_f32_pair);
    if(!strcmp(name,"native")) return operation ? native_complex : native_pair;
    if(!strcmp(name,"ordered")) return operation ? bench_ordered_complex : bench_ordered_pair;
    fail("unknown method"); return NULL;
}
static uint64_t checksum(const output_t *out) {
    uint64_t c=UINT64_C(0x3780032);
    for(size_t i=0;i<out->count;i++) c=(c<<7 | c>>57)^word(out->values[i]);
    return c;
}
static size_t selector(const output_t *out) {
    /* All outputs participate in a real result-to-address dependency.
     * Sign bits avoid differing approximation low bits selecting new inputs.
     * Equality of every bank's selector is checked before any measurement.
     */
    size_t s=0;
    for(size_t i=0;i<out->count;i++) s^=(size_t)(word(out->values[i])>>63);
    return s;
}
static uint64_t measure(method_t f, uint64_t iterations, int dependent) {
    output_t out={0};
    size_t index=0;
    uint64_t c=0;
    for(size_t i=0;i<128;i++) { f(banks[i&7],&out); barrier(banks[i&7],&out); }
    uint64_t start=now_ns();
    for(uint64_t i=0;i<iterations;i++) {
        if(!dependent) index=(size_t)i&7;
        barrier(banks[index],&out);
        f(banks[index],&out);
        barrier(banks[index],&out);
        c^=checksum(&out);
        if(dependent) index=((size_t)i+1+selector(&out))&7;
    }
    uint64_t elapsed=now_ns()-start;
    sink=c;
    return elapsed;
}
static uint64_t read_u64(FILE *f) {
    uint64_t v;
    if(fread(&v,sizeof v,1,f)!=1) fail("truncated input bank");
    return v;
}
static void load(const char *path) {
    const uint16_t endian=1;
    if(*(const unsigned char *)&endian!=1) fail("worker transport requires little endian");
    FILE *f=fopen(path,"rb");
    if(!f) fail("open banks");
    char magic[8];
    if(fread(magic,1,8,f)!=8 || memcmp(magic,"F32BANK1",8)) fail("bank format");
    size_t rows=(size_t)read_u64(f), columns=(size_t)read_u64(f), layout=(size_t)read_u64(f);
    for(size_t b=0;b<8;b++) {
        banks[b]=calloc(1,sizeof(bank_t));
        if(!banks[b]) fail("allocate banks");
        banks[b]->rows=rows; banks[b]->columns=columns; banks[b]->layout=layout;
        validate(banks[b]);
        for(size_t r=0;r<rows;r++) for(size_t c=0;c<columns;c++) {
            int sx,sy;
            double *x=(double *)real_row(banks[b],r,&sx);
            double *y=(double *)imaginary_row(banks[b],r,&sy);
            x[c*(size_t)sx]=number(read_u64(f));
            y[c*(size_t)sy]=number(read_u64(f));
        }
    }
    if(fgetc(f)!=EOF) fail("extra input bank bytes");
    fclose(f);
}

int main(int argc,char **argv) {
    if(argc>1 && !strcmp(argv[1],"--")) { argc--; argv++; }
    if(argc==2 && !strcmp(argv[1],"--help")) {
        puts("f32-native distance|complex|complex-vector BANKS.bin; stdin: state, observe METHOD, sample METHOD ITER throughput|chain");
        return 0;
    }
    if(argc==2 && !strcmp(argv[1],"--version")) { puts("f32-native-v1"); return 0; }
    if(argc!=3) fail("use --help");
    operation=!strcmp(argv[1],"complex-vector") ? 2 : !strcmp(argv[1],"complex");
    if(!operation && strcmp(argv[1],"distance")) fail("unknown operation");
    layout_t abi=bench_f32_layout();
    if(abi.bank_size!=sizeof(bank_t) || abi.output_size!=sizeof(output_t)
       || abi.x_offset!=offsetof(bank_t,x) || abi.y_offset!=offsetof(bank_t,y)
       || abi.rows_offset!=offsetof(bank_t,rows) || abi.output_count_offset!=offsetof(output_t,count))
        fail("Rust/C ABI layout mismatch");
    if(sizeof(int)!=4 || openblas_get_num_threads()!=1 || strcmp(openblas_get_corename(),REFERENCE_CORE))
        fail("reference ABI/backend/thread mismatch");
    if(fegetround()!=FE_TONEAREST) fail("rounding mode");
#if defined(__aarch64__)
    if(control_word()!=0) fail("unexpected FPCR");
#elif defined(__x86_64__)
    if((control_word() & MXCSR_CONTROL_MASK)!=MXCSR_REQUIRED) fail("unexpected MXCSR control");
#endif
#ifdef __APPLE__
    qos_result=pthread_set_qos_class_self_np(QOS_CLASS_USER_INITIATED,0);
#endif
    load(argv[2]);
    char command[256], name[32], mode[32];
    uint64_t iterations;
    while(fgets(command,sizeof command,stdin)) {
        if(!strcmp(command,"state\n")) {
            Dl_info loaded={0};
#if defined(__linux__)
            /* A PIE executable's address of an imported function is its
             * canonical PLT stub; report the object that defines it. */
            void *definition=dlsym(RTLD_NEXT,"cblas_ddot");
            if(!definition || !dladdr(definition,&loaded)) fail("loaded reference path");
#else
            if(!dladdr((void *)cblas_ddot,&loaded)) fail("loaded reference path");
#endif
            backend_t lanes={{0},0};
            bench_lane_backend(&lanes);
            if(lanes.len>=sizeof lanes.bytes) fail("lane backend name");
            printf("{\"worker\":\"f32-native-v1\",\"backend\":\"%s\",\"reference\":\"%s\","
                   "\"library\":\"%s\",\"threads\":%d,\"control\":%"PRIu64",\"qos\":%d,"
                   "\"lanes\":\"%.*s\"}\n",
                openblas_get_corename(),openblas_get_config(),loaded.dli_fname,
                openblas_get_num_threads(),control_word(),qos_result,
                (int)lanes.len,(const char *)lanes.bytes);
        } else if(sscanf(command,"observe %31s",name)==1) {
            method_t f=method(name);
            for(size_t b=0;b<8;b++) {
                output_t out={0}; f(banks[b],&out);
                printf("{\"bank\":%zu,\"selector\":%zu,\"bits\":[",b,selector(&out));
                for(size_t i=0;i<out.count;i++) printf("%s\"%016"PRIx64"\"",i?",":"",word(out.values[i]));
                puts("]}");
            }
            puts("{\"observed\":8}");
        } else if(sscanf(command,"sample %31s %"SCNu64" %31s",name,&iterations,mode)==3) {
            if(!iterations || (strcmp(mode,"throughput") && strcmp(mode,"chain"))) fail("sample arguments");
            uint64_t elapsed=measure(method(name),iterations,!strcmp(mode,"chain"));
            printf("{\"elapsed_ns\":%"PRIu64",\"iterations\":%"PRIu64",\"checksum\":\"%016"PRIx64"\"}\n",
                elapsed,iterations,sink);
        } else {
            fail("unknown worker command");
        }
        fflush(stdout);
    }
    for(size_t b=0;b<8;b++) free(banks[b]);
    return 0;
}
