/* Untimed reference-observer FPU check; never changes the environment. */
#include <stdint.h>

#if defined(__aarch64__)
uint64_t admission_fpcr(void) {
    uint64_t value;
    __asm__ volatile("mrs %0, fpcr" : "=r"(value));
    return value;
}
#elif defined(__x86_64__)
uint32_t admission_mxcsr(void) {
    uint32_t value;
    __asm__ volatile("stmxcsr %0" : "=m"(value));
    return value;
}
#endif
