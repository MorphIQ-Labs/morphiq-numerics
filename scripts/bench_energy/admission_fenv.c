/* Untimed aarch64 reference-observer FPU check; never changes the environment. */
#include <stdint.h>

uint64_t admission_fpcr(void) {
    uint64_t value;
    __asm__ volatile("mrs %0, fpcr" : "=r"(value));
    return value;
}
