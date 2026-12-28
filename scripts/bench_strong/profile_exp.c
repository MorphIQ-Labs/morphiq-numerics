#include <inttypes.h>
#include <stdio.h>
#include <string.h>

extern void control_exp_slice(const double *, double *, size_t);

int main(void) {
    double input[4096], output[4096];
    for (size_t i = 0; i < 4096; ++i) {
        uint64_t word;
        if (scanf("%" SCNx64, &word) != 1) return 1;
        memcpy(&input[i], &word, sizeof word);
    }
    for (unsigned i = 0; i < 8192; ++i)
        control_exp_slice(input, output, 4096);
    return fwrite(output, sizeof output, 1, stdout) != 1;
}
