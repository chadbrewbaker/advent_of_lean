/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static uint8_t T[4096] __attribute__((aligned(64)));
int main(void) {
    uint64_t d; __asm__ volatile("mrs %0, dczid_el0" : "=r"(d));
    printf("DCZID_EL0 = %#llx: DZP=%llu, block = %u bytes\n", (unsigned long long)d, (unsigned long long)((d >> 4) & 1), 4u << (d & 15));
    memset(T, 0xAB, sizeof T);
    for (int i = 0; i < 1024; i += 64) __asm__ volatile("dc zva, %0" :: "r"(T + i) : "memory");
    int z = 1; for (int i = 0; i < 1024; i++) if (T[i]) z = 0; printf("zeroed: %d, next byte %#x\n", z, T[1024]);
    double t0 = now(); for (long r = 0; r < 10000000; r++) { for (int i = 0; i < 1024; i += 64) __asm__ volatile("dc zva, %0" :: "r"(T + i) : "memory"); }
    printf("16 x dc zva (1 KB): %.2f ns\n", (now() - t0) / 1e7);
    t0 = now(); for (long r = 0; r < 10000000; r++) { __asm__ volatile("movi v0.16b, #0xff\n .set i, 0\n .rept 32\n stp q0, q0, [%0, #i]\n .set i, i + 32\n .endr" :: "r"(T) : "v0", "memory"); }
    printf("32 x stp q (1 KB):  %.2f ns\n", (now() - t0) / 1e7);
    return 0;
}
