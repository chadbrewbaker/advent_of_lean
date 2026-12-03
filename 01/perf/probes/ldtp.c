/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#include <stdio.h>
#include <stdint.h>
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
#define N 20000000L
static uint8_t T[8192] __attribute__((aligned(64)));
int main(void) {
    double G = 3.15;
#define RUN(name, body) { double t0 = now(); for (long i = 0; i < N; i++) __asm__ volatile(body :: "r"(T) : "v0","v1","v2","v3","v4","v5","v6","v7","v8","v9","v10","v11","v12","v13","v14","v15","memory"); \
    double t = (now() - t0) / N * G; printf("%-34s %.2f cycles/iter\n", name, t); }
    RUN("12 ldr q", "ldr q0,[%0]\n ldr q1,[%0,16]\n ldr q2,[%0,32]\n ldr q3,[%0,48]\n ldr q4,[%0,64]\n ldr q5,[%0,80]\n ldr q6,[%0,96]\n ldr q7,[%0,112]\n ldr q8,[%0,128]\n ldr q9,[%0,144]\n ldr q10,[%0,160]\n ldr q11,[%0,176]")
    RUN("6 ldp q (12 regs)", "ldp q0,q1,[%0]\n ldp q2,q3,[%0,32]\n ldp q4,q5,[%0,64]\n ldp q6,q7,[%0,96]\n ldp q8,q9,[%0,128]\n ldp q10,q11,[%0,160]")
    RUN("3 ld1 {4 regs} (12 regs)", "ld1 {v0.16b-v3.16b},[%0]\n add x9, %0, 64\n ld1 {v4.16b-v7.16b},[x9]\n add x10, %0, 128\n ld1 {v8.16b-v11.16b},[x10]")
    RUN("12 strb", "strb wzr,[%0]\n strb wzr,[%0,100]\n strb wzr,[%0,200]\n strb wzr,[%0,300]\n strb wzr,[%0,400]\n strb wzr,[%0,500]\n strb wzr,[%0,600]\n strb wzr,[%0,700]\n strb wzr,[%0,800]\n strb wzr,[%0,900]\n strb wzr,[%0,1000]\n strb wzr,[%0,1100]")
    RUN("6 ldp q + 6 strb", "ldp q0,q1,[%0,512]\n strb wzr,[%0]\n ldp q2,q3,[%0,544]\n strb wzr,[%0,100]\n ldp q4,q5,[%0,576]\n strb wzr,[%0,200]\n ldp q6,q7,[%0,608]\n strb wzr,[%0,300]\n ldp q8,q9,[%0,640]\n strb wzr,[%0,400]\n ldp q10,q11,[%0,672]\n strb wzr,[%0,500]")
    RUN("6 ldrb + 6 strb (diff addr)", "ldrb w9,[%0,2048]\n strb wzr,[%0]\n ldrb w9,[%0,2100]\n strb wzr,[%0,100]\n ldrb w9,[%0,2200]\n strb wzr,[%0,200]\n ldrb w9,[%0,2300]\n strb wzr,[%0,300]\n ldrb w9,[%0,2400]\n strb wzr,[%0,400]\n ldrb w9,[%0,2500]\n strb wzr,[%0,500]")
    return 0;
}
