/* bench/day07/gen_random.c: random instruction sets for Day 7, consistent by construction (random true
   positions; every line true of them), kept only when the reference places the SHOVEL and forces X onto
   whole coordinates. AI-assisted (Claude), human review required.

       cc -O2 -std=c11 -D_GNU_SOURCE -o gen bench/day07/gen_random.c && ./gen 4 bench/day07/inputs
       bash bench/run.sh --answers 07          (then adds their answers from the reference)        */
#define DAY07_NO_MAIN
#include "../../07/perf/day07_fast.c"
int main(int argc, char **argv)
{
    int want = argc > 1 ? atoi(argv[1]) : 4;
    const char *dir = argc > 2 ? argv[2] : "bench/day07/inputs";
    static char t[1 << 18];
    rs = 0x5EED0007ull;
    for (int k = 0, made = 0; made < want && k < 10000; k++) {
        size_t n = random_instr(t);
        if (n < 8000) continue;                              /* keep the larger ones */
        answers A = ref_answers(t, n);
        if (!A.p1 || A.p2 != 1) continue;
        char path[512];
        snprintf(path, sizeof path, "%s/random_%d.txt", dir, ++made);
        FILE *f = fopen(path, "wb");
        if (!f) { perror(path); return 1; }
        fwrite(t, 1, n, f); fputc('\n', f); fclose(f);
        printf("%s\n", path);
    }
    return 0;
}
