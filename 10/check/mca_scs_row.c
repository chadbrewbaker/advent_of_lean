/* One row of v8's lazy LCS table (10/perf/day10_fast.c, s2_add_row), marked for llvm-mca (santa mca).
   CARRY=0: the cell reads its left neighbour in the chain back from memory (a store-to-load forward every cell
   whose parent is the previous rank, the usual case along a path); CARRY=1: the previous cell stays in a
   register and a select picks it when q == rb - 1. No system headers: it cross-compiles for any target.
   AI-assisted (Claude), human review required. */
typedef unsigned short u16;
typedef unsigned char u8;
#ifndef CARRY
#define CARRY 0
#endif
void row(u16 *restrict rowC, const u16 *restrict rowP, const u16 *restrict prb, const u8 *restrict wb, u8 w, int nsb)
{
    u16 prev = 0;
    rowC[0] = 0;
    for (int rb = 1; rb < nsb; rb++) {
        __asm__ volatile("# LLVM-MCA-BEGIN cell");
        int q = prb[rb];
        u16 v1 = (u16)(rowP[q] + 1), x1 = rowP[rb];
#if CARRY
        u16 x2 = q == rb - 1 ? prev : rowC[q];
#else
        u16 x2 = rowC[q];
#endif
        u16 v2 = x1 > x2 ? x1 : x2;
        u16 v = wb[rb] == w ? v1 : v2;
        rowC[rb] = v;
        prev = v;
        __asm__ volatile("# LLVM-MCA-END");
    }
    (void)prev;
}
