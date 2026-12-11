/* Day 9: v3 to v7 again at rows of two 64-bit words and of one, every name suffixed _n2 / _n1, for v9.
   Generated from day09_rows.h's top-level names by check/gen_narrow.py; regenerate when a name is added there.
   AI-assisted (Claude), human review required. */
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-function"   /* v3 to v6 are not used at these widths */
#define D9CAT_(a, b) a##b
#define D9CAT(a, b) D9CAT_(a, b)
#define D9W(x) D9CAT(x, D9SUF)
#undef NW
#define NW 2
#define D9SUF _n2
#define row_t D9W(row_t)
#define VK3 D9W(VK3)
#define VO3 D9W(VO3)
#define HK3 D9W(HK3)
#define HO3 D9W(HO3)
#define DMG3 D9W(DMG3)
#define SHP3 D9W(SHP3)
#define DIRTY3 D9W(DIRTY3)
#define W3 D9W(W3)
#define H3 D9W(H3)
#define N3 D9W(N3)
#define sp3 D9W(sp3)
#define stk3 D9W(stk3)
#define COLBIT D9W(COLBIT)
#define shl1 D9W(shl1)
#define shr1 D9W(shr1)
#define SHC D9W(SHC)
#define SHCH D9W(SHCH)
#define parse3 D9W(parse3)
#define pair3 D9W(pair3)
#define two3 D9W(two3)
#define new_on3 D9W(new_on3)
#define mark3 D9W(mark3)
#define each_bit D9W(each_bit)
#define update3 D9W(update3)
#define oth3 D9W(oth3)
#define plen3 D9W(plen3)
#define set_off3 D9W(set_off3)
#define run3 D9W(run3)
#define total3 D9W(total3)
#define init3 D9W(init3)
#define p1_v3 D9W(p1_v3)
#define p2_v3 D9W(p2_v3)
#define CLS16 D9W(CLS16)
#define planes32 D9W(planes32)
#define mm16 D9W(mm16)
#define parse4 D9W(parse4)
#define pair4 D9W(pair4)
#define two4 D9W(two4)
#define new_on4 D9W(new_on4)
#define mark4 D9W(mark4)
#define each_bit4 D9W(each_bit4)
#define update4 D9W(update4)
#define oth4 D9W(oth4)
#define plen4 D9W(plen4)
#define set_off4 D9W(set_off4)
#define run4 D9W(run4)
#define total4 D9W(total4)
#define p1_v4 D9W(p1_v4)
#define p2_v4 D9W(p2_v4)
#define v4u D9W(v4u)
#define ld5 D9W(ld5)
#define st5 D9W(st5)
#define vshl1 D9W(vshl1)
#define vshr1 D9W(vshr1)
#define vany D9W(vany)
#define oth5 D9W(oth5)
#define P5 D9W(P5)
#define E5 D9W(E5)
#define two5 D9W(two5)
#define set_off5 D9W(set_off5)
#define pair5 D9W(pair5)
#define each_bit5 D9W(each_bit5)
#define update5 D9W(update5)
#define run5 D9W(run5)
#define p1_v5 D9W(p1_v5)
#define p2_v5 D9W(p2_v5)
#define bulk_pair6 D9W(bulk_pair6)
#define run6 D9W(run6)
#define p2_v6 D9W(p2_v6)
#define sweep7 D9W(sweep7)
#define run7 D9W(run7)
#define p1_v7 D9W(p1_v7)
#define p2_v7 D9W(p2_v7)
#include "day09_rows.h"
#undef row_t
#undef VK3
#undef VO3
#undef HK3
#undef HO3
#undef DMG3
#undef SHP3
#undef DIRTY3
#undef W3
#undef H3
#undef N3
#undef sp3
#undef stk3
#undef COLBIT
#undef shl1
#undef shr1
#undef SHC
#undef SHCH
#undef parse3
#undef pair3
#undef two3
#undef new_on3
#undef mark3
#undef each_bit
#undef update3
#undef oth3
#undef plen3
#undef set_off3
#undef run3
#undef total3
#undef init3
#undef p1_v3
#undef p2_v3
#undef CLS16
#undef planes32
#undef mm16
#undef parse4
#undef pair4
#undef two4
#undef new_on4
#undef mark4
#undef each_bit4
#undef update4
#undef oth4
#undef plen4
#undef set_off4
#undef run4
#undef total4
#undef p1_v4
#undef p2_v4
#undef v4u
#undef ld5
#undef st5
#undef vshl1
#undef vshr1
#undef vany
#undef oth5
#undef P5
#undef E5
#undef two5
#undef set_off5
#undef pair5
#undef each_bit5
#undef update5
#undef run5
#undef p1_v5
#undef p2_v5
#undef bulk_pair6
#undef run6
#undef p2_v6
#undef sweep7
#undef run7
#undef p1_v7
#undef p2_v7
#undef D9SUF

#undef NW
#define NW 1
#define D9SUF _n1
#define row_t D9W(row_t)
#define VK3 D9W(VK3)
#define VO3 D9W(VO3)
#define HK3 D9W(HK3)
#define HO3 D9W(HO3)
#define DMG3 D9W(DMG3)
#define SHP3 D9W(SHP3)
#define DIRTY3 D9W(DIRTY3)
#define W3 D9W(W3)
#define H3 D9W(H3)
#define N3 D9W(N3)
#define sp3 D9W(sp3)
#define stk3 D9W(stk3)
#define COLBIT D9W(COLBIT)
#define shl1 D9W(shl1)
#define shr1 D9W(shr1)
#define SHC D9W(SHC)
#define SHCH D9W(SHCH)
#define parse3 D9W(parse3)
#define pair3 D9W(pair3)
#define two3 D9W(two3)
#define new_on3 D9W(new_on3)
#define mark3 D9W(mark3)
#define each_bit D9W(each_bit)
#define update3 D9W(update3)
#define oth3 D9W(oth3)
#define plen3 D9W(plen3)
#define set_off3 D9W(set_off3)
#define run3 D9W(run3)
#define total3 D9W(total3)
#define init3 D9W(init3)
#define p1_v3 D9W(p1_v3)
#define p2_v3 D9W(p2_v3)
#define CLS16 D9W(CLS16)
#define planes32 D9W(planes32)
#define mm16 D9W(mm16)
#define parse4 D9W(parse4)
#define pair4 D9W(pair4)
#define two4 D9W(two4)
#define new_on4 D9W(new_on4)
#define mark4 D9W(mark4)
#define each_bit4 D9W(each_bit4)
#define update4 D9W(update4)
#define oth4 D9W(oth4)
#define plen4 D9W(plen4)
#define set_off4 D9W(set_off4)
#define run4 D9W(run4)
#define total4 D9W(total4)
#define p1_v4 D9W(p1_v4)
#define p2_v4 D9W(p2_v4)
#define v4u D9W(v4u)
#define ld5 D9W(ld5)
#define st5 D9W(st5)
#define vshl1 D9W(vshl1)
#define vshr1 D9W(vshr1)
#define vany D9W(vany)
#define oth5 D9W(oth5)
#define P5 D9W(P5)
#define E5 D9W(E5)
#define two5 D9W(two5)
#define set_off5 D9W(set_off5)
#define pair5 D9W(pair5)
#define each_bit5 D9W(each_bit5)
#define update5 D9W(update5)
#define run5 D9W(run5)
#define p1_v5 D9W(p1_v5)
#define p2_v5 D9W(p2_v5)
#define bulk_pair6 D9W(bulk_pair6)
#define run6 D9W(run6)
#define p2_v6 D9W(p2_v6)
#define sweep7 D9W(sweep7)
#define run7 D9W(run7)
#define p1_v7 D9W(p1_v7)
#define p2_v7 D9W(p2_v7)
#include "day09_rows.h"
#undef row_t
#undef VK3
#undef VO3
#undef HK3
#undef HO3
#undef DMG3
#undef SHP3
#undef DIRTY3
#undef W3
#undef H3
#undef N3
#undef sp3
#undef stk3
#undef COLBIT
#undef shl1
#undef shr1
#undef SHC
#undef SHCH
#undef parse3
#undef pair3
#undef two3
#undef new_on3
#undef mark3
#undef each_bit
#undef update3
#undef oth3
#undef plen3
#undef set_off3
#undef run3
#undef total3
#undef init3
#undef p1_v3
#undef p2_v3
#undef CLS16
#undef planes32
#undef mm16
#undef parse4
#undef pair4
#undef two4
#undef new_on4
#undef mark4
#undef each_bit4
#undef update4
#undef oth4
#undef plen4
#undef set_off4
#undef run4
#undef total4
#undef p1_v4
#undef p2_v4
#undef v4u
#undef ld5
#undef st5
#undef vshl1
#undef vshr1
#undef vany
#undef oth5
#undef P5
#undef E5
#undef two5
#undef set_off5
#undef pair5
#undef each_bit5
#undef update5
#undef run5
#undef p1_v5
#undef p2_v5
#undef bulk_pair6
#undef run6
#undef p2_v6
#undef sweep7
#undef run7
#undef p1_v7
#undef p2_v7
#undef D9SUF

#undef NW
#define NW 4
#pragma GCC diagnostic pop
