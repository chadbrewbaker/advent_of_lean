# santa bench job (python3 -m santa bench job ...): v8 against v9 (the committed carry), 9 interleaved rounds. AI-assisted (Claude), human review required.
set -u
T=$(mktemp -d)
clang -O3 -mcpu=apple-m2 -std=gnu11 -D_DARWIN_C_SOURCE -DD10_ONLY_BUILD='"v8"' -o $T/v8 10/perf/day10_fast.c
clang -O3 -mcpu=apple-m2 -std=gnu11 -D_DARWIN_C_SOURCE -DD10_ONLY_BUILD='"v9"' -o $T/v9 10/perf/day10_fast.c
echo "== self-checks"
print -r -- "v8: $($T/v8 10/input.txt 0 40 | grep -m1 -E agree)"
print -r -- "v9: $($T/v9 10/input.txt 0 40 | grep -m1 -E agree)"
echo "== timings"
$T/v8 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R1 v8 | /"
$T/v9 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R1 v9 | /"
$T/v9 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R2 v9 | /"
$T/v8 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R2 v8 | /"
$T/v9 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R3 v9 | /"
$T/v8 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R3 v8 | /"
$T/v8 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R4 v8 | /"
$T/v9 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R4 v9 | /"
$T/v8 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R5 v8 | /"
$T/v9 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R5 v9 | /"
$T/v9 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R6 v9 | /"
$T/v8 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R6 v8 | /"
$T/v9 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R7 v9 | /"
$T/v8 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R7 v8 | /"
$T/v8 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R8 v8 | /"
$T/v9 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R8 v9 | /"
$T/v8 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R9 v8 | /"
$T/v9 10/input.txt 0 40 2>&1 | grep -E 'part [12] us' | sed "s/^/R9 v9 | /"
rm -rf $T
