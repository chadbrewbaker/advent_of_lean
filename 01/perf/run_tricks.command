#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 1: the ten tricks from the roofline report, measured on the M2. Writes results_tricks.txt.
#   1. versions v7 (baseline) and v10..v18, with hardware counters, plus phase counters (trick 1)
#   2. llvm-mca's static model of each counting loop (if Homebrew LLVM is installed)
#   3. whole-process time: empty program, old stdio program, trimmed programs (trick 10)
#   4. the Lean proofs for tricks 6 and 9 (lake build + axioms)
cd "$(dirname "$0")" || exit 1
exec > >(tee results_tricks.txt) 2>&1
echo "== Day 1 tricks, $(sysctl -n machdep.cpu.brand_string), $(date)"
mkdir -p build
CF="-O3 -mcpu=apple-m2"; cc $CF -c -x c /dev/null -o /dev/null 2>/dev/null || CF="-O3 -mcpu=native"
echo "cc $CF ($(cc --version | head -1))"
cc $CF -Wno-unused-function day01_tricks.c -o build/day01_tricks || exit 1
cc $CF -Wno-unused-function day01_perf.c -o build/day01_perf || exit 1
cc $CF -Wl,-dead_strip -Wno-unused-function -Wno-unused-result day01_fast.c -o build/day01_fast || exit 1
cc $CF -Wl,-dead_strip -Wno-unused-function -Wno-unused-result -DUSE_MMAP day01_fast.c -o build/day01_fast_mmap || exit 1
cc -O2 empty.c -o build/empty || exit 1

echo; echo "== 0. SWAR parser: exhaustive check (all valid record pairs, 10^8 format checks)"
cc -O2 swar_check.c -o build/swar_check && ./build/swar_check || echo "   SWAR CHECK FAILED"

echo; echo "== 1. versions and phases (hardware counters, min of 9 repeats)"
./build/day01_tricks ../input.txt 20000

echo; echo "== 2. llvm-mca (static model) of each counting loop"
LLVM=$(ls -d /opt/homebrew/opt/llvm/bin 2>/dev/null)
if [ -n "$LLVM" ]; then
  "$LLVM/clang" $CF -S -Wno-unused-function day01_tricks.c -o build/tricks.s 2>/dev/null
  python3 - "$LLVM" <<'PY'
import re, subprocess, sys
llvm = sys.argv[1]; s = open('build/tricks.s').read()
for f in ['_solve_v7', '_solve_v12', '_solve_v14', '_solve_v15', '_solve_v16', '_solve_v21', '_solve_v25', '_solve_v28', '_solve_v33']:
    m = re.search(r'^' + f + r':.*?(?=^_\w+:)', s, re.S | re.M)
    if not m: print(f"   {f}: not found"); continue
    blocks = re.split(r'\n(?=LBB\S+:)', m.group(0))
    hot = max(blocks, key=lambda b: b.count('ldrb') + b.count('ldrh'))
    ins = [l for l in hot.splitlines()[1:] if l.startswith('\t') and not l.strip().startswith(('.', ';', '//'))]
    ins = [l for l in ins if not re.match(r'\s*b(\.\w+)?\s', l)]
    open('build/loop.s', 'w').write('\n'.join(ins) + '\n')
    r = subprocess.run([llvm + '/llvm-mca', '-mcpu=apple-m2', '-iterations=200', 'build/loop.s'], capture_output=True, text=True)
    g = lambda k: (re.search(k + r':\s*([\d.]+)', r.stdout) or [None, '?'])[1]
    print(f"   {f:12s} {len(ins):3d} instr per 8 IDs   Block RThroughput {g('Block RThroughput')}   IPC {g('IPC')}")
PY
else echo "   (Homebrew LLVM not found)"; fi

echo; echo "== 3. whole process (startup included), best of 5 x 40 runs"
t() { python3 - "$@" <<'PY'
import subprocess, sys, time
cmd = sys.argv[1:]; best = []
for r in range(5):
    t0 = time.perf_counter_ns()
    for i in range(40): subprocess.run(cmd, stdout=subprocess.DEVNULL)
    best.append((time.perf_counter_ns() - t0) / 40 / 1000)
print(f"   {min(best):8.0f} µs   {' '.join(cmd)}")
PY
}
t ./build/empty
t ./build/day01_perf ../input.txt 1 answer
t ./build/day01_fast ../input.txt
t ./build/day01_fast_mmap ../input.txt
echo "   answers: $(./build/day01_fast ../input.txt) (read)   $(./build/day01_fast_mmap ../input.txt) (mmap)"
ls -l build/empty build/day01_perf build/day01_fast build/day01_fast_mmap | awk '{print "   " $5 " bytes  " $9}'
echo "   dylibs of day01_fast: $(otool -L build/day01_fast | tail -n +2 | awk '{print $1}' | tr '\n' ' ')"

echo; echo "== 4. Lean: tricks 6 and 9, SWAR, the synthesized mask, the v29/v33 model, machine floors"
cd ../.. && lake build Day01.Pack Day01.Updates Day01.Swar Day01.Pack16 Day01.Blocked Day01.Machine Day01.Cand Day01.CandModel 2>&1 | grep -E "error|Built Day01.(Pack|Updates|Swar|Pack16|Blocked|Machine|Cand|CandModel)|Build completed" 
cat > /tmp/day01_tricks_axioms.lean <<'LEAN'
import Day01.Pack
import Day01.Updates
import Day01.Swar
import Day01.Pack16
import Day01.Blocked
import Day01.Machine
import Day01.Cand
import Day01.CandModel
#print axioms Day01.Pack.net_eq_insK
#print axioms Day01.Pack.netMin_eq_insKMin
#print axioms Day01.Pack.topKey_lt_iff
#print axioms Day01.Pack.botKey_wrap
#print axioms Day01.Updates.roofline_updates_input
#print axioms Day01.Swar.swar_valid
#print axioms Day01.Swar.swar_ids
#print axioms Day01.Swar.fold_mask_nat
#print axioms Day01.Pack16.top16_orn
#print axioms Day01.Pack16.sat_flag
#print axioms Day01.Pack16.raw_dot_bound
#print axioms Day01.Blocked.model_input
#print axioms Day01.Blocked.model_spec
#print axioms Day01.Blocked.blockKey_max
#print axioms Day01.Machine.hist_floor_input
#print axioms Day01.Cand.sum_mod_eq
#print axioms Day01.Cand.bias_check
#print axioms Day01.Cand.top3_in_top3_blocks
#print axioms Day01.Cand.lanes8
#print axioms Day01.Cand.lanes8B
#print axioms Day01.CandModel.modelCand_spec
#print axioms Day01.CandModel.modelCand_input
#print axioms Day01.CandModel.network_eq_pick
#print axioms Day01.CandModel.pick_threshold
LEAN
lake env lean /tmp/day01_tricks_axioms.lean
echo; echo "== done $(date)"
