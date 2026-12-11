#!/bin/bash
# AI-assisted (Claude), human review required.
# bench/freeze.sh: serialize a solution's compiled code as checked-in assembly, so that its build needs only an
# assembler and does not depend on which compiler (or version, or flags) the reader has.
#
#   bash bench/freeze.sh                                   every day's repo_best.c, for this platform
#   bash bench/freeze.sh 07                                day 7's repo_best.c
#   bash bench/freeze.sh bench/day07/solutions/mine.c      any solution
#   bash bench/freeze.sh --status                          which frozen files no longer match their sources
#   bash bench/freeze.sh --status --deep                   for this platform's stale files, also recompile and
#                                                          say whether the assembly itself changed
#   bash bench/freeze.sh --refresh                         re-freeze this platform's stale files whose assembly
#                                                          is unchanged (only their headers' hashes move)
#
# For SOLUTION.c on platform P (Linux_x86_64, Linux_aarch64, Darwin_aarch64) it writes
#   bench/dayNN/frozen/SOLUTION.P.s     the compiler's assembly of the whole solution (cc -S, the flags of
#                                       run.sh), with a header: compiler, flags, CPU features it needs, and
#                                       the SHA-256 of every repository file it was built from
#   bench/dayNN/solutions/SOLUTION_frozen.c
#                                       a stub naming, per platform, that assembly and the hand-written .S
#                                       files the solution links; run.sh builds it with the assembler alone
# Freeze each platform on its own machine (the assembly is per OS and ISA); the stub collects them all.
cd "$(dirname "$0")/.." || exit 1
. bench/env.sh
# a source's hash, without its "// bench-step-..." lines (the timeline's notes, which don't change the code)
sha() { if command -v sha256sum >/dev/null; then grep -v '^ *// *bench-step-' "$1" | sha256sum | cut -c1-64; else grep -v '^ *// *bench-step-' "$1" | shasum -a 256 | cut -c1-64; fi; }

# the compiler's assembly of solution $1 into $2, with run.sh's flags; the flags in $flags
compile_asm() {
  local cflags
  cflags="$(directive "$1" bench-cflags) $(directive "$1" bench-cflags-$isa)"
  flags="$base -std=c11 -w $cflags"
  $cc $flags -fno-ident -DBENCH_NAME_SUFFIX='"_frozen"' -S -o "$2" "$1" 2> "$2.log"
}

stale_files() {    # frozen files whose recorded sources changed, one per line
  for f in bench/day*/frozen/*.s; do
    [ -f "$f" ] || continue
    while read -r h p; do
      if [ ! -f "$p" ] || [ "$(sha "$p")" != "$h" ]; then echo "$f $p"; break; fi
    done < <(sed -n 's|^ \* source: \([0-9a-f]*\) \(.*\)$|\1 \2|p' "$f")
  done
}

# assembly with its local labels renamed in order of first use (adding a function renumbers .LFB1 -> .LFB2)
norm_asm() {
  python3 -c '
import re, sys
names = {}
pat = re.compile(r"(?<![\w.])(\.?L[A-Za-z_]*\d+(?:_\d+)*|Ltmp\d+|LBB\d+_\d+|Lloh\d+)\b")
sys.stdout.write(pat.sub(lambda m: names.setdefault(m.group(1), ".L_%d" % len(names)), sys.stdin.read()))'
}

# for a stale file of this platform: "same" if recompiling gives the frozen assembly (local label numbers
# aside), else the changed line count
asm_change() {
  local f=$1 s tmp=.lake/tmp/bench/deep.s
  s=$(sed -n 's|^/\* [^,]*, frozen for [^:]*: the compiler.s assembly of \(.*\)\.$|\1|p' "$f" | head -1)
  [ -f "$s" ] || { echo "no source"; return; }
  mkdir -p .lake/tmp/bench
  compile_asm "$s" "$tmp" || { echo "does not compile"; return; }
  local n
  n=$(diff <(sed '1,/^ \*\/$/d' "$f" | norm_asm) <(norm_asm < "$tmp") | grep -c '^[<>]')
  if [ "$n" = 0 ]; then echo same; else echo "$n lines differ"; fi
}

if [ "$1" = --status ]; then
  bad=0
  while read -r f p; do
    bad=1
    if [ "$2" = --deep ] && [[ "$f" == *".$plat.s" ]]; then echo "stale: $f ($p changed; assembly: $(asm_change "$f"))"
    else echo "stale: $f ($p changed)"; fi
  done < <(stale_files)
  [ $bad = 0 ] && echo "every frozen file matches its sources"
  exit $bad
fi

if [ "$1" = --refresh ]; then
  set --
  while read -r f p; do
    [[ "$f" == *".$plat.s" ]] || continue
    c=$(asm_change "$f")
    s=$(sed -n 's|^/\* [^,]*, frozen for [^:]*: the compiler.s assembly of \(.*\)\.$|\1|p' "$f" | head -1)
    if [ "$c" = same ]; then
      echo "refresh: $f (assembly unchanged)"; set -- "$@" "$s"
    else echo "left stale: $f (assembly: $c; re-freeze it with bash bench/freeze.sh $s)"; fi
  done < <(stale_files)
  [ $# -eq 0 ] && { echo "nothing to refresh"; exit 0; }
fi

# CPU features the frozen code may use, by platform (the build flags decide; listed so run.sh can skip a CPU without them)
case "$plat" in
  Linux_x86_64)  want="avx2 bmi1 bmi2 abm popcnt avx512f avx512bw avx512vl avx512dq avx512cd avx512vbmi avx512_vbmi2 avx512_vnni avx512_bitalg avx512_vpopcntdq gfni vpclmulqdq vaes"
                 req=""; for w in $want; do has_features "$w" && req="$req $w"; done ;;
  Linux_aarch64) req="asimddp" ;;
  Darwin_aarch64) req="FEAT_DotProd" ;;
  *) req="" ;;
esac

sols=()
if [ $# -eq 0 ]; then sols=(bench/day*/solutions/repo_best.c)
else for a in "$@"; do if [ -f "$a" ]; then sols+=("$a"); else sols+=(bench/day$a/solutions/repo_best.c); fi; done; fi

mkdir -p .lake/tmp/bench
for s in "${sols[@]}"; do
  dir=$(dirname "$s"); daydir=$(dirname "$dir"); name=$(basename "$s" .c)
  [ -n "$(directive "$s" bench-frozen)" ] && { echo "$s is itself frozen"; continue; }
  mkdir -p "$daydir/frozen"
  out="$daydir/frozen/$name.$plat.s"
  tmp=.lake/tmp/bench/freeze.s
  if ! compile_asm "$s" "$tmp"; then
    echo "FAILED: $s (see $tmp.log)"; continue
  fi
  deps=$($cc $flags -MM "$s" 2>/dev/null | tr ' \\' '\n\n' | grep -v ':$' | grep -v '^$' | grep -v '^/' | sort -u)
  {
    echo "/* $name, frozen for $plat: the compiler's assembly of $s."
    echo " * AI-assisted (Claude), human review required. Generated by bench/freeze.sh: do not edit, regenerate."
    echo " * compiler: $($cc --version 2>/dev/null | head -1)"
    echo " * flags: $flags"
    echo " * cpu: $cpu"
    echo " * requires:$req"
    echo " * date: $(date -u +%Y-%m-%dT%H:%MZ)"
    for d in $deps; do p=$(python3 -c "import os,sys; print(os.path.relpath(sys.argv[1]))" "$d"); echo " * source: $(sha "$p") $p"; done
    echo " */"
    cat "$tmp"
  } > "$out"
  echo "froze $s -> $out ($(wc -l < "$out") lines)"

  # the stub: one sources line and one requires line per platform that has a frozen file
  stub="$dir/${name}_frozen.c"
  {
    echo "/* $name, frozen: the compiled assembly of $name.c, checked in (bench/dayNN/frozen/), so the build needs"
    echo "   only an assembler. Generated by bench/freeze.sh; regenerate after changing $name.c or what it includes"
    echo "   (bash bench/freeze.sh --status lists stale files). AI-assisted (Claude), human review required. */"
    echo "// bench-frozen: $name.c"
    for f in "$daydir"/frozen/"$name".*.s; do
      p=$(basename "$f" .s); p=${p#"$name".}; pisa=${p#*_}
      extra=""
      for e in $(sed -n "s|^ *// *bench-sources: *||p; s|^ *// *bench-sources-$pisa: *||p" "$s" | sed "s|\${ISA}|$pisa|g"); do extra="$extra $e"; done
      echo "// bench-sources-$p: ../frozen/$(basename "$f")$extra"
      echo "// bench-requires-$p:$(sed -n 's|^ \* requires:||p' "$f" | head -1)"
    done
  } > "$stub"
  echo "wrote $stub"
done
