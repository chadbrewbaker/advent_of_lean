# bench/env.sh: the platform, compiler and flags, shared by run.sh and freeze.sh (sourced; run from the
# repository root). AI-assisted (Claude), human review required.
case "$(uname -m)" in x86_64|amd64) isa=x86_64 ;; arm64|aarch64) isa=aarch64 ;; *) isa=$(uname -m) ;; esac
os=$(uname -s)
plat="${os}_${isa}"
cc=${CC:-cc}
if [ "$isa" = x86_64 ]; then base="-O3 -march=native"
else
  base="-O3"   # AArch64: the M2 by name (clang), else ARMv8.4 (dot products: every Apple core, Neoverse N1 on)
  for f in "-mcpu=apple-m2" "-march=armv8.4-a"; do
    if echo 'int main(void){return 0;}' | $cc -O3 $f -x c - -o /dev/null 2>/dev/null; then base="-O3 $f"; break; fi
  done
fi
# feature macros for every file (glibc and macOS hide clock_gettime, MAP_* and friends under -std=c11)
if [ "$os" = Darwin ]; then base="$base -D_DARWIN_C_SOURCE"; else base="$base -D_GNU_SOURCE"; fi

cpu=$(sysctl -n machdep.cpu.brand_string 2>/dev/null)
[ -n "$cpu" ] || cpu=$(lscpu 2>/dev/null | sed -n 's/^Model name: *//p' | head -1)
[ -n "$cpu" ] || cpu="$(lscpu 2>/dev/null | sed -n 's/^Vendor ID: *//p' | head -1) $(uname -m) (VM?)"
machine="${os}_${isa}_$(echo "$cpu" | tr -c 'A-Za-z0-9' '_' | sed 's/__*/_/g; s/_$//')"

# directive FILE NAME: the values of "// NAME: ..." lines in FILE, ${ISA} expanded
directive() { sed -n "s|^ *// *$2: *||p" "$1" | sed "s|\${ISA}|$isa|g" | tr '\n' ' '; }

# has_features WORD...: the CPU has them all (Linux: /proc/cpuinfo flags; macOS: sysctl hw.optional.arm.WORD)
has_features() {
  local w
  for w in "$@"; do
    if [ "$os" = Darwin ]; then [ "$(sysctl -n hw.optional.arm.$w 2>/dev/null)" = 1 ] || return 1
    else grep -m1 -E '^(flags|Features)' /proc/cpuinfo | tr ' \t' '\n\n' | grep -qx "$w" || return 1; fi
  done
}

# build SOLUTION BINARY: the harness and one solution (a frozen one: its checked-in assembly for this
# platform). Returns 3 when a frozen solution has no assembly for this platform or needs a missing feature.
build() {
  local s=$1 bin=$2 dir cflags srcs f req
  dir=$(dirname "$s")
  if [ -n "$(directive "$s" bench-frozen)" ]; then
    srcs=""
    for f in $(directive "$s" bench-sources-$plat); do srcs="$srcs $dir/$f"; done
    [ -n "$srcs" ] || { echo "not frozen for $plat" > "$bin.log"; return 3; }
    req=$(directive "$s" bench-requires-$plat)
    has_features $req || { echo "needs: $req" > "$bin.log"; return 3; }
    $cc $base -std=c11 -w -o "$bin" bench/harness.c $srcs 2> "$bin.log"
    return
  fi
  cflags="$(directive "$s" bench-cflags) $(directive "$s" bench-cflags-$isa)"
  srcs=""
  for f in $(directive "$s" bench-sources) $(directive "$s" bench-sources-$isa); do srcs="$srcs $dir/$f"; done
  $cc $base -std=c11 -w $cflags -o "$bin" bench/harness.c "$s" $srcs 2> "$bin.log"
}

# build_counted SOLUTION WORK: the harness and one solution with every line of its assembly counted
# (bench/asmcount.py): WORK/bin, and the maps from counters to lines in the array maps (bench/profile.sh,
# bench/timeline.sh). A C solution is compiled to assembly first, with run.sh's flags.
build_counted() {
  local s=$1 work=$2 dir name cflags f i ext out srcs=() inst=()
  dir=$(dirname "$s"); name=$(basename "$s" .c); maps=()
  if [ -n "$(directive "$s" bench-frozen)" ]; then
    for f in $(directive "$s" bench-sources-$plat); do srcs+=("$dir/$f"); done
    [ ${#srcs[@]} -gt 0 ] || { echo "$s: not frozen for $plat"; return 3; }
  else
    cflags="$(directive "$s" bench-cflags) $(directive "$s" bench-cflags-$isa)"
    $cc $base -std=c11 -w $cflags -S -o "$work/$name.s" "$s" || return 1
    srcs+=("$work/$name.s")
    for f in $(directive "$s" bench-sources) $(directive "$s" bench-sources-$isa); do srcs+=("$dir/$f"); done
  fi
  i=0
  for f in "${srcs[@]}"; do
    ext=${f##*.}; out="$work/f$i.$ext"
    python3 bench/asmcount.py instrument "$f" "$out" "f$i" "$work/f$i.json" --isa "$isa" --os "$os" || return 1
    inst+=("$out"); maps+=("$work/f$i.json"); i=$((i + 1))
  done
  python3 bench/asmcount.py runtime "$work/asmcount_rt.c" "${maps[@]}" || return 1
  $cc $base -std=c11 -w -o "$work/bin" bench/harness.c "$work/asmcount_rt.c" "${inst[@]}" 2> "$work/build.log" ||
    { echo "BUILD FAILED (see $work/build.log)"; return 1; }
}
