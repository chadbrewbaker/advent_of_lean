# AI-assisted (Claude), human review required.
"""Write K reorderings of a day's input lines to bench/dayNN/inputs/shuffle_k.txt (for days whose answers do not
depend on the order of the lines: 1, 6, 7). Their answers are not assumed: bench/run.sh --solve-with ref adds
them to answers.tsv from the reference solution.

    python3 bench/make_shuffles.py 07 8
"""
import os, random, sys

day, k = sys.argv[1], int(sys.argv[2])
src = f'{day}/input.txt'
text = open(src, 'rb').read()
end = b'\n' if text.endswith(b'\n') else b''
lines = [l for l in text.split(b'\n') if l]
out = f'bench/day{day}/inputs'
os.makedirs(out, exist_ok=True)
rng = random.Random(int(day) * 1000 + k)
for i in range(1, k + 1):
    rng.shuffle(lines)
    open(f'{out}/shuffle_{i}.txt', 'wb').write(b'\n'.join(lines) + end)
    print(f'{out}/shuffle_{i}.txt')
