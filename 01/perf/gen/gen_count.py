# AI-assisted (Claude), human review required.
# Generates software-pipelined counting loops (variants of count_raw8_p5) for experiments.
import sys
SETS5 = [('x1','x2','x3','x4'),('x5','x6','x7','x8'),('x9','x10','x11','x12'),('x13','x14','x15','x16'),('x17','x19','x20','x21')]
SETS4 = SETS5[:4]

def gen(name, S, sets, mode='regs', val=True, table='TB8', incmode='rmw', esz='b'):
    def parse(j):
        r0,r1,r2,r3 = sets[j]
        L = ['ldp    q16, q17, [%[q]], #32', 'movi   v18.2d, #0', 'udot   v18.4s, v16.16b, %[w].16b',
             'movi   v19.2d, #0', 'udot   v19.4s, v17.16b, %[w].16b']
        if val:
            L += ['sub    v16.16b, v16.16b, %[pv].16b', 'sub    v17.16b, v17.16b, %[pv].16b',
                  'umax   v16.16b, v16.16b, v17.16b', 'umax   %[mx].16b, %[mx].16b, v16.16b']
        if mode == 'regs':
            L += [f'fmov   {r0}, d18', f'mov    {r1}, v18.d[1]', f'fmov   {r2}, d19', f'mov    {r3}, v19.d[1]']
        elif mode == 'half':
            L += [f'fmov   {r0}, d18', f'mov    {r1}, v18.d[1]', f'str    q19, [%[buf], #{16*j}]']
        elif mode == 'all':
            L += [f'stp    q18, q19, [%[buf], #{32*j}]']
        return L
    LD = {'b': 'ldrb', 'h': 'ldrh', 'w': 'ldr '}[esz]; ST = {'b': 'strb', 'h': 'strh', 'w': 'str '}[esz]
    SH = {'b': '', 'h': ' #1', 'w': ' #2'}[esz]; LSL = {'b': '', 'h': ', lsl #1', 'w': ', lsl #2'}[esz]
    def inc_lo(w):
        if esz != 'b':
            if incmode == 'rmw':   return [f'{LD}   w26, [%[t], {w}, uxtw{SH}]', 'add    w26, w26, #1', f'{ST}   w26, [%[t], {w}, uxtw{SH}]']
            if incmode == 'store': return [f'{ST}   w28, [%[t], {w}, uxtw{SH}]']
        if incmode == 'rmw':   return [f'ldrb   w26, [%[t], {w}, uxtw]', 'add    w26, w26, #1', f'strb   w26, [%[t], {w}, uxtw]']
        if incmode == 'load':  return [f'ldrb   w26, [%[t], {w}, uxtw]', 'add    x28, x28, x26']
        if incmode == 'store': return [f'strb   w28, [%[t], {w}, uxtw]']
        if incmode == 'addr':  return [f'add    x26, %[t], {w}, uxtw', 'ldrb   w27, [x26]', 'add    w27, w27, #1', 'strb   w27, [x26]']
        if incmode == 'copy':  return [f'ldrb   w26, [%[t], {w}, uxtw]', 'add    w26, w26, #1', f'strb   w26, [%[t2], {w}, uxtw]']
        if incmode == 'dec':   return [f'ldrb   w26, [%[t], {w}, uxtw]', 'sub    w26, w26, #1', f'strb   w26, [%[t], {w}, uxtw]']
        if incmode == 'twostore': return [f'strb   w28, [%[t], {w}, uxtw]', f'strb   w28, [%[t2], {w}, uxtw]']
    def inc_hi(x):
        if esz != 'b':
            if incmode == 'rmw':   return [f'{LD}   w26, [%[t], x27{LSL}]', 'add    w26, w26, #1', f'{ST}   w26, [%[t], x27{LSL}]']
            if incmode == 'store': return [f'{ST}   w28, [%[t], x27{LSL}]']
        if incmode == 'rmw':   return ['ldrb   w26, [%[t], x27]', 'add    w26, w26, #1', 'strb   w26, [%[t], x27]']
        if incmode == 'load':  return ['ldrb   w26, [%[t], x27]', 'add    x28, x28, x26']
        if incmode == 'store': return ['strb   w28, [%[t], x27]']
        if incmode == 'addr':  return ['add    x26, %[t], x27', 'ldrb   w27, [x26]', 'add    w27, w27, #1', 'strb   w27, [x26]']
        if incmode == 'copy':  return ['ldrb   w26, [%[t], x27]', 'add    w26, w26, #1', 'strb   w26, [%[t2], x27]']
        if incmode == 'dec':   return ['ldrb   w26, [%[t], x27]', 'sub    w26, w26, #1', 'strb   w26, [%[t], x27]']
        if incmode == 'twostore': return ['strb   w28, [%[t], x27]', 'strb   w28, [%[t2], x27]']
    def inc_pair(x):
        w = 'w' + x[1:]
        if incmode == 'addr':
            return inc_lo(w) + [f'add    x26, %[t], {x}, lsr #32', 'ldrb   w27, [x26]', 'add    w27, w27, #1', 'strb   w27, [x26]']
        return [f'lsr    x27, {x}, #32'] + inc_lo(w) + inc_hi(x)
    def inc(j):
        r0,r1,r2,r3 = sets[j]
        w2, w3 = 'w' + r2[1:], 'w' + r3[1:]
        if mode == 'regs':
            return inc_pair(r0) + inc_pair(r1) + inc_pair(r2) + inc_pair(r3)
        if mode == 'half':
            return (inc_pair(r0) + inc_pair(r1) + [f'ldp    {w2}, {w3}, [%[buf], #{16*j}]'] + inc_lo(w2) + inc_lo(w3)
                    + [f'ldp    {w2}, {w3}, [%[buf], #{16*j+8}]'] + inc_lo(w2) + inc_lo(w3))
        if mode == 'all':
            w0, w1 = 'w' + r0[1:], 'w' + r1[1:]
            L = []
            for k in range(4):
                L += [f'ldp    {w0}, {w1}, [%[buf], #{32*j+8*k}]'] + inc_lo(w0) + inc_lo(w1)
            return L
    L = []
    for j in range(S-1): L += parse(j)
    L += ['cbz    %[it], 2f', '1:']
    for j in range(S):
        L += parse((j+S-1) % S); L += inc(j)
    L += ['subs   %[it], %[it], #1', 'b.ne   1b', '2:']
    for j in range(S-1): L += inc(j)
    asm = '\n'.join('        "%s\\n"' % x for x in L)
    clob = sorted({r for st in sets for r in st}, key=lambda r: int(r[1:])) + ['x26', 'x27', 'x28']
    clobs = ', '.join('"%s"' % r for r in clob)
    sig = '(const uint8_t *p, size_t n, uint8_t *T)' if table == 'T' else '(const uint8_t *p, size_t n)'
    op = '--' if incmode == 'dec' else '++'
    buf = '' if mode == 'regs' else f'static uint8_t BUF_{name}[256] __attribute__((aligned(64)));\n'
    bufin = '' if mode == 'regs' else f', [buf] "r"(BUF_{name})'
    t2in = ', [t2] "r"(TB2)' if incmode in ('copy', 'twostore') else ''
    return f'''{buf}static int {name}{sig} {{
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    uint8x16_t mx = vdupq_n_u8(0);
    size_t nb = n / 32, nasm = 0;
    if (nb >= {S-1}) nasm = nb - ((nb - {S-1}) % {S});
    const uint8_t *q = p;
    size_t trips = nasm >= {S-1} ? (nasm - {S-1}) / {S} : 0;
    if (nasm) __asm__ volatile(
{asm}
        : [q] "+r"(q), [it] "+r"(trips), [mx] "+w"(mx)
        : [w] "w"(w), [pv] "w"(pv), [t] "r"({table}){t2in}{bufin}
        : "v16", "v17", "v18", "v19", {clobs}, "memory", "cc");
    const uint32x4_t z = vdupq_n_u32(0);
    for (size_t b = nasm; b < nb; b++) {{
        const uint8_t *r = p + b * 32;
        uint8x16_t v0 = vld1q_u8(r), v1 = vld1q_u8(r + 16);
        mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv)));
        uint64x2_t A = vreinterpretq_u64_u32(vdotq_u32(z, v0, w)), B = vreinterpretq_u64_u32(vdotq_u32(z, v1, w));
        {{ uint64_t a0 = vgetq_lane_u64(A, 0), a1 = vgetq_lane_u64(A, 1), b0 = vgetq_lane_u64(B, 0), b1 = vgetq_lane_u64(B, 1);
          {table}[(uint32_t)a0]{op}; {table}[a0 >> 32]{op}; {table}[(uint32_t)a1]{op}; {table}[a1 >> 32]{op};
          {table}[(uint32_t)b0]{op}; {table}[b0 >> 32]{op}; {table}[(uint32_t)b1]{op}; {table}[b1 >> 32]{op}; }}
    }}
    for (size_t i = nb * 32; i < n; i += 4) {{
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\\n') return 0;
        {table}[RAW_BIAS + (p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]{op};
    }}
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}}
'''

def emit_v51():
    return gen('count_raw8_p5t', 5, SETS5, 'regs', table='T')

def emit_v58():
    return gen('count_raw8_p5d', 5, SETS5, 'regs', table='TBD', incmode='dec')

if __name__ == '__main__':
    if len(sys.argv) > 2 and sys.argv[2] == 'v51':
        open(sys.argv[1], 'w').write(emit_v51()); sys.exit(0)
    if len(sys.argv) > 2 and sys.argv[2] == 'v58':
        open(sys.argv[1], 'w').write(emit_v58()); sys.exit(0)
    out = ['/* generated by gen_count.py -- AI-assisted (Claude), human review required */']
    out.append(gen('cnt5_regs', 5, SETS5, 'regs'))
    out.append(gen('cnt5_noval', 5, SETS5, 'regs', val=False))
    out.append(gen('cnt5_load', 5, SETS5, 'regs', incmode='load'))
    out.append(gen('cnt5_store', 5, SETS5, 'regs', incmode='store'))
    out.append(gen('cnt5_copy', 5, SETS5, 'regs', incmode='copy'))
    out.append(gen('cnt5_twostore', 5, SETS5, 'regs', incmode='twostore'))
    open(sys.argv[1], 'w').write('\n'.join(out))
