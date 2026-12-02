.Ltmp0:
	ldp	q16, q17, [x7], #32
	mov	v18.16b, v1.16b
	udot	v18.4s, v16.16b, v0.16b
	mov	v19.16b, v1.16b
	udot	v19.4s, v17.16b, v0.16b
	uzp1	v18.8h, v18.8h, v19.8h
	bic	v18.8h, #252, lsl #8
	sub	v16.16b, v16.16b, v2.16b
	sub	v17.16b, v17.16b, v2.16b
	umax	v16.16b, v16.16b, v17.16b
	umax	v3.16b, v3.16b, v16.16b
	umov	w9, v18.h[0]
	ldrb	w10, [x19, x9]
	add	w10, w10, #1
	strb	w10, [x19, x9]
	umov	w11, v18.h[1]
	ldrb	w12, [x3, x11]
	add	w12, w12, #1
	strb	w12, [x3, x11]
	umov	w13, v18.h[2]
	ldrb	w14, [x4, x13]
	add	w14, w14, #1
	strb	w14, [x4, x13]
	umov	w15, v18.h[3]
	ldrb	w16, [x5, x15]
	add	w16, w16, #1
	strb	w16, [x5, x15]
	umov	w9, v18.h[4]
	ldrb	w10, [x6, x9]
	add	w10, w10, #1
	strb	w10, [x6, x9]
	umov	w11, v18.h[5]
	ldrb	w12, [x17, x11]
	add	w12, w12, #1
	strb	w12, [x17, x11]
	umov	w13, v18.h[6]
	ldrb	w14, [x18, x13]
	add	w14, w14, #1
	strb	w14, [x18, x13]
	umov	w15, v18.h[7]
	ldrb	w16, [x2, x15]
	add	w16, w16, #1
	strb	w16, [x2, x15]
	subs	x8, x8, #1
	b.ne	.Ltmp0
