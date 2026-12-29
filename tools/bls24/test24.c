/*
 * Copyright (c) 2026 The Dash Core developers
 * Licensed under the Apache License, Version 2.0, see LICENSE for details.
 * SPDX-License-Identifier: Apache-2.0
 *
 * Self-checks of BLS24-509 below the exported interface, and its benchmarks.
 *
 *   ../../build.sh -bls24
 *   cc -O2 [-D__ADX__] test24.c libblst.a -o test24
 * or without the library
 *   cc -O2 -D__BLST_NO_ASM__ [-D__BLS24_MULX__] test24.c -o test24
 * With 32-bit limbs
 *   cc -O2 -D__BLST_NO_ASM__ -m32 test24.c -o test24
 *   ./test24                    the checks; prints "ok"
 *   ./test24 dump               the Miller loop and the pairing of the
 *                               generators, and hashes, to compare with
 *                               dump_model.py
 *   ./test24 bench
 *   ./test24 noadx [dump|bench] as if the processor had no ADX. The checks
 *                               without arguments do both.
 */
#include "../../src/server24.c"
#include <stdio.h>
#include <string.h>
#include <time.h>

static void dump_fp(const vec512 a) { vec512 t; unsigned char b[64]; from_fp(t, a); be_bytes_from_limbs(b, t, 64); for (int i=0;i<64;i++) printf("%02x", b[i]); }
static void dump24(const char *name, const vec512fp24 f) {
    printf("%s", name);
    for (int j=0;j<2;j++) for (int i=0;i<3;i++) for (int k=0;k<4;k++) { printf(" "); dump_fp(f[j][i][k>>1][k&1]); }
    printf("\n");
}
/* the hash of the other hash's digests of 0, 1, ... 299 bytes, in two parts each */
static void dump_sha(void)
{
    unsigned char msg[300], md[64];
    SHA512_CTX all384, all512, c;
    int i, j;

    for (i = 0; i < 300; i++) msg[i] = (unsigned char)(i * 7 + 1);
    sha384_init(&all384); sha512_init(&all512);
    for (i = 0; i < 300; i++) {
        sha512_init(&c); sha512_update(&c, msg, i/3); sha512_update(&c, msg + i/3, i - i/3);
        sha512_final(md, &c); sha512_update(&all384, md, 64);
        sha384_init(&c); sha512_update(&c, msg, i/3); sha512_update(&c, msg + i/3, i - i/3);
        sha512_final(md, &c); sha512_update(&all512, md, 48);
    }
    sha512_final(md, &all384); printf("sha384 "); for (j = 0; j < 48; j++) printf("%02x", md[j]);
    sha512_final(md, &all512); printf("\nsha512 "); for (j = 0; j < 64; j++) printf("%02x", md[j]);
    printf("\n");
}
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e6+t.tv_nsec/1e3;}
#define BENCH(name,it,code) do{ double best_=1e30; code; for(int r_=0;r_<7;r_++){ double a_=now(); for(int i_=0;i_<(it)/5+1;i_++){code;} double d_=(now()-a_)/((it)/5+1); if(d_<best_)best_=d_;} printf("%-28s %10.3f us\n",name,best_);}while(0)

/*
 * BLS signatures in G1 with public keys in G2 over the exported interface.
 * verify() takes decoded points, checks the group of the signature and not
 * the one of the public key, as BenchmarkCoreVerifyMinSig of bindings/go.
 */
static const byte DST[] = "BLS24_TEST";
static void *neg_g2_lines;

static void sign(blst24_p1_affine *sig, const byte sk[52], const byte *msg, size_t len)
{
    blst24_p1 h;
    blst24_hash_to_g1(&h, msg, len, DST, sizeof(DST) - 1);
    blst24_p1_mult_g1(&h, &h, sk, 409);
    blst24_p1_to_affine(sig, &h);
}
static void public_key(blst24_p2_affine *pk, const byte sk[52])
{
    blst24_p2 p;
    blst24_p2_mult_g2(&p, blst24_p2_generator(), sk, 409);
    blst24_p2_to_affine(pk, &p);
}
/* e(sig, -g2) e(H(msg), pk) == 1 */
static int verify(const blst24_p2_affine *pk, const blst24_p1_affine *sig, const byte *msg, size_t len)
{
    blst24_p1 h, s; blst24_p1_affine ha; blst24_fp24 f;
    blst24_p1_from_affine(&s, sig);
    if (!blst24_p1_in_g1(&s)) return 0;
    blst24_hash_to_g1(&h, msg, len, DST, sizeof(DST) - 1);
    blst24_p1_to_affine(&ha, &h);
    blst24_miller_loop_n_fixed(&f, neg_g2_lines, sig, pk, &ha, 1);
    blst24_final_exp(&f, &f);
    return blst24_fp24_is_one(&f);
}
static int verify_bytes(const byte pk[256], const byte sig[64], const byte *msg, size_t len)
{
    blst24_p2_affine pa; blst24_p2 p; blst24_p1_affine sa;
    if (blst24_p2_uncompress(&pa, pk) != BLST_SUCCESS || blst24_p1_uncompress(&sa, sig) != BLST_SUCCESS) return 0;
    blst24_p2_from_affine(&p, &pa);
    return !blst24_p2_is_inf(&p) && blst24_p2_in_g2(&p) && verify(&pa, &sa, msg, len);
}
static int signatures(int bench)
{
    static limb_t lines[1<<14];
    static const byte msg[] = "hello foo";
    byte sk[52], sk2[52], pkb[256], sigb[64];
    blst24_p2 q; blst24_p2_affine g, pk, pk2; blst24_p1 s; blst24_p1_affine sig;

    if (blst24_lines_sizeof() > sizeof(lines)) { puts("lines"); return 0; }
    q = *blst24_p2_generator(); blst24_p2_cneg(&q, 1); blst24_p2_to_affine(&g, &q);
    blst24_precompute_lines(neg_g2_lines = lines, &g);
    for (int i = 0; i < 52; i++) { sk[i] = (byte)(i * 73 + 41); sk2[i] = (byte)(i * 59 + 3); }
    sk[51] = sk2[51] = 0;   /* below r */
    public_key(&pk, sk); public_key(&pk2, sk2); sign(&sig, sk, msg, 9);
    blst24_p2_from_affine(&q, &pk); blst24_p2_compress(pkb, &q);
    blst24_p1_from_affine(&s, &sig); blst24_p1_compress(sigb, &s);
    if (!verify(&pk, &sig, msg, 9) || !verify_bytes(pkb, sigb, msg, 9)) { puts("signature rejected"); return 0; }
    if (verify(&pk, &sig, msg, 8) || verify(&pk2, &sig, msg, 9)) { puts("wrong signature accepted"); return 0; }
    if (bench) {
        BENCH("public key from secret key", 50, public_key(&pk2, sk));
        BENCH("sign", 100, sign(&sig, sk, msg, 9));
        BENCH("verify", 50, verify(&pk, &sig, msg, 9));
        BENCH("verify, decode and check all", 50, verify_bytes(pkb, sigb, msg, 9));
    }
    return 1;
}

/*
 * hash_to_g1 against answers that don't come from this code: "signatures"
 * 00, 01 and 04 of vectors/hash_to_curve.json in dashpay/bls24, written by
 * its reference/reference.py.
 */
static int hashes(void)
{
    static const char dst[] = "BLS_SIG_BLS24509G1_XMD:SHA-384_SVDW_RO_POP_";
    static const struct { const char *msg, *point; } known[] = {
        { "", "b11bd494f62de56d36db4eb8facbba7a5c7c2b0e3651eb215ae566e1f5295944"
              "eb7489c32df7cd1c8b5c02b673603e9fc661a942757884f0fa8803f07bc62071" },
        { "abc", "b5107ccacf025aeb03c2f029d82b1c5a8a8c95ba5f60f0bf88439def7dcef17f"
                 "f47eb1e045646e01677af2bbced75471fa6c64f0940bbdb7014a8033c0da2bb4" },
        { NULL, "815f55b355c82f909a8ac64f4d7d9779e58995c5fba23aa94a2a5634ace1889c"
                "4b058ac6eb4aaac6087144e67e19ce558164d64dae90f25762715339644ed9cd" }, /* "a" 200 times */
    };
    byte a200[200], out[64];
    blst24_p1 h;

    memset(a200, 'a', sizeof(a200));
    for (size_t i = 0; i < sizeof(known)/sizeof(known[0]); i++) {
        const byte *msg = known[i].msg ? (const byte *)known[i].msg : a200;
        char hex[2*64 + 1];
        blst24_hash_to_g1(&h, msg, known[i].msg ? strlen(known[i].msg) : sizeof(a200), (const byte *)dst, sizeof(dst) - 1);
        blst24_p1_compress(out, &h);
        for (int j = 0; j < 64; j++) sprintf(hex + 2*j, "%02x", out[j]);
        if (strcmp(hex, known[i].point)) { puts("hash_to_g1 differs"); return 0; }
    }
    return 1;
}

static int run(int argc, char **argv)
{
    POINTonB1_affine P; POINTonB2_affine Q;
    vec512fp24 m, e;
    vec_copy(&P, BLS24_G1_JAC, sizeof(P));
    vec_copy(&Q, BLS24_G2_JAC, sizeof(Q));
    if (!POINTonB1_affine_on_curve(&P) || !POINTonB2_affine_on_curve(&Q)) { puts("generators off curve"); return 1; }
    miller_loop_n(m, &Q, &P, 1);
    final_exp(e, m);
    {   /* the fixed-argument loop gives the same value */
        static bls24_lines_t L;
        vec512fp24 m2, m3;
        precompute_lines(L, &Q);
        miller_loop_n_fixed(m2, L, &P, NULL, NULL, 0);
        if (!vec_is_equal(m2, m, sizeof(m))) { puts("fixed-argument loop differs"); return 1; }
        POINTonB1_affine PP[2] = { P, P }; POINTonB2_affine QQ[2] = { Q, Q };
        miller_loop_n(m2, QQ, PP, 2);
        miller_loop_n_fixed(m3, L, &P, QQ, PP, 1);
        if (!vec_is_equal(m2, m3, sizeof(m2))) { puts("fixed-argument loop with a pair differs"); return 1; }
        {   /* more pairs than one block has */
            enum { N = 2*MILLER_LOOP24_N_MAX + 1 };
            static POINTonB1_affine Pn[N]; static POINTonB2_affine Qn[N];
            vec512fp24 prod;
            one_fp24(prod);
            for (int i = 0; i < N; i++) {
                Pn[i] = P; Qn[i] = Q;
                if (i & 1) neg_fp(Pn[i].Y, P.Y);
                if (i % 3 == 0) neg_fp4(Qn[i].Y, Q.Y);
                miller_loop_n(m2, Qn + i, Pn + i, 1);
                mul_fp24(prod, prod, m2);
                if (i != MILLER_LOOP24_N_MAX - 1 && i != MILLER_LOOP24_N_MAX && i != N - 1) continue;
                miller_loop_n(m2, Qn, Pn, i + 1);
                if (!vec_is_equal(m2, prod, sizeof(prod))) { puts("loop of many pairs differs"); return 1; }
                miller_loop_n_fixed(m2, L, &P, Qn, Pn, i + 1);
                mul_fp24(m3, prod, m);
                if (!vec_is_equal(m2, m3, sizeof(m3))) { puts("fixed-argument loop with many pairs differs"); return 1; }
            }
        }
        if (argc > 1 && !strcmp(argv[1], "bench")) {
            BENCH("miller 2 pairs", 100, miller_loop_n(m2, QQ, PP, 2));
            BENCH("miller 2 pairs, 1 fixed", 100, miller_loop_n_fixed(m3, L, &P, QQ, PP, 1));
        }
    }
    {   /* GLV, GLS and Pippenger against plain multiplication */
        byte k[52]; POINTonB1 g1, a1, b1; POINTonB2 g2, a2, b2;
        for (int i = 0; i < 52; i++) k[i] = (byte)(i * 89 + 7);
        k[51] = 0;  /* below r */
        vec_copy(&g1, BLS24_G1_JAC, sizeof(g1)); vec_copy(&g2, BLS24_G2_JAC, sizeof(g2));
        POINTonB1_mult_w5(&a1, &g1, k, 416); POINTonB1_mult_glv(&b1, &g1, k, 409);
        if (!POINTonB1_is_equal(&a1, &b1)) { puts("GLV differs"); return 1; }
        POINTonB2_mult_vartime(&a2, &g2, k, 416); POINTonB2_mult_gls(&b2, &g2, k, 409);
        if (!POINTonB2_is_equal(&a2, &b2)) { puts("GLS differs"); return 1; }
        POINTonB1 pts1[20], s1, t1; POINTonB2 pts2[20], s2, t2; byte ks[20][52];
        vec_zero(&s1, sizeof(s1)); vec_zero(&s2, sizeof(s2));
        for (int i = 0; i < 20; i++) {
            for (int j = 0; j < 52; j++) ks[i][j] = (byte)(i * 31 + j * 17 + 3);
            ks[i][51] = 0;
        }
        for (int i = 0; i < 20; i++) {
            POINTonB1_mult_w5(&pts1[i], &g1, ks[i], 409); POINTonB2_mult_vartime(&pts2[i], &g2, ks[i], 409);
            POINTonB1_mult_w5(&t1, &pts1[i], ks[(i+1)%20], 409); POINTonB1_dadd(&s1, &s1, &t1, NULL);
            POINTonB2_mult_vartime(&t2, &pts2[i], ks[(i+1)%20], 409); POINTonB2_dadd(&s2, &s2, &t2, NULL);
        }
        byte kk[20][52]; for (int i = 0; i < 20; i++) memcpy(kk[i], ks[(i+1)%20], 52);
        {   /* no bits, and more bytes than a scalar has */
            static byte wide[300];
            memcpy(wide, k, 52); wide[51] = 0; wide[50] = 0;
            POINTonB1_mult_glv(&a1, &g1, wide, 409); POINTonB1_mult_glv(&b1, &g1, wide, 8*sizeof(wide));
            POINTonB2_mult_gls(&a2, &g2, wide, 409); POINTonB2_mult_gls(&b2, &g2, wide, 8*sizeof(wide));
            if (!POINTonB1_is_equal(&a1, &b1) || !POINTonB2_is_equal(&a2, &b2)) { puts("long scalar differs"); return 1; }
            POINTonB1_mult_glv(&a1, &g1, wide, 0); POINTonB1_mult_vartime(&b1, &g1, wide, 0);
            POINTonB2_mult_gls(&a2, &g2, wide, 0); POINTonB2_mult_vartime(&b2, &g2, wide, 0);
            if (!vec_is_zero(a1.Z, sizeof(a1.Z)) || !vec_is_zero(b1.Z, sizeof(b1.Z)) ||
                !vec_is_zero(a2.Z, sizeof(a2.Z)) || !vec_is_zero(b2.Z, sizeof(b2.Z))) { puts("empty scalar"); return 1; }
        }
        {   /* the bits of the last byte above |nbits| are not the scalar's */
            for (size_t nbits = 1; nbits < 140; nbits++) {
                POINTonB1_mult_glv(&a1, &g1, k, nbits); POINTonB1_mult_vartime(&b1, &g1, k, nbits);
                POINTonB2_mult_gls(&a2, &g2, k, nbits); POINTonB2_mult_vartime(&b2, &g2, k, nbits);
                if (!POINTonB1_is_equal(&a1, &b1) || !POINTonB2_is_equal(&a2, &b2)) { puts("part of a scalar differs"); return 1; }
            }
        }
        static limb_t scr1[1<<16], scr2[1<<19];
        if (POINTonB1s_mult_scratch_sizeof(20) > sizeof(scr1) || POINTonB2s_mult_scratch_sizeof(20) > sizeof(scr2)) { puts("scratch"); return 1; }
        POINTonB1s_mult_glv_pippenger(&t1, pts1, 20, &kk[0][0], 52, scr1);
        if (!POINTonB1_is_equal(&s1, &t1)) { puts("G1 Pippenger differs"); return 1; }
        POINTonB2s_mult_gls_pippenger(&t2, pts2, 20, &kk[0][0], 52, scr2);
        if (!POINTonB2_is_equal(&s2, &t2)) { puts("G2 Pippenger differs"); return 1; }
        if (argc > 1 && !strcmp(argv[1], "bench")) {
            BENCH("G1 mult w5 (409)", 200, POINTonB1_mult_w5(&a1, &g1, k, 409));
            BENCH("G1 mult GLV", 200, POINTonB1_mult_glv(&b1, &g1, k, 409));
            BENCH("G2 mult vartime (409)", 50, POINTonB2_mult_vartime(&a2, &g2, k, 409));
            BENCH("G2 mult GLS", 50, POINTonB2_mult_gls(&b2, &g2, k, 409));
            BENCH("G1 MSM 20", 20, POINTonB1s_mult_glv_pippenger(&t1, pts1, 20, &kk[0][0], 52, scr1));
            BENCH("G2 MSM 20", 10, POINTonB2s_mult_gls_pippenger(&t2, pts2, 20, &kk[0][0], 52, scr2));
        }
    }
    {   /* (-1, 0) decodes whatever its sign bit is, and is outside the group */
        POINTonB1_affine z, d; POINTonB1 p; byte enc[64];
        neg_fp(z.X, BLS24_ONE); vec_zero(z.Y, sizeof(z.Y));
        POINTonB1_affine_Compress(enc, &z);
        for (int i = 0; i < 2; i++, enc[0] |= 0x20) {
            if (POINTonB1_Uncompress(&d, enc) != BLST_SUCCESS || !vec_is_equal(&d, &z, sizeof(z))) { puts("zero ordinate rejected"); return 1; }
            POINTonB1_from_affine(&p, &d);
            if (POINTonB1_in_G1(&p)) { puts("zero ordinate in the group"); return 1; }
        }
    }
    if (!hashes()) return 1;
    if (!signatures(argc > 1 && !strcmp(argv[1], "bench"))) return 1;
    if (argc > 1 && !strcmp(argv[1], "dump")) { dump24("miller", m); dump24("pairing", e); dump_sha(); return 0; }
    if (argc > 1 && !strcmp(argv[1], "bench")) {
        vec512 a, b; vec_copy(a, BLS24_G1_JAC[0], 64); vec_copy(b, BLS24_G1_JAC[1], 64);
        BENCH("fp mul", 1000000, mul_fp(a, a, b));
        BENCH("fp4 mul", 200000, mul_fp4(Q.X, Q.X, Q.Y));
        BENCH("fp24 mul", 20000, mul_fp24(m, m, e));
        BENCH("fp24 cyc sqr", 20000, cyclotomic_sqr_fp24(e, e));
        BENCH("miller loop", 200, miller_loop_n(m, &Q, &P, 1));
        BENCH("final exp", 200, final_exp(e, m));
        {
            unsigned char enc2[256], enc1[64]; POINTonB2_affine qa; POINTonB1_affine pa; POINTonB2 qj; POINTonB1 pj; vec512 r1;
            POINTonB2_affine_Compress(enc2, &Q); POINTonB1_affine_Compress(enc1, &P);
            vec_copy(&qj, BLS24_G2_JAC, sizeof(qj)); vec_copy(&pj, BLS24_G1_JAC, sizeof(pj));
            BENCH("sqrt_fp", 2000, sqrt_fp(r1, BLS24_G1_JAC[0]));
            BENCH("is_square_fp", 2000, is_square_fp(BLS24_G1_JAC[0]));
            BENCH("reciprocal_fp", 2000, reciprocal_fp(r1, BLS24_G1_JAC[0]));
            BENCH("G2 uncompress", 500, POINTonB2_Uncompress(&qa, enc2));
            BENCH("G2 in_G2", 500, POINTonB2_in_G2(&qj));
            BENCH("G1 uncompress", 500, POINTonB1_Uncompress(&pa, enc1));
            BENCH("G1 in_G1", 500, POINTonB1_in_G1(&pj));
            BENCH("hash_to_g1", 500, hash_to_g1(&pj, enc1, 32, enc1, 43));
        }
        BENCH("exp by x", 200, cyclotomic_exp_x(e, e));
        return 0;
    }
    return 0;
}

int main(int argc, char **argv)
{
    int noadx = argc > 1 && !strcmp(argv[1], "noadx");

    if (noadx) { argc--; argv++; }
#ifdef __BLS24_CPUID__
    if (noadx) __blst_platform_cap &= ~1;
    if (argc == 1 && (__blst_platform_cap & 1)) {
        if (run(argc, argv)) return 1;
        __blst_platform_cap &= ~1;
    }
#else
    if (noadx) { puts("no detection in this build"); return 1; }
#endif
    if (run(argc, argv)) return 1;
    if (argc == 1) puts("ok");
    return 0;
}
