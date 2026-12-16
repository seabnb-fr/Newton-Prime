"""Finite checks of the parts of Chen, arXiv:2612.05929v1, that the article assumes.

Each check runs one of Chen's constructions on small parameters and compares the
result with a direct computation. Where it makes sense, a negative control removes
one ingredient and confirms that the check then fails. These are tests of
identities and procedures; they say nothing about asymptotic running times. For
Appendix A, Lemma 1 they test the parameter chain and the algebraic identities, not
the circuit size bound, which rests on [9, Theorem 7.1] (OpenAI preprint).
See EXTERNAL_CHECKS.md for the referee notes. Python 3 standard library only.
"""
import math
import random
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import isqrt

random.seed(2612_05929)
RESULTS = []


def passed(name, detail):
    RESULTS.append(name)
    print(f"ok  {name}: {detail}")


# ---------------------------------------------------------------- helpers
def sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i :: i] = bytearray(len(s[i * i :: i]))
    return s


def primes_upto(n):
    s = sieve(n)
    return [i for i in range(n + 1) if s[i]]


def is_prime(m):
    if m < 2:
        return False
    i = 2
    while i * i <= m:
        if m % i == 0:
            return False
        i += 1
    return True


IRR = {3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011, 7: 0b10000011,
       8: 0b100011011, 9: 0b1000010001, 10: 0b10000001001,
       11: 0b100000000101, 12: 0b1000001010011}


def clmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def pmod(a, g):
    dg = g.bit_length() - 1
    while a and a.bit_length() - 1 >= dg:
        a ^= g << (a.bit_length() - 1 - dg)
    return a


class GF:
    """GF(2^m) in a polynomial basis."""

    def __init__(self, m):
        self.m, self.g, self.size = m, IRR[m], 1 << m

    def mul(self, a, b):
        return pmod(clmul(a, b), self.g)

    def pow(self, a, e):
        if a == 0:
            return 1 if e == 0 else 0
        r, e = 1, e % (self.size - 1)
        while e:
            if e & 1:
                r = self.mul(r, a)
            a, e = self.mul(a, a), e >> 1
        return r

    def inv(self, a):
        return self.pow(a, self.size - 2)


def power_sum_masks(B, R, E):
    """Chen's small-block code: singleton j -> (1, a_j, ..., a_j^{2R-1}) packed in bits."""
    return [sum(E.pow(t, k) << (k * E.m) for k in range(2 * R)) for t in range(B)]


def light_table(OM, B, R):
    table = {}
    for r in range(R + 1):
        for sup in combinations(range(B), r):
            s = 0
            for j in sup:
                s ^= OM[j]
            assert s not in table, "two light supports share a syndrome"
            table[s] = sup
    return table


# ------------------------------------------------- Section 2: parity identity
def check_parity_identity(N=200_000):
    cnt = bytearray(N)
    a = 1
    while a * a < 2 * N:
        b = 1
        while a * a + 2 * b * b < N:
            if a * a + 4 * b * b < N:
                cnt[a * a + 4 * b * b] ^= 1
            cnt[a * a + 2 * b * b] ^= 1
            b += 1
        b = 1
        while 2 * b <= a:
            u = a * a - 2 * b * b
            if u < N:
                cnt[u] ^= 1
            b += 1
        a += 2
    isp = sieve(N - 1)
    rep = bytearray(N)
    for p in range(3, N, 2):
        if not isp[p]:
            continue
        pe = p
        while pe < N:
            a = 1
            while a * a * pe < N:
                rep[a * a * pe] ^= 1
                a += 2
            pe *= p
    bad = [u for u in range(1, N, 2) if cnt[u] != rep[u]]
    assert not bad, bad[:10]
    passed("Harvey Thm 2.6 as used in Chen Sec. 2",
           f"form parity = parity of a^2 p^e representations for all odd u < {N}")


# ------------------------------------------- Section 2: code and one-sided count
def check_code():
    for B, R, m in [(15, 2, 4), (15, 3, 4), (7, 3, 3)]:
        E = GF(m)
        assert B <= E.size < 2 * B
        OM = power_sum_masks(B, R, E)
        table = light_table(OM, B, R)  # asserts injectivity on weight <= R
        for v in range(1 << B):
            s, wt, j, x = 0, 0, 0, v
            while x:
                if x & 1:
                    s ^= OM[j]
                    wt += 1
                x >>= 1
                j += 1
            got = len(table.get(s, ()))
            if wt <= R:
                assert got == wt
            else:
                assert got <= R < wt
    passed("Chen Sec. 2 power-sum code",
           "injective on weight <= R and one-sided on all 2^B inputs, (B,R) = (15,2), (15,3), (7,3)")


# ---------------------------------------------- Section 3: residues and fields
def rho(M):
    r, m, p = 1, M, 3
    while p * p <= m:
        if m % p == 0:
            r *= (p + 1) // 2
            m //= p
        p += 2
    if m > 1:
        r *= (m + 1) // 2
    return r


def check_residues_and_fields():
    for M in [3, 5, 15, 21, 35, 105, 165, 231, 1155, 15015]:
        assert len({x * x % M for x in range(M)}) == rho(M)
    W = 1155
    for c in (2, -2, 4):
        assert len({c * x * x % W for x in range(W)}) <= rho(W)
    for m in range(3, 13):
        F, k = GF(m), m // 2
        polys = range(1, 1 << (k + 1))
        invs = {b: F.inv(b) for b in polys}
        got = {F.mul(a, invs[b]) for a in polys for b in polys}
        assert len(got) == F.size - 1
    passed("Chen Sec. 3 residue counts and field search",
           "rho(M) = prod (p+1)/2; scaled squares occupy <= rho(W) classes; "
           "every nonzero element of GF(2^m) is a/b with deg <= m/2, m = 3..12")


# ------------------------------------------- Section 3: two-dimensional pipeline
class Pipeline:
    """Chen Sec. 3 on toy parameters: W=105, B=15, K=GF(2^7), E=GF(2^4), R=2."""

    W, B, R, b = 105, 15, 2, 3

    def __init__(self):
        self.J = self.W // self.B
        self.K, self.E = GF(7), GF(4)
        self.S = 2 * self.R * self.E.m
        self.OM = power_sum_masks(self.B, self.R, self.E)
        self.q = 0b10  # Y is primitive since 2^7 - 1 is prime
        self.order = self.K.size - 1
        self.qtab = [self.K.pow(self.q, e) for e in range(self.order)]

    def qpow(self, e):
        return self.qtab[e % self.order]

    def evaluate(self, coeffs, L):
        """Bluestein: P(q^i) = q^{-C(i,2)} sum_p c_p q^{-C(p,2)} q^{C(i+p,2)}."""
        K, c2 = self.K, (lambda i: i * (i - 1) // 2)
        out = []
        for i in range(L):
            s = 0
            for p, c in enumerate(coeffs):
                if c:
                    s ^= K.mul(K.mul(c, self.qpow(-c2(p))), self.qpow(c2(i + p)))
            out.append(K.mul(s, self.qpow(-c2(i))))
        return out

    def evaluate_direct(self, coeffs, L):
        out = []
        for i in range(L):
            z, s, zp = self.qpow(i), 0, 1
            for c in coeffs:
                s ^= self.K.mul(c, zp)
                zp = self.K.mul(zp, z)
            out.append(s)
        return out

    def interpolate(self, y, L):
        """t^{L-1} P(1/t) = H(t) * sum_j (sum_i d_i q^{ij}) t^j mod t^L, d_i = y_i / G'(q^i)."""
        K = self.K
        pts = [self.qpow(i) for i in range(L)]
        d = []
        for i in range(L):
            gp = 1
            for k in range(L):
                if k != i:
                    gp = K.mul(gp, pts[i] ^ pts[k])
            d.append(K.mul(y[i], K.inv(gp)))
        T = []
        for j in range(L):
            s = 0
            for i in range(L):
                s ^= K.mul(d[i], self.qpow(i * j))
            T.append(s)
        H = [1]
        for i in range(L):
            nh = [0] * (len(H) + 1)
            for k, c in enumerate(H):
                nh[k] ^= c
                nh[k + 1] ^= K.mul(c, pts[i])
            H = nh
        prod = []
        for k in range(L):
            s = 0
            for a in range(k + 1):
                s ^= K.mul(H[a], T[k - a])
            prod.append(s)
        return [prod[L - 1 - p] for p in range(L)]

    def run(self, Xs, Ys, nrows, carry=True, spill=True, fold=True):
        W, B, J, b, K = self.W, self.B, self.J, self.b, self.K
        rows = max(max(Xs, default=0), max(Ys, default=0)) // W + 1
        P = (rows + b - 1) // b
        L = 1
        while L < 2 * P - 1:
            L *= 2
        assert L <= 127

        def columns(pos):
            col = {}
            for x in pos:
                u, v = divmod(x, W)
                p, dd = divmod(u, b)
                col.setdefault(v, [0] * P)[p] ^= 1 << dd
            return col

        Fc, Gc = columns(Xs), columns(Ys)
        Fe = {v: self.evaluate(c, L) for v, c in Fc.items()}
        Ge = {v: self.evaluate(c, L) for v, c in Gc.items()}
        for v in list(Fc)[:3]:
            assert Fe[v] == self.evaluate_direct(Fc[v], L)
        Out = [[[0] * L for _ in range(2 * J)] for _ in range(self.S)]
        for i in range(L):
            for r in sorted({v % B for v in Fe}):
                left = [0] * J
                for v, ev in Fe.items():
                    if v % B == r:
                        left[v // B] = ev[i]
                for nu in range(self.S):
                    for c in (0, 1):
                        right = [0] * J
                        for v, ev in Ge.items():
                            jp, s = divmod(v, B)
                            if (1 if r + s >= B else 0) != c:
                                continue
                            if (self.OM[(r + s) % B] >> nu) & 1:
                                right[jp] ^= ev[i]
                        shift = c if carry else 0
                        for j in range(J):
                            if left[j]:
                                for jp in range(J):
                                    if right[jp]:
                                        Out[nu][j + jp + shift][i] ^= K.mul(left[j], right[jp])
        sig = {}
        for nu in range(self.S):
            gt = {}
            for jj in range(2 * J):
                C = self.interpolate(Out[nu][jj], L)
                for p, cp in enumerate(C):
                    for dd in range(2 * b - 1 if spill else b):
                        if (cp >> dd) & 1:
                            key = (p * b + dd, jj)
                            gt[key] = gt.get(key, 0) ^ 1
            for u in range(nrows):
                for j in range(J):
                    bit = gt.get((u, j), 0)
                    if fold and u >= 1:
                        bit ^= gt.get((u - 1, j + J), 0)
                    if bit:
                        sig[u * J + j] = sig.get(u * J + j, 0) | (1 << nu)
        return {k: v for k, v in sig.items() if v}

    def direct(self, Xs, Ys, nblocks):
        sig = {}
        for x in Xs:
            for y in Ys:
                z = x + y
                if z < nblocks * self.B:
                    sig[z // self.B] = sig.get(z // self.B, 0) ^ self.OM[z % self.B]
        return {k: v for k, v in sig.items() if v}


def check_pipeline(pl):
    n = pl.W * 24
    U = n // pl.W
    Xs = [a * a for a in range(1, isqrt(n) + 1, 2) if a * a < n]
    for name, c in (("a^2+4b^2", 4), ("a^2+2b^2", 2)):
        Ys = [c * t * t for t in range(1, isqrt(n)) if c * t * t < n]
        ref = pl.direct(Xs, Ys, U * pl.J)
        assert pl.run(Xs, Ys, U) == ref, name
    Ys = [4 * t * t for t in range(1, isqrt(n)) if 4 * t * t < n]
    ref = pl.direct(Xs, Ys, U * pl.J)
    for flag in ("carry", "spill", "fold"):
        assert pl.run(Xs, Ys, U, **{flag: False}) != ref, f"control without {flag} did not fail"
    passed("Chen Sec. 3 evaluation, carry, interpolation and unpacking",
           f"pipeline = direct block syndromes for both forms through {n}; "
           "dropping the carry, the package spill or the overflow fold each fails")


def check_restricted_difference(pl):
    """a^2 - 2b^2 with a >= 2b via bisection on X = a^2, Y = 4b^2 (Chen Sec. 3)."""
    W, B, OM = pl.W, pl.B, pl.OM
    n = W * 24
    A = [a for a in range(1, isqrt(2 * n) + 2, 2) if a * a < 2 * n]
    Bs = [t for t in range(1, isqrt(n) + 2) if 4 * t * t < 2 * n]
    ref = {}
    for a in A:
        for t in Bs:
            if 2 * t <= a and a * a - 2 * t * t < n:
                u = a * a - 2 * t * t
                ref[u // B] = ref.get(u // B, 0) ^ OM[u % B]
    ref = {k: v for k, v in ref.items() if v}

    def run(H0):
        """Return the syndromes with and without the same-leaf filter in the leaf step."""
        sig, leaves = {}, []

        def recurse(lo, hi):
            if hi - lo <= H0:
                leaves.append((lo, hi))
                return
            mid = (lo + hi) // 2
            Xs = [a * a for a in A if mid <= a * a < hi]
            Yh = [2 * t * t for t in Bs if lo <= 4 * t * t < mid]
            if Xs and Yh:
                Tx, Ty = W * (mid // W), W * ((max(Yh) + W - 1) // W)
                xs, ys = [x - Tx for x in Xs], [Ty - y for y in Yh]
                rows = max(max(xs), max(ys)) // W + 1
                shift = (Ty - Tx) // B
                for blk, s in pl.run(xs, ys, 2 * rows + 1).items():
                    g = blk - shift
                    if 0 <= g < n // B:
                        sig[g] = sig.get(g, 0) ^ s
            recurse(lo, mid)
            recurse(mid, hi)

        recurse(0, 2 * n)
        leaf = lambda X: next(i for i, (l, h) in enumerate(leaves) if l <= X < h)
        results = []
        for same_leaf in (True, False):
            s = dict(sig)
            for a in A:
                for t in Bs:
                    X, Y = a * a, 4 * t * t
                    if 0 <= X - Y <= H0 and (not same_leaf or leaf(X) == leaf(Y)):
                        u = X - Y // 2
                        if u < n:
                            s[u // B] = s.get(u // B, 0) ^ OM[u % B]
            results.append({k: v for k, v in s.items() if v})
        return results

    for H0 in (200, 700):
        filtered, unfiltered = run(H0)
        assert filtered == ref
        assert unfiltered != ref, "control without the same-leaf filter did not fail"
    passed("Chen Sec. 3 restricted difference",
           "bisection recursion = direct a^2-2b^2 syndromes (H0 = 200, 700) when leaves toggle only "
           "same-leaf pairs; toggling every pair with 0 <= a^2-4b^2 <= H0 fails")


# ------------------------------------- Section 4: corrections, decoding, fallback
def sweep(W, B, R, m, nW, use_failed_list=False):
    E = GF(m)
    assert B <= E.size < 2 * B
    OM = power_sum_masks(B, R, E)
    table = light_table(OM, B, R)
    n, rt = W * nW, isqrt(W * nW)
    cnt = bytearray(n)
    a = 1
    while a * a < 2 * n:
        t = 1
        while a * a + 2 * t * t < n:
            if a * a + 4 * t * t < n:
                cnt[a * a + 4 * t * t] ^= 1
            cnt[a * a + 2 * t * t] ^= 1
            t += 1
        t = 1
        while 2 * t <= a:
            u = a * a - 2 * t * t
            if u < n:
                cnt[u] ^= 1
            t += 1
        a += 2
    sig = [0] * (n // B)

    def tog(u):
        sig[u // B] ^= OM[u % B]

    for u in range(n):
        if cnt[u]:
            tog(u)
    isp = sieve(n - 1)
    i0 = rt // W
    out = [p for p in range((i0 + 1) * W) if isp[p]]
    for p in [p for p in out if 2 < p <= rt]:
        pe, e = p, 1
        while pe < n:
            a = 1 if e >= 2 else 3
            while a * a * pe < n:
                tog(a * a * pe)
                a += 2
            pe, e = pe * p, e + 1

    def forward(p):
        a = 3
        while a * a * p < n:
            tog(a * a * p)
            a += 2

    for p in out:
        if p > rt:
            forward(p)
    fails = heavy_blocks = 0
    invariant = True
    for i in range(i0 + 1, nW):
        lo, hi = i * W, (i + 1) * W
        for blk in range(lo // B, hi // B):
            s = 0
            for t in range(B):
                if isp[blk * B + t]:
                    s ^= OM[t]
            invariant &= s == sig[blk]
        tent, heavy = [], False
        for blk in range(lo // B, hi // B):
            heavy |= sum(isp[blk * B : (blk + 1) * B]) > R
            if sig[blk]:
                tent += [blk * B + t for t in table.get(sig[blk], ())]
        exact = sum(isp[lo:hi])  # stands in for the independent count of Sec. 5
        heavy_blocks += heavy
        if len(tent) == exact:
            cert = tent
        else:
            fails += 1
            # stands in for AKS on every position of the failed block
            cert = tent if use_failed_list else [p for p in range(lo, hi) if isp[p]]
        out += cert
        for p in cert:
            forward(p)
    ok = invariant and out == [p for p in range(n) if isp[p]]
    return ok, fails, heavy_blocks


def check_sweep():
    total = 0
    for args in [(105, 15, 2, 4, 400), (105, 15, 3, 4, 400), (1155, 15, 2, 4, 30), (105, 7, 2, 3, 300)]:
        ok, fails, heavy = sweep(*args)
        assert ok and fails == heavy
        total += fails
    ok, _, _ = sweep(105, 15, 2, 4, 400, use_failed_list=True)
    assert not ok, "control using a failed block's tentative list did not fail"
    passed("Chen Sec. 4 corrections, certification and fallback",
           f"invariant holds before every block, output = sieve, {total} fallbacks exactly at heavy blocks; "
           "reusing a failed block's tentative list fails")


# -------------------------------------------- Section 5: simultaneous prime counts
def s_log(v, L):
    t = (v - 1) / (v + 1)
    t2, s, p = t * t, Fraction(0), t
    for i in range(L):
        s += p / (2 * i + 1)
        p *= t2
    return 2 * s


def bucket_map(T, L):
    lam = s_log(Fraction(2), L)

    @lru_cache(maxsize=None)
    def f(u):
        j = u.bit_length() - 1
        g = min(s_log(Fraction(u, 1 << j), L) / lam, Fraction(1))
        return math.floor(T * (j + g))

    return f


def series_mul(a, b, M, P):
    """Product mod (P, z^{M+1}) by Kronecker substitution into one integer product."""
    a, b = [x % P for x in a[: M + 1]], [x % P for x in b[: M + 1]]
    nb = (2 * P.bit_length() + (M + 1).bit_length() + 8) // 8
    A = int.from_bytes(b"".join(x.to_bytes(nb, "little") for x in a), "little")
    Bv = int.from_bytes(b"".join(x.to_bytes(nb, "little") for x in b), "little")
    raw = (A * Bv).to_bytes(nb * (len(a) + len(b)), "little")
    return [int.from_bytes(raw[i * nb : (i + 1) * nb], "little") % P for i in range(M + 1)]


def series_exp(g, M, P):
    """exp(g) mod (P, z^{M+1}) from E' = g'E, i.e. k e_k = sum_j j g_j e_{k-j}; needs M < P."""
    nz = [j for j in range(1, M + 1) if g[j]]
    e = [1] + [0] * M
    for k in range(1, M + 1):
        s = 0
        for j in nz:
            if j > k:
                break
            s += j * g[j] * e[k - j]
        e[k] = s % P * pow(k, P - 2, P) % P
    return e


def chen_counts(n, W, T, C0=3, D0=None):
    w = math.ceil(math.log2(n))
    f = bucket_map(T, w)
    r = isqrt(n)
    small = primes_upto(r)
    M = math.ceil(T * math.log2(n)) + C0 * w + 2
    if D0 is None:
        D0 = math.ceil(n * ((C0 + 2) * w + 6) / T)
    P = 4 * n + 1
    while not is_prime(P):
        P += 1
    assert P > M + 1
    A = [0] * (M + 1)
    for k in range(1, 2 * n + 1):
        if f(k) <= M:
            A[f(k)] += 1
    prod = [1] + [0] * M
    for p in small:
        fp = f(p)
        new = prod[:]
        for i in range(M + 1 - fp):
            new[i + fp] = (new[i + fp] - prod[i]) % P
        prod = new
    g = [0] * (M + 1)
    for p in small:
        fp, rr = f(p), 1
        while rr * fp <= M:
            g[rr * fp] = (g[rr * fp] - pow(rr, P - 2, P)) % P
            rr += 1
    assert series_exp(g, M, P) == prod, "exp(sum of logs) differs from the product"
    C = series_mul(A, prod, M, P)
    pref, s = [], 0
    for x in C:
        s = (s + x) % P
        pref.append(s)
    out = {}
    for i in range(1, n // W + 1):
        x = i * W - 1
        if x < r:
            continue
        Dx = f(x) + C0 * w
        assert Dx <= M and x + D0 <= 2 * n
        val = pref[Dx]
        for m in range(x + 1, x + D0 + 1):
            ps = [p for p in small if m % p == 0]
            for k in range(len(ps) + 1):
                for ds in combinations(ps, k):
                    if f(m // math.prod(ds)) + sum(f(p) for p in ds) <= Dx:
                        val = (val - (-1) ** k) % P
        out[x] = val
    return out, r


def check_counts():
    for n in (1000, 3000):
        r = isqrt(n)
        small = primes_upto(r)
        isp = sieve(2 * n)
        pi, phi = [0] * (2 * n + 1), [0] * (2 * n + 1)
        for m in range(1, 2 * n + 1):
            pi[m] = pi[m - 1] + isp[m]
            phi[m] = phi[m - 1] + all(m % p for p in small)
        nxt = next(p for p in range(r + 1, 2 * n) if isp[p])
        assert nxt * nxt < 2 * n
        for x in range(r, 2 * n):
            # phi(x): integers in [1, x] without prime factors <= sqrt(n); Chen uses 1 + pi(x) - pi(sqrt n)
            assert (phi[x] == 1 + pi[x] - pi[r]) == (x < nxt * nxt), (n, x)
    for T in (3, 50, 1000, 100_000):
        f = bucket_map(T, 14)
        assert f(1) == 0
        prev = 0
        for u in range(1, 1 << 12):
            assert f(u) >= prev and abs(f(u) - T * math.log2(u)) <= 2
            prev = f(u)
    total = 0
    for n, W, T in [(3000, 15, 200), (6300, 105, 400)]:
        got, r = chen_counts(n, W, T)
        isp = sieve(n)
        pi = [0] * (n + 1)
        for i in range(1, n + 1):
            pi[i] = pi[i - 1] + isp[i]
        assert all(v == 1 + pi[x] - pi[r] for x, v in got.items())
        total += len(got)
    bad, r = chen_counts(3000, 15, 200, D0=5)
    isp = sieve(3000)
    pi = [0] * 3001
    for i in range(1, 3001):
        pi[i] = pi[i - 1] + isp[i]
    assert any(v != 1 + pi[x] - pi[r] for x, v in bad.items()), "control with a short window did not fail"
    W = 105
    for p in primes_upto(80):
        for h in range(1, 40):
            if W % p:
                cls = (1 - h) * pow(W, -1, p) % p
                assert all(((i * W - 1 + h) % p == 0) == (i % p == cls) for i in range(1, 300))
            else:
                assert len({(i * W - 1 + h) % p == 0 for i in range(1, 300)}) == 1
    passed("Chen Sec. 5 exact counts at all boundaries",
           f"Legendre range, bucket map, exp/log identity and window corrections exact at {total} boundaries; "
           "sieve residue rule; a too-short correction window fails")


# ------------------------------------ Appendix A: parameter chain of Lemma 1
def largest_prime_factor(m):
    best, p = 1, 2
    while p * p <= m:
        while m % p == 0:
            best, m = p, m // p
        p += 1
    return max(best, m) if m > 1 else best


def check_lemma1_parameters():
    C = 2
    for T in (500, 1000, 2000, 5000):
        B = C * T
        adm = [p for p in primes_upto(B) if p > 2 and largest_prime_factor(p - 1) <= B ** 0.8]
        lcm = 1
        for p in adm:
            lcm = lcm // math.gcd(lcm, p - 1) * (p - 1)
        s = 1
        while s * 3 <= 8 * B:
            s *= 3
        e = lcm * (2 * s // 3)  # e = lcm(p_i - 1) * phi(s)
        L = 2 ** T  # so that T = ceil(log2 L)
        assert math.prod(adm) > L * L, "prime supply estimate"
        N, d = 1, 0
        for p in adm:
            if e * N * p * B > L:
                break
            N, d = N * p, d + 1
        assert 0 < d < len(adm) and e * N * B * B > L, "prefix bounds L/B^2 < eN <= L/B"
        r = -(-8 * L // (e * N))
        assert 8 * B <= r <= 9 * B * B and 8 * L <= e * r * N <= 9 * L, "truncation length r"
        assert all(pow(2, e, p) == 1 for p in adm[:d]) and pow(2, e, s) == 1, "X^m - 1 splits"
        for p in adm[:d]:
            t = 1
            while t < 2 * p:
                t *= 3
            assert t < 6 * p and s % t == 0, "radix-3 auxiliary length"
    passed("Chen App. A, Lemma 1 parameter chain",
           "for T = 500..5000: prime supply, prefix and truncation bounds 8L <= erN <= 9L, "
           "2^e = 1 mod every p_i and s, radix-3 auxiliary lengths")


# ------------------------------------- Appendix A: algebraic identities of Lemma 1
def check_lemma1_identities():
    """Toy instance in characteristic two: primes {3, 5}, s = 27, e = lcm(2, 4) * phi(27) = 72."""
    rnd = random.Random(1)
    e = 72

    def pgcd(a, b):
        while b:
            a, b = b, pmod(a, b)
        return a

    def irreducible(f):  # Ben-Or
        t = 2
        for _ in range((f.bit_length() - 1) // 2):
            t = pmod(clmul(t, t), f)
            if pgcd(f, t ^ 2) != 1:
                return False
        return True

    f = next((1 << e) | (c << 1) | 1 for c in range(1, 1 << 20) if irreducible((1 << e) | (c << 1) | 1))
    emul = lambda a, b: pmod(clmul(a, b), f)

    def epow(a, k):
        r = 1
        while k:
            if k & 1:
                r = emul(r, a)
            a, k = emul(a, a), k >> 1
        return r

    einv = lambda a: epow(a, (1 << e) - 2)
    rev = lambda a, n: int(format(a, f"0{n}b")[::-1], 2)

    def inv_series(g, n):
        h = 1
        for k in range(1, n):
            if (clmul(g, h) >> k) & 1:
                h ^= 1 << k
        return h & ((1 << n) - 1)

    frev_inv = inv_series(rev(f, e + 1), e - 1)

    def reduce3(c):  # c of degree <= 2e - 2, reduced with two more convolutions
        qrev = clmul(rev(c, 2 * e - 1) & ((1 << (e - 1)) - 1), frev_inv) & ((1 << (e - 1)) - 1)
        return c ^ clmul(rev(qrev, e - 1), f)

    for _ in range(300):
        a, b = rnd.getrandbits(e), rnd.getrandbits(e)
        assert reduce3(clmul(a, b)) == emul(a, b), "E-multiplication by three F_2 convolutions"

    # polynomials over E, low degree first
    def ptrim(P):
        while P and P[-1] == 0:
            P.pop()
        return P

    def padd(P, Q):
        n = max(len(P), len(Q))
        return ptrim([(P[i] if i < len(P) else 0) ^ (Q[i] if i < len(Q) else 0) for i in range(n)])

    def pmul(P, Q):
        R = [0] * (len(P) + len(Q) - 1) if P and Q else []
        for i, x in enumerate(P):
            if x:
                for j, y in enumerate(Q):
                    R[i + j] ^= emul(x, y)
        return ptrim(R)

    def pdivmod(P, Q):
        P, Q = P[:], ptrim(Q[:])
        dq, il = len(Q) - 1, einv(Q[-1])
        Qt = [0] * max(0, len(P) - dq)
        while P and len(ptrim(P)) - 1 >= dq:
            k = len(P) - 1 - dq
            c = emul(P[-1], il)
            Qt[k] = c
            for i, y in enumerate(Q):
                P[i + k] ^= emul(c, y)
            ptrim(P)
        return ptrim(Qt), P

    def monic_gcd(P, Q):
        P, Q = ptrim(P[:]), ptrim(Q[:])
        while Q:
            P, Q = Q, pdivmod(P, Q)[1]
        il = einv(P[-1])
        return [emul(c, il) for c in P]

    def roots(P):  # deterministic trace splitting over the basis X^j of E
        if len(P) == 2:
            return [P[0]]
        for j in range(e):
            t = pdivmod([0, 1 << j], P)[1]
            acc = t[:]
            for _ in range(e - 1):
                t = pdivmod(pmul(t, t), P)[1]
                acc = padd(acc, t)
            g = monic_gcd(P, acc) if acc else P
            if 1 < len(g) < len(P):
                return roots(g) + roots(pdivmod(P, g)[0])
        raise AssertionError("trace splitting failed")

    def order(z):
        k, x = 1, z
        while x != 1:
            x, k = emul(x, z), k + 1
        return k

    prim = {}
    for m in (3, 5, 27):
        rts = roots([1] + [0] * (m - 1) + [1])
        assert len(set(rts)) == m and all(epow(z, m) == 1 for z in rts), "X^m - 1 splits"
        z = next(z for z in rts if (z != 1 if m < 27 else epow(z, 9) != 1))
        assert order(z) == m
        prim[m] = z

    def dft(vec, w):
        n, out = len(vec), []
        for k in range(n):
            s = 0
            for j in range(n):
                s ^= emul(vec[j], epow(w, j * k % n))
            out.append(s)
        return out

    for p in (3, 5):  # Bluestein through the least power of 3 that is at least 2p
        nu = epow(prim[p], (p + 1) // 2)
        b = 1
        while b < 2 * p:
            b *= 3
        u = epow(prim[27], 27 // b)
        x = [emul(rnd.getrandbits(e), 1) for _ in range(p)]
        xs = [emul(x[j], epow(nu, j * j)) for j in range(p)] + [0] * (b - p)
        h = [0] * b
        for t in range(-(p - 1), p):
            h[t % b] = einv(epow(nu, t * t))
        X, H = dft(xs, u), dft(h, u)
        y = dft([emul(X[i], H[i]) for i in range(b)], einv(u))
        assert [emul(epow(nu, k * k), y[k]) for k in range(p)] == dft(x, prim[p]), "Bluestein"

    r = 3

    def jet_direct(P, Q):
        R = [0] * r
        for i in range(r):
            for j in range(r - i):
                R[i + j] ^= emul(P[i], Q[j])
        return R

    def jet_packed(P, Q):  # one packed F_2 convolution, then r reductions
        sh = 2 * e - 1
        c = clmul(sum(P[i] << (sh * i) for i in range(r)), sum(Q[i] << (sh * i) for i in range(r)))
        return [reduce3((c >> (sh * i)) & ((1 << sh) - 1)) for i in range(r)]

    for _ in range(100):
        P = [rnd.getrandbits(e) for _ in range(r)]
        Q = [rnd.getrandbits(e) for _ in range(r)]
        assert jet_packed(P, Q) == jet_direct(P, Q), "packed jet product"

    primes_, N = (3, 5), 15

    def crt_dft(arr, inverse):
        out = {k: v[:] for k, v in arr.items()}
        for ax, p in enumerate(primes_):
            w = einv(prim[p]) if inverse else prim[p]
            new = {}
            for o in sorted({k[1 - ax] for k in out}):
                idx = [(o, t) if ax == 1 else (t, o) for t in range(p)]
                for c in range(r):
                    for k, val in zip(idx, dft([out[k][c] for k in idx], w)):
                        new.setdefault(k, [0] * r)[c] = val
            out = new
        return out  # the inverse needs no 1/N scaling in characteristic two

    def cyc_conv(Av, Bv):
        to = lambda v: {(j % 3, j % 5): v[j] for j in range(N)}
        FA, FB = crt_dft(to(Av), False), crt_dft(to(Bv), False)
        Cg = crt_dft({k: jet_direct(FA[k], FB[k]) for k in FA}, True)
        return [Cg[(j % 3, j % 5)] for j in range(N)]

    Av = [[rnd.getrandbits(e) for _ in range(r)] for _ in range(N)]
    Bv = [[rnd.getrandbits(e) for _ in range(r)] for _ in range(N)]
    direct = [[0] * r for _ in range(N)]
    for i in range(N):
        for j in range(N):
            k = (i + j) % N
            direct[k] = [x ^ y for x, y in zip(direct[k], jet_direct(Av[i], Bv[j]))]
    assert cyc_conv(Av, Bv) == direct, "CRT tensor decomposition of the cyclic convolution"

    def packed_product(a, b, L, E0, R0):
        def pack(x):
            arr = [[0] * r for _ in range(N)]
            for i in range(L):
                if (x >> i) & 1:
                    rest = i // E0
                    arr[rest // R0][rest % R0] |= 1 << (i % E0)
            return arr

        out = 0
        for jj, row in enumerate(cyc_conv(pack(a), pack(b))):
            for bb, el in enumerate(row):
                for aa in range(e):
                    if (el >> aa) & 1:
                        out ^= 1 << (aa + E0 * bb + E0 * R0 * jj)
        return out

    E0, R0, U0 = (e + 1) // 2, (r + 1) // 2, (N + 1) // 2
    for L in (E0 * R0 * U0, 200, 37):
        a, b = rnd.getrandbits(L), rnd.getrandbits(L)
        assert packed_product(a, b, L, E0, R0) == clmul(a, b), "half-radix packing and gather"
    a, b = rnd.getrandbits(e * R0 * U0), rnd.getrandbits(e * R0 * U0)
    assert packed_product(a, b, e * R0 * U0, e, R0) != clmul(a, b), "control with full radix did not fail"
    passed("Chen App. A, Lemma 1 algebraic identities",
           "in GF(2^72): E-multiplication by three F_2 convolutions, X^m - 1 split by traces (m = 3, 5, 27), "
           "radix-3 Bluestein, packed jet products, CRT tensor convolution, half-radix packing; "
           "full-radix packing fails")


if __name__ == "__main__":
    check_parity_identity()
    check_code()
    check_residues_and_fields()
    pl = Pipeline()
    check_pipeline(pl)
    check_restricted_difference(pl)
    check_sweep()
    check_counts()
    check_lemma1_parameters()
    check_lemma1_identities()
    print(f"Chen finite checks passed: {len(RESULTS)} groups. Asymptotic costs, the circuit size bound of "
          "Lemma 1 and its source [9, Theorem 7.1] are not tested.")
