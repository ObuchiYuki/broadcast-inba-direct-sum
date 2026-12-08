#!/usr/bin/env python3
"""Checks of small instances and of the arithmetic for the note
"Direct sums of INBA in the Broadcast Model" (see README.md, PROOF.md).

Standard library only.  Exit code 0 means that every check passed.

What is checked (small instances and constants; this is not a proof):
  1. the constants c_1, c_B, 1 + log2(240) and the thresholds of Remark 1.2,
     and the comparison of Theorem 1 with Theorem 3 as bounds on T;
  2. elementary facts about phi(t) = 2 + ln t used in Section 2.2, the
     example of Remark 4.4(i), the leaf estimate of Lemma 3.10, and
     random instances of Lemma 2.2 (phi3) and Lemma 3.4(2);
  3. the example of Remark 4.4(ii) (complete graph on ten names);
  4. Proposition 4: the protocol for INBA^3 on eight names, on all
     1,404,928 inputs satisfying the promise (correct, cost 8, the order of
     the speakers and the message lengths are fixed);
     the protocol of Section 1.2 for one copy on eight names (cost 3);
     the combinatorial facts used in the one-copy lower bound (Sperner);
  5. exact minimum costs, by exhaustive search over protocols satisfying (A1):
     one copy of INBA on 3 names (and on 4 names with --deep), and
     two copies on 3 names (with --deep).

Exact arithmetic is used wherever the quantity is rational or an integer.
Quantities involving natural logarithms are computed with the decimal
module at 50 significant digits and compared with a margin; random tests
of inequalities between real numbers use floating point with a tolerance.
"""

import itertools
import random
import sys
from decimal import Decimal, getcontext
from functools import lru_cache

getcontext().prec = 50
DEEP = "--deep" in sys.argv
FAIL = []


def check(cond, msg):
    if cond:
        print("  ok   " + msg)
    else:
        print("  FAIL " + msg)
        FAIL.append(msg)


D = Decimal
E = D(1).exp()
LN2 = D(2).ln()


def log2(x):
    return D(x).ln() / LN2


# ---------------------------------------------------------------------------
# 1. constants
# ---------------------------------------------------------------------------
def constants():
    print("1. constants and thresholds")
    c1 = E / (E - 1) + D("0.5")
    cB = 1 + log2(c1)
    check(abs(c1 - D("2.0819767")) < D("1e-7"), "c_1 = e/(e-1) + 1/2 = %.10f" % c1)
    check(abs(cB - D("2.0579539")) < D("1e-7"), "c_B = 1 + log2 c_1 = %.10f" % cB)
    check(cB < D("2.058") < D("2.06"), "c_B < 2.058 < 2.06")
    check(log2(2 * c1) == cB or abs(log2(2 * c1) - cB) < D("1e-40"), "c_B = log2(2 c_1)")
    lo = log2(LN2 / (2 + LN2))
    check(abs(lo - D("-1.958059")) < D("1e-6") and lo > D("-1.96"),
          "log2(ln2/(2+ln2)) = %.6f > -1.96" % lo)

    def exact_form(n):
        return log2((2 + n * LN2) / (2 + LN2)) / cB

    def simple_form(n):
        return (log2(n) - D("1.96")) / D("2.06")

    v13, v14 = exact_form(13), exact_form(14)
    check(v13 < 1 < v14 and abs(v13 - D("0.9872")) < D("5e-5") and abs(v14 - D("1.0300")) < D("5e-5"),
          "exact form / l: n = 13 -> %.4f, n = 14 -> %.4f (threshold n >= 14)" % (v13, v14))
    check(all(exact_form(n) < 1 for n in range(1, 14)) and all(exact_form(n) > 1 for n in range(14, 2000)),
          "exact form exceeds l exactly for n >= 14 (checked n < 2000; increasing in n)")
    s16, s17 = simple_form(16), simple_form(17)
    check(s16 < 1 < s17 and abs(s16 - D("0.9903")) < D("5e-5") and abs(s17 - D("1.0327")) < D("5e-5"),
          "simplified form / l: n = 16 -> %.4f, n = 17 -> %.4f (threshold n >= 17)" % (s16, s17))
    # simplified right-hand side is below the exact one: (2 + n ln2)/(2 + ln2) > n ln2/(2 + ln2)
    check(all(log2((2 + n * LN2) / (2 + LN2)) > log2(n) - D("1.96") for n in range(1, 5000)),
          "log2((2 + n ln2)/(2 + ln2)) >= log2 n - 1.96 for 1 <= n < 5000 (holds for all n)")
    # Theorem 3 constant
    c3 = 1 + log2(240)
    check(abs(c3 - D("8.9069")) < D("1e-4") and c3 < D("8.91"), "1 + log2 240 = %.6f < 8.91" % c3)
    # As bounds on T, the exact form of Theorem 1 is larger than Theorem 3 for every n >= 2.
    # Check 2 <= n <= 20000 directly; for n >= 2^14 the difference is increasing (both sides are
    # affine in log2 n up to a term tending to 0 from above, with slopes 1/c_B > 1/c3).
    ok = True
    for n in list(range(2, 20001)):
        if not exact_form(n) > log2(n) / c3:
            ok = False
            break
    check(ok, "T-bound of Theorem 1 (exact form) > l log2 n / (1 + log2 240) for 2 <= n <= 20000")
    gap_slope = 1 / cB - 1 / c3
    check(gap_slope > 0, "slope 1/c_B - 1/(1 + log2 240) = %.4f > 0 (so the comparison persists)" % gap_slope)
    # n = 20 example of the comparison of right-hand sides
    r3 = log2(20)
    r1 = log2((2 + 20 * LN2) / (2 + LN2))
    check(abs(r3 - D("4.3219")) < D("1e-4") and abs(r1 - D("2.5583")) < D("1e-4"),
          "n = 20: right-hand sides 4.32 l (Theorem 3) and 2.56 l (Theorem 1, exact form)")
    # n = 3, l = 3: Theorem 1 gives a bound on T below 1
    check(3 * exact_form(3) < 1, "n = 3, l = 3: bound of Theorem 1 on T is %.3f < 1" % (3 * exact_form(3)))


# ---------------------------------------------------------------------------
# 2. the function phi, Lemma 3.4(2), Lemma 3.10
# ---------------------------------------------------------------------------
def phi_c(c, t):
    return c + D(t).ln()


def indep_max(pairs, names, P):
    """max P(I) over sets I of names independent in the graph of the pairs."""
    names = list(names)
    best = 0.0
    adj = set()
    for (u, v) in pairs:
        adj.add((u, v))
        adj.add((v, u))
    for r in range(1, len(names) + 1):
        for I in itertools.combinations(names, r):
            if any((a, b) in adj for a in I for b in I if a != b):
                continue
            s = sum(P.get(x, 0.0) for x in I)
            if s > best:
                best = s
    return best


def phi_section():
    print("2. phi(t) = 2 + ln t, Lemma 2.2, Lemma 3.4(2), Lemma 3.10, Remark 4.4(i)")
    # concavity of t/(c + ln t) on [1, oo): second derivative has the sign of 2 - c - ln t
    import math

    def h2(c, t, eps=1e-4):
        f = lambda s: s / (c + math.log(s))
        return (f(t + eps) - 2 * f(t) + f(t - eps)) / eps ** 2

    check(all(h2(2.0, t) <= 1e-6 for t in [1.0001, 1.5, 2, 5, 10, 100, 1000]),
          "t/(2 + ln t) is concave on [1, oo) (sampled second differences <= 0)")
    check(h2(1.5, 1.0001) > 0, "t/(1.5 + ln t) is not concave near t = 1")
    # Remark 4.4(i): B = two disjoint pairs; P = (1/2, 0 ; 1/4, 1/4); sigma = 3/4
    for c, e1, e2 in [(D("1.5"), D("0.5959"), D("0.4076")), (D(2), D("0.5719"), D("0.4247"))]:
        kappa = D(4) / 3
        t1 = phi_c(c, kappa) * D("0.5") / phi_c(c, 1)  # C = {name of mass 1/2}: pi = alpha = 1/2
        t2 = phi_c(c, kappa) * D("0.5") / phi_c(c, 2)  # D = other pair: pi = 1/2, alpha = 1/4
        good = abs(t1 - e1) < D("5e-5") and abs(t2 - e2) < D("5e-5")
        if c == D("1.5"):
            good = good and t1 + t2 > 1 and abs(t1 + t2 - D("1.0035")) < D("5e-5")
        else:
            good = good and t1 + t2 <= 1
        check(good, "Remark 4.4(i), constant %s: terms %.4f + %.4f = %.4f" % (c, t1, t2, t1 + t2))

    # Lemma 3.10: (2 - ln s) * min(1, 2 s) <= 2 + ln 2 for 0 < s <= 1, equality at s = 1/2
    vals = [(D(2) - (D(k) / 1000).ln()) * min(D(1), 2 * D(k) / 1000) for k in range(1, 1001)]
    check(max(vals) <= 2 + LN2 + D("1e-40") and abs(vals[499] - (2 + LN2)) < D("1e-40"),
          "Lemma 3.10: (2 - ln s) min(1, 2s) <= 2 + ln 2 on a grid of s, equality at s = 1/2")

    rng = random.Random(1)
    import math
    phi = lambda t: 2 + math.log(t)
    psi = lambda p, s: p / phi(p / s)
    ok = True
    for _ in range(20000):
        s, s2 = rng.uniform(1e-3, 1), rng.uniform(1e-3, 1)
        p, p2 = rng.uniform(s, 1), rng.uniform(s2, 1)
        if psi(p, s) + psi(p2, s2) > psi(p + p2, s + s2) + 1e-12:
            ok = False
    check(ok, "Lemma 2.2 (phi3): psi(p,s) + psi(p',s') <= psi(p+p',s+s') on 20000 random points")

    # Lemma 3.4(2) on random small instances: B random set of pairs on <= 6 names,
    # C, D disjoint, no pair between C and D; P random; check the two terms sum to <= 1.
    ok, tested = True, 0
    for _ in range(600):
        m = rng.randint(2, 6)
        names = list(range(m))
        allp = [(u, v) for u in names for v in names if u != v]
        B = [p for p in allp if rng.random() < 0.35]
        if not B:
            continue
        V = sorted({x for p in B for x in p})
        # split V into C, D, rest such that no pair joins C and D
        lab = {x: rng.randint(0, 2) for x in V}
        if any((lab[u], lab[v]) in [(0, 1), (1, 0)] for (u, v) in B):
            continue
        C = [x for x in V if lab[x] == 0]
        Dd = [x for x in V if lab[x] == 1]
        w = [rng.random() for _ in V]
        tot = sum(w)
        P = {x: wi / tot for x, wi in zip(V, w)}
        sig = indep_max(B, V, P)
        kappa = 1 / sig
        terms = 0.0
        for T in (C, Dd):
            pi = sum(P[x] for x in T)
            if pi == 0:
                continue
            al = indep_max(B, T, P)
            terms += phi(kappa) * pi / phi(pi / al)
        tested += 1
        if terms > 1 + 1e-12:
            ok = False
    check(ok and tested > 200, "Lemma 3.4(2): rho_s(C) + rho_s(D) <= 1 on %d random instances" % tested)


# ---------------------------------------------------------------------------
# 3. Remark 4.4(ii)
# ---------------------------------------------------------------------------
def k10_example():
    print("3. Remark 4.4(ii): complete graph on ten names, z_k = 1/phi(k)")
    phi = lambda t: 2 + D(t).ln()
    z = [1 / phi(k) for k in range(1, 11)]
    # W_B(z) = sup_u u * phi(chi_f(B[L_u])); for the complete graph chi_f(K_s) = s and
    # L_u = {1..k} for z_{k+1} < u <= z_k.  The supremum over u in (z_{k+1}, z_k] is at u = z_k.
    W = max(z[k - 1] * phi(k) for k in range(1, 11))
    check(abs(W - 1) < D("1e-40"), "W_B(z) = 1")
    N_unif = phi(10) / 10 * sum(z)
    check(N_unif > D("1.2904") and abs(N_unif - D("1.2904988")) < D("1e-6"),
          "uniform distribution on the ten names gives N^1_B(z) >= %.7f > 1" % N_unif)


# ---------------------------------------------------------------------------
# 4. Proposition 4
# ---------------------------------------------------------------------------
def prop4():
    print("4. Proposition 4 (eight names, l = 3, under (A1))")
    names = list(range(8))
    Q = [[0, 1], [2, 3], [4, 5], [6, 7]]
    subsets2 = [frozenset(s) for s in itertools.combinations(range(4), 2)]  # six 2-subsets of 4 colours
    U = {}  # U[j][x] for x outside Q[j]
    for j in range(4):
        outside = [x for x in names if x not in Q[j]]
        U[j] = {x: subsets2[k] for k, x in enumerate(outside)}
    col = {}  # col[j][(u, v)]
    for j in range(4):
        cj = {}
        for u in names:
            for v in names:
                if u == v:
                    continue
                uin, vin = u in Q[j], v in Q[j]
                if not uin and not vin:
                    c = min(U[j][u] - U[j][v])
                elif not uin and vin:
                    c = min(U[j][u])
                elif uin and not vin:
                    c = min(set(range(4)) - U[j][v])
                else:
                    c = 0
                cj[(u, v)] = c
        col[j] = cj
    # the colouring property for names outside Q^j
    good = True
    for j in range(4):
        for (u, v), c in col[j].items():
            if u not in Q[j] and c not in U[j][u]:
                good = False
            if v not in Q[j] and c in U[j][v]:
                good = False
    check(good, "for each j: pairs with left entry x (x not in Q^j) have colours in U_x, "
                "pairs with right entry x have colours outside U_x")

    pairs = [(u, v) for u in names for v in names if u != v]
    dom1 = [(x, p) for p in pairs for x in p]  # (Alice's name, pair) with x in the pair
    check(len(dom1) == 112, "one copy: 112 inputs satisfying the promise")
    # Alice's message: the smallest j such that no x_i lies in Q^j (2 bits).
    cls = {x: x // 2 for x in names}
    count, errors, costs = 0, 0, set()
    for (x1, p1) in dom1:
        for (x2, p2) in dom1:
            j12 = {cls[x1], cls[x2]}
            for (x3, p3) in dom1:
                used = j12 | {cls[x3]}
                j = 0
                while j in used:
                    j += 1
                cj, Uj = col[j], U[j]
                # transcript: Alice 2 bits (j), then Bob_1, Bob_2, Bob_3 two bits each (colours)
                out = (cj[p1] in Uj[x1], cj[p2] in Uj[x2], cj[p3] in Uj[x3])
                truth = (x1 == p1[0], x2 == p2[0], x3 == p3[0])
                count += 1
                if out != truth:
                    errors += 1
                costs.add(2 + 3 * 2)
    check(count == 1404928 and errors == 0 and costs == {8},
          "protocol for INBA^3: %d promise inputs, %d errors, cost %s" % (count, errors, sorted(costs)))

    # one copy on eight names (n = 3): the protocol of Section 1.2 has cost ceil(log2 3) + 1 = 3
    ok = True
    for (x, (u, v)) in dom1:
        bu, bv, bx = [format(t, "03b") for t in (u, v, x)]
        jpos = min(k for k in range(3) if bu[k] != bv[k])  # 2 bits suffice for 3 positions
        out = (bx[jpos] == bu[jpos])
        if out != (x == u):
            ok = False
    check(ok, "one copy, n = 3: the protocol of Section 1.2 (cost 3) is correct on all 112 inputs")

    # Sperner facts used in the lower bound for one copy (Remark 4.5)
    def max_antichain(ground, allowed):
        best = 0
        fam = [s for s in allowed]
        for r in range(len(fam), 0, -1):
            for F in itertools.combinations(fam, r):
                if all(not (a < b) and not (b < a) for a in F for b in F if a != b):
                    return r
        return best

    all4 = [frozenset(s) for r in range(5) for s in itertools.combinations(range(4), r)]
    check(max_antichain(4, all4) == 6, "largest antichain of subsets of a 4-set has 6 members (Sperner)")
    two = [frozenset(s) for s in ([0], [1])]  # nonempty proper subsets of a 2-set
    check(max_antichain(2, two) == 2, "nonempty proper subsets of a 2-set: at most 2 (so |A_beta| <= 2)")
    # Conversely, six names admit a depth-2 Bob-Bob protocol: colour (u, v) by an element of U_u \ U_v.
    six = list(range(6))
    Us = {x: subsets2[x] for x in six}
    good = True
    for x in six:
        for y in six:
            if x != y:
                c = min(Us[x] - Us[y])
                # purity: left entry x -> colour in U_x; right entry y -> colour outside U_y
                if c not in Us[x] or c in Us[y]:
                    good = False
    check(good, "six names: two bits of Bob suffice (antichain colouring), so the bound N <= 6 is tight")


# ---------------------------------------------------------------------------
# 5. exhaustive search over protocols satisfying (A1)
# ---------------------------------------------------------------------------
def min_cost(N, ell, limit):
    """Minimum worst-case cost of a protocol satisfying (A1) for INBA^ell on N names,
    by exhaustive search over the protocol tree (boxes A x B_1 x ... x B_ell).
    Returns the minimum if it is <= limit, else None."""
    names = range(N)
    pairs = [(u, v) for u in names for v in names if u != v]

    def normalize(A, Bs):
        # keep live elements of A, and pairs that meet the projections of live A
        Vs = [{x for p in B for x in p} for B in Bs]
        A = frozenset(x for x in A if all(x[i] in Vs[i] for i in range(ell)))
        S = [{x[i] for x in A} for i in range(ell)]
        Bs = tuple(frozenset(p for p in Bs[i] if p[0] in S[i] or p[1] in S[i]) for i in range(ell))
        return A, Bs

    def is_leaf(A, Bs):
        for i in range(ell):
            S = {x[i] for x in A}
            for u in S:
                sides = {p.index(u) for p in Bs[i] if u in p}
                if len(sides) > 1:
                    return False
        return True

    def splits(items):
        items = sorted(items)
        first, rest = items[0], items[1:]
        for r in range(0, len(rest)):
            for comb in itertools.combinations(rest, r):
                part = frozenset((first,) + comb)
                yield part, frozenset(items) - part

    @lru_cache(maxsize=None)
    def feasible(A, Bs, d):
        if not A:
            return True
        if is_leaf(A, Bs):
            return True
        if d == 0:
            return False
        if len(A) > 1:
            for A0, A1 in splits(A):
                ok = True
                for Ac in (A0, A1):
                    s = normalize(Ac, Bs)
                    if not feasible(s[0], s[1], d - 1):
                        ok = False
                        break
                if ok:
                    return True
        for i in range(ell):
            if len(Bs[i]) <= 1:
                continue
            for B0, B1 in splits(Bs[i]):
                ok = True
                for Bc in (B0, B1):
                    nb = Bs[:i] + (Bc,) + Bs[i + 1:]
                    s = normalize(A, nb)
                    if not feasible(s[0], s[1], d - 1):
                        ok = False
                        break
                if ok:
                    return True
        return False

    A0 = frozenset(itertools.product(names, repeat=ell))
    root = normalize(A0, tuple(frozenset(pairs) for _ in range(ell)))
    for d in range(limit + 1):
        if feasible(root[0], root[1], d):
            return d
    return None


def exhaustive():
    print("5. exhaustive search over protocols satisfying (A1)")
    v = min_cost(3, 1, 3)
    check(v == 2, "one copy of INBA on 3 names: minimum cost %s (expected 2)" % v)
    if DEEP:
        v = min_cost(4, 1, 3)
        check(v == 2, "one copy of INBA on 4 names: minimum cost %s (expected 2)" % v)
        v = min_cost(3, 2, 4)
        check(v == 4, "two copies of INBA on 3 names: minimum cost %s (expected 4 = 2 x 2)" % v)
    else:
        print("  (skipped: 4 names, and two copies on 3 names; run with --deep)")


def main():
    constants()
    phi_section()
    k10_example()
    prop4()
    exhaustive()
    if FAIL:
        print("\n%d check(s) FAILED" % len(FAIL))
        sys.exit(1)
    print("\nall checks passed")


if __name__ == "__main__":
    main()
