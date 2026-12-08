# A Deterministic Direct-Sum Lower Bound for the Partial Function INBA in the Broadcast Model, with Speakers that May Depend on the Inputs

Yuki Obuchi. Research note, first published 2026-12-08. https://github.com/ObuchiYuki/broadcast-inba-direct-sum

## Abstract

Hazan and Kushilevitz [HK17] introduced the Broadcast Model (M2) as an intermediate model for the two-party direct-sum question: one party, Alice, holds `ℓ` inputs `x_1, …, x_ℓ`, each of `ℓ` further parties `Bob_i` holds one input `y_i`, all messages are broadcast, and at the end Alice knows all `ℓ` outputs. For the partial function `INBA` on `n`-bit names (Bob holds an ordered pair `(u, v)` of distinct names, Alice holds a name `x` with the promise `x ∈ {u, v}`, and the output says whether `x = u`) they show a lower bound `ℓ log n` for protocols in which every Bob sends one message, and they state as a conjecture that `D_2(INBA^ℓ) = Ω(ℓ log n)` for deterministic protocols with an unbounded number of rounds.

This note records a lower bound of this form under an explicit reading of the model, which we call (R1): every party decides from its own view (its input, the bits broadcast so far and the parties that broadcast them) whether it is its turn and which bit it broadcasts; every step consists of one bit broadcast by one party; whether the protocol has ended is determined by the bits broadcast so far and the parties that broadcast them; and on every input satisfying the promise exactly one party speaks at every step. The speaker may thus depend on the inputs. Under (R1), for all `n ≥ 1` and `ℓ ≥ 1`, every deterministic protocol for `INBA^ℓ` in M2 has a leaf, reached by an input satisfying the promise, on which the number `a` of bits broadcast by Alice and the total number `b` of bits broadcast by the Bobs satisfy

`a + 2.058 · b ≥ ℓ · log₂((2 + n ln 2)/(2 + ln 2)) ≥ ℓ · (log₂ n − 1.96)`.

Consequently the worst-case cost is at least `ℓ · (log₂ n − 1.96)/2.06`. The constants do not depend on `ℓ` or `n`. The upper bound `ℓ(⌈log₂ n⌉ + 1)` is immediate. The same bound holds when Alice only has to learn the XOR of the `ℓ` values, for the one-way variant M3 of the model, and, with `log₂ n` replaced by a function of the fractional chromatic number, for the analogous promise problem on an arbitrary nonempty set of ordered pairs.

The proof follows a potential function along one root-to-leaf path of the protocol tree. The potential is built from a convex body `K¹(B)` attached to a set `B` of pairs: the convex hull of the vectors `(2 + ln(1/σ_B(P))) · P`, where `P` ranges over the probability distributions on the names occurring in `B` and `σ_B(P)` is the largest mass that `P` gives to a set of names no two of which form a pair of `B`. The step at which the identity of the speaker is revealed costs nothing, because `t/(2 + ln t)` is concave; a bit of a Bob costs a constant factor, because the support function of `K¹(B)` agrees up to the factor `e/(e − 1) + 1/2` with a quantity that is subadditive when `B` is split into two parts.

The note also contains two further statements. Under the narrower reading (A1), in which the next speaker is determined by the bits broadcast so far, a second argument (with a polytope cut out by a logarithmic price and a layer-cake inequality) gives `a + (1 + log₂ 240) · b ≥ ℓ · log₂ n`, hence a cost of at least `ℓ · log₂ n / 8.91` (Theorem 3, Appendix A); as inequalities between `a` and `b`, neither of Theorems 1 and 3 contains the other. And the direct-sum equality fails: under (A1), for eight names, one copy of `INBA` costs 3 bits while three copies can be computed with 8 bits (Proposition 4).

The statements depend on the reading of the model. Nothing is claimed for protocols in which a party may announce itself without broadcasting a bit, for protocols in which the silence of a Bob may end the protocol depending on his input, for synchronous protocols, for randomized protocols, or for the two-party model M1, in which [HK17] report a cost `O(ℓ + log ℓ · log n)` for the same problem. We follow the conference version of [HK17]; we have not consulted a full version.

## 1. Introduction

Throughout, `log₂` is the binary and `ln` the natural logarithm. In formulas quoted from [HK17] we read `log` as the binary logarithm.

### 1.1 The model, and the readings used in this note

The model M2 is defined in [HK17, Section 1.1] as follows.

> The Broadcast Model (M2). In this model, there are (ℓ + 1) parties; one Alice and ℓ Bobs, denoted Bob_1, …, Bob_ℓ. Alice receives an ℓ-tuple of n-bit inputs, (x_1, …, x_ℓ) ∈ ({0, 1}^n)^ℓ, and each Bob_i receives an n-bit input, y_i ∈ {0, 1}^n. Together, they wish to compute P(x_i, y_i) for every i ∈ [ℓ], such that when the protocol terminates, Alice knows all ℓ outputs. The communication is by broadcast among all parties; namely, every message sent by any party is received by all other parties.

The conventions on protocols are stated in [HK17, Section 2]: the protocols are asynchronous, the cost is "the total number of bits sent between the parties", and

> In a protocol π, in all models, the messages each party sends rely solely on its current view of the state of the protocol, i.e. its input (including, possibly, its randomness) and the previous messages it received in the protocol. We further assume that each party knows when it is its turn to speak based on its view of the state of the protocol. Therefore, all messages sent in the protocol are self terminating, e.g. drawn from some prefix code.

Synchronous protocols, in which silence may convey information, are excluded there. The worst-case cost of a protocol `π` is denoted `|π|`, and `D_2(P^ℓ)` is the minimum of `|π|` over deterministic protocols for `P^ℓ` in M2.

This note uses the following reading of these conventions for a problem with a promise. It is an assumption of this note about the model, not a statement made in [HK17]. The parties are Alice, `Bob_1`, …, `Bob_ℓ`. A transcript is a finite sequence of pairs (speaker, bit).

(R1) A deterministic protocol consists of a set of terminal transcripts and, for every party `p` and every transcript `h` that is not terminal, of two functions of the view of `p` (the input of `p` and `h`): a turn indicator `g_p ∈ {0, 1}` and a bit `f_p ∈ {0, 1}`. On an input, the protocol starts with the empty transcript; at a transcript `h` that is not terminal, a party `p` with `g_p = 1` broadcasts the bit `f_p`, and the transcript becomes `h` followed by `(p, f_p)`. It is required that

- (R1-i) at every transcript `h` that is not terminal and that is reached by an input satisfying the promise, exactly one party has `g_p = 1` on that input;
- (R1-ii) every step consists of exactly one bit broadcast by one party (a party cannot take a turn without broadcasting a bit);
- (R1-iii) whether the protocol has ended is determined by the transcript (this is built into the definition: the terminal transcripts form a set fixed by the protocol), and every input satisfying the promise reaches a terminal transcript.

Nothing is required on inputs that violate the promise; there, several parties or no party may have `g_p = 1`. At a terminal transcript `h`, Alice outputs a function of her input and of `h`. The cost `T` is the largest number of bits broadcast on an input satisfying the promise.

In (R1) the transcript records who broadcast each bit. This only helps the protocol: a protocol in which the parties see the bits but not the names of the speakers (call this reading (R1′)) is, as far as the inputs satisfying the promise are concerned, a protocol in the sense of (R1) whose functions ignore the names. So a lower bound under (R1) is a lower bound under (R1′).

The following narrower reading is used for Theorem 3 and Proposition 4.

(A1) For every transcript `h`, whether the protocol has ended at `h`, and if not, which of the parties broadcasts the next bit, are determined by `h` alone.

A protocol satisfying (A1) satisfies (R1). A sufficient condition for (A1): suppose that the rules by which the parties decide whether it is their turn are defined for all inputs in the full product `X^ℓ × Y^ℓ` of the input sets, including inputs that violate the promise; that whether the protocol has ended is a function of the transcript; and that at every transcript at which the protocol has not ended exactly one party speaks, on every input of the full product that is consistent with the transcript. Then (A1) holds. Indeed, by induction on the length of the transcript, the set of inputs consistent with `h` is a product over the parties; if the turn indicator of some party took two values on its factor, one could start from a consistent input at which that party is not to speak (so another party speaks there) and change only the input of that party to one at which it is to speak, obtaining a consistent input at which two parties are to speak. In particular, for total functions the requirement that exactly one party speaks on every input implies (A1).

For a partial function this is not so. Example (`ℓ = 1`, four names `0, 1, 2, 3`): suppose that at some transcript the consistent inputs are `x ∈ {0, 1, 2, 3}` and `y ∈ {(0, 1), (1, 0), (2, 3), (3, 2)}`. The rule "Alice speaks next if `x ∈ {0, 1}`; Bob speaks next if his pair consists of the names 2 and 3" lets every party decide from its own view whether it is its turn, and exactly one party speaks on every input satisfying the promise, but the speaker is not a function of the transcript. With several Bobs, the identity of the speaker may carry information about the inputs of Alice to the other Bobs. The sentences of [HK17] quoted above do not exclude such rules explicitly. Lemma 3.1 below describes all rules that (R1) admits.

Under (A1) a deterministic protocol is a rooted binary tree. Every inner node `v` has an owner, Alice or some `Bob_i`. If the owner is Alice, the bit broadcast at `v` is a function of `(x_1, …, x_ℓ)` (and of `v`); if the owner is `Bob_i`, it is a function of `y_i` (and of `v`). At a leaf Alice outputs a function of `(x_1, …, x_ℓ)` and of the leaf.

Two further readings are mentioned in the results. In (R2), the requirements (R1-i) and (R1-iii) are replaced by the following: at a transcript `h`, on every input satisfying the promise at most one party speaks; if no party speaks, the protocol has ended on that input, and whether this happens is, on the inputs satisfying the promise, a function of the input `x` of Alice and of `h`, so that Alice knows that the protocol has ended and outputs a function of `(x, h)`. The model M3 of [HK17] (the One-Way Broadcast Model: a message of a Bob is received by Alice only) is treated as follows: a protocol of M3 in which the end is determined by the record that Alice sees and in which, on the inputs satisfying the promise, exactly one party sends one bit at every step, is a protocol of M2 in the sense of (R1) in which the Bobs ignore the messages of the other Bobs.

Readings that are not covered. (a) Protocols in which a party may announce itself by a message of length zero when the names of the speakers are visible; the requirement (R1-ii) excludes them, and the proof uses it (Remark 4.1). (b) Protocols in which a Bob stays silent depending on his own input and this silence ends the protocol. (c) Synchronous protocols, in which silence at a given time carries information; these are excluded in [HK17] as well.

### 1.2 The partial function INBA and the conjecture of [HK17]

Let `n ≥ 1`, `X = {0,1}^n` (the set of names; there are `N = 2^n` of them) and `Y = {(u, v) ∈ X × X : u ≠ v}`. For a pair `p = (u, v)` we call `u` the left entry and `v` the right entry of `p`. [HK17, Definition 23] define, for `x = (u, v) ∈ {0,1}^n × {0,1}^n` and `y ∈ {0,1}^n`, the partial function `NBA(x, y)`, which is undefined if `y ∉ {u, v}` or `u = v`, equals 1 if `y = u` and 0 if `y = v` (the league problem of Orlitsky [Orl90, Orl91], for which `D(NBA) = log n + 1`, as quoted in [HK17]), and [HK17, Definition 24]

> For every x ∈ {0, 1}^n and y ∈ {0, 1}^n × {0, 1}^n, the Inverted-NBA function is defined to be INBA(x, y) ≜ NBA(y, x).

So in `INBA` Alice holds a name `x ∈ X`, Bob holds a pair `(u, v) ∈ Y`, the promise is `x ∈ {u, v}`, and the value is 1 if `x` is the left entry and 0 if `x` is the right entry. We write `dom = {(x, (u, v)) ∈ X × Y : x ∈ {u, v}}`. In `INBA^ℓ` Alice holds `x = (x_1, …, x_ℓ) ∈ X^ℓ`, `Bob_i` holds `y_i = (u_i, v_i) ∈ Y`, the promise is `x_i ∈ {u_i, v_i}` for every `i` (we write `dom^ℓ` for the set of these inputs), and at the end Alice has to know `INBA(x_i, y_i)` for every `i`. Pairs with `u = v` are outside the domain and are omitted from `Y`.

An upper bound is immediate: `Bob_i` broadcasts a position `j` in which `u_i` and `v_i` differ and the `j`-th bit of `u_i`; Alice compares with the `j`-th bit of `x_i`. Hence `D_2(INBA^ℓ) ≤ ℓ(⌈log₂ n⌉ + 1)`, with one message per Bob and no message from Alice. This protocol satisfies (A1).

[HK17, Example 25] consider protocols in which each Bob sends one message; from their Claim 21 and `D(NBA) = log n + 1` they obtain the lower bound `ℓ log n` for such protocols in M2. For the two-party model M1 (one Bob holding all of `y_1, …, y_ℓ`) they state, without proof and with a reference to the full version, that the protocol of [FKNN95] for the direct sum of `NBA` can be turned into a one-round protocol for `INBA^ℓ` of cost `O(ℓ + log ℓ · log n)`. They conclude the section with the following sentences.

> Proving that D^B_2(INBA^ℓ) = Ω(ℓ log n) would strengthen the gap presented in the example above. We conjecture that the INBA problem remains hard in M2 even in the unbounded-round setting. That is: D_2(INBA^ℓ) = Ω(ℓ log n).

Here `D^B_2` refers to protocols of M2 in which Alice is silent while the Bobs may send any number of messages. In the bound, `n` is the length of a name; in terms of the number `N = 2^n` of names it reads `Ω(ℓ log log N)`.

### 1.3 Results

Put

`c_1 = e/(e − 1) + 1/2 = 2.0819…` and `c_B = 1 + log₂ c_1 = 2.0579…`.

**Theorem 1.** Let `n ≥ 1` and `ℓ ≥ 1`. Consider a deterministic protocol for `INBA^ℓ` in the Broadcast Model M2, with names of `n` bits, in the sense of (R1), which is correct on all inputs satisfying the promise (at the end Alice knows `INBA(x_i, y_i)` for every `i`). Then there is an input satisfying the promise such that, on the leaf reached by this input, the number `a` of bits broadcast by Alice and the total number `b` of bits broadcast by `Bob_1, …, Bob_ℓ` satisfy

`a + 2.058 · b ≥ a + c_B · b ≥ ℓ · log₂((2 + n ln 2)/(2 + ln 2)) ≥ ℓ · (log₂ n − 1.96)`.

Consequently the worst-case cost `T` of the protocol satisfies

`T ≥ ℓ · log₂((2 + n ln 2)/(2 + ln 2)) / c_B ≥ ℓ · (log₂ n − 1.96)/2.06`.

The same holds under (R1′) and under (A1), which are special cases of (R1).

The inequality treats the two kinds of bits differently: a run with few bits of the Bobs must contain many bits of Alice. The bound on `T` follows from the displayed inequality by `c_B · (a + b) ≥ a + c_B · b`.

**Theorem 2 (variants).** (i) Arbitrary sets of pairs. Let `X` be a finite set of names and let `D ⊆ {(u, v) ∈ X × X : u ≠ v}` be a nonempty set of ordered pairs. In the problem `P_D`, Bob holds a pair `(u, v) ∈ D`, Alice holds a name `x` with the promise `x ∈ {u, v}`, and the value is 1 if `x = u` and 0 if `x = v`. Let `G_D` be the undirected graph on the names occurring in `D` in which two names are adjacent if they form a pair of `D` in one of the two orders, and let `χ_f(G_D)` be its fractional chromatic number. Then every deterministic protocol for `P_D^ℓ` in M2 in the sense of (R1), correct on all inputs satisfying the promise, has a leaf reached by an input satisfying the promise with

`a + c_B · b ≥ ℓ · log₂((2 + ln χ_f(G_D))/(2 + ln 2))`.

For the set of all ordered pairs of `N ≥ 2` names, `χ_f(G_D) = N`; Theorem 1 is the case `N = 2^n`.

(ii) The XOR. Under (R1), a deterministic protocol at the end of which Alice knows only `P_D(x_1, y_1) ⊕ ⋯ ⊕ P_D(x_ℓ, y_ℓ)` becomes, with the same tree and with only the output rule of Alice changed, a protocol for `P_D^ℓ`. Hence the minimum costs of the two tasks under (R1) coincide, and the bounds of Theorem 1 and of (i) hold, with the same constants, when the output is the XOR of the `ℓ` values.

(iii) The model M3. The bounds of Theorem 1 and of (i), (ii) hold for the protocols of the One-Way Broadcast Model M3 described in Section 1.1.

(iv) The reading (R2). For a deterministic protocol for `INBA^ℓ` in M2 in the sense of (R2), correct on all inputs satisfying the promise, there are an input satisfying the promise and a node on the run of this input such that the numbers `a` and `b` of bits broadcast by Alice and by the Bobs up to this node satisfy `2a + c_B · b ≥ ℓ · log₂((2 + n ln 2)/(2 + ln 2)) − 1`.

**Remark 1.2** (the range of parameters in which the bound is informative). Under (R1), every `Bob_i` broadcasts at least one bit on every input satisfying the promise (a short argument is given at the end of Section 3.9), so `T ≥ ℓ` by an elementary argument. The bound of Theorem 1 exceeds `ℓ` for `n ≥ 14` in its exact form and for `n ≥ 17` in the simplified form `ℓ · (log₂ n − 1.96)/2.06`. For `ℓ = 1` there are two parties (under (R1) the turns may still depend on the inputs); the cost of one copy of `INBA` is at most `⌈log₂ n⌉ + 1` (Section 1.2), and Theorem 1 gives less than this for one copy. The content of Theorem 1 is the growth `ℓ · log n`, with both parameters arbitrary and constants independent of both, for protocols in which Alice may broadcast, the number of rounds is not bounded, and the speaker may depend on the inputs.

**Theorem 3** (the reading (A1)). Under (A1), with the assumptions of Theorem 1, there is an input satisfying the promise such that on the leaf reached by this input `a + (1 + log₂ 240) · b ≥ ℓ · log₂ n`; consequently `T ≥ ℓ · log₂ n / (1 + log₂ 240) ≥ ℓ · log₂ n / 8.91`. The same holds for protocols of the model M3 that satisfy (A1) when viewed as protocols of M2.

The proof is in Appendix A. As a bound on the worst-case cost `T`, the exact bound of Theorem 1, `ℓ · log₂((2 + n ln 2)/(2 + ln 2))/c_B`, is larger for every `n ≥ 2`. As inequalities between `a` and `b`, neither of the two statements contains the other: the right-hand side of Theorem 1 is smaller by about `1.96 · ℓ`, so on runs with few bits of the Bobs the inequality of Theorem 3 can be the stronger one (for `n = 20` the right-hand sides are `4.32 · ℓ` in Theorem 3 and `2.56 · ℓ` in the exact form of Theorem 1). Theorem 3 is stated under (A1) only. Its proof (a polytope cut out by a logarithmic price, and a layer-cake inequality with the constant 240) is independent of the proof of Theorem 1.

**Proposition 4** (the cost of `ℓ` copies can be smaller than `ℓ` times the cost of one copy). Let `n = 3` (eight names). Under (A1), the minimum cost of one copy of `INBA` in M2 is 3, and there is a protocol for `INBA^3` of cost 8. So `D_2(INBA^3) ≤ 8 < 9 = 3 · D_2(INBA)`, where both minima are taken over protocols satisfying (A1).

The protocol and the proof are in Remark 4.5.

### 1.4 Relation to known results

- The conjecture of [HK17]. Under the reading (R1) of the model, the lower bound stated as a conjecture in [HK17] holds with explicit constants: `D_2(INBA^ℓ) ≥ ℓ · (log₂ n − 1.96)/2.06` for all `ℓ, n ≥ 1`, where `D_2` is taken over protocols in the sense of (R1). Together with the upper bound of Section 1.2, under (R1) the cost lies between `ℓ · (log₂ n − 1.96)/2.06` and `ℓ(⌈log₂ n⌉ + 1)`. This is a statement under an explicit reading, not an unqualified statement about the conjecture: whether (R1) covers the conjecture as intended in [HK17] depends on the reading of their conventions (Section 1.1; the readings (a), (b), (c) listed there are not covered). In our literature search (including the works citing [HK17] that we could identify) we did not find a proof or a refutation of the conjecture; we have not consulted the full version of [HK17].
- What [HK17] show. The lower bound `ℓ log n` of [HK17, Example 25] is for protocols in which each Bob sends one message (it is derived from Claim 21, which is a statement about such protocols; the superscript `B` in the formula of Example 25 should presumably be read as `1`, as the sentence quoted in Section 1.2 indicates). For protocols of M2 in which Alice is silent and the Bobs send any number of messages, an elementary adversary argument gives, under (A1), `D^B_2(INBA^ℓ) = ℓ · D^1(INBA) ≥ ℓ · ⌈log₂ n⌉` ([XOR, Proposition 5.8 and Remark 5.9]). Theorems 1 and 3 concern protocols in which Alice broadcasts as well; there a bit of Alice may depend on all coordinates at once, and the set of inputs of Alice consistent with a transcript is not a product over the coordinates.
- The two proofs. Both proofs follow a potential that is a maximum of multilinear sums over a product of convex sets along one path of the protocol tree, with the same treatment of a bit of Alice and the same purity argument at the leaves. In the proof of Theorem 3 (Appendix A) the set attached to `B` is cut out by the inequalities `w(S) ≤ max(1, log₂ χ_f(B[S]))`, and a bit of a Bob is handled by a layer-cake inequality with the constant 240 (Lemma A.5). In the proof of Theorem 1 the set is the convex hull of the generators `(2 + ln(1/σ_B(P))) · P`. With these sets the step at which a speaker depending on the inputs is revealed loses nothing (Lemma 3.5), and a bit of a Bob is handled by a short comparison with a weak-type quantity (Lemmas 3.7 to 3.9).
- The two-party model M1. In M1 the cost of `INBA^ℓ` is `O(ℓ + log ℓ · log n)` according to [HK17, Example 25] (stated there without proof for one-round protocols; the underlying protocol for the direct sum of `NBA` is from [FKNN95]). We have not re-derived this bound. Granting it, Theorem 1 gives, under (R1), a gap between M1 and M2 for deterministic protocols with an unbounded number of rounds for this partial function: `O(ℓ + log ℓ · log n)` against `Ω(ℓ log n)`. In particular a lower bound for `INBA^ℓ` in M2 of order `ℓ log n` cannot be inherited from lower bounds that hold for all two-party protocols (rank, fooling sets, covers by rectangles). The proof of Theorem 1 uses that each bit of a Bob depends on one coordinate; Remark 4.3 says where it stops in M1.
- The related note [XOR]. Theorem 2 of [XOR] is a lower bound in the same model for the XOR of `k` copies of a total Boolean function, proved by following a potential function along one path of the protocol tree. The proofs here have the same overall structure. [XOR, Theorem 2] is stated for total functions and does not apply to `INBA`.
- Tools. The fractional chromatic number, its linear programming dual, and its behaviour under unions of edge sets are standard (see, for instance, [SU97]); proofs of the properties used are included in Section 2 and Appendix A. Support functions of convex sets and the separation theorem are used as in [XOR].

## 2. Tools

### 2.1 The fractional chromatic number

Let `G` be a finite simple graph with vertex set `W`. A set `I ⊆ W` is independent if no two of its vertices are adjacent. A fractional colouring of `G` is an assignment of weights `λ_I ≥ 0` to the independent sets `I` of `G` such that `∑_{I ∋ x} λ_I ≥ 1` for every `x ∈ W`; its weight is `∑_I λ_I`. The fractional chromatic number `χ_f(G)` is the minimum weight of a fractional colouring. For `S ⊆ W`, `G[S]` is the induced subgraph. The following facts are immediate from the definition.

- (F1) If `W ≠ ∅` then `1 ≤ χ_f(G) ≤ |W|`. If `S ⊆ T ⊆ W` then `χ_f(G[S]) ≤ χ_f(G[T])`.
- (F2) For the complete graph `K_s` on `s ≥ 1` vertices, `χ_f(K_s) = s` (the nonempty independent sets are the singletons). If `G` is bipartite and `W ≠ ∅` then `χ_f(G) ≤ 2`.
- (F3) If `W ≠ ∅` and `G⁺` is obtained from `G` by adding isolated vertices, then `χ_f(G⁺) = χ_f(G)`: add the new vertices to every independent set of a fractional colouring of `G`; its weight is at least 1, so the new vertices are covered.

For a probability distribution `P` on `W` (with `W ≠ ∅`) put

`σ_G(P) = max {P(I) : I ⊆ W independent in G}`.

Since singletons are independent, `1/|W| ≤ σ_G(P) ≤ 1`.

**Lemma 2.1.** (χ1) If `G` and `F` are graphs on the same vertex set `W ≠ ∅`, and `G ∪ F` is the graph on `W` whose edge set is the union of the two edge sets, then `χ_f(G ∪ F) ≤ χ_f(G) · χ_f(F)`.

(σ1) For every probability distribution `P` on `W` and every nonempty `L ⊆ W`: `P(L) ≤ χ_f(G[L]) · σ_G(P)`.

(σ2) For every nonempty `L ⊆ W` there is a probability distribution `P` on `W` with `P(L) = 1` and `σ_G(P) ≤ 1/χ_f(G[L])`.

Proof. (χ1) Let `(λ_I)` and `(μ_J)` be fractional colourings of `G` and `F` of minimum weight. For independent sets `I` of `G` and `J` of `F`, the set `I ∩ J` is independent in `G ∪ F`; give it the weight `λ_I μ_J` (adding up the weights if the same set arises several times). A vertex `x` is covered with weight `(∑_{I ∋ x} λ_I)(∑_{J ∋ x} μ_J) ≥ 1`, and the total weight is `χ_f(G) · χ_f(F)`.

(σ1) Let `(λ_I)` be a fractional colouring of `G[L]` of minimum weight. Its sets are independent in `G`. Hence `P(L) ≤ ∑_I λ_I P(I) ≤ χ_f(G[L]) · σ_G(P)`.

(σ2) By linear programming duality, `χ_f(G[L])` is the maximum of `∑_{x ∈ L} q_x` over `q ≥ 0` on `L` with `q(I) ≤ 1` for every independent set `I` of `G[L]`. Let `q` attain the maximum and put `P = q/χ_f(G[L])` on `L` and `P = 0` outside `L`. If `I` is independent in `G`, then `I ∩ L` is independent in `G[L]`, and `P(I) = P(I ∩ L) ≤ 1/χ_f(G[L])`. ∎

### 2.2 The function φ

Put `φ(t) = 2 + ln t` for `t ≥ 1`, and `h(t) = t/φ(t)`.

**Lemma 2.2.** (φ1) `φ` is increasing and `t ↦ φ(t)/t` is decreasing on `[1, ∞)`.

(φ2) `h` is increasing and concave on `[1, ∞)`.

(φ3) On the cone `Γ = {(p, s) ∈ ℝ² : 0 < s ≤ p}` put `ψ(p, s) = p/φ(p/s) = s · h(p/s)`. Then `ψ` is increasing in each of the two variables, and `ψ(p, s) + ψ(p′, s′) ≤ ψ(p + p′, s + s′)` for `(p, s), (p′, s′) ∈ Γ`.

(φ4) For `κ ≥ 1` and `0 < π ≤ 1`: `φ(κ) · π ≤ φ(max(1, κπ))`.

Proof. (φ1) `(φ(t)/t)′ = −(1 + ln t)/t² < 0`. (φ2) `h′(t) = (1 + ln t)/(2 + ln t)² > 0` and `h″(t) = −ln t/(t (2 + ln t)³) ≤ 0`. (φ3) With `t = p/s ≥ 1`: `∂ψ/∂p = h′(t) > 0` and `∂ψ/∂s = h(t) − t h′(t) = t/(2 + ln t)² > 0`. By the concavity of `h`,

`ψ(p, s) + ψ(p′, s′) = (s + s′) · [ (s/(s + s′)) · h(p/s) + (s′/(s + s′)) · h(p′/s′) ] ≤ (s + s′) · h((p + p′)/(s + s′)) = ψ(p + p′, s + s′)`.

(φ4) If `κπ ≥ 1`, then `φ(κ) π = (φ(κ)/κ) · κπ ≤ (φ(κπ)/κπ) · κπ` by (φ1). If `κπ < 1`, then `φ(κ) π < φ(κ)/κ ≤ φ(1)` by (φ1). ∎

The constant 2 in `φ` is the smallest constant `c` for which `t/(c + ln t)` is concave on all of `[1, ∞)`; see Remark 4.4.

## 3. Proof of Theorem 1

### 3.1 Transcripts, boxes, live inputs

Fix a protocol as in Theorem 1. The functions `g_p` and `f_p` may be taken to be defined for all inputs of the party `p` (extend them arbitrarily; this does not change the protocol on inputs satisfying the promise). For a transcript `h`, the box of `h` is the set of all inputs in the full product `X^ℓ × Y^ℓ`, satisfying the promise or not, such that at every step of `h` the party recorded as the speaker has `g = 1` and broadcasts the recorded bit, and every other party has `g = 0`. Each of these conditions concerns the input of one party, so the box is a product

`A × B_1 × ⋯ × B_ℓ`, with `A ⊆ X^ℓ` and `B_i ⊆ Y`.

The set `A` is an arbitrary subset of `X^ℓ`; it need not be a product. For a transcript `h` none of whose proper prefixes is terminal, by induction on the length of `h` and by (R1-i), the set of inputs satisfying the promise whose run passes through `h` is the intersection of the box of `h` with `dom^ℓ`. (This applies to the nodes and to the children of nodes that are not leaves, which are the only transcripts used below.) The nodes of the protocol are the transcripts reached by an input satisfying the promise; they form a finite tree, the root is the empty transcript with box `X^ℓ × Y × ⋯ × Y`, and the leaves are the terminal transcripts.

Notation for a box `A × B_1 × ⋯ × B_ℓ`. For `B ⊆ Y` and a name `u`, `B(u)` is the set of pairs of `B` that contain `u`, and `V(B)` is the set of names that occur in some pair of `B`. An element `x ∈ A` is live if `x_i ∈ V(B_i)` for every `i`. `A^live` is the set of live elements of `A`, and `S_i = {x_i : x ∈ A^live}`. For a live `x` put `Y(x) = B_1(x_1) × ⋯ × B_ℓ(x_ℓ)`; it is nonempty, and the inputs in the box that satisfy the promise and in which Alice holds `x` are exactly the inputs `(x, y)` with `y ∈ Y(x)`. In particular a box contains an input satisfying the promise if and only if `A^live ≠ ∅`.

### 3.2 The structure of one step

**Lemma 3.1.** Let `h` be a node that is not a leaf, with box `A × B_1 × ⋯ × B_ℓ`, and write `g_p` for the turn indicators at `h`.

- (a) For every live `x`, the speaker at `h` on the input `(x, y)` does not depend on `y ∈ Y(x)`. Call it `s(x)`; it is Alice or one of the indices `1, …, ℓ`.
- (b) For every `j` there is a set `C_j ⊆ S_j` such that, for live `x`, `s(x) = j` if and only if `x_j ∈ C_j`. Every pair of `B_j` that contains a name of `C_j` has `g_j = 1`, and every pair of `B_j` that contains a name of `D_j = S_j ∖ C_j` has `g_j = 0`.
- (c) No pair of `B_j` consists of a name of `C_j` and a name of `D_j`.
- (d) The sets `A_j = {x ∈ A^live : x_j ∈ C_j}` (`j = 1, …, ℓ`) are pairwise disjoint; `A_A = A^live ∖ ⋃_j A_j` is the set of live `x` with `s(x) = ` Alice. If `x ∈ A_j` then `x_i ∈ D_i` for all `i ≠ j`; if `x ∈ A_A` then `x_i ∈ D_i` for all `i`.
- (e) Children. Put `B_i^{(A)} = B_i ∩ {g_i = 0}` for all `i`, and, for a fixed `j`, `B_j^{(j)} = B_j ∩ {g_j = 1}` and `B_i^{(j)} = B_i ∩ {g_i = 0}` for `i ≠ j`. The live part of `A ∩ {g_A = 1}` with respect to `(B_i^{(A)})_i` is `A_A`, and the live part of `A ∩ {g_A = 0}` with respect to `(B_i^{(j)})_i` is `A_j`. Moreover `B_i^{(A)}(u) = B_i(u)` for `u ∈ D_i`, `B_j^{(j)}(u) = B_j(u)` for `u ∈ C_j`, and `B_i^{(j)}(u) = B_i(u)` for `u ∈ D_i`, `i ≠ j`.

Proof. (a) If `g_A(x) = 1`, Alice speaks on `(x, y)` for every `y ∈ Y(x)`, by (R1-i). Let `g_A(x) = 0`, and suppose that for `y, y′ ∈ Y(x)` the speakers are `Bob_i` and `Bob_j` with `i ≠ j`; then `g_i(y_i) = 1` and `g_j(y′_j) = 1`. Let `y″ ∈ Y(x)` have the `i`-th entry `y_i`, the `j`-th entry `y′_j`, and arbitrary other entries. The input `(x, y″)` satisfies the promise and lies in the box, and two parties speak on it, contradicting (R1-i).

(b) Let `u ∈ S_j`, and let `x` be live with `x_j = u`. If `s(x) = j`, then `Bob_j` speaks on `(x, y)` for every `y ∈ Y(x)`, and the `j`-th entry of `y` ranges over `B_j(u)`; so `g_j = 1` on `B_j(u)`. If `s(x) ≠ j`, then `Bob_j` does not speak on any of these inputs, so `g_j = 0` on `B_j(u)`. As `B_j(u) ≠ ∅`, which of the two cases occurs depends only on `u`. Let `C_j` be the set of the names `u ∈ S_j` of the former kind.

(c) A pair of `B_j` consisting of `u ∈ C_j` and `v ∈ D_j` would have `g_j = 1` and `g_j = 0` by (b).

(d) `s(x)` takes one value. If `x ∈ A_j` and `i ≠ j`, then `s(x) ≠ i`, so `x_i ∉ C_i`; similarly for `x ∈ A_A`.

(e) Let `x ∈ A` with `g_A(x) = 1` be live with respect to `(B_i^{(A)})_i`. Then `x` is live with respect to `(B_i)_i`, and `s(x) = ` Alice, so `x ∈ A_A`. Conversely, if `x ∈ A_A` then `g_A(x) = 1`, `x_i ∈ D_i` for all `i` by (d), and `B_i^{(A)}(x_i) = B_i(x_i) ≠ ∅` by (b). Let `x ∈ A` with `g_A(x) = 0` be live with respect to `(B_i^{(j)})_i`. Then `x` is live with respect to `(B_i)_i`, and some pair of `B_j` containing `x_j` has `g_j = 1`, so `Bob_j` speaks on some input `(x, y)` with `y ∈ Y(x)`, and `s(x) = j`. Conversely, if `x ∈ A_j` then `g_A(x) = 0`, `x_j ∈ C_j`, `x_i ∈ D_i` for `i ≠ j`, and the sets `B_i^{(j)}(x_i)` equal `B_i(x_i) ≠ ∅` by (b). The last sentence of (e) is contained in (b). ∎

The step from `h` to its children thus has two parts. In the turn part, the live inputs of Alice are divided into the sets `A_A, A_1, …, A_ℓ` according to the speaker, and the factors are restricted to `B^{(A)}` or `B^{(j)}`. In the bit part, either `A_A` is split into `A_A ∩ {f_A = 0}` and `A_A ∩ {f_A = 1}`, or `B_j^{(j)}` is split into `B_j^{(j)} ∩ {f_j = 0}` and `B_j^{(j)} ∩ {f_j = 1}`. Under (A1) the turn part is trivial (one of the sets is `A^live`).

### 3.3 The convex body and the potential

Let `B ⊆ Y`. A set `I ⊆ V(B)` is independent in `B` if no pair of `B` has both entries in `I`. For `L ⊆ V(B)` let `B[L]` be the simple undirected graph on the vertex set `L` in which `u` and `v` are adjacent if `(u, v) ∈ B` or `(v, u) ∈ B`. For a probability distribution `P` on `V(B)` (when `B ≠ ∅`) we write `σ_B(P)` for `σ_{B[V(B)]}(P)`, the largest mass of a set independent in `B`. Vectors `w ∈ ℝ^X` are written with entries `w(u)`, and `w(S) = ∑_{u ∈ S} w(u)`; a distribution on `V(B)` is regarded as a vector in `ℝ^X` vanishing outside `V(B)`; `1_S` is the indicator vector of `S`, and `w · 1_S` in the lemmas below denotes the entrywise product (the restriction of `w` to `S`).

Generators. `γ_B(P) = φ(1/σ_B(P)) · P`.

Convex body. `K¹(B)` is the convex hull of `0` and of the generators `γ_B(P)`, `P` a probability distribution on `V(B)`; that is, the set of all `∑_s λ_s γ_B(P_s)` with `λ_s ≥ 0` and `∑_s λ_s ≤ 1`. For `B = ∅`, `K¹(B) = {0}`.

The map `P ↦ γ_B(P)` is continuous on the simplex (`σ_B` is a maximum of linear functions and is at least `1/|V(B)|`), so the set of generators is compact, and `K¹(B)` is compact and convex. Every `w ∈ K¹(B)` is nonnegative and vanishes outside `V(B)`.

Support function. For `z ∈ ℝ^X`, `z ≥ 0`: `N¹_B(z) = max {w · z : w ∈ K¹(B)} = max_P φ(1/σ_B(P)) · ⟨P, z⟩` for `B ≠ ∅`, and `N¹_∅(z) = 0`.

Potential. For `A ⊆ X^ℓ` and `B_1, …, B_ℓ ⊆ Y`,

`Φ¹(A; B_1, …, B_ℓ) = max { ∑_{x ∈ A} ∏_{i=1}^{ℓ} w_i(x_i) : w_i ∈ K¹(B_i) for i = 1, …, ℓ }`.

Since the `w_i` vanish outside `V(B_i)`, only the live elements of `A` contribute: `Φ¹(A; B) = Φ¹(A^live; B)`, and `Φ¹(A; B) > 0` implies `A^live ≠ ∅`. For a node `v` with box `A × B_1 × ⋯ × B_ℓ` we write `Φ¹(v) = Φ¹(A; B_1, …, B_ℓ)`. If `Φ¹(v) > 0`, the box of `v` contains an input satisfying the promise.

### 3.4 The root

**Lemma 3.2.** `Φ¹(X^ℓ; Y, …, Y) ≥ (2 + n ln 2)^ℓ`.

Proof. `V(Y) = X`, and the graph `Y[X]` is complete, so the nonempty independent sets are the singletons. For the uniform distribution `U` on `X`, `σ_Y(U) = 2^{−n}` and `γ_Y(U) = (2 + n ln 2) · U`, of total mass `2 + n ln 2`. With `w_i = γ_Y(U)` for all `i`, `∑_{x ∈ X^ℓ} ∏_i w_i(x_i) = (2 + n ln 2)^ℓ`. ∎

### 3.5 Restriction

**Lemma 3.3.** Let `B′ ⊆ B ⊆ Y` and `S′ ⊆ X` be such that `B′(u) = B(u) ≠ ∅` for every `u ∈ S′`. If `w ∈ K¹(B)` then `w · 1_{S′} ∈ K¹(B′)`.

Proof. It suffices to treat a generator `γ_B(P)`. Let `κ = 1/σ_B(P)` and `π = P(S′)`. If `π = 0` the restriction is 0. Otherwise let `Q = P · 1_{S′}/π`, a probability distribution on `S′ ⊆ V(B′)`. A pair with both entries in `S′` belongs to `B` if and only if it belongs to `B′`; so if `I` is independent in `B′`, then `I ∩ S′` is independent in `B`, and `Q(I) = P(I ∩ S′)/π ≤ σ_B(P)/π`. Hence `1/σ_{B′}(Q) ≥ max(1, κπ)`, and

`γ_B(P) · 1_{S′} = φ(κ) π · Q = θ · γ_{B′}(Q)` with `θ = φ(κ) π / φ(1/σ_{B′}(Q)) ≤ φ(κ) π / φ(max(1, κπ)) ≤ 1`

by (φ1) and (φ4). So the restriction of a generator of `K¹(B)` is a multiple, with a factor in `[0, 1]`, of a generator of `K¹(B′)`; convex combinations with 0 are preserved. ∎

### 3.6 Separated sets, and the turn part of a step

Let `B ⊆ Y`, `B ≠ ∅`, and fix a representation `w = ∑_s λ_s γ_B(P_s)` of a vector `w ∈ K¹(B)` (`λ_s ≥ 0`, `∑_s λ_s ≤ 1`), with `κ_s = 1/σ_B(P_s)`. For `T ⊆ V(B)` put `π_s(T) = P_s(T)` and `α_s(T) = max {P_s(I) : I ⊆ T independent in B}`, and

`ρ(T) = ∑_s λ_s · φ(κ_s) · π_s(T) / φ(π_s(T)/α_s(T))`,

where the terms with `π_s(T) = 0` are 0. If `π_s(T) > 0` then `0 < α_s(T) ≤ π_s(T)` (a single name of positive mass is independent), so the terms are defined.

**Lemma 3.4.** (1) If `ρ(T) > 0` then `w · 1_T / ρ(T) ∈ K¹(B)`; if `ρ(T) = 0` then `w · 1_T = 0`.

(2) If `C, D ⊆ V(B)` are disjoint and no pair of `B` consists of a name of `C` and a name of `D`, then `ρ(C) + ρ(D) ≤ 1`. In particular `ρ(T) ≤ 1` for every `T ⊆ V(B)`.

Proof. (1) For `s` with `π_s(T) > 0` let `Q_s = P_s · 1_T/π_s(T)`. If `I` is independent in `B`, so is `I ∩ T`, hence `σ_B(Q_s) = α_s(T)/π_s(T)` and `γ_B(Q_s) = φ(π_s(T)/α_s(T)) · Q_s`. Therefore

`γ_B(P_s) · 1_T = [φ(κ_s) π_s(T) / φ(π_s(T)/α_s(T))] · γ_B(Q_s)`,

and `w · 1_T` is a combination of the generators `γ_B(Q_s)` with nonnegative coefficients whose sum is `ρ(T)`.

(2) We show that for each `s` the two terms with index `s` add up to at most `λ_s`. Write `π = π_s(C)`, `π′ = π_s(D)`, `α = α_s(C)`, `α′ = α_s(D)`, `κ = κ_s`. The union of a set independent in `B` contained in `C` and one contained in `D` is independent in `B`, so `α + α′ ≤ σ_B(P_s) = 1/κ ≤ 1`; also `π + π′ ≤ 1`. In the notation of (φ3), the two terms are `λ_s φ(κ) ψ(π, α)` and `λ_s φ(κ) ψ(π′, α′)`. If `π > 0` and `π′ > 0`, then by (φ3)

`ψ(π, α) + ψ(π′, α′) ≤ ψ(π + π′, α + α′) ≤ ψ(1, α + α′) ≤ ψ(1, 1/κ) = 1/φ(κ)`,

where the argument is increased to 1 in the former variable and then to `1/κ` in the latter; in this order the points stay in the cone `Γ`. If `π′ = 0` and `π > 0`, the term for `D` is 0 and `ψ(π, α) ≤ ψ(1, α) ≤ ψ(1, 1/κ)` in the same way; the case `π = 0` is symmetric. The last statement is the case `D = ∅`. ∎

**Lemma 3.5** (the turn part costs nothing). In the situation and notation of Lemma 3.1,

`Φ¹(A; B_1, …, B_ℓ) ≤ max ( Φ¹(A_A; B^{(A)}), max_j Φ¹(A_j; B^{(j)}) )`,

where `B^{(A)}` and `B^{(j)}` stand for the `ℓ`-tuples of Lemma 3.1 (e).

Proof. If `A^live = ∅` the left-hand side is 0; assume `A^live ≠ ∅`, so that all `S_i` and all `B_i` are nonempty. Let `w_i ∈ K¹(B_i)` attain the maximum on the left, fix representations of the `w_i`, and let `ρ_i` be the corresponding functions. Let `J = {j : C_j ≠ ∅}`; for `i ∉ J`, `D_i = S_i`. By Lemma 3.1 (d),

`Φ¹(A; B) = ∑_{x ∈ A_A} ∏_i (w_i · 1_{D_i})(x_i) + ∑_{j ∈ J} ∑_{x ∈ A_j} (w_j · 1_{C_j})(x_j) · ∏_{i ≠ j} (w_i · 1_{D_i})(x_i)`.

For `i ∈ J`, Lemma 3.4 (1) gives `w_i · 1_{D_i} = ρ_i(D_i) · w̃_i` with `w̃_i ∈ K¹(B_i)` vanishing outside `D_i` (if `ρ_i(D_i) = 0` take `w̃_i = 0`), and by Lemma 3.3, whose assumption holds by Lemma 3.1 (e), `w̃_i ∈ K¹(B_i ∩ {g_i = 0})`. In the same way `w_j · 1_{C_j} = ρ_j(C_j) · ŵ_j` with `ŵ_j ∈ K¹(B_j ∩ {g_j = 1})`. For `i ∉ J`, Lemma 3.3 gives directly `w̃_i := w_i · 1_{D_i} ∈ K¹(B_i ∩ {g_i = 0})`. Inserting these vectors, the sum over `A_A` is at most `∏_{i ∈ J} ρ_i(D_i) · Φ¹(A_A; B^{(A)})`, and the sum over `A_j` is at most `ρ_j(C_j) ∏_{i ∈ J, i ≠ j} ρ_i(D_i) · Φ¹(A_j; B^{(j)})`. So `Φ¹(A; B)` is at most the maximum on the right multiplied by

`∏_{i ∈ J} ρ_i(D_i) + ∑_{j ∈ J} ρ_j(C_j) ∏_{i ∈ J, i ≠ j} ρ_i(D_i) ≤ ∏_{i ∈ J} (ρ_i(D_i) + ρ_i(C_i)) ≤ 1`.

The middle inequality holds because the left-hand side consists of some of the terms of the expanded product, all of which are nonnegative; the last one is Lemma 3.4 (2), whose assumption holds for `C_i` and `D_i` by Lemma 3.1 (c). ∎

### 3.7 A bit of Alice

**Lemma 3.6.** If `A = A_0 ⊔ A_1` then `Φ¹(A; B_1, …, B_ℓ) ≤ Φ¹(A_0; B_1, …, B_ℓ) + Φ¹(A_1; B_1, …, B_ℓ)`.

Proof. For weights attaining the maximum for `A`, the sum over `A` is the sum over `A_0` plus the sum over `A_1`, and each of these is at most the corresponding maximum. ∎

### 3.8 A bit of a Bob

For `B ⊆ Y`, `z ∈ ℝ^X` with `z ≥ 0`, and `u > 0` let `L_u = L_u(z, B) = {x ∈ V(B) : z_x ≥ u}`, and put

`W_B(z) = sup {u · φ(χ_f(B[L_u])) : u > 0, L_u ≠ ∅}`,

with `W_B(z) = 0` if all `L_u` are empty. The supremum is over finitely many values, since `L_u` takes finitely many values and is constant on intervals closed on the right.

**Lemma 3.7.** For every `B ⊆ Y` and `z ≥ 0`: `W_B(z) ≤ N¹_B(z) ≤ c_1 · W_B(z)`, with `c_1 = e/(e − 1) + 1/2`.

Proof. If `B = ∅` or `z` vanishes on `V(B)`, all three quantities are 0. Assume otherwise.

Lower bound. Let `L_u ≠ ∅`. By (σ2) there is a distribution `P` on `V(B)` with `P(L_u) = 1` and `1/σ_B(P) ≥ χ_f(B[L_u])`. Then `⟨P, z⟩ ≥ u`, and `N¹_B(z) ≥ γ_B(P) · z ≥ u · φ(χ_f(B[L_u]))`.

Upper bound. Let `W = W_B(z) > 0` and `z_max = max {z_x : x ∈ V(B)} > 0`. Taking `u = z_max` in the definition of `W` gives `W ≥ 2 z_max`. For `0 < u ≤ z_max` the set `L_u` is nonempty and `u · φ(χ_f(B[L_u])) ≤ W`, that is, `χ_f(B[L_u]) ≤ exp(W/u − 2)`. Let `P` be a distribution on `V(B)`, `κ = 1/σ_B(P)` and `φ = φ(κ) ≥ 2`. We claim that for every `t > 0`

`⟨P, z⟩ ≤ t + (1/κ) · (W/2) · exp(W/t − 2)`.

If `t ≥ z_max` this holds because `⟨P, z⟩ ≤ z_max`. Let `t < z_max`. For `x ∈ V(B)`, `z_x ≤ t + ∫_t^{z_max} 1_{L_u}(x) du`, so `⟨P, z⟩ ≤ t + ∫_t^{z_max} P(L_u) du`. By (σ1), `P(L_u) ≤ χ_f(B[L_u])/κ ≤ exp(W/u − 2)/κ ≤ exp(W/t − 2)/κ` for `t ≤ u ≤ z_max`, and the interval has length less than `z_max ≤ W/2`. This proves the claim. Now `φ − ln φ ≥ 2 − ln 2 > 0`; take `t = W/(φ − ln φ)`. Then `W/t − 2 = ln κ − ln φ`, so `exp(W/t − 2) = κ/φ`, and

`φ · ⟨P, z⟩ ≤ W · [ φ/(φ − ln φ) + 1/2 ] ≤ W · [ e/(e − 1) + 1/2 ]`,

because `(ln φ)/φ ≤ 1/e`. Taking the maximum over `P` gives `N¹_B(z) ≤ c_1 W`. ∎

**Lemma 3.8.** If `B = B⁰ ⊔ B¹` then `W_B(z) ≤ W_{B⁰}(z) + W_{B¹}(z)` for every `z ≥ 0`.

Proof. Let `u > 0` with `L = L_u(z, B) ≠ ∅`. For `c ∈ {0, 1}`, `L_u(z, B^c) = L ∩ V(B^c)`; let `G^c` be the graph on the vertex set `L` whose edges are the edges of `B^c[L ∩ V(B^c)]`. Then `B[L] = G⁰ ∪ G¹`, and `χ_f(B[L]) ≤ χ_f(G⁰) · χ_f(G¹)` by (χ1). If `L ∩ V(B^c) ≠ ∅`, then `G^c` is `B^c[L ∩ V(B^c)]` with isolated vertices added, and `χ_f(G^c) = χ^c := χ_f(B^c[L ∩ V(B^c)])` by (F3); if `L ∩ V(B^c) = ∅`, then `G^c` has no edges and `χ_f(G^c) = 1`. The set `L` meets `V(B⁰)` or `V(B¹)`. If it meets both, then `φ(χ⁰ χ¹) = φ(χ⁰) + φ(χ¹) − 2`, and `u · φ(χ_f(B[L])) ≤ u · φ(χ⁰) + u · φ(χ¹) ≤ W_{B⁰}(z) + W_{B¹}(z)`. If it meets only `V(B⁰)`, then `u · φ(χ_f(B[L])) ≤ u · φ(χ⁰) ≤ W_{B⁰}(z)`; similarly for `B¹`. ∎

**Lemma 3.9.** If `B_j = B⁰ ⊔ B¹` for some `j`, then

`Φ¹(A; B_1, …, B_j, …, B_ℓ) ≤ c_1 · (Φ¹(A; B_1, …, B⁰, …, B_ℓ) + Φ¹(A; B_1, …, B¹, …, B_ℓ))`.

Proof. By Lemmas 3.7 and 3.8, for every `z ≥ 0`,

`N¹_B(z) ≤ c_1 W_B(z) ≤ c_1 (W_{B⁰}(z) + W_{B¹}(z)) ≤ c_1 (N¹_{B⁰}(z) + N¹_{B¹}(z))`,

where `B = B_j`. Let `E = c_1 · (K¹(B⁰) + K¹(B¹))` (Minkowski sum); it is compact and convex, and `max_{t ∈ E} t · z = c_1 (N¹_{B⁰}(z) + N¹_{B¹}(z))` for `z ≥ 0`. We claim that every `w ∈ K¹(B)` satisfies `w ≤ t` entrywise for some `t ∈ E`. Otherwise `w` does not belong to the closed convex set `E − ℝ^X_{≥ 0}`, and by the separation theorem there is `z ∈ ℝ^X` with `w · z` larger than the supremum of `t′ · z` over `t′ ∈ E − ℝ^X_{≥ 0}`. This supremum is finite only if `z ≥ 0`, and then it equals `max_{t ∈ E} t · z`; so `w · z > c_1 (N¹_{B⁰}(z) + N¹_{B¹}(z)) ≥ N¹_B(z) ≥ w · z`, a contradiction.

Let `w_1, …, w_ℓ` attain the maximum on the left, and let `w_j ≤ c_1 (v⁰ + v¹)` with `v^c ∈ K¹(B^c)`. The sum `∑_{x ∈ A} ∏_i w_i(x_i)` is linear in `w_j` with nonnegative coefficients, so it is at most `c_1` times the sum of the two expressions in which `w_j` is replaced by `v⁰` and by `v¹`; these are at most the two maxima on the right. ∎

### 3.9 Leaves

Let `B ⊆ Y`. A name `u ∈ V(B)` is pure in `B` if it is the left entry of every pair of `B` that contains it, or the right entry of every pair of `B` that contains it.

**Lemma 3.10.** Let `λ` be a leaf with box `A × B_1 × ⋯ × B_ℓ`. Then `Φ¹(λ) ≤ (2 + ln 2)^ℓ`.

Proof. If `A^live = ∅` then `Φ¹(λ) = 0`. Assume `A^live ≠ ∅`.

Purity. Let `u ∈ S_i`, and let `x ∈ A^live` with `x_i = u`. For every `r ≠ i` fix a pair `p_r ∈ B_r(x_r)`. For every pair `p ∈ B_i(u)`, the input consisting of `x`, of the pairs `p_r` (`r ≠ i`) and of `p` lies in the box of `λ` and satisfies the promise, so its run ends at `λ`. The `i`-th output of Alice at `λ` is a function of `x`, and it has to be 1 if `u` is the left entry of `p` and 0 if `u` is the right entry of `p`. So every name of `S_i` is pure in `B_i`.

Hence `S_i = S_i⁺ ⊔ S_i⁻`, where the names of `S_i⁺` occur in `B_i` only as left entries and those of `S_i⁻` only as right entries. Each of the two sets is independent in `B_i`: a pair of `B_i` with both entries in `S_i⁺` would contain one of them as its right entry.

The potential. Let `P` be a distribution on `V(B_i)` and `σ = σ_{B_i}(P)`. Then `P(S_i) ≤ min(1, 2σ)`, and `γ_{B_i}(P)(S_i) ≤ (2 − ln σ) · min(1, 2σ) ≤ 2 + ln 2`: for `σ ≥ 1/2` because `2 − ln σ ≤ 2 + ln 2`, and for `σ ≤ 1/2` because `2σ(2 − ln σ)` is increasing in `σ` (its derivative is `2(1 − ln σ) > 0`). So `w_i(S_i) ≤ 2 + ln 2` for every `w_i ∈ K¹(B_i)`, and

`∑_{x ∈ A} ∏_i w_i(x_i) = ∑_{x ∈ A^live} ∏_i w_i(x_i) ≤ ∑_{x ∈ S_1 × ⋯ × S_ℓ} ∏_i w_i(x_i) = ∏_i w_i(S_i) ≤ (2 + ln 2)^ℓ`. ∎

The restriction to live elements is needed: an element of `A` that is not live is not constrained by the promise.

Proof of the elementary bound of Remark 1.2. Let `i` be fixed. By induction along a path from the root, as long as `Bob_i` has not broadcast a bit, `B_i(x_i)` consists of all pairs of `Y` containing `x_i`, for every live `x` of the box: this holds at the root, and it is preserved by a step in which another party speaks, by the last sentence of Lemma 3.1 (e) (a live element of a child is live at the parent, and lies in `A_A` or in `A_j` according to the speaker). At a leaf reached by an input `(x, y)` satisfying the promise, `x` is live and `x_i` is pure in `B_i` by the proof of Lemma 3.10; so `B_i(x_i)` cannot contain both `(x_i, v)` and `(v, x_i)`, and `Bob_i` has broadcast a bit on the way. ∎

### 3.10 Conclusion of the proof

Start at the root `v_0`, where `Φ¹(v_0) ≥ (2 + n ln 2)^ℓ > 0` by Lemma 3.2. Let `v` be a node that is not a leaf, with `Φ¹(v) > 0`. By Lemma 3.5 one of the parts, `A_A` or some `A_j`, has potential at least `Φ¹(v)` with respect to the restricted factors.

- If it is `A_A`: by Lemma 3.6 there is a bit `β` with `Φ¹(A_A ∩ {f_A = β}; B^{(A)}) ≥ Φ¹(v)/2`. By Lemma 3.1 (e), this is the potential of the child of `v` in which Alice broadcasts `β`.
- If it is `A_j`: by Lemma 3.9, applied to the split of `B_j^{(j)}` by the bit `f_j`, there is a bit `β` such that the potential of `A_j` with respect to the factors `B_j^{(j)} ∩ {f_j = β}` and `B_i^{(j)}` (`i ≠ j`) is at least `Φ¹(v)/(2 c_1)`. By Lemma 3.1 (e), this is the potential of the child of `v` in which `Bob_j` broadcasts `β` (the live elements of that child lie in `A_j`).

In both cases the child has positive potential, so its box contains an input satisfying the promise, and the child is a node. Move to this child. The path obtained in this way ends at a leaf `λ`. If `a` and `b` are the numbers of bits of Alice and of the Bobs on this path, then by Lemma 3.10

`(2 + ln 2)^ℓ ≥ Φ¹(λ) ≥ (2 + n ln 2)^ℓ · 2^{−a} · (2 c_1)^{−b} > 0`,

and some input satisfying the promise reaches `λ`. Taking logarithms, `a + c_B · b ≥ ℓ · log₂((2 + n ln 2)/(2 + ln 2))` with `c_B = log₂(2 c_1) = 2.05795…`.

Arithmetic. `c_1 = 2.08197…`, so `c_B < 2.058 < 2.06`. For every `n ≥ 1`, `(2 + n ln 2)/(2 + ln 2) > n · ln 2/(2 + ln 2)`, and `log₂(ln 2/(2 + ln 2)) = −1.95805… > −1.96`; this gives the simplified right-hand side `ℓ · (log₂ n − 1.96)`. The bound on `T` follows from `c_B · T ≥ c_B · (a + b) ≥ a + c_B · b` (if the right-hand side is negative there is nothing to show). The thresholds of Remark 1.2: `log₂((2 + n ln 2)/(2 + ln 2))/c_B` is `0.9872` for `n = 13` and `1.0300` for `n = 14`; `(log₂ n − 1.96)/2.06` is `0.9903` for `n = 16` and `1.0327` for `n = 17`. This proves Theorem 1. ∎

### 3.11 Proof of Theorem 2

(i) In Sections 3.1 to 3.10 the set `Y` of all pairs is used only at the root (Lemma 3.2); Lemma 3.1 and Lemmas 3.3 to 3.10 hold for arbitrary sets of pairs. Let `D ≠ ∅` and `χ = χ_f(G_D)`; then `V(D)` has at least two names and `χ ≥ 2`. By (σ2), applied with `L = V(D)`, and (σ1) there is a distribution `P_0` on `V(D)` with `σ_D(P_0) = 1/χ`. With `w_i = γ_D(P_0)` for all `i`, the potential at the root is at least `(2 + ln χ)^ℓ`. The rest of the proof is unchanged. The assumption `D ≠ ∅` is needed: for `D = ∅` no input satisfies the promise and the right-hand side is not defined. (If all pairs of `D` are directed from one set of names to a disjoint set of names, then `χ_f(G_D) = 2`, the right-hand side is 0, and the cost is 0.)

(ii) Only Lemma 3.10 uses the output. Suppose that at a leaf `λ` the output of Alice, a function of `x` and `λ`, equals the XOR of the `ℓ` values on all inputs of the box that satisfy the promise. In the purity argument, fix the live `x` with `x_i = u` and the pairs `p_r ∈ B_r(x_r)` for `r ≠ i`. For every `p ∈ B_i(u)`, the value `P_D(u, p)` is the XOR of the output at `(x, λ)` and of the values in the coordinates `r ≠ i`, which are fixed; so it does not depend on `p`, and `u` is pure in `B_i`. Hence Lemma 3.10 holds, and with it the bounds. Moreover, at every leaf Alice can read each of the `ℓ` values from `x` and `λ`: the box of `λ` is determined by the protocol and `λ`, and the `i`-th value is the side on which `x_i` occurs in the pairs of `B_i(x_i)`. So the same tree, with only the output rule changed, is a protocol for `P_D^ℓ`; conversely a protocol for `P_D^ℓ` computes the XOR.

(iii) The protocols of M3 described in Section 1.1 are protocols of M2 in the sense of (R1), of the same cost.

(iv) In (R2), the argument of Lemma 3.1 (a) shows that for a live `x` at a transcript `h` one of three cases holds for all `y ∈ Y(x)` simultaneously: Alice speaks, a fixed `Bob_j` speaks, or nobody speaks and the protocol has ended. Lemma 3.1 (b) to (e) hold with the same proofs; let `A_end` be the set of live `x` of the third kind. Its elements have `x_i ∈ D_i` for all `i`, and the purity argument of Lemma 3.10 applies to them (the output is a function of `(x, h)`, and all `y ∈ Y(x)` end at `h`), so the sum over `A_end` of `∏_i w_i(x_i)` is at most `(2 + ln 2)^ℓ` for all `w_i ∈ K¹(B_i^{(A)})`. In the proof of Lemma 3.5 the set `A_end` is treated together with `A_A`, and one obtains

`Φ¹(v) ≤ max ( (2 + ln 2)^ℓ + Φ¹(A_A; B^{(A)}), max_j Φ¹(A_j; B^{(j)}) )`.

As long as `Φ¹(v) ≥ 2 (2 + ln 2)^ℓ`, the node has a child with potential at least `Φ¹(v)/4` reached by a bit of Alice (if the maximum is attained by the former expression, `Φ¹(A_A; B^{(A)}) ≥ Φ¹(v)/2`) or a child with potential at least `Φ¹(v)/(2 c_1)` reached by a bit of a Bob. Follow such children from the root and stop at the earliest node `v` with `Φ¹(v) < 2 (2 + ln 2)^ℓ`. If the root is such a node, the right-hand side of (iv) is negative. Otherwise `(2 + n ln 2)^ℓ ≤ 4^a (2 c_1)^b · 2 (2 + ln 2)^ℓ` for the numbers `a` and `b` of bits up to `v`, and `Φ¹(v) > 0`, so an input satisfying the promise reaches `v`. The node `v` need not be a leaf; the inequality concerns the bits broadcast on the run of that input up to `v`. ∎

## 4. Remarks

**Remark 4.1** (the requirements in (R1)). (i) One bit per step. Suppose that the names of the speakers are visible and that a party could take a turn with a message of length zero. By Lemma 3.1, a turn divides the live inputs of Alice into the parts `A_A, A_1, …, A_ℓ`, and all parties learn which part contains `x`. With messages of length zero such divisions could be repeated at no cost; the count of bits in Section 3.10, in which the turn part of a step is paid for by the bit that follows it, would not be available. The convention of [HK17] that messages are drawn from a prefix code suggests that every message has at least one bit. (ii) The end is determined by the transcript. If the end may depend on the input of Alice, Theorem 2 (iv) gives a bound of the same order. A reading in which a Bob stays silent depending on his own input, and the protocol ends when nobody speaks, is not covered by Theorem 1 or by Theorem 2 (iv). (iii) Synchronous protocols are not covered.

**Remark 4.2** (what the choice of the speaker can convey). By Lemma 3.1, on the inputs satisfying the promise the speaker at a transcript is a function of the input `x` of Alice alone. The event that `Bob_j` is the speaker is known to Alice (from `x_j`) and to `Bob_j` (from his pair); what the other Bobs learn concerns `x`. If `A^live` is a product over the coordinates, at most one of the sets `C_j` is nonempty (two nonempty sets `C_i`, `C_j` with `i ≠ j` would give a live `x` with `x_i ∈ C_i` and `x_j ∈ C_j`, contradicting Lemma 3.1 (d)), so the choice is between Alice and one Bob. More precisely, two sets `C_i` and `C_j` with `i ≠ j` can be nonempty only if `A^live` is not a product and the graphs `B_i[S_i]` and `B_j[S_j]` are disconnected: a live `x` with `x_i ∈ C_i` has `x_j ∈ D_j`, so `C_j` and `D_j` are both nonempty, and no pair of `B_j` joins them (Lemma 3.1 (c)). At the root `A^live` is a product and these graphs are complete. A product is turned into a set that is not a product only by a bit of Alice, and, as in the argument at the end of Section 3.9, the graph `B_j[S_j]` stays complete as long as `Bob_j` has not broadcast a bit. So such a step requires earlier bits of Alice, of `Bob_i` and of `Bob_j`. Lemma 3.5 does not depend on the number of nonempty sets `C_j`.

**Remark 4.3** (models in which the argument stops). (i) The two-party model M1. There one Bob holds all of `y_1, …, y_ℓ`, a bit of Bob may depend on all pairs, and the set of his inputs consistent with a transcript is an arbitrary subset of `Y^ℓ`. Lemma 3.9 (linearity in one factor) and Lemma 3.10 (purity of the projections at a leaf, obtained by exchanging the pairs in the other coordinates) both use the product structure and have no counterpart. This is as it must be, since according to [HK17] (stated there without proof) the cost of `INBA^ℓ` in M1 is `O(ℓ + log ℓ · log n)`. (ii) The problem with the roles exchanged. For `NBA^ℓ` in M2 (Alice holds `ℓ` pairs, `Bob_i` holds a name), [HK17] note that the protocol of [FKNN95], of cost `O(ℓ + log n · log ℓ)`, can be run in M2. The analogue of the argument of Appendix A gives nothing there, and it stops at the root. With the roles exchanged, the sets of Alice are sets of pairs and the analogous price of a set of pairs is the logarithm of the fractional chromatic number of the graph it forms on the names of Bob. For every nonzero `r ∈ {0,1}^n` the set `E_r` of the pairs `(u, v)` with `⟨r, u⟩ ≠ ⟨r, v⟩` (inner product modulo 2) forms a bipartite graph (one bit `⟨r, y⟩` of Bob separates its two classes), so its price is 1. Every pair lies in `2^{n−1}` of the `2^n − 1` sets `E_r`, so every weight `w ≥ 0` on the pairs with `w(E_r) ≤ 1` for all `r` has total mass less than 2, and the value of the potential at the root is less than `2^ℓ`. (iii) Randomized protocols are not considered.

**Remark 4.4** (the constants; computations are not part of the proof). (i) The constant 2 in `φ`. For `φ_c(t) = c + ln t`, the function `t/φ_c(t)` has second derivative of the sign of `2 − c − ln t`; it is concave on `[1, ∞)` if and only if `c ≥ 2`. With `c = 1.5` in place of 2, the conclusion of Lemma 3.4 (2) fails: let `B` consist of two disjoint pairs, let `P` give mass `1/2` to one name of the one pair and `1/4` to each name of the other pair (so `σ_B(P) = 3/4`), let `C` consist of the name of mass `1/2` and `D` of the two names of the other pair; the two terms are `0.5959` and `0.4076`, with sum `1.0035`. (With the constant 2 they are `0.5719` and `0.4247`.) (ii) The constant `c_1` of Lemma 3.7. In the proof the integrand is bounded by its value at the left end of the interval, which is coarse; no attempt is made here to lower `c_1`. The constant 1 is not possible in the upper bound of Lemma 3.7: for the complete graph on ten names with `z_k = 1/φ(k)` on the `k`-th name, `W_B(z) = 1`, while the uniform distribution on the ten names gives `N¹_B(z) ≥ (φ(10)/10) · ∑_{k ≤ 10} 1/φ(k) = 1.2904…`. (iii) The constant 240 of Theorem 3 is the product `2 · 3 · 8 · 5` of the losses in the steps (Λ1), (Λ3), (Λ4), (Λ5) of Lemma A.5, and it is coarse. The proof of Theorem 1 does not use Lemma A.5.

**Remark 4.5** (Proposition 4: the protocol, and the cost of one copy). This remark is under (A1).

The protocol for `INBA^3` with `n = 3`. Divide the eight names into four classes `Q^0, Q^1, Q^2, Q^3` of two names each. For `x = (x_1, x_2, x_3)` there is an index `j` such that no `x_i` lies in `Q^j`, since three names meet at most three classes; that is, the four boxes `(X ∖ Q^j)^3`, each with sides of six names, cover `X^3`. Alice broadcasts such an index `j` (two bits). For each `j` fix distinct two-element subsets `U_x ⊆ {1, 2, 3, 4}` for the six names `x ∈ X ∖ Q^j` (there are six such subsets), and colour the pairs of `Y` with four colours as follows: a pair `(u, v)` with `u, v ∉ Q^j` receives a colour of `U_u ∖ U_v`; a pair with `u ∉ Q^j`, `v ∈ Q^j` a colour of `U_u`; a pair with `u ∈ Q^j`, `v ∉ Q^j` a colour outside `U_v`; the remaining pairs any colour. Then, for a name `x ∉ Q^j`, the pairs with left entry `x` have colours in `U_x` and the pairs with right entry `x` have colours outside `U_x`. After the message of Alice, `Bob_1`, `Bob_2`, `Bob_3` broadcast in this order the colours of their pairs in the colouring for `j` (two bits each), and Alice outputs, for each `i`, the value 1 if the colour of `Bob_i` lies in `U_{x_i}` and 0 otherwise. The order of the speakers and the lengths of the messages are fixed, so (A1) holds; the cost is `2 + 3 · 2 = 8` on every input.

The cost of one copy is 3. The upper bound is the protocol of Section 1.2 (`⌈log₂ 3⌉ + 1 = 3`). For the lower bound, consider a protocol for one copy satisfying (A1), of depth at most 2, on `N ≥ 2` names. At a leaf with box `A × B`, every name of `A` that occurs in a pair of `B` is pure in `B`; this condition concerns the names one at a time, so splitting `A` does not help to satisfy it. If the root belongs to Bob, the leaves give a colouring of `Y` with at most four colours in which every name is pure in every colour class. For a name `x` let `U_x` be the set of colours of the pairs with left entry `x`; the pairs with right entry `x` have colours outside `U_x`. For `x ≠ x′` the colour of `(x, x′)` lies in `U_x` and not in `U_{x′}`, so the sets `U_x` form an antichain of subsets of a set of four colours, and `N ≤ 6` by the theorem of Sperner. If the root belongs to Alice, each of its children that is a node has a box `A_β × Y` with `A_β ≠ ∅`. Such a box is not the box of a leaf (no name is pure in `Y`), and it remains so after a further bit of Alice; so Bob broadcasts one bit there, and the two children are leaves. The same argument with two colours, in which the sets `U_x` (`x ∈ A_β`) are neither empty nor the whole set of colours, gives `|A_β| ≤ 2`, hence `N ≤ 4`. So for `N = 8` the cost is at least 3.

Consequently the equality `D_2(INBA^ℓ) = ℓ · D_2(INBA)` does not hold in general under (A1). In the protocols of this type that were examined, the saving is less than one bit per copy. Theorems 1 and 3 are not affected: for `n = 3` and `ℓ = 3` the bound of Theorem 1 on `T` is below 1.

**Remark 4.6** (small parameters; computations, not part of the proof). For small numbers of names the bound of Theorem 1 is below the elementary bound `ℓ` (Remark 1.2), so it cannot be compared with exact values; such comparisons have no power as a test of the bound. For the record: for the analogue of `INBA` on `N = 3` names and `ℓ = 2`, the minimum cost is 4, both under (A1) and under (R1) (exhaustive searches by independent implementations; the value under (A1) is recomputed by `verify.py --deep`). The one-copy value under (A1) is 2 for `N = 3, …, 6` and 3 for `N = 7, 8` (for `N ≤ 6` by the antichain construction of Remark 4.5 with two bits of Bob, and for `N = 7, 8` by the argument there).

**Remark 4.7** (what is not claimed). (i) No statement is made for the readings (a), (b), (c) of Section 1.1; in particular it is not claimed that the conjecture of [HK17] holds without qualification. (ii) No statement is made for M1 or for `NBA^ℓ`; in both, savings are reported in [HK17] and [FKNN95]. (iii) The bound is in terms of the length `n` of the names; in terms of the number `N = 2^n` of names it is of order `ℓ · log log N`, not `ℓ · log N`. (iv) The form `D_2(INBA^ℓ) ≥ ℓ · D_2(INBA) − O(ℓ)` is not shown; the factor `1/2.06` is far from 1, and, under (A1), Proposition 4 shows that the equality `D_2(INBA^ℓ) = ℓ · D_2(INBA)` fails. (v) Theorem 1 does not contain the inequality of Theorem 3. (vi) Theorem 2 (i) is not stated for `D = ∅`. (vii) Neither constant (`2.058`, `1 + log₂ 240`) is claimed to be optimal. (viii) Part 1 of step (Λ5) in Lemma A.5 is not a statement about arbitrary sequences whose consecutive terms differ by a factor larger than 2 (see the parenthesis there). (ix) No claim of priority is made; the literature search had a limited range, and the full version of [HK17] has not been consulted.

## 5. Questions

1. The constant, and the direct sum. By Proposition 4 the equality `D_2(INBA^ℓ) = ℓ · D_2(INBA)` fails under (A1); the saving that was found is less than one bit per copy. On the side of lower bounds the matter is open: is it true, under (R1) or under (A1), that some run has `a + b ≥ ℓ · (log₂ n − O(1))`, or that `D_2(INBA^ℓ) ≥ ℓ · D_2(INBA) − O(ℓ)`? Can the factor `c_1` in Lemma 3.9 be replaced by 1?
2. The reading of the model. Does a bound of the form `Ω(ℓ log n)` hold for the reading in which a Bob may end the protocol by staying silent depending on his input? What is the reading intended in [HK17]?
3. Other promise problems of the same shape. For which sets `D` of pairs is the cost of `ℓ` copies of `P_D` in M2 of the order of `ℓ` times the one-copy cost, and for which are there savings? Theorem 2 (i) gives a lower bound in terms of the fractional chromatic number of `G_D`.
4. Other models. [HK17, Section 5] suggest studying deterministic protocols in their model M4 (point-to-point channels). Is there an analogue of Theorem 1 there?

## Appendix A. Proof of Theorem 3

Throughout this appendix, (A1) is assumed, and the notation `X`, `Y`, `V(B)`, `B[S]`, pure names, and `χ_f` is that of Sections 2 and 3. For `W = ∅` we set `χ_f(G) = 0`.

### A.1 Two further properties of the fractional chromatic number

**Lemma (two further properties).** Let `G` be a finite simple graph with vertex set `W`.

(χ2) For `S, T ⊆ W`, `χ_f(G[S ∪ T]) ≤ χ_f(G[S]) + χ_f(G[T])`. More generally, if `β_U ≥ 0` are weights on subsets `U ⊆ W` with `∑_{U ∋ x} β_U ≥ 1` for every `x ∈ S`, then `χ_f(G[S]) ≤ ∑_U β_U · χ_f(G[U])`.

(χ3) For every nonempty `T ⊆ W` there is a probability distribution `P` on `T` such that `P(S) ≤ χ_f(G[S ∩ T]) / χ_f(G[T])` for every `S ⊆ W`.

Proof. (χ2) An independent set of `G[U]` is an independent set of `G`. Take, for every `U` with `β_U > 0` and `U ≠ ∅`, a fractional colouring of `G[U]` of minimum weight and multiply its weights by `β_U`; restrict all sets to `S`. A vertex `x ∈ S` is covered with weight at least `∑_{U ∋ x} β_U ≥ 1`. The case of two sets is `β_S = β_T = 1`.

(χ3) By linear programming duality, `χ_f(G[T])` is the maximum of `∑_{x ∈ T} q_x` over `q ≥ 0` on `T` with `q(I) ≤ 1` for every independent set `I` of `G[T]`. Let `q` attain the maximum and put `P = q / χ_f(G[T])`; then `P(I) ≤ 1/χ_f(G[T])` for every independent set `I` of `G[T]`. Let `S ⊆ W`. If `S ∩ T = ∅` then `P(S) = 0`. Otherwise let `(λ_I)` be a fractional colouring of `G[S ∩ T]` of minimum weight; its sets are independent in `G[T]`, and `P(S) = P(S ∩ T) ≤ ∑_I λ_I P(I) ≤ χ_f(G[S ∩ T]) / χ_f(G[T])`. ∎

### A.2 Protocol trees and boxes

Fix a protocol as in Theorem 3. By (A1) it is a binary tree as described in Section 1.1; we keep only the nodes reached by some input satisfying the promise, so that the tree is finite and its depth is `T`. The bit functions of the parties may be taken to be defined for all inputs of the party. For a node `v` let `R_v ⊆ X^ℓ × Y^ℓ` be the set of all inputs, satisfying the promise or not, that follow the path from the root to `v`. Since the bit at a node of Alice depends on `x` only and the bit at a node of `Bob_i` on `y_i` only,

`R_v = A_v × B_{v,1} × ⋯ × B_{v,ℓ}`, with `A_v ⊆ X^ℓ` and `B_{v,i} ⊆ Y`.

The set `A_v` is an arbitrary subset of `X^ℓ`; it need not be a product. At a node of Alice, `A_v` is split into two parts and the `B_{v,i}` are unchanged. At a node of `Bob_j`, `B_{v,j}` is split into two parts and `A_v` and the other `B_{v,i}` are unchanged. At the root, `A = X^ℓ` and `B_i = Y` for all `i`. For a leaf `λ` let `a(λ)` and `b(λ)` be the numbers of nodes of Alice and of nodes of the Bobs on the path to `λ`.

### A.3 Price, polytope, potential

Let `B ⊆ Y`. Price. For `S ⊆ X` put `S′ = S ∩ V(B)` and

`g(S, B) = 0` if `S′ = ∅`, and `g(S, B) = max(1, log₂ χ_f(B[S′]))` otherwise.

By (F1), `g(S, B) ≤ g(T, B)` for `S ⊆ T`, and `g(S, B) ≤ n` for all `S` (as `χ_f ≤ |X| = 2^n` and `n ≥ 1`).

Polytope. `K(B) = {w ∈ ℝ^X : w ≥ 0 and w(S) ≤ g(S, B) for all S ⊆ X}`. The set `K(B)` is compact and convex, it contains 0, and it is closed downwards (if `0 ≤ w′ ≤ w ∈ K(B)` then `w′ ∈ K(B)`). Every `w ∈ K(B)` vanishes outside `V(B)` (take `S = {x}` with `x ∉ V(B)`). For `x ∈ V(B)` the unit vector `e_x` belongs to `K(B)` (every `S` containing `x` has `g(S, B) ≥ 1`). For `B = ∅`, `K(B) = {0}`.

Support function. For `z ∈ ℝ^X`, `z ≥ 0`, put `N_B(z) = max {w · z : w ∈ K(B)}`. It is sublinear (`N_B(z + z′) ≤ N_B(z) + N_B(z′)`, `N_B(c z) = c N_B(z)` for `c ≥ 0`) and monotone in `z`, and `N_B(1_S) ≤ g(S, B)` for the indicator vector `1_S` of a set `S`.

Potential. For `A ⊆ X^ℓ` and `B_1, …, B_ℓ ⊆ Y`,

`Φ(A; B_1, …, B_ℓ) = max { ∑_{x ∈ A} ∏_{i=1}^{ℓ} w_i(x_i) : w_i ∈ K(B_i) for i = 1, …, ℓ }`.

For a node `v` we write `Φ(v) = Φ(A_v; B_{v,1}, …, B_{v,ℓ})`.

### A.4 The root, and a bit of Alice

**Lemma A.1.** The vector `w⁰ = (n/2^n) · 1_X` belongs to `K(Y)`. Consequently `Φ(X^ℓ; Y, …, Y) ≥ n^ℓ`.

Proof. `V(Y) = X`, and for `S ⊆ X` with `|S| = s ≥ 1` the graph `Y[S]` is complete, so `g(S, Y) = max(1, log₂ s)` by (F2). We have to show `s · n/2^n ≤ max(1, log₂ s)` for `1 ≤ s ≤ 2^n`. For `s ≤ 2` this is `2n ≤ 2^n`, which holds for all `n ≥ 1`. For `s ≥ 3` the function `t ↦ (log₂ t)/t` is decreasing on `[e, ∞)`, so `(log₂ s)/s ≥ (log₂ 2^n)/2^n = n/2^n`. With `w_i = w⁰` for all `i`, `∑_{x ∈ X^ℓ} ∏_i w⁰(x_i) = (w⁰(X))^ℓ = n^ℓ`. ∎

**Lemma A.2.** If `A = A_0 ⊔ A_1` then `Φ(A; B_1, …, B_ℓ) ≤ Φ(A_0; B_1, …, B_ℓ) + Φ(A_1; B_1, …, B_ℓ)`.

Proof. As for Lemma 3.6. ∎

### A.5 A bit of a Bob

**Proposition A.3.** Let `B ⊆ Y` and `B = B⁰ ⊔ B¹`. Then `K(B) ⊆ 240 · (K(B⁰) + K(B¹))`, where the sum is the Minkowski sum.

**Lemma A.4.** If `B_j = B⁰ ⊔ B¹` for some `j`, then `Φ(A; B_1, …, B_j, …, B_ℓ) ≤ 240 · (Φ(A; B_1, …, B⁰, …, B_ℓ) + Φ(A; B_1, …, B¹, …, B_ℓ))`.

Proof of Lemma A.4 from Proposition A.3. Let `w_1, …, w_ℓ` attain the maximum on the left. By Proposition A.3, `w_j = 240 · (v⁰ + v¹)` with `v⁰ ∈ K(B⁰)` and `v¹ ∈ K(B¹)`. The product `∏_i w_i(x_i)` is linear in `w_j`, so the sum over `A` equals 240 times the sum of the two expressions in which `w_j` is replaced by `v⁰` and by `v¹`; these are at most the two maxima on the right. ∎

Proposition A.3 is derived from three statements. For `z ≥ 0` and `u > 0` let `L_u(z) = {x ∈ X : z_x ≥ u}`.

(i) For every `B ⊆ Y` and `z ≥ 0`: `N_B(z) ≤ ∫_0^∞ g(L_u(z), B) du`.

(ii) For `B = B⁰ ⊔ B¹` and every `S ⊆ X`: `g(S, B) ≤ g(S, B⁰) + g(S, B¹)`.

(iii) (Lemma A.5) For every `B ⊆ Y` and `z ≥ 0`: `∫_0^∞ g(L_u(z), B) du ≤ 240 · N_B(z)`.

Proof of (i). The vector `z` takes finitely many values and `z = ∫_0^∞ 1_{L_u(z)} du` (a finite sum). By sublinearity, `N_B(z) ≤ ∫_0^∞ N_B(1_{L_u(z)}) du ≤ ∫_0^∞ g(L_u(z), B) du`. ∎

Proof of (ii). Let `S′ = S ∩ V(B)`. If `S′ = ∅` the left-hand side is 0. Otherwise, for `c ∈ {0, 1}` let `G^c` be the graph on the vertex set `S′` whose edges are the edges of `B^c[S ∩ V(B^c)]`; note that `V(B^c) ⊆ V(B)`. Then `B[S′] = G⁰ ∪ G¹`, and by (χ1), `log₂ χ_f(B[S′]) ≤ log₂ χ_f(G⁰) + log₂ χ_f(G¹)`. If `S ∩ V(B^c) = ∅`, then `G^c` has no edges, `χ_f(G^c) = 1`, and `log₂ χ_f(G^c) = 0 = g(S, B^c)`. If `S ∩ V(B^c) ≠ ∅`, then `G^c` is `B^c[S ∩ V(B^c)]` with isolated vertices added, so by (F3) `log₂ χ_f(G^c) = log₂ χ_f(B^c[S ∩ V(B^c)]) ≤ g(S, B^c)`. Hence `log₂ χ_f(B[S′]) ≤ g(S, B⁰) + g(S, B¹)`. Finally, as `S′ ≠ ∅`, the set `S` meets `V(B⁰)` or `V(B¹)`, so the right-hand side of (ii) is at least 1. Together, `g(S, B) = max(1, log₂ χ_f(B[S′])) ≤ g(S, B⁰) + g(S, B¹)`. ∎

Proof of Proposition A.3 from (i), (ii), (iii). For every `z ≥ 0`, by (i), (ii) and then (iii) applied to `B⁰` and to `B¹`,

`N_B(z) ≤ ∫_0^∞ g(L_u(z), B) du ≤ ∑_{c ∈ {0,1}} ∫_0^∞ g(L_u(z), B^c) du ≤ 240 · (N_{B⁰}(z) + N_{B¹}(z))`.

Let `D = 240 · (K(B⁰) + K(B¹))`. It is compact and convex, and it is closed downwards within the nonnegative orthant: if `0 ≤ t ≤ w⁰ + w¹` with `w^c ∈ 240 · K(B^c)`, put `t⁰ = min(t, w⁰)` (entrywise) and `t¹ = t − t⁰`; then `0 ≤ t^c ≤ w^c`, so `t ∈ D`. The displayed inequality says that `max_{w ∈ K(B)} w · z ≤ max_{t ∈ D} t · z` for all `z ≥ 0`. Suppose some `w ∈ K(B)` is not in `D`. By the separation theorem there is `z ∈ ℝ^X` with `w · z > max_{t ∈ D} t · z`. Let `z⁺ = max(z, 0)`. Then `w · z⁺ ≥ w · z` because `w ≥ 0`, and `max_{t ∈ D} t · z⁺ = max_{t ∈ D} t · z`: for `t ∈ D`, setting to 0 the entries of `t` at which `z < 0` gives a vector `t′ ∈ D` with `t′ · z = t · z⁺`. So `w · z⁺ > max_{t ∈ D} t · z⁺` with `z⁺ ≥ 0`, a contradiction. ∎

### A.6 The layer-cake inequality

**Lemma A.5.** For every `B ⊆ Y` and every `z ∈ ℝ^X` with `z ≥ 0`,

`∫_0^∞ g(L_u(z), B) du ≤ 240 · N_B(z)`.

The proof uses only that `X` is a finite set, the properties (χ2) and (χ3), and the monotonicity (F1).

Proof. Let `V = V(B)`. Both sides depend only on the entries of `z` in `V` (the price `g(S, B)` depends on `S ∩ V` only, and the vectors of `K(B)` vanish outside `V`), so we may assume `z_x = 0` for `x ∉ V`. If `z = 0` both sides are 0. Assume `z ≠ 0`. We write `g(S)` for `g(S, B)`.

(Λ1) Rounding to powers of 2. For `x` with `z_x > 0` let `z′_x` be the largest number of the form `2^{−s}`, `s ∈ ℤ`, with `2^{−s} ≤ z_x`; put `z′_x = 0` if `z_x = 0`. Then `z′ ≤ z ≤ 2z′`. Hence `N_B(z′) ≤ N_B(z)`, and `L_u(z) ⊆ L_{u/2}(z′)` for every `u > 0`, so by monotonicity of `g` and the substitution `u = 2r`,

`∫_0^∞ g(L_u(z)) du ≤ 2 · ∫_0^∞ g(L_r(z′)) dr`.

(Λ2) Layers. For `s ∈ ℤ` let `T_s = {x ∈ V : z′_x = 2^{−s}}`; finitely many of these layers are nonempty, and at least one is. Let `U_t = ⋃_{s ≤ t} T_s`. For `r ∈ (2^{−(t+1)}, 2^{−t}]` we have `L_r(z′) = U_t`, because the entries of `z′` are 0 or powers of 2, and this interval has length `2^{−(t+1)}`. Hence

`∫_0^∞ g(L_r(z′)) dr = ∑_{t ∈ ℤ} 2^{−(t+1)} · g(U_t)`.

For a nonempty layer put `γ_s = g(T_s)`; then `γ_s ≥ 1` and `χ_f(B[T_s]) ≤ 2^{γ_s}`. In the sums below, `s` runs over the indices of nonempty layers.

(Λ3) From the union of the layers to the layers. Let `t` be such that `U_t ≠ ∅`, and let `m = max_{s ≤ t} (γ_s − s)`. By (χ2),

`χ_f(B[U_t]) ≤ ∑_{s ≤ t} 2^{γ_s} ≤ 2^m · ∑_{s ≤ t} 2^s ≤ 2^{m + t + 1}`.

Since `m + t + 1 = max_{s ≤ t} (γ_s + t − s + 1) ≥ 2`, this gives `g(U_t) ≤ max_{s ≤ t} (γ_s + t − s + 1) ≤ ∑_{s ≤ t} (γ_s + t − s + 1)`. All terms are nonnegative, so the order of summation may be exchanged; with `k = t − s`, `∑_{k ≥ 0} 2^{−(k+1)} = 1` and `∑_{k ≥ 0} (k + 1) 2^{−(k+1)} = 2`,

`∑_t 2^{−(t+1)} g(U_t) ≤ ∑_s 2^{−s} ∑_{k ≥ 0} 2^{−(k+1)} (γ_s + k + 1) = ∑_s 2^{−s} (γ_s + 2) ≤ 3 · ∑_s 2^{−s} γ_s`,

using `γ_s ≥ 1` in the last step.

(Λ4) Selection of layers. For `j ≥ 0` let the class `j` consist of the nonempty layers `s` with `2^j ≤ γ_s < 2^{j+1}`. For a nonempty class let `s_j` be its smallest element. For `s` in the class `j`, `γ_s < 2^{j+1} ≤ 2γ_{s_j}` and `s ≥ s_j`, so the class contributes at most `2γ_{s_j} · ∑_{s ≥ s_j} 2^{−s} = 4 · 2^{−s_j} γ_{s_j}` to `∑_s 2^{−s} γ_s`. Thus `∑_s 2^{−s} γ_s ≤ 4 · ∑_j 2^{−s_j} γ_{s_j}`. Split the classes according to the parity of `j`, and let `R` be the set of the representatives `s_j` of the parity for which `∑_j 2^{−s_j} γ_{s_j}` is larger. Then

`∑_s 2^{−s} γ_s ≤ 8 · ∑_{s ∈ R} 2^{−s} γ_s`.

By construction, `R` contains at most one layer from each class, and the classes that occur in `R` have indices of the same parity.

(Λ5) A weight. For `s ∈ R` let `P_s` be the probability distribution on `T_s` given by (χ3) for the graph `B[V]` and the set `T_s`: for every `S ⊆ X`, `P_s(S) ≤ χ_f(B[S ∩ T_s]) / χ_f(B[T_s])`. Put

`w = (1/5) · ∑_{s ∈ R} γ_s · P_s`.

Since `P_s` is concentrated on `T_s`, where `z′ = 2^{−s}`, we have `w · z′ = (1/5) · ∑_{s ∈ R} 2^{−s} γ_s`.

Claim: `w ∈ K(B)`. Let `S ⊆ X` and `S′ = S ∩ V`. If `S′ = ∅` then `w(S) = 0`. Otherwise let `σ = log₂ χ_f(B[S′]) ≥ 0` and `σ′ = max(1, σ) = g(S)`. We show `∑_{s ∈ R} γ_s P_s(S) ≤ 5σ′`, in two parts.

Part 1: the layers `s ∈ R` with `γ_s ≤ 2σ′`. Here we use `P_s(S) ≤ 1`. If there is no such layer, this part contributes nothing. Otherwise let `J` be the largest index of a class containing such a layer. Its representative satisfies `2^J ≤ γ_{s_J} ≤ 2σ′`. The other layers of this part lie in classes `J − 2, J − 4, …` (same parity, one layer per class), and a layer in the class `J − 2r` has `γ < 2^{J − 2r + 1}`. Their sum is less than `∑_{r ≥ 1} 2^{J + 1 − 2r} = (2/3) · 2^J ≤ (2/3) · 2σ′`. So this part contributes at most `2σ′ + (4/3)σ′ = (10/3)σ′`. (It is used here that `R` consists of representatives of dyadic classes `[2^j, 2^{j+1})` of one parity. For an arbitrary sequence in which consecutive terms differ by a factor larger than 2, the sum of the terms below `2σ′` is only bounded by `4σ′`.)

Part 2: the layers `s ∈ R` with `γ_s > 2σ′`. Then `γ_s > 2`, so `γ_s = log₂ χ_f(B[T_s])`. If `S ∩ T_s = ∅` then `P_s(S) = 0`. Otherwise `χ_f(B[S ∩ T_s]) ≤ χ_f(B[S′]) = 2^σ ≤ 2^{σ′}` by (F1), and (χ3) gives `P_s(S) ≤ 2^{σ′ − γ_s} < 2^{−γ_s/2}`. So the layer contributes less than `h(γ_s)`, where `h(t) = t · 2^{−t/2}`. The function `h` has its maximum at `t₀ = 2/ln 2 = 2.885…`, where `h(t₀) = 2/(e ln 2) < 1.0615`, and is decreasing for `t > t₀`. If the classes of `R` are odd, the class 1 contributes at most `1.0615`, the class 3 at most `h(8) = 0.5`, the class 5 at most `h(32) = 2^{−11}`, and the classes `j ≥ 7` together less than `10^{−6}`; the total is less than 1.57. If the classes of `R` are even, the class 0 does not occur in this part (there `γ_s < 2`), the class 2 contributes at most `h(4) = 1`, the class 4 at most `h(16) = 0.0625`, and the classes `j ≥ 6` together less than `10^{−6}`; the total is less than 1.07. In both cases this part contributes at most `1.6 ≤ 1.6σ′`.

Together, `∑_{s ∈ R} γ_s P_s(S) ≤ (10/3 + 8/5) σ′ < 5σ′`, so `w(S) ≤ σ′ = g(S)`. This proves the claim.

Conclusion. By (Λ1) to (Λ5),

`∫_0^∞ g(L_u(z)) du ≤ 2 · 3 · 8 · ∑_{s ∈ R} 2^{−s} γ_s = 2 · 3 · 8 · 5 · (w · z′) ≤ 240 · N_B(z′) ≤ 240 · N_B(z)`. ∎

### A.7 Leaves, and the conclusion

**Lemma A.6.** Let `λ` be a leaf with box `A × B_1 × ⋯ × B_ℓ`. Then `Φ(λ) ≤ 1`. If `Φ(λ) > 0`, then some input satisfying the promise reaches `λ`.

Proof. Call `x ∈ A` live if `x_r ∈ V(B_r)` for every `r`. Let `A^live` be the set of live elements of `A` and `S_i = {x_i : x ∈ A^live}`.

Purity. Let `u ∈ S_i`, and let `x ∈ A^live` with `x_i = u`. For every `r ≠ i` fix a pair `p_r ∈ B_r` containing `x_r`; it exists because `x` is live. For every pair `p ∈ B_i` containing `u`, the input consisting of `x` and of the pairs `p_r` (`r ≠ i`) and `p` lies in the box of `λ`, so it reaches `λ`, and it satisfies the promise. The `i`-th output of Alice at `λ` is a function of `x`, and it has to be 1 if `u` is the left entry of `p` and 0 if `u` is the right entry of `p`. So `u` is on the same side in all pairs of `B_i` that contain it: every name of `S_i` is pure in `B_i`.

The price. `S_i ⊆ V(B_i)`. If `S_i ≠ ∅`, every edge of `B_i[S_i]` comes from a pair `(u, v) ∈ B_i` with `u, v ∈ S_i`; here `u` is a name that occurs only as a left entry and `v` a name that occurs only as a right entry. So `B_i[S_i]` is bipartite, `χ_f(B_i[S_i]) ≤ 2` by (F2), and `g(S_i, B_i) = 1`.

The potential. Let `w_i ∈ K(B_i)`. An element `x ∈ A` that is not live has `w_r(x_r) = 0` for some `r`, since `w_r` vanishes outside `V(B_r)`. Hence

`∑_{x ∈ A} ∏_i w_i(x_i) = ∑_{x ∈ A^live} ∏_i w_i(x_i) ≤ ∑_{x ∈ S_1 × ⋯ × S_ℓ} ∏_i w_i(x_i) = ∏_i w_i(S_i) ≤ ∏_i g(S_i, B_i) ≤ 1`.

If `Φ(λ) > 0` then `A^live ≠ ∅`; for a live `x` choose pairs `p_r ∈ B_r` containing `x_r` for all `r`. This input satisfies the promise and reaches `λ`. ∎

Proof of Theorem 3. Start at the root, where `Φ ≥ n^ℓ > 0` by Lemma A.1, and at every inner node move to a child with the larger value of `Φ`. At a node of Alice the value decreases by at most the factor 2 (Lemma A.2); at a node of a Bob by at most the factor `2 · 240` (Lemma A.4). Along this path `Φ > 0` at every node, and, by the argument at the end of the proof of Lemma A.6 (which applies to every node), a node with `Φ > 0` is reached by an input satisfying the promise; so the path stays within the tree of Section A.2 and ends at a leaf. At the leaf `λ` reached in this way,

`1 ≥ Φ(λ) ≥ n^ℓ · 2^{−a(λ)} · (2 · 240)^{−b(λ)} > 0`

by Lemma A.6, and some input satisfying the promise reaches `λ`. Taking logarithms, `a(λ) + (1 + log₂ 240) · b(λ) ≥ ℓ · log₂ n`. Since `1 + log₂ 240 = 8.9069…`, the bound on `T` follows by `8.91 · (a + b) ≥ a + 8.91 · b`. A protocol of M3 is a protocol of M2 of the same cost. ∎

## References

- [FKNN95] T. Feder, E. Kushilevitz, M. Naor, N. Nisan. Amortized communication complexity. SIAM Journal on Computing 24(4) (1995), 736–750.
- [HK17] I. Hazan, E. Kushilevitz. Two-party direct-sum questions through the lens of multiparty communication complexity. DISC 2017, LIPIcs 91, 26:1–26:15. (Conference version; the full version was not consulted.)
- [Orl90] A. Orlitsky. Worst-case interactive communication I: Two messages are almost optimal. IEEE Transactions on Information Theory 36(5) (1990), 1111–1126.
- [Orl91] A. Orlitsky. Worst-case interactive communication II: Two messages are not optimal. IEEE Transactions on Information Theory 37(4) (1991), 995–1005.
- [SU97] E. R. Scheinerman, D. H. Ullman. Fractional Graph Theory. Wiley, 1997.
- [XOR] Y. Obuchi. Two XOR lemmas for deterministic communication in restricted models: two-message protocols and protocols with one coordinate-local party. Research note, 2026. Zenodo, https://doi.org/10.5281/zenodo.24968887. https://github.com/ObuchiYuki/deterministic-xor-lemmas
