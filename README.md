# A Deterministic Direct-Sum Lower Bound for INBA in the Broadcast Model, with Speakers that May Depend on the Inputs

**In the Broadcast Model M2 of Hazan and Kushilevitz, under a reading (R1) of the model in which the turn of each party may depend on its own view (input and transcript), every deterministic protocol for ℓ copies of the partial function INBA on n-bit names costs at least ℓ·(log₂ n − 1.96)/2.06; more precisely, some leaf reached by a promise input has a + 2.058·b ≥ ℓ·log₂((2 + n ln 2)/(2 + ln 2)), where a and b count the bits of Alice and of the Bobs. The direct-sum equality fails: for eight names, under the narrower reading (A1), three copies cost at most 8 < 9 = 3 × (cost of one copy).**

[![verify](https://github.com/ObuchiYuki/broadcast-inba-direct-sum/actions/workflows/verify.yml/badge.svg)](https://github.com/ObuchiYuki/broadcast-inba-direct-sum/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24970474.svg)](https://doi.org/10.5281/zenodo.24970474)

**Author:** Yuki Obuchi  
**First published:** 2026-12-08  
**DOI:** [10.5281/zenodo.24970474](https://doi.org/10.5281/zenodo.24970474) (all versions)  
**Status:** research note (not peer-reviewed). There is no Lean formalization; the proofs are on paper only. Small cases and the arithmetic are recomputed by a standard-library script ([verify.py](verify.py)).

## Setting

The Broadcast Model M2 of Hazan and Kushilevitz [HK17]: one party, Alice, holds `x = (x_1, …, x_ℓ)`; each of `ℓ` parties `Bob_i` holds `y_i`; every message is broadcast to all parties; at the end Alice knows all `ℓ` outputs. Protocols are deterministic and asynchronous, with any number of rounds, and the cost is the worst-case number of bits. We follow the conference version of [HK17]; we have not consulted a full version.

`INBA` [HK17, Definition 24]: names are `n`-bit strings (`N = 2^n` of them). Bob holds an ordered pair `(u, v)` of distinct names, Alice holds a name `x` with the promise `x ∈ {u, v}`, and the value is 1 if `x = u` and 0 if `x = v`. `INBA^ℓ` is the direct sum of `ℓ` copies (Alice must learn all `ℓ` values). [HK17] prove the lower bound `ℓ log n` for protocols in which every Bob sends one message, and state as a conjecture that `D_2(INBA^ℓ) = Ω(ℓ log n)` for protocols with an unbounded number of rounds. The upper bound `ℓ(⌈log₂ n⌉ + 1)` is immediate.

For a partial function, the conventions of [HK17] ("each party knows when it is its turn to speak based on its view of the state of the protocol") leave room for several readings. This note states its reading explicitly:

- **(R1)** The turn indicator and the bit of every party are functions of its own view (its input and the transcript of (speaker, bit) pairs so far); every step is exactly one bit broadcast by one party; whether the protocol has ended is determined by the transcript; and on every input satisfying the promise exactly one party speaks at every step. So **the speaker may depend on the inputs**. Nothing is required on inputs outside the promise.
- **(A1)** (narrower; a special case of (R1)) Whether the protocol has ended, and who speaks next, are determined by the transcript alone.

Readings not covered: a party announcing itself with a message of length zero; a Bob ending the protocol by staying silent depending on his input; synchronous protocols (silence carrying information).

## Results

Put `c_1 = e/(e − 1) + 1/2 = 2.0819…` and `c_B = 1 + log₂ c_1 = 2.0579…`.

**Theorem 1 (reading (R1)).** Let `n ≥ 1`, `ℓ ≥ 1`. Every deterministic protocol for `INBA^ℓ` in M2 in the sense of (R1), correct on all inputs satisfying the promise, has a leaf, reached by an input satisfying the promise, on which the number `a` of bits of Alice and the total number `b` of bits of the Bobs satisfy

`a + 2.058·b ≥ a + c_B·b ≥ ℓ·log₂((2 + n ln 2)/(2 + ln 2)) ≥ ℓ·(log₂ n − 1.96)`.

Hence the worst-case cost is `T ≥ ℓ·log₂((2 + n ln 2)/(2 + ln 2))/c_B ≥ ℓ·(log₂ n − 1.96)/2.06`. The same holds when the names of the speakers are not visible, and under (A1). The bound exceeds the elementary bound `T ≥ ℓ` for `n ≥ 14` (exact form) and `n ≥ 17` (simplified form).

**Theorem 2 (variants, reading (R1)).**
- (i) For an arbitrary **nonempty** set `D` of ordered pairs of distinct names and the analogous promise problem `P_D`: `a + c_B·b ≥ ℓ·log₂((2 + ln χ_f(G_D))/(2 + ln 2))`, where `χ_f(G_D)` is the fractional chromatic number of the underlying undirected graph.
- (ii) XOR: a protocol after which Alice knows only the XOR of the `ℓ` values becomes, with the same tree, a protocol for the direct sum; the minimum costs coincide, and the bounds hold with the same constants.
- (iii) The One-Way Broadcast Model M3: the same bounds.
- (iv) Reading (R2) (the end may depend on Alice's input and the transcript): some run of a promise input has a node with `2a + c_B·b ≥ ℓ·log₂((2 + n ln 2)/(2 + ln 2)) − 1`.

**Theorem 3 (reading (A1)).** Under (A1), some leaf reached by a promise input has `a + (1 + log₂ 240)·b ≥ ℓ·log₂ n`; hence `T ≥ ℓ·log₂ n / 8.91`. (Proof in Appendix A of [PROOF.md](PROOF.md).)

As a bound on `T`, the exact form of Theorem 1 is larger than Theorem 3 for every `n ≥ 2`. As inequalities between `a` and `b`, **neither theorem contains the other**: the right-hand side of Theorem 1 is smaller by about `1.96·ℓ`, so on runs with few bits of the Bobs, Theorem 3 can be the stronger statement (for `n = 20`: `4.32·ℓ` against `2.56·ℓ`).

**Proposition 4 (the direct-sum equality fails).** For `n = 3` (eight names), under (A1), one copy of `INBA` costs 3 bits, and three copies can be computed with 8 bits. So `D_2(INBA^3) ≤ 8 < 9 = 3·D_2(INBA)` (both minima over protocols satisfying (A1)).

### Relation to the conjecture of [HK17]

Under the reading (R1) of the model, the lower bound stated as a conjecture in [HK17] holds with explicit constants. This is a statement under an explicit reading, not an unqualified statement about the conjecture: whether (R1) covers the conjecture as intended in [HK17] depends on the reading of their conventions, and the readings listed above as not covered are not treated. In our literature search (including the works citing [HK17] that we could identify) we did not find a proof or a refutation of the conjecture; we have not consulted the full version of [HK17]. No claim of priority is made.

## The idea

A potential function is followed along one root-to-leaf path of the protocol tree, as in Theorem 2 of the related note [XOR]. Inputs consistent with a transcript form a box `A × B_1 × ⋯ × B_ℓ`, where Alice's part `A ⊆ X^ℓ` need not be a product. The potential is the maximum of `∑_{x ∈ A} ∏_i w_i(x_i)` over weights `w_i` in a convex set attached to the set `B_i` of pairs.

- **Theorem 1.** The convex body `K¹(B)` is the convex hull of `0` and of the vectors `(2 + ln(1/σ_B(P)))·P`, where `P` ranges over the distributions on the names of `B` and `σ_B(P)` is the largest mass of a set of names containing no pair of `B`. Under (R1), the speaker at a node is a function of Alice's input alone (Lemma 3.1), and a turn splits the live inputs of Alice into parts separated in the graphs of the pairs. That step costs nothing, because `t/(2 + ln t)` is concave (Lemma 3.5). A bit of Alice costs a factor 2. A bit of a Bob costs a factor `2c_1`, because the support function of `K¹(B)` agrees up to `c_1` with a weak-type quantity built from fractional chromatic numbers of level sets, which is subadditive when `B` is split (Lemmas 3.7–3.9). At a leaf every relevant name is pure (always on the same side of its pairs), and the potential is at most `(2 + ln 2)^ℓ`.
- **Theorem 3.** The polytope is cut out by the price `max(1, log₂ χ_f)`, and a bit of a Bob is handled by a layer-cake inequality with the constant 240 (Lemma A.5).
- **Proposition 4.** Alice announces one of four classes of two names that none of her three names meets (2 bits); then each Bob sends one of four colours (2 bits), using an antichain of two-element subsets of the colours for the six remaining names. One copy needs 3 bits by Sperner's theorem.

## Verification

- The proofs were developed with AI assistance (Claude by Anthropic).
- Theorem 1 and Theorem 2 each passed an independent adversarial check by an AI agent of the same model family (which re-derived the proof from scratch before reading the candidate) and a cross-family check by Gemini (Google) (which re-derived the proof, recomputed every step and ran power tests showing that weaker constants break specific steps). The structure lemma for (R1) (Lemma 3.1) was checked by a same-family check; the cross-family check confirmed its use.
- Theorem 3 passed one same-family and one cross-family check.
- Proposition 4 passed two same-family checks and two cross-family checks; each implemented the protocol and ran it on all 1,404,928 inputs satisfying the promise.
- The comparison of Theorems 1 and 3 was checked by two same-family checks only.
- The English text of the note (the proofs of Theorems 1 and 2, the added elementary bound of Remark 1.2, Proposition 4 and the remarks) was checked once more in each family by re-deriving every step from the text alone; the text of Appendix A (the proof of Theorem 3) was likewise checked in both families. When this repository was prepared, some remarks, numerical observations and comparison sentences that had not been checked in this form were removed.
- There is no Lean formalization; the proofs are on paper only.
- No human expert has reviewed the proofs, and the note is not peer-reviewed.

Per-statement check levels: [STATEMENTS.md](STATEMENTS.md).

## Verifier

[verify.py](verify.py) uses only the Python standard library (3.10+). Integer and combinatorial checks are exact; quantities involving `e` and natural logarithms are computed with the `decimal` module at 50 digits and compared with a margin; random tests of real inequalities use floating point with a tolerance. It checks:
- the constants `c_1`, `c_B`, `1 + log₂ 240`, the thresholds `n ≥ 14` and `n ≥ 17`, and the comparison of Theorems 1 and 3 as bounds on `T` for `2 ≤ n ≤ 20000`;
- the facts about `φ(t) = 2 + ln t` used in Section 2.2, the example of Remark 4.4(i) (constant 1.5 instead of 2 breaks Lemma 3.4(2)), the leaf estimate of Lemma 3.10, Lemma 2.2(φ3) on random points and Lemma 3.4(2) on random small instances;
- the example of Remark 4.4(ii) (`W_B(z) = 1`, `N¹_B(z) ≥ 1.2904…` for the complete graph on ten names);
- Proposition 4: the protocol for `INBA^3` on eight names on all 1,404,928 promise inputs (correct, cost 8), the one-copy protocol of cost 3, and the Sperner facts used in the one-copy lower bound;
- exhaustive search over all protocols satisfying (A1): one copy on 3 names (cost 2); with `--deep` also one copy on 4 names (cost 2) and two copies on 3 names (cost 4).

These are checks of small instances and of the arithmetic, not a proof of the theorems. For small `n` the bound of Theorem 1 is below the trivial bound `ℓ`, so comparisons with exact values have no power as tests of the bound.

```sh
python3 verify.py          # about 5 s
python3 verify.py --deep   # adds the larger exhaustive searches, about 35 s
```

## Scope and limits

- The results depend on the reading of the model. Nothing is claimed for the readings listed as not covered above, for randomized protocols, for the two-party model M1 (where [HK17] report a cost `O(ℓ + log ℓ · log n)`, stated there without proof), or for `NBA^ℓ` with the roles exchanged (where the protocol of [FKNN95] gives savings).
- The bound is in terms of the name length `n`; in terms of the number `N = 2^n` of names it is of order `ℓ·log log N`, not `ℓ·log N`.
- A loss-free form `D_2(INBA^ℓ) ≥ ℓ·D_2(INBA) − O(ℓ)` is not shown; the factor `1/2.06` is far from 1, and the exact equality fails (Proposition 4). Neither constant is claimed to be optimal.
- For `ℓ = 1` the bound is weaker than the one-copy cost; the content is the growth `ℓ·log n`.
- Theorem 2(i) requires `D ≠ ∅`.

## Related work

- [HK17] introduce the models M1–M5 and the INBA conjecture, and prove the one-message-per-Bob lower bound (Example 25, from Claim 21).
- [XOR] (same author): for protocols of M2 in which Alice is silent, under (A1), `D_2^B(INBA^ℓ) = ℓ·D^1(INBA) ≥ ℓ·⌈log₂ n⌉` (Proposition 5.8 and Remark 5.9 there); Theorem 2 there is an XOR lemma in M2 for total functions, proved with a potential along one path of the protocol tree, and does not apply to `INBA`.
- The league problem `NBA` is due to Orlitsky [Orl90, Orl91]; the amortized protocol for its direct sum is from [FKNN95].
- Tools: fractional chromatic number and LP duality [SU97], support functions and the separation theorem.

## References

- [FKNN95] T. Feder, E. Kushilevitz, M. Naor, N. Nisan. Amortized communication complexity. SIAM J. Comput. 24(4), 1995.
- [HK17] I. Hazan, E. Kushilevitz. Two-party direct-sum questions through the lens of multiparty communication complexity. DISC 2017, LIPIcs 91, 26:1–26:15 (conference version).
- [Orl90] A. Orlitsky. Worst-case interactive communication I: Two messages are almost optimal. IEEE Trans. Inf. Theory 36(5), 1990.
- [Orl91] A. Orlitsky. Worst-case interactive communication II: Two messages are not optimal. IEEE Trans. Inf. Theory 37(4), 1991.
- [SU97] E. R. Scheinerman, D. H. Ullman. Fractional Graph Theory. Wiley, 1997.
- [XOR] Y. Obuchi. Two XOR lemmas for deterministic communication in restricted models. Research note, 2026. Zenodo, https://doi.org/10.5281/zenodo.24968887. https://github.com/ObuchiYuki/deterministic-xor-lemmas

## How to cite

Use GitHub's "Cite this repository" button, or see [CITATION.cff](CITATION.cff).

> Yuki Obuchi. *A Deterministic Direct-Sum Lower Bound for the Partial Function INBA in the Broadcast Model, with Speakers that May Depend on the Inputs.* Research note, 2026. Zenodo. https://doi.org/10.5281/zenodo.24970474. https://github.com/ObuchiYuki/broadcast-inba-direct-sum

## Acknowledgments

The proofs, the text and the verifier were developed and checked with the help of AI assistants: Claude by Anthropic for drafting, the search for proofs and the checks, and Gemini by Google for the cross-family check.

## License

Code (`verify.py`): [MIT](LICENSE). Text (README, PROOF.md, STATEMENTS.md, `paper/`): [CC BY 4.0](LICENSE-docs).
