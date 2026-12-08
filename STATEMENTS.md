# Statements and check levels

Check levels count independent adversarial checks by AI agents: "same-family" means checkers built on the same model family as the derivation (Claude by Anthropic); "cross-family" means a checker built on a different model family (Gemini by Google). No statement has been reviewed by a human expert, and none is formalized in Lean. Numbering follows [PROOF.md](PROOF.md).

All statements are for deterministic protocols in the Broadcast Model M2 of [HK17] (conference version), worst-case cost, and correctness on all inputs satisfying the promise. The readings (R1), (R1′), (A1), (R2) are defined in Section 1.1 of PROOF.md.

| Statement | Hypotheses | Check level |
|---|---|---|
| Theorem 1: `a + c_B·b ≥ ℓ·log₂((2 + n ln 2)/(2 + ln 2)) ≥ ℓ(log₂ n − 1.96)`, `T ≥ ℓ(log₂ n − 1.96)/2.06` | reading (R1) (includes (R1′) and (A1)); `n, ℓ ≥ 1` | same-family 1 / cross-family 1 |
| Lemma 3.1 (structure of a step under (R1)) | reading (R1) | same-family 1; the cross-family check of Theorem 1 confirmed its use |
| Remark 1.2: every Bob broadcasts at least one bit under (R1), so `T ≥ ℓ`; thresholds `n ≥ 14`, `n ≥ 17` | reading (R1) | argument: checks of the text (both families); thresholds: same-family 1 / cross-family 1 |
| Theorem 2(i): nonempty set `D` of pairs, `χ_f(G_D)` | reading (R1); `D ≠ ∅` | same-family 1 / cross-family 1 |
| Theorem 2(ii): XOR and direct sum have the same minimum cost; same bounds | reading (R1) | same-family 1 (same bounds) / cross-family 1 (equality of the costs) |
| Theorem 2(iii): model M3 | as described in Section 1.1 | same-family 1 / cross-family 1 |
| Theorem 2(iv): `2a + c_B·b ≥ ℓ·log₂((2 + n ln 2)/(2 + ln 2)) − 1` | reading (R2) | same-family 1 / cross-family 1 |
| Theorem 3: `a + (1 + log₂ 240)·b ≥ ℓ·log₂ n`, `T ≥ ℓ·log₂ n/8.91` (with Lemma A.5) | reading (A1) | same-family 1 / cross-family 1 |
| Comparison of Theorems 1 and 3 (larger as a bound on `T` for `n ≥ 2`; neither contains the other as an inequality in `a, b`) | — | same-family 2 |
| Proposition 4: `D_2(INBA^3) ≤ 8 < 9 = 3·D_2(INBA)` for eight names | reading (A1) | same-family 2 / cross-family 2 (each ran the protocol on all 1,404,928 promise inputs) |
| Remark 4.4(i), (ii): examples for the constants | — | same-family 1 / cross-family 1 (values recomputed by verify.py) |
| Remark 4.6: small exact values | readings as stated there | computations by independent implementations; the (A1) values are recomputed by verify.py |
| The English text of the note | — | checked once in each family by re-deriving every step from the text alone (main text and Appendix A) |

What verify.py does is listed in the README; it checks small instances and the arithmetic, not the theorems.
