# R115 — release gate (P0 OPEN)

- The exact target is Renyi.Conjecture in Renyi/Basic.lean, a definition, not an established theorem.
- Run 46 verified all 94 declarations. Run 47 has one elaboration error in CrossingOmission (line 35); corrected at d632cd4ed1061aec9a12596e62b118c722e6f4b9, confirm full CI. No new custom assumptions or proof placeholders added.
- R115 gives a complete candidate human proof for g=P+Q exp(λz) with polynomial P,Q, Q≠0, λ≠0. In particular it closes the d≥2 regime for a single exponential term. It depends on R03, R72, R105, R108 and classical complex analysis; not a kernel certificate.
- P0: AS/DA for arbitrary entire factors remains unproved. Multiple exponential frequencies and arbitrary infinite-dimensional shift span remain open; the low-growth and equal-growth cases of R114 are not disposed of.
- P1: full formalization missing for F3, F6, general self-map rigidity, algebraic normalization/residue, and all global candidate theorems including R115. No unconditional Renyi.Conjecture proof.
- P2: independent specialist review and originality/priority verification missing.
- P3: full conjecture announcement BLOCKED. No external submission. A partial-results manuscript could be prepared after independent review, clearly identifying its restricted hypotheses.

Do not infer proximity to a proof from the number of declarations. This iteration removes a definite subclass, not a known finite fraction of the open problem.
