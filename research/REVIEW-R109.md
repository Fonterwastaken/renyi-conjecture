# R109 release audit — OPEN

- Run 42: all 85 declarations verified, no nonstandard dependencies. https://github.com/Fonterwastaken/renyi-conjecture/actions/runs/49885635475
- Run 43 failed on two concrete CollisionPower proof issues; corrected at f398354244be9bb1ba8141a4c9026c017d63f720, new CI required.
- R107 explicitly disproves deriving AS from absence of unequal-modulus shift collisions even with escape, slow variation, affine limits and properness.
- R108: candidate full classification for polynomial first difference at a composite period. Human proof using exact fiber rigidity, two omitted values, Schottky/Montel and Cauchy growth; not independent review or a general proof.
- ShiftFiberOmission.lean: three candidate declarations covering exact local omission and quadratic collision location. CI pending.
- F1/F2/F4, conditional F5, outer compact bounds with explicit Picard premise, affine F7, invariant finite-order and exact limit injection: kernel verified.
- F3 inner normality, F6 analytic common-factor existence, general F7, R91 residue elimination and R108 global argument: incomplete kernel formalization.
- General AS/DA and theorem asserting Renyi.Conjecture: unproved. No complete publication or breakthrough claim. No independent review, priority determination or external submission.
