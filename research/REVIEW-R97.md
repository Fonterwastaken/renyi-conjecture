# R97 release gate — OPEN

- Run 32 at 172ad63aef7a475e49b9195ca529642278149184 verified 66 distinct declarations, standard axiom dependencies (132 audit lines): https://github.com/Fonterwastaken/renyi-conjecture/actions/runs/49853126548
- F1 regular collisions, F2 uniform escape, F4 exact limit transfer and global limit symmetry, affine and scalar derivative descent, explicit quadratic differential identities: kernel verified.
- F5 slow variation: new three-theorem candidate in SlowVariation.lean, with explicit equicontinuity/local boundedness/escape premises; CI pending. F3 is still needed to discharge those premises for actual normalized factors.
- F6 common-factor theory, F7 general self-map rigidity, R87–R93 algebraic normalization and residue elimination: human arguments, not fully formalized.
- R94 finite-dimensional log-derivative orbit: candidate partial theorem, explicit hypotheses and torus proof. Independent review needed.
- General AS/DA and arbitrary primitive transcendental case: OPEN.
- Full general Lean theorem, independent review and priority verification: absent. No external submission.

Do not confuse an increasing count of conditional lemmas with proof of the open general theorem. The remaining mathematical priority is AS/DA or a counterexample, not merely adding auxiliary declarations.
