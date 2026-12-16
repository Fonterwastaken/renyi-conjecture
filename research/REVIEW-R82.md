# R82 — release gate, explicit mathematical status

OPEN. No complete proof or counterexample. The appropriate output is a partial-results research dossier, not a breakthrough announcement.

| Dependency | Status |
|---|---|
| F1 regular collisions | Lean verified |
| F2 compact-uniform escape | Lean verified both directions |
| F3 normalized factor compactness | Eremenko–Rubel Prop. 4.1 + human outer limit proof; not kernel-certified |
| F4 exact limit fiber transfer | Lean verified run 26 |
| F5 slow variation | human proof; not kernel-certified |
| F6 common-factor theory and tail rigidity | human proof with Grauert/Eremenko–Rubel dependency; not kernel-certified |
| F7 invariant self-map rigidity | nonaffine-to-affine step: human proof only; affine descent classification candidate in AffineDescent.lean |
| R51/R73 global symmetries of normalized limits | candidate LimitSymmetry.lean, new CI pending |
| R77 finite monodromy test | human proof only, finite covering hypothesis |
| R78 recurrent finite-type inner case | human proof only, explicit recurrence hypothesis |
| R79 bounded-singular-value inner factors | affine normalized limits only, not full classification |
| R81 affine descent | human proof, Lean candidate; existence of descent not proved |
| AS / general primitive transcendental case | OPEN |
| Complete general manuscript and theorem | not available |
| Independent specialist review and priority | not established |

Evidence: run 26 at 697dffc02ca272bcebc29c0fd5fc7dbf95c89f5e passed 54 distinct declarations with standard axiom dependencies (108 printed audit lines). https://github.com/Fonterwastaken/renyi-conjecture/actions/runs/49811235999

Research decision: the next genuinely decisive obligation is a proof or counterexample for AS, or a mechanism ruling out a primitive transcendental g with affine limits. Proving more conditional consequences alone does not close it. The new monodromy test is an exact tool but does not imply a return to the original normalized factor. No external submission was made.
