# Proof blueprint — reviewable research draft, R58

**Status: OPEN.** No proof of the general conjecture is asserted. This document distinguishes a complete proposed proof of a restricted theorem from the remaining global statement. Not a publication submission or priority claim.

## 1. Exact target

For nonconstant entire f,g with nonconstant F=f∘g having a nonzero period, show that g is periodic, or g has a nonzero additive step with matching period of f, or g=P∘h where P is quadratic, h has a nonzero additive step, and f∘P has the matching period. The quadratic polynomial case is included by affine h. This matches Eremenko's formulation dated 21 July 2025. The period of an alternative need not be the initially given period T.

The equivalent algebraic-shift condition AS is: for some integer M≥1, the pair (g(z+MT),g(z)) is algebraically dependent over C. See R58 for the two implications, conditional on the cited classical complex-analytic theorems. AS remains unproved.

## 2. Foundation and dependencies

F1. Regular collision: two entire right factors with equal composition and equal value at a regular outer preimage are identical. Formalized in AnalyticCollision.lean; run 19 passed.

F2. Escape: for nonperiodic g, g(z+nT)→∞ locally uniformly as |n|→∞. Proof in R01-D/R28. Uses discreteness of fibers and F1, not growth restrictions.

F3. Normalized right factors: affine-normalize at two points with distinct F-values. Eremenko–Rubel Prop. 4.1 gives relative compactness with nonconstant entire limits; the Rouché/maximum-principle argument makes the normalized outer factors normal as well. F=phi∘H. R02.

F4. Exact limit transfer: H(z)=H(w) implies equality of the corresponding g-shifts at z,w for all sufficiently late indices in the convergent subsequence, by Rouché and discreteness of F-fibers. R02-B. This does NOT give a uniform index for all z,w.

F5. Slow variation: g(z+nT)/g(nT)→1 locally uniformly; normalized scale divided by center tends to zero by F2–F3 and nonconstancy of f. R03.

F6. Greatest common right factor: Eremenko–Rubel Theorem 1.1 and §2 give the pure one-dimensional/perfect part of the intersection of the relations. This is not the full set-theoretic intersection at isolated coincidences. R27.

F7. Invariant holomorphic self-map on C or C*: rigidity via Pólya–Clunie and lifting in R57, or Bergweiler in R27. The theorem on the least common left multiple is Eremenko–Rubel Theorem 1.2. These cited results must be formally integrated or separately proved if a kernel certificate is required.

## 3. Complete candidate restricted theorem for review

Statement: if for every a∈C and M≥2 the bounded-degree critical stratum C(a,M)={w:f(w)=a,2≤e(f,w)≤M} is finite, then the Rényi alternatives hold, in fact only periodic or translational g. In the latter case f' is zero-free.

Proof:
1. Assume g nonperiodic. Fix z and d=e(F,z). Multiplicativity gives e(g_n,z)e(f,g_n(z))=d. By F2 and finiteness of C(F(z),d), the outer local degree is 1 for every sufficiently late n (if d=1 this is immediate).
2. Let h_N be the common right factor of all n≥N. Its fiber relation is contained in the relation of h_(N+1), which is the shifted relation of h_N by the universal property. This gives h_N(z+T)=A(h_N(z)), with A holomorphic on h_N(C) by local branched-coordinate descent. Because F factors through h_N, A preserves the nonconstant outer factor. By F7 A is an automorphism, so the relations of h_N and h_(N+1) coincide. Hence every analytic curve germ in all sufficiently late E_{g_n} belongs to E_g.
3. At the fixed z, use a local coordinate t with F=F(z)+t^d. For late n, all d root-of-unity branches of E_F at (z,z) are in E_{g_n}, since the outer local degree is 1. Step 2 propagates them to E_g. Therefore e(g,z)=d and e(f,g(z))=1. This is true for every z.
4. Any collision g(z+kT)=g(z) for k≠0 would now be regular for f and would make g periodic by F1. Thus D(z)=g(z+T)-g(z) and D(z+T)+D(z) are zero-free. Little Picard gives D(z+T)/D(z)=lambda constant, since it omits 0,-1. If lambda≠1, the two-sided geometric orbit either repeats (root of unity) or has a finite accumulation point of distinct values, contradicting periodicity of F and discreteness of the f-fiber. So D is T-periodic.
5. If D nonconstant, choose z* with D'(z*)≠0. The functions [g(w+nT)-g(z*+(n+1)T)]/n converge locally uniformly to D(w)-D(z*). Rouché produces w_n→z* satisfying equality of the two g-values; F(w_n)=F(z*) forces w_n=z* eventually. But the numerator at z* is -D(z*)≠0. Contradiction. Thus D=K≠0. Identity on the open image of g gives f(w+K)=f(w).
6. A critical point of periodic f would have infinitely many translates of the same local degree in its fiber, contrary to the hypothesis. Thus f' has no zeros. QED.

This is a candidate complete human-readable proof of a restricted theorem, relying on the stated classical foundations. It is not a full Lean proof; only F1 and arithmetic/consequences have been formalized. See R27, R38 and R57 for details.

## 4. Exact missing global step

AS would finish the general proof using R01-A/B and R58. Equivalent practical targets: eliminate transcendental primitive shift families; produce an algebraic relation after a suitable multiple of T; or construct a genuine counterexample. R56 excludes some high-degree polynomial-plus-periodic cases, not all. R57 supplies a sufficient condition via a nonperiodic common left multiple, but no universal existence theorem. R42 shows mixed recurrent degrees cannot be discarded; R37-D gives a valid quadratic example with mixed ramification. The universal finite-component-orbit property is false (R12).

## 5. Formalization roadmap ordered by mathematical dependency

A. F1: done; exact run 19. New ShiftCollision module formalizes the two-shift regular collision implication; check its own CI.
B. F2: prove locally uniform escape using compact disks, discrete fibers, and the inverse/identity theorem. Requires a careful topological statement about fibers.
C. F3–F5: normalized right-factor normality (Montel plus exceptional-value extension), outer compactness, exact Rouché transfer and slow variation.
D. F6–F7: analytic equivalence relations, perfect-part common factor theorem, Pólya–Clunie or alternative self-map rigidity; analytic descent on C and C*. These are substantial library gaps, not just syntax.
E. Restricted theorem of §3: local ramification multiplicativity, root-of-unity local relations, Picard and the final difference argument.
F. AS: mathematical proof or counterexample, currently absent. Only after it is established should a final manuscript and complete kernel proof of the general conjecture be labeled as such.

## 6. Release gate

- [x] Exact target defined in Lean and aligned with Eremenko's stated alternatives.
- [x] Run 19 at commit 5ed1afc735ad952ce30fa77bcde09e1060616a3a compiled 37 distinct theorems (74 axiom lines including duplicate audit during build and explicit audit). Only standard Lean axioms were reported.
- [x] Eremenko–Rubel Theorems 1.1/1.2 and Prop. 4.1 checked against the accessible original text.
- [x] Explicit restricted proof and gap statement consolidated.
- [ ] New ShiftCollision.lean CI and audit at its own commit.
- [ ] Independent expert review of the analytic foundations, cited theorem hypotheses and restricted proof.
- [ ] AS or a genuine counterexample.
- [ ] Complete analytic manuscript for the general claim.
- [ ] Complete kernel verification of the general target (if advertised as formalized).
- [ ] Priority search and independent review.

No external submission made. The dossier may be used for targeted criticism of explicitly partial results, not an announcement of a verified breakthrough.
