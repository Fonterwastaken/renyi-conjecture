import Renyi.OuterFactorBound

open Filter Set Metric
open scoped Topology

namespace Renyi
set_option autoImplicit false

theorem invariant_iterate_fiber (f A : ℂ → ℂ)
    (h : ∀ z, f (A z) = f z) (n : ℕ) (z : ℂ) :
    f (A^[n] z) = f z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', h, ih]

theorem entire_iterate (A : ℂ → ℂ) (hA : Differentiable ℂ A) (n : ℕ) :
    Differentiable ℂ (A^[n]) := by
  induction n with
  | zero => exact differentiable_id
  | succ n ih =>
    rw [Function.iterate_succ]
    exact ih.comp hA

theorem invariant_fixed_point_iterates_bounded
    (f A : ℂ → ℂ) (p : ℂ)
    (hf : Differentiable ℂ f) (hnf : Nonconstant f)
    (hA : Differentiable ℂ A) (h : ∀ z, f (A z) = f z)
    (hp : A p = p) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
      ∀ n : ℕ, ∀ z ∈ ball p s, A^[n] z ∈ closedBall p r := by
  obtain ⟨r,hr,hbar⟩ := entire_fiber_sphere_barrier f p hf hnf
  let B : Set ℂ := f '' sphere p r
  have hB : IsCompact B := (isCompact_sphere _ _).image hf.continuous
  have hnotB : f p ∉ B := by
    rintro ⟨v,hv,he⟩
    exact hbar v (mem_sphere.mp hv) he
  have hU : f ⁻¹' Bᶜ ∈ 𝓝 p :=
    (hB.isClosed.isOpen_compl.preimage hf.continuous).mem_nhds hnotB
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r,s,hr,hs,?_⟩
  intro n z hz
  have hfix : A^[n] p = p := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hp]
  by_contra hn
  have hdist : Continuous (fun x : ℂ => dist (A^[n] x) p) :=
    (entire_iterate A hA n).continuous.dist continuous_const
  have hl : dist (A^[n] p) p ≤ r := by rw [hfix, dist_self]; exact hr.le
  have hh : r ≤ dist (A^[n] z) p := by
    have hh' : ¬ dist (A^[n] z) p ≤ r := hn
    exact le_of_lt (lt_of_not_ge hh')
  obtain ⟨v,hv,he⟩ := (convex_ball p s).isPreconnected.intermediate_value₂
    (mem_ball_self hs) hz hdist.continuousOn continuousOn_const hl hh
  have hfv : f v ∉ B := hsub hv
  exact hfv ⟨A^[n] v, mem_sphere.mpr he, invariant_iterate_fiber f A h n v⟩

theorem invariant_map_iterate_nonconstant
    (f A : ℂ → ℂ) (hnf : Nonconstant f)
    (h : ∀ z, f (A z) = f z) (n : ℕ) :
    Nonconstant (A^[n]) := by
  obtain ⟨x,y,hxy⟩ := hnf
  refine ⟨x,y,?_⟩
  intro he
  apply hxy
  calc
    f x = f (A^[n] x) := (invariant_iterate_fiber f A h n x).symm
    _ = f (A^[n] y) := congrArg f he
    _ = f y := invariant_iterate_fiber f A h n y

theorem invariant_map_bounded_regular_orbit_repetition
    (f A : ℂ → ℂ) (z : ℂ) (K : Set ℂ)
    (hf : Differentiable ℂ f) (hnf : Nonconstant f)
    (hA : Differentiable ℂ A) (h : ∀ x, f (A x) = f x)
    (hz : deriv f z ≠ 0) (hK : IsCompact K)
    (hb : ∀ n : ℕ, A^[n] z ∈ K) :
    ∃ m n : ℕ, m ≠ n ∧ A^[m] = A^[n] := by
  classical
  by_contra hno
  have hi : Function.Injective (fun n : ℕ => A^[n] z) := by
    intro m n he
    by_contra hmn
    have hm := entire_iterate A hA m
    have hn := entire_iterate A hA n
    have hcomp : f ∘ (A^[m]) = f :=
      funext (fun x => invariant_iterate_fiber f A h m x)
    have hreg : deriv f (A^[m] z) ≠ 0 :=
      regular_outer_of_regular_composite f (A^[m]) z hf hm (by rw [hcomp]; exact hz)
    have hEq : A^[m] = A^[n] :=
      entire_regular_collision f (A^[m]) (A^[n]) z hf hm hn
        (fun x => (invariant_iterate_fiber f A h m x).trans
          (invariant_iterate_fiber f A h n x).symm) he hreg
    exact hno ⟨m,n,hmn,hEq⟩
  have hesc := injective_entire_fiber_avoids_compact f
    (fun n : ℕ => A^[n] z) (f z) K hf hnf hi
    (fun n => invariant_iterate_fiber f A h n z) hK
  obtain ⟨n,hn⟩ := hesc.exists
  exact hn (hb n)

theorem invariant_fixed_point_finite_order
    (f A : ℂ → ℂ) (p : ℂ)
    (hf : Differentiable ℂ f) (hnf : Nonconstant f)
    (hA : Differentiable ℂ A) (h : ∀ z, f (A z) = f z)
    (hp : A p = p) :
    ∃ k : ℕ, 0 < k ∧ A^[k] = id := by
  obtain ⟨r,s,hr,hs,hb⟩ := invariant_fixed_point_iterates_bounded f A p hf hnf hA h hp
  obtain ⟨z,hz,hreg⟩ := entire_regular_point_in_ball f p s hf hnf hs
  obtain ⟨m,n,hmn,he⟩ := invariant_map_bounded_regular_orbit_repetition
    f A z (closedBall p r) hf hnf hA h hreg (isCompact_closedBall _ _)
    (fun n => hb n z hz)
  have hc : ∀ i j : ℕ, i < j → A^[i] = A^[j] →
      ∃ k : ℕ, 0 < k ∧ A^[k] = id := by
    intro i j hij hij'
    let k := j - i
    have hk : 0 < k := by dsimp [k]; omega
    have hki : k + i = j := by dsimp [k]; omega
    have hi := entire_iterate A hA i
    have hnc := invariant_map_iterate_nonconstant f A hnf h i
    have ha : AnalyticOnNhd ℂ (A^[i]) univ := fun x _ => hi.analyticAt x
    rcases ha.is_constant_or_isOpen isPreconnected_univ with hconst | hopen
    · obtain ⟨c,hc⟩ := hconst
      obtain ⟨x,y,hxy⟩ := hnc
      exact False.elim (hxy ((hc x (mem_univ x)).trans (hc y (mem_univ y)).symm))
    · have hO : IsOpen ((A^[i]) '' univ) := hopen univ Subset.rfl isOpen_univ
      have hm : (A^[i]) 0 ∈ (A^[i]) '' univ := ⟨0,mem_univ _,rfl⟩
      have heq : ∀ᶠ u in 𝓝 ((A^[i]) 0), (A^[k]) u = id u := by
        filter_upwards [hO.mem_nhds hm] with u hu
        obtain ⟨v,_,rfl⟩ := hu
        rw [← Function.iterate_add_apply, hki, ← hij']
        rfl
      have hka : AnalyticOnNhd ℂ (A^[k]) univ :=
        fun x _ => (entire_iterate A hA k).analyticAt x
      have hid : AnalyticOnNhd ℂ (id : ℂ → ℂ) univ :=
        fun x _ => differentiable_id.analyticAt x
      exact ⟨k,hk,hka.eq_of_eventuallyEq hid heq⟩
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact hc m n hlt he
  · exact hc n m hgt he.symm

theorem invariant_periodic_point_finite_order
    (f A : ℂ → ℂ) (p : ℂ) (l : ℕ)
    (hf : Differentiable ℂ f) (hnf : Nonconstant f)
    (hA : Differentiable ℂ A) (h : ∀ z, f (A z) = f z)
    (hl : 0 < l) (hp : A^[l] p = p) :
    ∃ k : ℕ, 0 < k ∧ A^[k] = id := by
  obtain ⟨m,hm,he⟩ := invariant_fixed_point_finite_order
    f (A^[l]) p hf hnf (entire_iterate A hA l)
    (fun z => invariant_iterate_fiber f A h l z) hp
  refine ⟨l*m, Nat.mul_pos hl hm, ?_⟩
  simpa only [Function.iterate_mul] using he

#print axioms invariant_iterate_fiber
#print axioms entire_iterate
#print axioms invariant_fixed_point_iterates_bounded
#print axioms invariant_map_iterate_nonconstant
#print axioms invariant_map_bounded_regular_orbit_repetition
#print axioms invariant_fixed_point_finite_order
#print axioms invariant_periodic_point_finite_order
end Renyi
