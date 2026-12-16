import Renyi.ShiftFiberOmission

open Filter Set Metric
open scoped Topology

namespace Renyi
set_option autoImplicit false

/-! Regularity of a composite orbit removes the finite-zero-set assumption
from the exact omission mechanism. -/

theorem regular_outer_at_period_shift
    (f g : ℂ → ℂ) (S z : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hS : HasPeriod (f ∘ g) S)
    (hreg : deriv (f ∘ g) z ≠ 0) :
    deriv f (g (z+S)) ≠ 0 := by
  let A : ℂ → ℂ := fun v => g (v+S)
  have hA : Differentiable ℂ A :=
    hg.comp (differentiable_id.add_const S)
  have hc : f ∘ A = f ∘ g := funext (fun x => hS x)
  exact regular_outer_of_regular_composite f A z hf hA (by rw [hc]; exact hreg)

theorem outer_fiber_separation_at_shift
    (f g : ℂ → ℂ) (S z u : ℂ) (r δ : ℝ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hnf : Nonconstant f) (hng : Nonconstant g)
    (hS : HasPeriod (f ∘ g) S)
    (hr : 0 < r)
    (huniq : ∀ v ∈ closedBall z r, f (g v) = f (g z) → v = z)
    (hbar : ∀ v ∈ sphere z r, δ ≤ ‖g (v+S) - g (z+S)‖)
    (hu : f u = f (g z))
    (hne : u ≠ g (z+S)) :
    δ / 2 ≤ dist u (g (z+S)) := by
  by_contra hn
  have hsmall : dist u (g (z+S)) < δ / 2 := lt_of_not_ge hn
  let A : ℂ → ℂ := fun v => g (v+S)
  have hA : Differentiable ℂ A :=
    hg.comp (differentiable_id.add_const S)
  have hnF : Nonconstant (f ∘ g) :=
    entire_comp_nonconstant f g hf hg hnf hng
  have hnA : Nonconstant A := by
    obtain ⟨x,y,hxy⟩ := hnF
    refine ⟨x,y,?_⟩
    intro he
    apply hxy
    calc
      (f ∘ g) x = f (A x) := (hS x).symm
      _ = f (A y) := congrArg f he
      _ = (f ∘ g) y := hS y
  have hdiff : DiffContOnCl ℂ A (ball z r) :=
    ⟨hA.differentiableOn,hA.continuous.continuousOn⟩
  have htarget : u ∈ ball (A z) (δ / 2) := mem_ball.mpr hsmall
  obtain ⟨v,hv,he⟩ := hdiff.ball_subset_image_closedBall hr hbar
    (entire_not_locally_constant A z hA hnA) htarget
  have hval : f (g v) = f (g z) := by
    calc
      f (g v) = f (A v) := (hS v).symm
      _ = f u := congrArg f he
      _ = f (g z) := hu
  have hvz := huniq v hv hval
  rw [hvz] at he
  exact hne he.symm

theorem regular_shift_fiber_increment_lower_bound
    (f g : ℂ → ℂ) (T S z w : ℂ) (r δ : ℝ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hnf : Nonconstant f) (hng : Nonconstant g)
    (hT : HasPeriod (f ∘ g) T)
    (hS : HasPeriod (f ∘ g) S)
    (hnp : ¬ HasPeriod g T)
    (hreg : deriv (f ∘ g) z ≠ 0)
    (hr : 0 < r)
    (huniq : ∀ v ∈ closedBall z r, f (g v) = f (g z) → v = z)
    (hbar : ∀ v ∈ sphere z r, δ ≤ ‖g (v+S) - g (z+S)‖)
    (hcol : g w = g (z+S)) :
    δ / 2 ≤ ‖g (w+T) - g w‖ := by
  have hregw : deriv f (g w) ≠ 0 := by
    rw [hcol]
    exact regular_outer_at_period_shift f g S z hf hg hS hreg
  have hne : g (w+T) ≠ g (z+S) := by
    intro he
    have hc : g (w+T) = g w := he.trans hcol.symm
    exact hnp (period_of_regular_collision f g T w hf hg hT hc hregw)
  have hu : f (g (w+T)) = f (g z) := by
    calc
      f (g (w+T)) = f (g w) := hT w
      _ = f (g (z+S)) := congrArg f hcol
      _ = f (g z) := hS z
  have hb := outer_fiber_separation_at_shift f g S z (g (w+T)) r δ
    hf hg hnf hng hS hr huniq hbar hu hne
  rw [dist_eq_norm, ← hcol] at hb
  exact hb

theorem regular_shift_fiber_omission_without_zero_set
    (f g : ℂ → ℂ) (T S z : ℂ) (r δ : ℝ) (K : Set ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hnf : Nonconstant f) (hng : Nonconstant g)
    (hT : HasPeriod (f ∘ g) T)
    (hS : HasPeriod (f ∘ g) S)
    (hnp : ¬ HasPeriod g T)
    (hreg : deriv (f ∘ g) z ≠ 0)
    (hr : 0 < r)
    (huniq : ∀ v ∈ closedBall z r, f (g v) = f (g z) → v = z)
    (hbar : ∀ v ∈ sphere z r, δ ≤ ‖g (v+S) - g (z+S)‖)
    (hsmall : ∀ w ∈ K, ‖g (w+T) - g w‖ < δ / 2) :
    g (z+S) ∉ g '' K := by
  rintro ⟨w,hw,hcol⟩
  exact (not_lt_of_ge (regular_shift_fiber_increment_lower_bound
    f g T S z w r δ hf hg hnf hng hT hS hnp hreg hr huniq hbar hcol))
    (hsmall w hw)

#print axioms regular_outer_at_period_shift
#print axioms outer_fiber_separation_at_shift
#print axioms regular_shift_fiber_increment_lower_bound
#print axioms regular_shift_fiber_omission_without_zero_set
end Renyi
