import Renyi.ExactLimitTransfer

open Filter Set Metric
open scoped Topology

namespace Renyi
set_option autoImplicit false

/-! A small displacement of an alternate preimage is forced to be zero by
the exact composite equation and a quantitative open mapping barrier. -/

theorem shift_fiber_small_increment_forces_zero
    (f g : ℂ → ℂ) (T S z w : ℂ) (r δ : ℝ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hnf : Nonconstant f) (hng : Nonconstant g)
    (hT : HasPeriod (f ∘ g) T) (hS : HasPeriod (f ∘ g) S)
    (hr : 0 < r)
    (huniq : ∀ v ∈ closedBall z r, f (g v) = f (g z) → v = z)
    (hbar : ∀ v ∈ sphere z r, δ ≤ ‖g (v+S) - g (z+S)‖)
    (hcol : g w = g (z+S))
    (hsmall : dist (g (w+T)) (g (z+S)) < δ / 2) :
    g (w+T) = g w := by
  let A : ℂ → ℂ := fun v => g (v+S)
  have hA : Differentiable ℂ A := hg.comp (differentiable_id.add_const S)
  have hnF : Nonconstant (f ∘ g) := entire_comp_nonconstant f g hf hg hnf hng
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
  have htarget : g (w+T) ∈ ball (A z) (δ / 2) := mem_ball.mpr hsmall
  obtain ⟨v,hv,he⟩ := hdiff.ball_subset_image_closedBall hr hbar
    (entire_not_locally_constant A z hA hnA) htarget
  have hFv : f (g v) = f (g z) := by
    calc
      f (g v) = f (A v) := (hS v).symm
      _ = f (g (w+T)) := congrArg f he
      _ = f (g w) := hT w
      _ = f (g (z+S)) := congrArg f hcol
      _ = f (g z) := hS z
  have hvz := huniq v hv hFv
  rw [hvz] at he
  exact he.symm.trans hcol.symm

theorem shift_fiber_omission_on_set
    (f g : ℂ → ℂ) (T S z : ℂ) (r δ : ℝ) (K : Set ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hnf : Nonconstant f) (hng : Nonconstant g)
    (hT : HasPeriod (f ∘ g) T) (hS : HasPeriod (f ∘ g) S)
    (hr : 0 < r)
    (huniq : ∀ v ∈ closedBall z r, f (g v) = f (g z) → v = z)
    (hbar : ∀ v ∈ sphere z r, δ ≤ ‖g (v+S) - g (z+S)‖)
    (hsmall : ∀ w ∈ K, g w = g (z+S) →
      dist (g (w+T)) (g (z+S)) < δ / 2)
    (hbad : ∀ w ∈ K, g (w+T) = g w → g w ≠ g (z+S)) :
    g (z+S) ∉ g '' K := by
  rintro ⟨w,hw,hcol⟩
  have he := shift_fiber_small_increment_forces_zero
    f g T S z w r δ hf hg hnf hng hT hS hr huniq hbar hcol (hsmall w hw hcol)
  exact hbad w hw he hcol

theorem quadratic_plus_periodic_collision_location
    (p : ℂ → ℂ) (T z : ℂ) (n : ℕ)
    (hp : HasPeriod p T) (hT : T ≠ 0) (hn : n ≠ 0)
    (hcol : (z+(n:ℂ)*T)^2 + p (z+(n:ℂ)*T) = z^2+p z) :
    2*z+(n:ℂ)*T = 0 := by
  have he := period_nat p T hp z n
  rw [he] at hcol
  have hprod : ((n:ℂ)*T)*(2*z+(n:ℂ)*T) = 0 := by
    linear_combination hcol
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hnC hT)

#print axioms shift_fiber_small_increment_forces_zero
#print axioms shift_fiber_omission_on_set
#print axioms quadratic_plus_periodic_collision_location
end Renyi
