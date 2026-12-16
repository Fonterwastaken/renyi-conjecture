import Renyi.RegularOmission

open Set Metric

namespace Renyi
set_option autoImplicit false

/-! Discrete crossing estimates and the simultaneous two-value omission
implication. Complex distortion and Schottky estimates are not asserted here. -/

theorem norm_increment_sum_bound
    (b : ℕ → ℂ) (a N : ℕ) (L : ℝ)
    (h : ∀ i : ℕ, i < N → ‖b (a+i+1) - b (a+i)‖ ≤ L) :
    ‖b (a+N)‖ ≤ ‖b a‖ + (N : ℝ)*L := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hp := ih (fun i hi => h i (by omega))
    have hstep := h N (Nat.lt_succ_self N)
    have ht := norm_add_le (b (a+N)) (b (a+N+1)-b (a+N))
    have he : b (a+N) + (b (a+N+1)-b (a+N)) = b (a+N+1) := by abel
    rw [he] at ht
    rw [Nat.cast_succ]
    have hn : a+N.succ = a+N+1 := by omega
    rw [hn]
    linarith

theorem crossing_forces_large_increment
    (b : ℕ → ℂ) (a N : ℕ) (L : ℝ)
    (hcross : ‖b a‖ + (N : ℝ)*L < ‖b (a+N)‖) :
    ∃ i : ℕ, i < N ∧ L < ‖b (a+i+1) - b (a+i)‖ := by
  by_contra hn
  push_neg at hn
  have hb := norm_increment_sum_bound b a N L
    (fun i hi => le_of_not_gt (hn i hi))
  exact (not_lt_of_ge hb) hcross

theorem two_regular_shift_values_omitted
    (f g : ℂ → ℂ) (T S₁ S₂ z : ℂ) (r δ₁ δ₂ : ℝ) (K : Set ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hnf : Nonconstant f) (hng : Nonconstant g)
    (hT : HasPeriod (f ∘ g) T)
    (hS₁ : HasPeriod (f ∘ g) S₁) (hS₂ : HasPeriod (f ∘ g) S₂)
    (hnp : ¬ HasPeriod g T)
    (hreg : deriv (f ∘ g) z ≠ 0)
    (hr : 0 < r)
    (huniq : ∀ v ∈ closedBall z r, f (g v) = f (g z) → v = z)
    (hbar₁ : ∀ v ∈ sphere z r, δ₁ ≤ ‖g (v+S₁) - g (z+S₁)‖)
    (hbar₂ : ∀ v ∈ sphere z r, δ₂ ≤ ‖g (v+S₂) - g (z+S₂)‖)
    (hsmall : ∀ w ∈ K, ‖g (w+T) - g w‖ < min δ₁ δ₂ / 2) :
    g (z+S₁) ∉ g '' K ∧ g (z+S₂) ∉ g '' K := by
  constructor
  · apply regular_shift_fiber_omission_without_zero_set f g T S₁ z r δ₁ K
      hf hg hnf hng hT hS₁ hnp hreg hr huniq hbar₁
    intro w hw
    exact (hsmall w hw).trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  · apply regular_shift_fiber_omission_without_zero_set f g T S₂ z r δ₂ K
      hf hg hnf hng hT hS₂ hnp hreg hr huniq hbar₂
    intro w hw
    exact (hsmall w hw).trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))

#print axioms norm_increment_sum_bound
#print axioms crossing_forces_large_increment
#print axioms two_regular_shift_values_omitted
end Renyi
