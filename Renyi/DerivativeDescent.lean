import Renyi.AffineDescent

namespace Renyi
set_option autoImplicit false

/-! Integration of a scalar derivative step. This does not assert that a
general logarithmic derivative quotient is rational or constant. -/

theorem affine_step_of_derivative_scalar_step (g : ℂ → ℂ) (T a : ℂ)
    (hg : Differentiable ℂ g)
    (hstep : ∀ z, deriv g (z + T) = a * deriv g z) :
    ∃ b : ℂ, ∀ z, g (z + T) = a * g z + b := by
  let h : ℂ → ℂ := fun z => g (z + T) - a * g z
  have hd : Differentiable ℂ h :=
    (hg.comp (differentiable_id.add_const T)).sub (hg.const_mul a)
  have hz : ∀ z, deriv h z = 0 := by
    intro z
    have h1 : HasDerivAt (fun x : ℂ => g (x + T)) (deriv g (z + T)) z := by
      simpa [Function.comp_def] using
        ((hg (z + T)).hasDerivAt.comp z ((hasDerivAt_id z).add_const T))
    have h2 : HasDerivAt (fun x : ℂ => a * g x) (a * deriv g z) z :=
      (hg z).hasDerivAt.const_mul a
    change deriv (fun x : ℂ => g (x + T) - a * g x) z = 0
    rw [(h1.sub h2).deriv, hstep z, sub_self]
  refine ⟨h 0, ?_⟩
  intro z
  have he := is_const_of_deriv_eq_zero hd hz z 0
  change g (z + T) - a * g z = h 0 at he
  linear_combination he

theorem derivative_scalar_step_classification
    (f g : ℂ → ℂ) (T a : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hnf : Nonconstant f) (hng : Nonconstant g)
    (hT : T ≠ 0) (ha : a ≠ 0)
    (hp : HasPeriod (f ∘ g) T)
    (hnp : ∀ S : ℂ, S ≠ 0 → ¬ HasPeriod g S)
    (hstep : ∀ z, deriv g (z + T) = a * deriv g z) :
    a = 1 ∧ ∃ b : ℂ, b ≠ 0 ∧ TranslationStep g T b ∧ HasPeriod f b := by
  obtain ⟨b, hb⟩ := affine_step_of_derivative_scalar_step g T a hg hstep
  obtain ⟨h1, h2, h3, h4⟩ := affine_descent_nonperiodic_translation
    f g T a b hf hg hnf hng hT ha hp hnp hb
  exact ⟨h1, b, h2, h3, h4⟩

#print axioms affine_step_of_derivative_scalar_step
#print axioms derivative_scalar_step_classification
end Renyi
