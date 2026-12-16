import Renyi.DerivativeDescent

namespace Renyi
set_option autoImplicit false

/-! A direct algebraic equation from an explicit square representation and
a differential relation. This does not establish those hypotheses in general. -/

theorem derivative_of_square_representation (g h : ℂ → ℂ) (a b : ℂ)
    (hh : Differentiable ℂ h)
    (hrep : ∀ z, g z = a * (h z)^2 + b) :
    ∀ z, deriv g z = 2 * a * h z * deriv h z := by
  intro z
  have he : g = (fun x : ℂ => a * (h x)^2 + b) := funext hrep
  have hd := (((hh z).hasDerivAt.pow 2).const_mul a).add_const b
  rw [he, hd.deriv]
  ring

theorem quadratic_differential_shift_relation (g h : ℂ → ℂ) (a b S : ℂ)
    (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (hn : ∀ z, h z ≠ 0 → deriv g (z + S) - deriv g z =
      2 * a * deriv h z)
    (hz : ∀ z, h z = 0 → deriv g (z + S) - deriv g z =
      2 * a * deriv h z)
    (hrep : ∀ z, g z = a * (h z)^2 + b) :
    ∃ c : ℂ, ∀ z, (g (z + S) - g z - c)^2 =
      4 * a * (g z - b) := by
  let U : ℂ → ℂ := fun z => g (z + S) - g z - (2 * a) * h z
  have hd : Differentiable ℂ U :=
    ((hg.comp (differentiable_id.add_const S)).sub hg).sub
      (hh.const_mul (2 * a))
  have hd0 : ∀ z, deriv U z = 0 := by
    intro z
    have h1 : HasDerivAt (fun x : ℂ => g (x + S)) (deriv g (z + S)) z := by
      simpa [Function.comp_def] using
        ((hg (z + S)).hasDerivAt.comp z ((hasDerivAt_id z).add_const S))
    have h2 := (hh z).hasDerivAt.const_mul (2 * a)
    have he : deriv g (z + S) - deriv g z = 2 * a * deriv h z := by
      by_cases h0 : h z = 0
      · exact hz z h0
      · exact hn z h0
    change deriv (fun x : ℂ => g (x + S) - g x - (2 * a) * h x) z = 0
    rw [((h1.sub (hg z).hasDerivAt).sub h2).deriv, he, sub_self]
  refine ⟨U 0, ?_⟩
  intro z
  have he := is_const_of_deriv_eq_zero hd hd0 z 0
  change g (z + S) - g z - (2 * a) * h z = U 0 at he
  have he' : g (z + S) - g z - U 0 = 2 * a * h z := by
    linear_combination he
  rw [he', hrep z]
  ring

#print axioms derivative_of_square_representation
#print axioms quadratic_differential_shift_relation
end Renyi
