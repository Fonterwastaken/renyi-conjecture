import Renyi.Basic

namespace Renyi
set_option autoImplicit false

/-! Exact algebraic identity for the quadratic alternative.
This is the necessity direction of a special AS relation, not the general AS theorem. -/

theorem quadratic_step_algebraic_relation (g h : ℂ → ℂ) (a b T K : ℂ)
    (hg : ∀ z, g z = a * (h z)^2 + b)
    (hh : TranslationStep h T K) :
    ∀ z, (g (z + T) - g z - a * K^2)^2 =
      4 * a * K^2 * (g z - b) := by
  intro z
  rw [hg (z + T), hg z, hh z]
  ring

theorem quadratic_nat_step_algebraic_relation (g h : ℂ → ℂ) (a b T K : ℂ)
    (hg : ∀ z, g z = a * (h z)^2 + b)
    (hh : TranslationStep h T K) (n : ℕ) :
    ∀ z, (g (z + (n : ℂ) * T) - g z - a * ((n : ℂ) * K)^2)^2 =
      4 * a * ((n : ℂ) * K)^2 * (g z - b) := by
  exact quadratic_step_algebraic_relation g h a b ((n : ℂ) * T)
    ((n : ℂ) * K) hg (fun z => translation_nat h T K hh z n)

#print axioms quadratic_step_algebraic_relation
#print axioms quadratic_nat_step_algebraic_relation
end Renyi
