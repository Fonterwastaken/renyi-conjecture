import Renyi.Basic

namespace Renyi
set_option autoImplicit false

/-- Set-theoretic descent; holomorphic descent is a separate analytic result. -/
theorem descent_on_surjective (g h : ℂ → ℂ)
    (hs : Function.Surjective g)
    (hf : ∀ z w, g z = g w → h z = h w) :
    ∃ A : ℂ → ℂ, ∀ z, h z = A (g z) := by
  classical
  let s : ℂ → ℂ := fun u => Classical.choose (hs u)
  have ss : ∀ u, g (s u) = u := fun u => Classical.choose_spec (hs u)
  refine ⟨fun u => h (s u), ?_⟩
  intro z
  exact hf z (s (g z)) (ss (g z)).symm

theorem invariant_descent (f g A : ℂ → ℂ) (T : ℂ)
    (hs : Function.Surjective g) (hp : HasPeriod (f ∘ g) T)
    (hd : ∀ z, g (z + T) = A (g z)) :
    ∀ w, f (A w) = f w := by
  intro w
  obtain ⟨z, rfl⟩ := hs w
  rw [← hd]
  exact hp z

theorem affine_translation (g : ℂ → ℂ) (T b : ℂ)
    (h : ∀ z, g (z + T) = 1 * g z + b) :
    TranslationStep g T b := by
  intro z
  simpa using h z

theorem local_degree_unit (m n : ℕ) (h : m = 1) : m * n = n := by
  simp [h]

#print axioms descent_on_surjective
#print axioms invariant_descent
#print axioms affine_translation
#print axioms local_degree_unit
end Renyi
