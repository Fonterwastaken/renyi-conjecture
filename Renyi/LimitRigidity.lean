import Renyi.AnalyticCollision

namespace Renyi
set_option autoImplicit false

theorem regular_outer_of_regular_composite (f g : ℂ → ℂ) (z : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : deriv (f ∘ g) z ≠ 0) : deriv f (g z) ≠ 0 := by
  intro hz
  apply h
  have hd := (hf (g z)).hasDerivAt.comp z (hg z).hasDerivAt
  rw [hd.deriv, hz, zero_mul]

theorem period_of_regular_composite_collision (f g : ℂ → ℂ) (T z : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hp : HasPeriod (f ∘ g) T)
    (h0 : g (z + T) = g z)
    (hreg : deriv (f ∘ g) z ≠ 0) : HasPeriod g T := by
  exact period_of_regular_collision f g T z hf hg hp h0
    (regular_outer_of_regular_composite f g z hf hg hreg)

theorem period_from_two_affine_symmetries (g : ℂ → ℂ) (a b c : ℂ)
    (ha : a ≠ 0)
    (h1 : ∀ z, g (a * z + b) = g z)
    (h2 : ∀ z, g (a * z + c) = g z) :
    HasPeriod g (c - b) := by
  intro z
  let w : ℂ := (z - b) / a
  have hw : a * w + b = z := by
    dsimp [w]
    field_simp [ha] <;> ring
  have hx : z + (c - b) = a * w + c := by
    calc
      z + (c - b) = (a * w + b) + (c - b) := by rw [hw]
      _ = a * w + c := by ring
  calc
    g (z + (c - b)) = g (a * w + c) := congrArg g hx
    _ = g w := h2 w
    _ = g (a * w + b) := (h1 w).symm
    _ = g z := congrArg g hw

#print axioms regular_outer_of_regular_composite
#print axioms period_of_regular_composite_collision
#print axioms period_from_two_affine_symmetries
end Renyi
