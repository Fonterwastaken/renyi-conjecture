import Renyi.CollisionPower

namespace Renyi
set_option autoImplicit false

/-! Algebraic endpoints of the trace argument for commensurable exponential modes.
The existence of logarithmic collision sequences and the algebraic trace
argument are not asserted by these lemmas. -/

theorem trace_coefficients_force_negative_one
    (a a₁ l s C η : ℂ)
    (ha : a ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0)
    (h₁ : C*s = 1-η)
    (h₂ : a*l*s + (1-η)*a₁ = C*(a*l*s^2/2+a₁*s)) :
    η = -1 := by
  have hp : a*l*s*(1+η) = 0 := by
    linear_combination 2*h₂ + (a*l*s+2*a₁)*h₁
  have he := (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (mul_ne_zero ha hl) hs)
  linear_combination he

theorem unit_phase_collision_equation_impossible
    (m L s : ℂ)
    (hm : ‖m‖ = 1)
    (hnear : 1 ≤ ‖m+1‖)
    (hlarge : 4 < ‖L‖*‖s‖)
    (he : 2*(m-1) = L*s*(m+1)) :
    False := by
  have hb : ‖m-1‖ ≤ 2 := by
    calc
      ‖m-1‖ ≤ ‖m‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hm,norm_one]; norm_num
  have hnorm := congrArg (fun z : ℂ => ‖z‖) he
  simp only [norm_mul] at hnorm
  have htwo : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [htwo] at hnorm
  have hpos : 0 ≤ ‖L‖*‖s‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc : ‖L‖*‖s‖ ≤ ‖L‖*‖s‖*‖m+1‖ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hnear hpos
  nlinarith

#print axioms trace_coefficients_force_negative_one
#print axioms unit_phase_collision_equation_impossible
end Renyi
