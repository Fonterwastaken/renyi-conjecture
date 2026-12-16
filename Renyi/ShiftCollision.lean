import Renyi.LimitRigidity

namespace Renyi
set_option autoImplicit false

theorem critical_of_nonperiodic_collision (f g : ℂ → ℂ) (T z : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hp : HasPeriod (f ∘ g) T)
    (hnp : ¬ HasPeriod g T)
    (h0 : g (z + T) = g z) :
    deriv f (g z) = 0 := by
  by_contra hreg
  exact hnp (period_of_regular_collision f g T z hf hg hp h0 hreg)

theorem composite_critical_of_nonperiodic_collision (f g : ℂ → ℂ) (T z : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hp : HasPeriod (f ∘ g) T)
    (hnp : ¬ HasPeriod g T)
    (h0 : g (z + T) = g z) :
    deriv (f ∘ g) z = 0 := by
  by_contra hreg
  exact hnp (period_of_regular_composite_collision f g T z hf hg hp h0 hreg)

theorem period_of_two_regular_shift_collision (f g : ℂ → ℂ) (T S z : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (ht : HasPeriod (f ∘ g) T) (hs : HasPeriod (f ∘ g) S)
    (h0 : g (z + T) = g (z + S))
    (hreg : deriv f (g (z + T)) ≠ 0) :
    HasPeriod g (T - S) := by
  have ha : Differentiable ℂ (fun x : ℂ => g (x + T)) :=
    hg.comp (differentiable_id.add_const T)
  have hb : Differentiable ℂ (fun x : ℂ => g (x + S)) :=
    hg.comp (differentiable_id.add_const S)
  have he : (fun x : ℂ => g (x + T)) = (fun x : ℂ => g (x + S)) :=
    entire_regular_collision f (fun x => g (x + T)) (fun x => g (x + S))
      z hf ha hb
      (fun x => calc
        f (g (x + T)) = f (g x) := ht x
        _ = f (g (x + S)) := (hs x).symm)
      h0 hreg
  intro x
  have hh : g (x - S + T) = g (x - S + S) := congrFun he (x - S)
  have h1 : x - S + T = x + (T - S) := by ring
  have h2 : x - S + S = x := by ring
  rw [h1, h2] at hh
  exact hh

theorem distinct_regular_shifts (f g : ℂ → ℂ) (T S z : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (ht : HasPeriod (f ∘ g) T) (hs : HasPeriod (f ∘ g) S)
    (hnp : ¬ HasPeriod g (T - S))
    (hreg : deriv f (g (z + T)) ≠ 0) :
    g (z + T) ≠ g (z + S) := by
  intro h0
  exact hnp (period_of_two_regular_shift_collision f g T S z hf hg ht hs h0 hreg)

#print axioms critical_of_nonperiodic_collision
#print axioms composite_critical_of_nonperiodic_collision
#print axioms period_of_two_regular_shift_collision
#print axioms distinct_regular_shifts
end Renyi
