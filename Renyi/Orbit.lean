import Renyi.Basic

namespace Renyi
set_option autoImplicit false

theorem period_neg (F : ℂ → ℂ) (T : ℂ)
    (hp : HasPeriod F T) : HasPeriod F (-T) := by
  intro z
  have he : z + (-T) + T = z := by ring
  have hh := hp (z + (-T))
  rw [he] at hh
  exact hh.symm

theorem period_add (F : ℂ → ℂ) (T S : ℂ)
    (ht : HasPeriod F T) (hs : HasPeriod F S) :
    HasPeriod F (T + S) := by
  intro z
  calc
    F (z + (T + S)) = F ((z + T) + S) := by rw [add_assoc]
    _ = F (z + T) := hs (z + T)
    _ = F z := ht z

theorem period_of_square_lift (f g h : ℂ → ℂ) (a b T K : ℂ)
    (hg : ∀ z, g z = a * (h z)^2 + b)
    (hh : TranslationStep h T K)
    (hf : HasPeriod (fun u => f (a * u^2 + b)) K) :
    HasPeriod (f ∘ g) T := by
  intro z
  change f (g (z + T)) = f (g z)
  calc
    f (g (z + T)) = f (a * (h (z + T))^2 + b) := congrArg f (hg (z + T))
    _ = f (a * (h z + K)^2 + b) := by rw [hh z]
    _ = f (a * (h z)^2 + b) := hf (h z)
    _ = f (g z) := (congrArg f (hg z)).symm

theorem shift_collision_transfer (f g : ℂ → ℂ) (T L z w : ℂ)
    (ht : HasPeriod (f ∘ g) T) (hl : HasPeriod f L)
    (m n k : ℕ)
    (he : g (z + (m : ℂ) * T) =
      g (w + (n : ℂ) * T) + (k : ℂ) * L) :
    f (g z) = f (g w) := by
  calc
    f (g z) = f (g (z + (m : ℂ) * T)) := (fiber_orbit f g T ht z m).symm
    _ = f (g (w + (n : ℂ) * T) + (k : ℂ) * L) := congrArg f he
    _ = f (g (w + (n : ℂ) * T)) := period_nat f L hl _ k
    _ = f (g w) := fiber_orbit f g T ht w n

#print axioms period_neg
#print axioms period_add
#print axioms period_of_square_lift
#print axioms shift_collision_transfer
end Renyi
