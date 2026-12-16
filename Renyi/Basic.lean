import Mathlib

/-! Algebraic consequences only. The analytic conjecture remains open. -/
namespace Renyi
set_option autoImplicit false

def HasPeriod (F : ℂ → ℂ) (T : ℂ) : Prop :=
  ∀ z, F (z + T) = F z

def TranslationStep (g : ℂ → ℂ) (T K : ℂ) : Prop :=
  ∀ z, g (z + T) = g z + K

def Entire (g : ℂ → ℂ) : Prop := Differentiable ℂ g

def Nonconstant (g : ℂ → ℂ) : Prop := ∃ z w, g z ≠ g w

/-- Target statement, not an asserted theorem. Periods may be chosen. -/
def Conjecture : Prop :=
  ∀ f g : ℂ → ℂ, Entire f → Entire g → Nonconstant f → Nonconstant g →
    (∃ T : ℂ, T ≠ 0 ∧ HasPeriod (f ∘ g) T) →
    (∃ L : ℂ, L ≠ 0 ∧ HasPeriod g L) ∨
    (∃ T K : ℂ, T ≠ 0 ∧ K ≠ 0 ∧ TranslationStep g T K ∧ HasPeriod f K) ∨
    (∃ h : ℂ → ℂ, ∃ a b T K : ℂ, Entire h ∧ a ≠ 0 ∧ T ≠ 0 ∧ K ≠ 0 ∧
      (∀ z, g z = a * (h z)^2 + b) ∧ TranslationStep h T K ∧
      HasPeriod (fun u => f (a * u^2 + b)) K)

theorem period_nat (F : ℂ → ℂ) (T : ℂ) (h : HasPeriod F T)
    (z : ℂ) (n : ℕ) : F (z + (n : ℂ) * T) = F z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h, ih]

theorem translation_nat (g : ℂ → ℂ) (T K : ℂ)
    (h : TranslationStep g T K) (z : ℂ) (n : ℕ) :
    g (z + (n : ℂ) * T) = g z + (n : ℂ) * K := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h, ih]
    ring

theorem fiber_orbit (f g : ℂ → ℂ) (T : ℂ)
    (h : HasPeriod (f ∘ g) T) (z : ℂ) (n : ℕ) :
    f (g (z + (n : ℂ) * T)) = f (g z) := by
  exact period_nat (f ∘ g) T h z n

theorem period_of_translation (f g : ℂ → ℂ) (T K : ℂ)
    (hg : TranslationStep g T K) (hf : HasPeriod f K) :
    HasPeriod (f ∘ g) T := by
  intro z
  change f (g (z + T)) = f (g z)
  rw [hg, hf]

theorem period_of_antitranslation (h : ℂ → ℂ) (T K : ℂ)
    (ha : ∀ z, h (z + T) = -h z + K) : HasPeriod h (T + T) := by
  intro z
  rw [← add_assoc, ha, ha]
  ring

theorem invariant_fiber_transfer (f g : ℂ → ℂ) (T z w : ℂ)
    (h : HasPeriod (f ∘ g) T) (n : ℕ)
    (he : g (z + (n : ℂ) * T) = g (w + (n : ℂ) * T)) :
    f (g z) = f (g w) := by
  calc
    f (g z) = f (g (z + (n : ℂ) * T)) := (fiber_orbit f g T h z n).symm
    _ = f (g (w + (n : ℂ) * T)) := congrArg f he
    _ = f (g w) := fiber_orbit f g T h w n

theorem square_shift_branch_pointwise (u v : ℂ) (h : u^2 = v^2) :
    u = v ∨ u = -v := by
  have hz : (u - v) * (u + v) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hz with h1 | h2
  · left; exact sub_eq_zero.mp h1
  · right; linear_combination h2

#print axioms period_nat
#print axioms translation_nat
#print axioms fiber_orbit
#print axioms period_of_translation
#print axioms period_of_antitranslation
#print axioms invariant_fiber_transfer
#print axioms square_shift_branch_pointwise
end Renyi
