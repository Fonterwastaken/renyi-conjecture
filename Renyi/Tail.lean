import Renyi.Basic

namespace Renyi
set_option autoImplicit false

/-! Abstract tail-membership algebra. The analytic quotient and local-degree
theorems in R27–R29 are not formalized by these statements. -/

def TailFiber {α : Type*} (p : ℕ → α → Prop) (N : ℕ) (x : α) : Prop :=
  ∀ n : ℕ, N ≤ n → p n x

theorem tailFiber_mono {α : Type*} (p : ℕ → α → Prop)
    (N M : ℕ) (hNM : N ≤ M) (x : α) :
    TailFiber p N x → TailFiber p M x := by
  intro h n hn
  exact h n (Nat.le_trans hNM hn)

theorem tailFiber_succ {α : Type*} (p : ℕ → α → Prop) (s : α → α)
    (hshift : ∀ n x, p (n+1) x ↔ p n (s x)) (N : ℕ) (x : α) :
    TailFiber p (N+1) x ↔ TailFiber p N (s x) := by
  constructor
  · intro h n hn
    exact (hshift n x).mp (h (n+1) (Nat.succ_le_succ hn))
  · intro h n hn
    cases n with
    | zero => omega
    | succ k =>
      exact (hshift k x).mpr (h k (Nat.le_of_succ_le_succ hn))

theorem tailFiber_stable {α : Type*} (p : ℕ → α → Prop) (s : α → α)
    (hshift : ∀ n x, p (n+1) x ↔ p n (s x))
    (hrev : ∀ N x, TailFiber p N (s x) → TailFiber p N x) :
    ∀ N x, TailFiber p N x ↔ TailFiber p 0 x := by
  intro N
  induction N with
  | zero => intro x; rfl
  | succ N ih =>
    intro x
    constructor
    · intro h
      exact (ih x).mp (hrev N x ((tailFiber_succ p s hshift N x).mp h))
    · intro h
      exact tailFiber_mono p 0 (N+1) (Nat.zero_le _) x h

theorem bad_membership_recurs {α : Type*} (p : ℕ → α → Prop) (s : α → α)
    (hshift : ∀ n x, p (n+1) x ↔ p n (s x))
    (hrev : ∀ N x, TailFiber p N (s x) → TailFiber p N x)
    (x : α) (hbad : ¬ p 0 x) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ¬ p n x := by
  classical
  by_contra h
  have hall : TailFiber p N x := by
    intro n hn
    by_contra hp
    exact h ⟨n, hn, hp⟩
  have hz := (tailFiber_stable p s hshift hrev N x).mp hall
  exact hbad (hz 0 (Nat.le_refl 0))

theorem injective_descent_fiber_reverse {α β : Type*}
    (h : α → β) (s : α → α) (A : β → β)
    (hA : Function.Injective A) (hd : ∀ z, h (s z) = A (h z))
    (z w : α) (he : h (s z) = h (s w)) : h z = h w := by
  apply hA
  rw [← hd z, ← hd w]
  exact he

#print axioms tailFiber_mono
#print axioms tailFiber_succ
#print axioms tailFiber_stable
#print axioms bad_membership_recurs
#print axioms injective_descent_fiber_reverse
end Renyi
