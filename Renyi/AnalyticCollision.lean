import Renyi.Basic

open Filter
open scoped Topology

namespace Renyi
set_option autoImplicit false

/-! Regular collisions of entire right factors.
This file uses actual complex analyticity and the local inverse theorem. -/

theorem entire_regular_collision (f a b : ℂ → ℂ) (z : ℂ)
    (hf : Differentiable ℂ f) (ha : Differentiable ℂ a)
    (hb : Differentiable ℂ b)
    (hcomp : ∀ x, f (a x) = f (b x))
    (h0 : a z = b z) (hreg : deriv f (a z) ≠ 0) : a = b := by
  obtain ⟨p, hp⟩ := hf.analyticAt (a z)
  have hd : HasStrictDerivAt f (deriv f (a z)) (a z) := by
    rw [hp.deriv]
    exact hp.hasStrictDerivAt
  let inv := hd.localInverse f (deriv f (a z)) (a z) hreg
  have hl : ∀ᶠ u in 𝓝 (a z), inv (f u) = u :=
    (hd.hasStrictFDerivAt_equiv hreg).eventually_left_inverse
  have hA : Tendsto a (𝓝 z) (𝓝 (a z)) := (ha z).continuousAt
  have hB : Tendsto b (𝓝 z) (𝓝 (a z)) := by
    rw [h0]
    exact (hb z).continuousAt
  have heq : a =ᶠ[𝓝 z] b := by
    filter_upwards [hA.eventually hl, hB.eventually hl] with x hx hy
    calc
      a x = inv (f (a x)) := hx.symm
      _ = inv (f (b x)) := congrArg inv (hcomp x)
      _ = b x := hy
  have haa : AnalyticOnNhd ℂ a Set.univ := fun x _ => ha.analyticAt x
  have hba : AnalyticOnNhd ℂ b Set.univ := fun x _ => hb.analyticAt x
  exact haa.eq_of_eventuallyEq hba heq

theorem period_of_regular_collision (f g : ℂ → ℂ) (T z : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hp : HasPeriod (f ∘ g) T)
    (h0 : g (z + T) = g z) (hreg : deriv f (g z) ≠ 0) :
    HasPeriod g T := by
  have hb : Differentiable ℂ (fun x : ℂ => g (x + T)) :=
    hg.comp (differentiable_id.add_const T)
  have he : g = (fun x : ℂ => g (x + T)) :=
    entire_regular_collision f g (fun x => g (x + T)) z hf hg hb
      (fun x => (hp x).symm) h0.symm hreg
  intro x
  exact (congrFun he x).symm

theorem translation_of_regular_modular_collision (f g : ℂ → ℂ) (T L z : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hp : HasPeriod (f ∘ g) T) (hl : HasPeriod f L)
    (h0 : g (z + T) = g z + L) (hreg : deriv f (g (z + T)) ≠ 0) :
    TranslationStep g T L := by
  have ha : Differentiable ℂ (fun x : ℂ => g (x + T)) :=
    hg.comp (differentiable_id.add_const T)
  have hb : Differentiable ℂ (fun x : ℂ => g x + L) :=
    hg.add_const L
  have he : (fun x : ℂ => g (x + T)) = (fun x : ℂ => g x + L) :=
    entire_regular_collision f (fun x => g (x + T)) (fun x => g x + L)
      z hf ha hb
      (fun x => calc
        f (g (x + T)) = f (g x) := hp x
        _ = f (g x + L) := (hl (g x)).symm)
      h0 hreg
  intro x
  exact congrFun he x

#print axioms entire_regular_collision
#print axioms period_of_regular_collision
#print axioms translation_of_regular_modular_collision
end Renyi
