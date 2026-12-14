import Conjectures.Goldbach.FctCube9.QuadSplit
import Conjectures.Goldbach.FctCube9.QuadProjection

namespace FctCube9.Quad
open FctCube9.Rational

def BPair (s t u v : ℤ) : Prop :=
  IsCoprime u v ∧ u % 2 ≠ v % 2 ∧ ¬ (3:ℤ) ∣ u ∧
  2*s^2 = 7*u^3+36*u^2*v+63*u*v^2+36*v^3 ∧ 2*t^2 = u^3+6*u^2*v+9*u*v^2+6*v^3

theorem branch_three {s t σ h Y : ℤ} (hst : IsCoprime s t)
    (hs : ¬ (3:ℤ) ∣ s) (ht : t ≠ 0) (hσ : σ=1 ∨ σ= -1)
    (hh : (h=1 ∧ s % 2 ≠ t % 2) ∨ (h=2 ∧ σ=1 ∧ s % 2=1 ∧ t % 2=1))
    (hy : s^4+6*σ*s^2*t^2-3*t^4=h^2*Y^3) (ht3 : (3:ℤ) ∣ t) :
    ∃ X Y : ℚ, E ((-3*σ : ℤ) : ℚ) X Y := by
  obtain ⟨u,v,hc,hp,hu,H,_⟩ := norm_cube s t σ h Y hst hs hσ hh hy
  exact q3_project (by omega) hσ ht hc hp hu (H ht3).1 (H ht3).2

theorem branch_A {s t h Y : ℤ} (hst : IsCoprime s t)
    (hs : ¬ (3:ℤ) ∣ s)
    (hh : (h=1 ∧ s % 2 ≠ t % 2) ∨ (h=2 ∧ s % 2=1 ∧ t % 2=1))
    (hy : s^4+6*s^2*t^2-3*t^4=h^2*Y^3) (ht3 : ¬ (3:ℤ) ∣ t)
    (he : ∀ X Z : ℚ, E 1 X Z → X=3) :
    s^2=t^2 := by
  obtain ⟨u,v,hc,hp,hu,_,H⟩ := norm_cube s t 1 h Y hst hs (.inl rfl) (by omega)
    (by simpa using hy)
  exact (q1_unique he (by omega : h=1 ∨ h=2) hc hp hu
    (by simpa using (H ht3).1 : s^2+3*t^2 = h*(2*u^3+18*u*v^2+9*u^2*v+9*v^3))
    (H ht3).2).2

theorem branch_B {s t Y : ℤ} (hst : IsCoprime s t)
    (hs : ¬ (3:ℤ) ∣ s) (hp : s % 2 ≠ t % 2)
    (hy : s^4-6*s^2*t^2-3*t^4=Y^3) (ht3 : ¬ (3:ℤ) ∣ t) :
    ∃ u v : ℤ, BPair s t u v := by
  obtain ⟨u,v,hc,hp,hu,_,H⟩ := norm_cube s t (-1) 1 Y hst hs (.inr rfl) (by omega)
    (by linear_combination hy)
  obtain ⟨ha,hb⟩ := H ht3
  exact ⟨u,v,hc,hp,hu,by linear_combination 2*ha+3*hb,by linear_combination hb⟩



end FctCube9.Quad
