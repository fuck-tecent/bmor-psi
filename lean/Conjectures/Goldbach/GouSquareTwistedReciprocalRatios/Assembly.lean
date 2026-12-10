import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Analytic
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.MainArithmetic
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Transfer

open MeasureTheory

namespace GoldbachSquareRatios

theorem ofBounds
    (hreg : AnalyticOnNhd ℂ invZeta {s | 1 / 2 < s.re})
    (weakBound : ∀ (η ε : ℝ), 0 < η → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (U : ℝ) (k l : ℕ) (a b : ℝ) (z : ℂ),
        2 ≤ U → 1 ≤ k → 1 ≤ l → |a| ≤ U → |b| ≤ U → η / 2 ≤ z.re →
        ‖integralError U k l a b z‖ ≤ C * U ^ (1 + ε) * (1 + |z.im|) ^ (2 : ℝ))
    (rightBound : ∃ C : ℝ, 0 < C ∧ ∀ (U : ℝ) (k l : ℕ), 0 < k → 0 < l →
      ∀ (a b : ℝ) (z : ℂ), z.re = 5/2 →
        ‖integralError U k l a b z‖ ≤ C * ((k : ℝ) * l) ^ (2 : ℕ)) :
    (by
  classical
  exact
    let Z := fun (a : ℂ) (x : ℝ) => riemannZeta (1/2+a+(x:ℂ)*Complex.I)
    let D := fun (s : ℂ) => riemannZeta (1+s) / riemannZeta (2+2*s)
    let R := fun (η ω θ ν A B : ℝ) =>
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U →
        ∀ a b : ℂ, a.re=η → b.re=η → |a.im| ≤ U^θ → |b.im| ≤ U^θ →
        ∀ k l : ℕ, 1 ≤ k → 1 ≤ l → (k:ℝ) ≤ U^ν → (l:ℝ) ≤ U^ν →
          let f := fun x : ℝ => ((l:ℂ)/k)^(2*Complex.I*(x:ℂ))/(Z a x * Z b (-x))
          IntervalIntegrable f MeasureTheory.volume 0 U ∧
          ‖(∫ x in (0:ℝ)..U, f x) - (if k=l then (U:ℂ)*D (a+b) else 0)‖ ≤
            C * U^(1-ω+ε) * ((k:ℝ)*l)^A * (1+|a.im|+|b.im|)^B
    ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      ∃ ω θ ν A B : ℝ, 0 < ω ∧ ω ≤ 1/2 ∧ 0 < θ ∧ 0 < ν ∧ 0 ≤ A ∧ 0 ≤ B ∧ R η ω θ ν A B) := by
  dsimp only
  intro η hη hupper
  obtain ⟨hω, hωu⟩ := SquareStrip.square_saving_range hη hupper
  refine ⟨η / (5 - η), 1, 1, 2, 0, hω, hωu, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  intro ε hε
  obtain ⟨L, hL, hweak⟩ := weakBound η ε hη hε
  obtain ⟨R, hR, hright⟩ := rightBound
  obtain ⟨C, hC, hbound⟩ :=
    SquareStrip.uniform_power_saving hη hupper hε (by norm_num : (0 : ℝ) ≤ 2) hL hR
  refine ⟨C, hC, ?_⟩
  intro U hU a b ha hb hai hbi k l hk hl _ _
  have hUa : |a.im| ≤ U := by simpa only [Real.rpow_one] using hai
  have hUb : |b.im| ≤ U := by simpa only [Real.rpow_one] using hbi
  have hu : 0 < U := by linarith
  have hs (w : ℂ) (hw : η / 2 ≤ w.re) :
      ‖integralError U k l a.im b.im w‖ ≤ L * U ^ (1 + ε) * (1 + |w.im|) ^ (2 : ℝ) :=
    hweak U k l a.im b.im w hU hk hl hUa hUb hw
  have hbnd := hbound U hU k l hk hl (integralError U k l a.im b.im)
    (integralError_strip hreg (by positivity) U hk hl a.im b.im)
    ⟨L * U ^ (1 + ε), 2, by positivity, by norm_num, fun w hwl _ => hs w hwl⟩
    (fun w hw => hs w hw.ge) (fun w hw => hright U k l hk hl a.im b.im w hw)
  constructor
  · change IntervalIntegrable (sourceIntegrand k l a b) volume 0 U
    rw [source_eq hupper ha hb]
    exact (integrand_continuous hreg hk hl a.im b.im (by simpa using hη)).intervalIntegrable 0 U
  · change ‖(∫ x in (0 : ℝ)..U, sourceIntegrand k l a b x) -
      (if k = l then (U : ℂ) * diagonal (a + b) else 0)‖ ≤
      C * U ^ (1 - η / (5 - η) + ε) * ((k : ℝ) * l) ^ (2 : ℝ) *
        (1 + |a.im| + |b.im|) ^ (0 : ℝ)
    rw [error_at_real U k l hupper ha hb, Real.rpow_zero, mul_one]
    exact hbnd

end GoldbachSquareRatios
