import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Orthogonal

open Finset Filter Topology MeasureTheory Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction
open scoped Classical
noncomputable section
namespace SmoothCOne

variable {N m q : ℕ} {w : ℝ → ℝ} {H T : ℝ}


def S (N m : ℕ) (w : ℝ → ℝ) :=
  ∑' p : ℕ × ℕ, if 0 < p.1 ∧ 0 < p.2 ∧
    N ∣ p.1+p.2 ∧ (p.1*p.2).Coprime N then
      Λ p.1 * Λ p.2 * U m w ((p.1:ℝ)/N) * U m w ((p.2:ℝ)/N)
    else 0

lemma pairs_eq (N m : ℕ) (w : ℝ → ℝ) : S N m w = ∑' p, pairWt N (wt N m w) p := by
  refine tsum_congr ?_
  rintro ⟨a,b⟩
  rcases a.eq_zero_or_pos with rfl|ha
  · simp [pairWt,wt_zero]
  rcases b.eq_zero_or_pos with rfl|hb
  · simp [pairWt,wt_zero]
  simp only [pairWt,wt,ha,hb,true_and]
  split <;> ring

def energy (χ : DirichletCharacter ℂ q) (z : ℂ) := parity χ * ‖z‖^2

lemma parity_abs (χ : DirichletCharacter ℂ q) : |parity χ| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)

lemma energy_abs (χ : DirichletCharacter ℂ q) (z : ℂ) : |energy χ z| ≤ ‖z‖^2 := by
  rw [energy,abs_mul,abs_of_nonneg (sq_nonneg ‖z‖)]
  exact mul_le_of_le_one_left (sq_nonneg _) (parity_abs _)

lemma energy_lift (hd : q ∣ N) (χ : DirichletCharacter ℂ q) (z : ℂ) :
    energy (DirichletCharacter.changeLevel hd χ) z = energy χ z := by
  rw [energy,energy,parity,parity,lift_minus]

lemma Stage.pairs [NeZero N] (s : Stage w N m H T) :
    (N.totient:ℝ)/(N:ℝ)^2 * S N m w =
      (∑ χ : DirichletCharacter ℂ N, energy χ (actual N m w H χ)) / (N:ℝ) := by
  rw [pairs_eq]
  simp only [energy,actual,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rt_pos _),div_pow,s.ns,← mul_div_assoc,← Finset.sum_div]
  rw [trans_orth s.wt_sum]
  ring

end SmoothCOne
