import Conjectures.Goldbach.FareyHyperbolaRectangles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

open Finset
noncomputable section
namespace Estermann

theorem card_divisors_for_estermann {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ)^ε := by
  obtain ⟨C, hC, h⟩ := MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.divisors_completion_loss hε
  refine ⟨C, hC, fun n hn => ?_⟩
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith : 1 ≤ 3+2*Real.log n)).trans (h n hn)


def correlation (f M : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 M, (n.divisors.card : ℝ) * (n + f).divisors.card

def lead (f : ℕ) : ℝ :=
  (6 / Real.pi ^ 2) * ∑ d ∈ f.divisors, (1 : ℝ) / d

def poly (f : ℕ) (b c : ℝ) (M : ℕ) :=
  (M : ℝ) * (lead f * (Real.log M)^2 + b * Real.log M + c)

set_option maxHeartbeats 900000 in
theorem weak (f : ℕ) (ε : ℝ) (hε : 1/12 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      |correlation f M - poly f 0 0 M| ≤ C * (M : ℝ)^(11/12 + ε : ℝ) := by
  let δ := (ε - 1/12) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨A,hA,hτ⟩ := Estermann.card_divisors_for_estermann hδ
  let F : ℝ := (1 + (f : ℝ)) ^ δ
  have hF : 0 < F := Real.rpow_pos_of_pos (by positivity) _
  have hL : 0 ≤ lead f := by unfold lead; positivity
  refine ⟨A^2 * F + lead f / δ^2, by positivity, ?_⟩
  intro M hM
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hp : 0 < (M : ℝ) := by linarith
  let X : ℝ := (M : ℝ)^δ
  have hx : 0 < X := Real.rpow_pos_of_pos hp _
  have hs : correlation f M ≤ (M : ℝ) * (A^2 * F * X^2) := by
    unfold correlation
    calc
      _ ≤ ∑ _n ∈ Icc 1 M, A^2 * F * X^2 := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hn1,hnM⟩ := mem_Icc.mp hn
        have hn' : (n : ℝ) ≤ M := by exact_mod_cast hnM
        have hnf : (n+f : ℝ) ≤ M * (1 + (f : ℝ)) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hm) (Nat.cast_nonneg f)]
        have hleft := (hτ n hn1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg n) hn' hδ.le) hA.le)
        have hright := hτ (n+f) (by omega)
        push_cast at hright
        have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ (n+f : ℝ)) hnf hδ.le
        rw [Real.mul_rpow hp.le (by positivity)] at hpow
        have hab := mul_le_mul hleft (hright.trans (mul_le_mul_of_nonneg_left hpow hA.le))
          (by positivity) (by positivity)
        exact hab.trans_eq (by dsimp [X,F]; ring)
      _ = _ := by simp [Nat.card_Icc]
  have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hm
  have hl : Real.log (M : ℝ) ≤ X / δ := Real.log_le_rpow_div hp.le hδ
  have hl2 : (Real.log (M : ℝ))^2 ≤ (X/δ)^2 := by gcongr
  have hc : 0 ≤ correlation f M := sum_nonneg fun n _ =>
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hh : 0 ≤ poly f 0 0 M := by
    simp only [poly, zero_mul, add_zero]
    exact mul_nonneg hp.le (mul_nonneg hL (sq_nonneg _))
  have hi : (M : ℝ)^(11/12 + ε : ℝ) = M * X^2 := by
    rw [show (11/12+ε : ℝ) = 1 + δ*2 by dsimp [δ]; ring, Real.rpow_add hp, Real.rpow_one]
    dsimp [X]
    rw [Real.rpow_mul hp.le, Real.rpow_two]
  rw [hi]
  calc
    _ ≤ correlation f M + poly f 0 0 M := by
      simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hc, abs_of_nonneg hh] using
        (abs_sub_le (correlation f M) 0 (poly f 0 0 M))
    _ ≤ (M : ℝ) * (A^2 * F * X^2) + M * (lead f * (X/δ)^2) := by
      simp only [poly, zero_mul, add_zero]
      gcongr
    _ = _ := by ring

def model (f M : ℕ) : ℝ :=
  4 * ∑ n ∈ Icc 1 M, ∑ a ∈ Icc 1 n.sqrt, ∑ b ∈ Icc 1 (n+f).sqrt,
    if a.gcd b ∣ f then 1 / (a.lcm b : ℝ) else 0

theorem combine (f : ℕ) (ε b c A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hr : ∀ M : ℕ, 2 ≤ M → |correlation f M - model f M| ≤ A * (M:ℝ)^(11/12+ε:ℝ))
    (hm : ∀ M : ℕ, 2 ≤ M → |model f M - poly f b c M| ≤ B * (M:ℝ)^(11/12+ε:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      |correlation f M - poly f b c M| ≤ C * (M:ℝ)^(11/12+ε:ℝ) := by
  refine ⟨A+B, add_pos hA hB, fun M hM => ?_⟩
  calc
    _ ≤ |correlation f M - model f M| + |model f M - poly f b c M| := abs_sub_le .. 
    _ ≤ _ := (add_le_add (hr M hM) (hm M hM)).trans_eq (add_mul ..).symm

end Estermann
