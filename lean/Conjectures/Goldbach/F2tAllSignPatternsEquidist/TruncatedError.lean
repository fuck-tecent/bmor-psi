import Conjectures.Goldbach.F2tAllSignPatternsEquidist.SieveTailAP
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.SignExpansion

namespace F2tSignPatterns

open Finset Polynomial GoldbachF2SignSieve
open Char2Chowla.Part17a
open scoped Classical

theorem moebius_prod_abs_le_one {k : ℕ} (S : Finset (Fin k)) (p : Fin k → Poly) :
    |∏ i ∈ S, (UniqueFactorizationMonoid.moebius (p i) : ℝ)| ≤ 1 := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _i ∈ S, (1 : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i hi
      by_cases hsq : Squarefree (p i)
      · rw [hsq.moebius_eq]
        simp
      · simp [UniqueFactorizationMonoid.moebius_of_not_squarefree hsq]
    _ = _ := by simp

private theorem mixedTerm_as_filtered {k : ℕ} (S : Finset (Fin k)) (p : Fin k → Poly) :
    mixedTerm S p = if ∀ i ∈ Sᶜ, Squarefree (p i)
      then ∏ i ∈ S, (UniqueFactorizationMonoid.moebius (p i) : ℝ) else 0 := by
  classical
  unfold mixedTerm
  by_cases hs : ∀ i ∈ Sᶜ, Squarefree (p i)
  · have hone : (∏ i ∈ Sᶜ, sqfInd (p i)) = 1 :=
      Finset.prod_eq_one (fun i hi => by simp [sqfInd, hs i hi])
    rw [hone, mul_one, ite_eq_left hs]
  · rw [ite_eq_right hs]
    push Not at hs
    obtain ⟨i, hi, hp⟩ := hs
    have hzero : (∏ j ∈ Sᶜ, sqfInd (p j)) = 0 :=
      Finset.prod_eq_zero hi (by simp [sqfInd, hp])
    rw [hzero, mul_zero]

theorem truncated_error {k d : ℕ} (h : Fin k → Poly) (S : Finset (Fin k))
    (hdeg : ∀ i, (h i).natDegree < d) (R : ℕ) :
    |truncatedMean h S (smoothPrimes R) d - mixedMean h S d| ≤ (k : ℝ) * (1 / 2 : ℝ) ^ R := by
  classical
  let w (x : Poly) : ℝ := ∏ i ∈ S, (UniqueFactorizationMonoid.moebius (x + h i) : ℝ)
  let tr (x : Poly) : ℝ :=
    if ∀ i ∈ Sᶜ, ∀ P ∈ smoothPrimes R, ¬ P ^ 2 ∣ x + h i then w x else 0
  let sf (x : Poly) : ℝ := if ∀ i ∈ Sᶜ, Squarefree (x + h i) then w x else 0
  have htr : truncatedMean h S (smoothPrimes R) d =
      (∑ F : MonicDeg d, tr F.1) / (2 : ℝ)^d :=
    congrArg (fun y : ℝ => y / (2 : ℝ)^d) (sum_coeff_monic d tr)
  have hsf : mixedMean h S d = (∑ F : MonicDeg d, sf F.1) / (2 : ℝ)^d := by
    unfold mixedMean
    apply congrArg (fun y : ℝ => y / (2 : ℝ)^d)
    calc
      _ = ∑ c : Fin d → ZMod 2, sf (monic d c) := Finset.sum_congr rfl (fun c _ =>
        mixedTerm_as_filtered S (fun i => monic d c + h i))
      _ = _ := sum_coeff_monic d sf
  rw [htr, hsf, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ d)]
  exact abs_smooth_sift_error h Sᶜ hdeg R (fun F => w F.1)
    (fun F => moebius_prod_abs_le_one S (fun i => F.1 + h i))

end F2tSignPatterns
