import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

theorem Conjectures.Goldbach.SynthKloostermanBilinearType2Level5over8Transfer : (letI := Classical.propDecidable;
∀ (X : ℕ) (A C : ℝ) (I : Finset ℕ) (B : ℕ → Finset ℕ) (Q : Finset ℕ) (lam Delta : ℕ → ℝ),
  16 ≤ X → 0 < A → 0 < C →
  (I.card : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 →
  (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) →
  Q = I.biUnion B →
  (∀ i ∈ I, |∑ q ∈ B i, lam q * Delta q| ≤
    C * (X : ℝ) * ((Real.log (X : ℝ)) ^ (-(A + 3)))) →
  |∑ q ∈ Q, lam q * Delta q| ≤ C * (X : ℝ) * ((Real.log (X : ℝ)) ^ (-A))) := by
  classical
  letI : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
  intro X A C I B Q lam Delta hX hA hC hcard hdis hQ hblock
  have hXr : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos hXr
  have hnonneg : 0 ≤ C * (X : ℝ) * ((Real.log (X : ℝ)) ^ (-(A + 3))) :=
    mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg X)) (Real.rpow_nonneg hlog.le _)
  have hp : (Real.log (X : ℝ)) ^ 3 * (Real.log (X : ℝ)) ^ (-(A + 3)) =
      (Real.log (X : ℝ)) ^ (-A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hlog]
    congr 1
    norm_num
  have hsum : (∑ q ∈ I.biUnion B, lam q * Delta q) = ∑ i ∈ I, ∑ q ∈ B i, lam q * Delta q :=
    Finset.sum_biUnion hdis
  rw [hQ]
  change |∑ q ∈ I.biUnion B, lam q * Delta q| ≤ C * (X : ℝ) * ((Real.log (X : ℝ)) ^ (-A))
  rw [hsum]
  calc
    |∑ i ∈ I, ∑ q ∈ B i, lam q * Delta q| ≤
        ∑ i ∈ I, |∑ q ∈ B i, lam q * Delta q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, C * (X : ℝ) * ((Real.log (X : ℝ)) ^ (-(A + 3))) :=
      Finset.sum_le_sum hblock
    _ = (I.card : ℝ) * (C * (X : ℝ) * ((Real.log (X : ℝ)) ^ (-(A + 3)))) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log (X : ℝ)) ^ 3 * (C * (X : ℝ) * ((Real.log (X : ℝ)) ^ (-(A + 3)))) :=
      mul_le_mul_of_nonneg_right hcard hnonneg
    _ = C * (X : ℝ) * ((Real.log (X : ℝ)) ^ (-A)) := by
      calc
        _ = C * (X : ℝ) * ((Real.log (X : ℝ)) ^ 3 * (Real.log (X : ℝ)) ^ (-(A + 3))) := by ring
        _ = _ := by rw [hp]
