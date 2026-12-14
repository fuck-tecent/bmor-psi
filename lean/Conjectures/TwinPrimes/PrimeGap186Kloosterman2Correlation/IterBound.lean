import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.IterCore
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound
import Mathlib.Analysis.Matrix.Normed

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.IterBound.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Analytic realization and decay of the matrix coefficients in the second variable.
The varying-parameter product below adapts Dwork.frobMatDisk in DiskFrobenius.lean
of Deligne1977HyperKloostermanKl3PrimeBound. Original by Google DeepMind, Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DiskFrobenius.lean
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE -/

noncomputable section
namespace Dwork.Birch.Iter
open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime] {m : ℕ → Matrix I9 I9 (TateDisk p (rc p))}
    (hm : Tendsto (fun n => ‖m n‖ * (rd p).1 ^ n) atTop (𝓝 0))
    (s : ℂ_[p]) (hs : ‖s‖ ≤ 1)

lemma norm_atS_le (m : ℕ → Matrix I9 I9 (TateDisk p (rc p)))
    (s : ℂ_[p]) (hs : ‖s‖ ≤ 1) (n : ℕ) : ‖atS m s hs n‖ ≤ ‖m n‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j => ?_
  exact (TateDisk.norm_eval_le s (hs.trans (rc_gt p).le) (m n i j)).trans (Matrix.norm_apply_le_norm (m n))

include hm in
lemma atS_tends (i j : I9) :
    Tendsto (fun n => ‖atS m s hs n i j‖ * (rd p).1 ^ n) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg (rd p).2.le _))
    (fun n => mul_le_mul_of_nonneg_right ?_ (pow_nonneg (rd p).2.le _)) hm
  exact (Matrix.norm_apply_le_norm _).trans (norm_atS_le m s hs n)

def diskM : Matrix I9 I9 (TateDisk p (rd p)) :=
  fun i j => TateDisk.ofFun (fun n => atS m s hs n i j) (atS_tends hm s hs i j)

lemma coeff_diskM (i j : I9) (n : ℕ) :
    (diskM hm s hs i j).coeff n = atS m s hs n i j :=
  TateDisk.coeff_ofFun _ _ _

/-- At iteration r the radius is rd raised to the reciprocal of p^(r−1). -/
def diskH : (r : ℕ) → Matrix I9 I9 (TateDisk p (iterRadius (rd p) p r))
  | 0 => 1
  | r + 1 =>
    (diskM hm (s ^ (p ^ r)) (norm_pow_le s hs _)).map
      ((TateDisk.frob (p ^ r) (Nat.pow_pos (Fact.out : p.Prime).pos)).comp
        (TateDisk.restrict (iterRadius_succ_pow_le (Fact.out : p.Prime).pos r))) *
      (diskH r).map (TateDisk.restrict (iterRadius_succ_le (rd_gt p) (Fact.out : p.Prime).pos r))

private lemma coeff_prod {ρ u v : PosReal} {q : ℕ} (hq : 0 < q)
    (hu : (PosReal.pow ρ q).1 ≤ u.1) (hv : ρ.1 ≤ v.1)
    (A : Matrix I9 I9 (TateDisk p u)) (B : Matrix I9 I9 (TateDisk p v))
    (a b : ℕ → Matrix I9 I9 ℂ_[p]) (ha : ∀ n i j, (A i j).coeff n = a n i j)
    (hb : ∀ n i j, (B i j).coeff n = b n i j) (n : ℕ) (i j : I9) :
    ((A.map ((TateDisk.frob q hq).comp (TateDisk.restrict hu)) *
      B.map (TateDisk.restrict hv)) i j).coeff n =
      (∑ de ∈ Finset.antidiagonal n, if q ∣ de.1 then a (de.1 / q) * b de.2 else 0) i j := by
  rw [Matrix.mul_apply, TateDisk.coeff_sum, Matrix.sum_apply]
  simp only [TateDisk.coeff_mul, Matrix.map_apply, AlgHom.comp_apply,
    TateDisk.coeff_frob, TateDisk.coeff_restrict, ha, hb]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun de _ => ?_
  by_cases hd : q ∣ de.1
  · simp only [hd, ite_true, Matrix.mul_apply]
  · simp [hd]

lemma diskH_zero : diskH hm s hs 0 = 1 := rfl

lemma diskH_succ (r : ℕ) :
    diskH hm s hs (r + 1) =
    (diskM hm (s ^ (p ^ r)) (norm_pow_le s hs _)).map
      ((TateDisk.frob (p ^ r) (Nat.pow_pos (Fact.out : p.Prime).pos)).comp
        (TateDisk.restrict (iterRadius_succ_pow_le (Fact.out : p.Prime).pos r))) *
      (diskH hm s hs r).map
        (TateDisk.restrict (iterRadius_succ_le (rd_gt p) (Fact.out : p.Prime).pos r)) := rfl

lemma coeff_diskH (r n : ℕ) (i j : I9) :
    (diskH hm s hs r i j).coeff n = H m s hs r n i j := by
  induction r generalizing n i j with
  | zero =>
    rw [diskH_zero, H_zero, Matrix.one_apply]
    by_cases hi : i = j <;> by_cases hn : n = 0 <;>
      simp only [hi, hn, ite_true, ite_false, TateDisk.coeff_one, TateDisk.coeff_zero,
        Matrix.one_apply, Matrix.zero_apply]
  | succ r ih =>
    rw [diskH_succ, H_succ]
    exact coeff_prod _ _ _ _ _ _ _ (fun n i j => coeff_diskM hm (s ^ (p ^ r)) (norm_pow_le s hs _) i j n) ih n i j

lemma H_bound (r n : ℕ) :
    ‖H m s hs r n‖ * (iterRadius (rd p) p r).1 ^ n ≤ ‖diskH hm s hs r‖ := by
  have h := pow_pos (iterRadius (rd p) p r).2 n
  refine (le_div_iff₀ h).mp ((Matrix.norm_le_iff (div_nonneg (norm_nonneg _) h.le)).mpr ?_)
  intro i j
  rw [← coeff_diskH hm s hs]
  exact (le_div_iff₀ h).mpr (((diskH hm s hs r i j).term_le_norm n).trans
    (Matrix.norm_apply_le_norm _))

lemma iterRadius_pow {r : ℕ} (hr : 1 ≤ r) :
    (iterRadius (rd p) p r).1 ^ (p ^ r) = (re p).1 := by
  obtain _ | r := r
  · omega
  have hne : ((p ^ r : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  rw [pow_succ, pow_mul, iterRadius_val, Nat.add_sub_cancel, ← Real.rpow_natCast _ (p ^ r),
    ← Real.rpow_mul (rd p).2.le, inv_mul_cancel₀ hne, Real.rpow_one]
  rfl

include hm in
theorem T_bound {r : ℕ} (hr : 1 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖T m s hs r i j‖ * (re p).1 ^ i ≤ c * (rd p).1 ^ j := by
  let R := iterRadius (rd p) p r
  let c := ‖diskH hm s hs r‖ + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  refine ⟨c, hc, fun i j => ?_⟩
  by_cases hj : j ≤ p ^ r * i
  · rw [T, ite_eq_left hj, ← iterRadius_pow hr, ← pow_mul, ← Nat.sub_add_cancel hj,
      pow_add, ← mul_assoc, Nat.add_sub_cancel]
    have hle : ‖diskH hm s hs r‖ ≤ c := le_add_of_nonneg_right zero_le_one
    exact mul_le_mul ((H_bound hm s hs r _).trans hle)
      (pow_le_pow_left₀ R.2.le (iterRadius_le (rd_gt p) (Fact.out : p.Prime).pos _) _)
      (pow_nonneg R.2.le _) hc.le
  rw [T, ite_eq_right hj, norm_zero, zero_mul]
  exact mul_nonneg hc.le (pow_nonneg (rd p).2.le _)

end Dwork.Birch.Iter
