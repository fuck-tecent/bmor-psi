import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.FastGram
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SparseSpans
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.MomentChecks

namespace AquilaSpline
namespace KernelCert

theorem corr_abs_eq (hc : ∀ k < 1025, corrTable k = diagonal k) {z : ℤ} (hz : z.natAbs < 1025) :
    corrTable z.natAbs = diagonal z := by
  rw [hc _ hz,Int.natCast_natAbs]
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,diagonal_neg]

theorem cumMoment_correct (hc : ∀ k < 1025, corrTable k = diagonal k)
    {n p : ℕ} (hn : n ≤ 2049) (hp : p < 6) : cumMoment n p = baseMoment n p := by
  induction n with
  | zero => simp [baseMoment,cumMoment]
  | succ n ih =>
    rw [moment_step_num (by omega) hp,ih (by omega)]
    unfold baseMoment
    rw [Finset.sum_range_succ]
    have ha : (stepIndex n).natAbs < 1025 := by unfold stepIndex; omega
    rw [corr_abs_eq hc ha]
    rfl

theorem fullPoly_eq {q : ℕ} (hq : q=1 ∨ q=5) (x y : ℤ) :
    fullPoly q x y = momentPoly q x y (cumMoment 2049) := by
  have h0 : cumMoment 2049 0 = 850096067178823936 := by decide
  have h1 : cumMoment 2049 1 = 0 := by decide
  have h2 : cumMoment 2049 2 = -8457946032188172453687432 := by decide
  have h3 : cumMoment 2049 3 = 0 := by decide
  have h4 : cumMoment 2049 4 = -2864785919849108040429024382152 := by decide
  have h5 : cumMoment 2049 5 = 0 := by decide
  rcases hq with rfl | rfl <;> norm_num [fullPoly,momentPoly,Fit.evalOne,Fit.evalFive,h0,h1,h2,h3,h4,h5] <;> ring

theorem fastTerm_correct (hc : ∀ k < 1025, corrTable k = diagonal k) {q : ℕ} (hq : q=1 ∨ q=5)
    (x : ℤ) {y : ℤ} (hy : 0 < y) :
    fastTerm q x y = ∑ k ∈ offsets, diagonal k*max (x-y*k) 0 ^ q := by
  rw [← cut_moment_poly hq x hy]
  have hp (i : ℕ) (hi : i < 6) := cumMoment_correct hc (cutCount_le x y) hi
  have hfun : momentPoly q x y (cumMoment (cutCount x y)) =
      momentPoly q x y (baseMoment (cutCount x y)) := by
    rcases hq with rfl | rfl <;> norm_num [momentPoly,Fit.evalOne,Fit.evalFive,← hp]
  rw [← hfun]
  unfold fastTerm
  by_cases h₀ : x < -(1024*y)
  · rw [if_pos h₀]
    have hn : cutCount x y=0 := by
      by_contra hh
      have h := (cutCount_mem (x := x) hy (by decide : 0 < 2049)).mp (Nat.pos_of_ne_zero hh)
      norm_num at h
      omega
    rw [hn]
    rcases hq with rfl | rfl <;> simp [momentPoly,Fit.evalOne,Fit.evalFive,cumMoment]
  · rw [if_neg h₀]
    by_cases h₁ : 1024*y ≤ x
    · rw [if_pos h₁]
      have hn : cutCount x y=2049 := by
        have h := (cutCount_mem (x := x) hy (by decide : 2048 < 2049)).mpr (by norm_num; exact h₁)
        have hb := cutCount_le x y
        omega
      rw [hn,fullPoly_eq hq]
    · rw [if_neg h₁]

theorem fastBare_correct {q : ℕ} (hq : q=1 ∨ q=5) (t : ℤ) :
    fastBare q t = -Fit.gramNumerator q 4194304 t := by
  unfold fastBare
  by_cases ht : t < 0
  · rw [if_pos ht]
  · rw [if_neg ht]
    let k := (4*t/4194304).toNat
    have hk₀ : (k:ℤ) = 4*t/4194304 := Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by decide))
    have hl : (k:ℤ)*4194304 ≤ 4*t := (Int.le_ediv_iff_mul_le (by decide)).mp hk₀.le
    have hr : 4*t < ((k:ℤ)+1)*4194304 := by
      by_contra hh
      have hg := (Int.le_ediv_iff_mul_le (by decide : (0:ℤ) < 4194304)).mpr (le_of_not_gt hh)
      omega
    change (if 128 ≤ k then 0 else if q=1 then _ else _) = _
    by_cases hk : 128 ≤ k
    · rw [if_pos hk]
      have hK : (128:ℤ) ≤ k := by exact_mod_cast hk
      rcases hq with rfl | rfl
      · rw [Fit.gram_one_row (by decide) hl hr]
        simp [Fit.evalOne,Fit.tailRow_zero hK]
      · rw [Fit.gram_five_row (by decide) hl hr]
        simp [Fit.evalFive,Fit.tailRow_zero hK]
    · rw [if_neg hk]
      have hrow (j : ℕ) (hj : j < 6) := Fit.moments_correct (by omega : k ≤ 128) hj
      rcases hq with rfl | rfl
      · rw [Fit.gram_one_row (by decide) hl hr]
        change -Fit.evalOne 4194304 (4*t) (Fit.moment k) = _
        simp only [Fit.evalOne,hrow _ (by decide : 1 < 6),hrow _ (by decide : 0 < 6)]
      · rw [Fit.gram_five_row (by decide) hl hr]
        change -Fit.evalFive 4194304 (4*t) (Fit.moment k) = _
        simp only [Fit.evalFive,hrow _ (by decide : 0 < 6),hrow _ (by decide : 1 < 6),hrow _ (by decide : 2 < 6),hrow _ (by decide : 3 < 6),hrow _ (by decide : 4 < 6),hrow _ (by decide : 5 < 6)]

theorem three_sum {I J K R : Type*} [AddCommMonoid R] (A : Finset I) (B : Finset J) (C : Finset K)
    (f : I → J → K → R) :
    (∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, f i j k) = ∑ k ∈ C, ∑ i ∈ A, ∑ j ∈ B, f i j k := by
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

theorem fastSpec_correct (hc : ∀ k < 1025, corrTable k = diagonal k) {q : ℕ} (hq : q=1 ∨ q=5)
    {l : ℤ} (hl : 0 < l) (h16 : 16 ∣ l) (t : ℤ) :
    fastSpec q l t = ∑ k ∈ offsets, diagonal k * (-Fit.gramNumerator q 4194304 (t+k*(l/16))) := by
  have hdiv := Int.ediv_mul_cancel h16
  have hy : 0 < 4*(l/16) := by omega
  unfold fastSpec
  rw [spanSum_pairs]
  simp_rw [fastTerm_correct hc hq _ hy,Finset.mul_sum,mul_neg,Finset.sum_neg_distrib]
  apply congrArg Neg.neg
  rw [three_sum]
  unfold Fit.gramNumerator
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show Fit.knotSpan i j*4194304-4*t-4*(l/16)*k =
    (Fit.signedPlace j-Fit.signedPlace i)*4194304-4*(t+k*(l/16)) by unfold Fit.knotSpan; ring]
  ring

end KernelCert
end AquilaSpline
