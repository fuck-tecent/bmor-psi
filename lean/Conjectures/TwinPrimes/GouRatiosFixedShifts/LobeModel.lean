import Conjectures.TwinPrimes.GouRatiosFixedShifts.Detector
import Conjectures.TwinPrimes.GouRatiosFixedShifts.ModelEvaluation

open scoped Topology ContDiff
open Set Real Complex MeasureTheory
namespace GouFixed.Detector
noncomputable section

theorem lobe_lattice {h m n : ℕ} {u : ℝ} (hu : 1≤u)
    (hb : u≤1+1/(8*((h:ℝ)+1))) :
    lobe h m (n/u) = if n=h then 1 else 0 := by
  have hu0 : 0<u := by linarith
  have hh0 : 0<(h:ℝ)+1 := by positivity
  have hmid : ((h:ℝ)-1/8)*u ≤ h := by
    by_cases hz : h=0
    · subst h; simp; linarith
    have hh : (1:ℝ) ≤ h := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    refine (mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ (h:ℝ)-1/8)).trans ?_
    field_simp; linarith
  split_ifs with he
  · subst n
    apply plateau
    have hL := (le_div_iff₀ hu0).mpr hmid
    have hU : (h:ℝ)/u ≤ h := div_le_self (Nat.cast_nonneg _) hu
    rw [abs_le]
    constructor <;> linarith
  · apply deriv_vanish
    rcases lt_or_gt_of_ne he with hl | hl
    · have hU := div_le_self (Nat.cast_nonneg n : 0≤(n:ℝ)) hu
      have hn : (n:ℝ)+1 ≤ h := by exact_mod_cast hl
      exact lt_abs.mpr (.inr (by linarith))
    · have hn : (h:ℝ)+1 ≤ n := by exact_mod_cast hl
      have hL : (h:ℝ)+1/2 ≤ (n:ℝ)/u := by
        apply (le_div_iff₀ hu0).mpr
        refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (h:ℝ)+1/2)).trans (le_trans ?_ hn)
        field_simp
        linarith
      exact lt_abs.mpr (.inl (by linarith))

theorem model_lobe {a u : ℝ} (ha : 0<a) (ha1 : a<1) {h m : ℕ} (hh : 0 < h) (hm : 0 < m)
    (hu : 1≤u) (hb : u≤1+1/(8*((h:ℝ)+1))) :
    (1/(2*Real.pi):ℝ) • (∫ y : ℝ, let z := (a:ℂ)+(y:ℂ)*I
      Model.D z*((u:ℂ)^z*mellin (fun t => (lobe h m t:ℂ)) z)) = seriesCoeff h := by
  have hs : ContDiff ℝ ∞ (lobe h m) := smooth_iter (smooth_seed h m) m
  have hz : mellin (fun t => (lobe h m t:ℂ)) 1 = 0 := by
    simp only [mellin,sub_self,Complex.cpow_zero,one_smul]
    rw [integral_complex_ofReal,integral_lobe hh hm,ofReal_zero]
  rw [eval_test ha ha1 (zero_lt_one.trans_le hu) _ (hs.of_le (by simp)) (supp_lobe h m) hz]
  rw [tsum_eq_single h (fun n hn => ?_)]
  · simp [hh.ne', lobe_lattice hu hb]
  · by_cases hz : n=0
    · simp [hz]
    · simp [hz,lobe_lattice hu hb,hn]

end
end GouFixed.Detector
