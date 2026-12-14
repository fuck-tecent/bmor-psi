import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter
namespace SignedArcs

noncomputable def scaleAboveCutoff (K : ℝ) : ℕ := ⌈Real.exp ((Real.log K)^5)⌉₊

theorem cutoff_scale_log_bounds {K : ℝ} (hK : Real.exp 1 ≤ K) :
    (Real.log K)^5 ≤ Real.log (scaleAboveCutoff K) ∧
    Real.log (scaleAboveCutoff K) ≤ 2 * (Real.log K)^5 := by
  let L := (Real.log K)^5
  have hK0 : 0<K := (Real.exp_pos _).trans_le hK
  have hL1 : 1≤L := one_le_pow₀ ((Real.le_log_iff_exp_le hK0).2 hK)
  have hL0 : 0<L := zero_lt_one.trans_le hL1
  have he : 0<Real.exp L := Real.exp_pos _
  have hn : Real.exp L≤(scaleAboveCutoff K : ℝ) := Nat.le_ceil _
  constructor
  · exact (Real.le_log_iff_exp_le (he.trans_le hn)).2 hn
  · apply (Real.log_le_iff_le_exp (he.trans_le hn)).2
    have hlt : (scaleAboveCutoff K : ℝ)<Real.exp L+1 :=
      Nat.ceil_lt_add_one he.le
    have hE : 2 ≤ Real.exp L := (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1:ℝ)]).trans
      (Real.exp_le_exp.mpr hL1)
    have hb : Real.exp L+1≤Real.exp L * Real.exp L := by nlinarith only [hE,mul_nonneg he.le (show 0≤Real.exp L-2 by linarith)]
    have heq : Real.exp L*Real.exp L = Real.exp (2*L) := by rw [← Real.exp_add,two_mul]
    exact hlt.le.trans (hb.trans_eq heq)

theorem cutoff_scale_tendsto : Tendsto scaleAboveCutoff atTop atTop := by
  have ht := (Real.tendsto_exp_atTop.comp
    ((tendsto_pow_atTop (n:=5) (by decide : 5≠0)).comp Real.tendsto_log_atTop))
  exact tendsto_atTop.2 fun n =>
    ((tendsto_atTop.1 ht) (n:ℝ)).mono fun K h =>
      Nat.cast_le.mp (h.trans (Nat.le_ceil _))

theorem cutoff_scale_fits {K : ℝ} (hK : Real.exp 1≤K) :
    Real.exp ((Real.log (scaleAboveCutoff K))^(1/5:ℝ)/2) ≤ K ∧
    K≤Real.exp ((Real.log (scaleAboveCutoff K))^(1/5:ℝ)) := by
  have hK0 : 0<K := (Real.exp_pos _).trans_le hK
  have hlog := (Real.le_log_iff_exp_le hK0).2 hK
  obtain ⟨h₁,h₂⟩ := cutoff_scale_log_bounds hK
  have hbase := zero_le_one.trans hlog
  have h₁' := Real.rpow_le_rpow (pow_nonneg hbase _) h₁ (by norm_num : (0:ℝ)≤1/5)
  have h₂' := Real.rpow_le_rpow ((pow_nonneg hbase _).trans h₁) h₂ (by norm_num : (0:ℝ)≤1/5)
  have hh : ((Real.log K)^5)^(1/5:ℝ)=Real.log K := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hbase]
    norm_num
  rw [hh] at h₁'
  have hh₂ : (2*((Real.log K)^5))^(1/5:ℝ) ≤ 2*Real.log K := by
    rw [Real.mul_rpow (by positivity) (by positivity),hh]
    apply mul_le_mul_of_nonneg_right _ hbase
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (1/5:ℝ)≤1)).trans_eq (Real.rpow_one 2)
  constructor
  · calc _ ≤ Real.exp (Real.log K) := Real.exp_le_exp.mpr (by linarith only [h₂'.trans hh₂])
         _ = K := Real.exp_log hK0
  · simpa only [Real.exp_log hK0] using Real.exp_le_exp.mpr h₁'

end SignedArcs
