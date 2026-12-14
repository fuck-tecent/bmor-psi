import Conjectures.Goldbach.Anon12Artin.Circle

namespace Conjectures.Goldbach.Anon12Artin_aux.Circle

open Finset SieveParity.KloostermanGeneralWeilBound_aux

noncomputable section

def loss (q len : ℕ) : ℝ := len / (q : ℝ) + 2 * (1 + Real.log q)

lemma long_interval {q : ℕ} [NeZero q] (len : ℕ) :
    ∑ freq : ZMod q, ‖intervalFourier q 0 len freq‖ ≤ (q : ℝ) * loss q len := by
  have hq : 0 < q := NeZero.pos q
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsum (f : ZMod q → ℝ) : (∑ u : ZMod q, f u) = ∑ k ∈ range q, f k := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm
  rw [hsum, sum_range_eq_add_Ico _ hq, Nat.cast_zero]
  have hh : (∑ k ∈ Ico 1 q, (k : ℝ)⁻¹) ≤ 1 + Real.log q := by
    apply le_trans _ (harmonic_le_one_add_log q)
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    exact sum_le_sum_of_subset_of_nonneg
      (fun k hk => mem_Icc.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.le⟩)
      (fun _ _ _ => by positivity)
  refine (add_le_add (intervalFourier_norm_le_length 0 len (0 : ZMod q))
    (sum_le_sum fun k hk => intervalFourier_norm_le_reciprocals 0 len k
      (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)).trans ?_
  rw [← mul_sum, sum_add_distrib,
    sum_Ico_reflect (fun n : ℕ => (n : ℝ)⁻¹) 1 (m := q) (n := q) (by omega),
    Nat.add_sub_cancel_left, Nat.add_sub_cancel_right, loss, mul_add _ (_ / _), mul_div_cancel₀ _ hq0.ne']
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hh]) hq0.le)

variable {q : ℕ} [Fact q.Prime]

lemma loss_nonneg (len : ℕ) : 0 ≤ loss q len := by
  have hl : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (Fact.out : q.Prime).one_le)
  unfold loss
  positivity

set_option maxHeartbeats 600000 in
lemma progression (F : ZMod q → ℂ) {bound : ℝ} (hb : 0 ≤ bound)
    (hF : ∀ freq : ZMod q, ‖∑ x : ZMod q, F x * ZMod.stdAddChar (freq*x)‖ ≤ bound)
    (offset stride : ZMod q) (hs : stride ≠ 0) (len : ℕ) :
    ‖∑ j ∈ range len, F (offset + stride * j)‖ ≤ loss q len * bound := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have hbound (freq : ZMod q) : ‖ZMod.dft F freq‖ ≤ bound := by
    simpa only [ZMod.dft_apply, smul_eq_mul, neg_mul, mul_comm freq, mul_comm (F _)] using hF (-freq)
  have hinv (arg : ZMod q) : F arg = (q : ℂ)⁻¹ *
      ∑ freq : ZMod q, ZMod.stdAddChar (freq * arg) * ZMod.dft F freq := by
    simpa only [ZMod.invDFT_apply, smul_eq_mul] using congrFun (ZMod.dft.symm_apply_apply F).symm arg
  have hfourier (freq : ZMod q) : (∑ j ∈ range len,
      ZMod.stdAddChar (freq * (offset + stride * (j : ZMod q))) * ZMod.dft F freq) =
      ZMod.stdAddChar (freq * offset) * intervalFourier q 0 len (freq * stride) * ZMod.dft F freq := by
    simp only [intervalFourier, Int.cast_zero, zero_add, mul_sum, sum_mul, mul_add,
      AddChar.map_add_eq_mul, mul_assoc]
  have hcomp : (∑ j ∈ range len, F (offset + stride * j)) = (q : ℂ)⁻¹ *
      ∑ freq : ZMod q, ZMod.stdAddChar (freq * offset) * intervalFourier q 0 len (freq * stride) *
        ZMod.dft F freq := by
    conv_lhs => arg 2; ext; rw [hinv]
    rw [← mul_sum, sum_comm]
    exact congrArg _ (sum_congr rfl fun freq _ => hfourier freq)
  rw [hcomp, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (q : ℝ)⁻¹ * ∑ freq : ZMod q, ‖intervalFourier q 0 len (freq * stride)‖ * bound := by
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun freq _ => ?_))
        (by positivity)
      rw [norm_mul, norm_mul, stdAddChar_norm, one_mul]
      exact mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _)
    _ = (q : ℝ)⁻¹ * ((∑ freq : ZMod q, ‖intervalFourier q 0 len freq‖) * bound) := by
      rw [← sum_mul]
      exact congrArg (fun total => (q : ℝ)⁻¹ * (total * bound))
        (Equiv.sum_comp (Equiv.mulRight₀ stride hs) (fun freq => ‖intervalFourier q 0 len freq‖))
    _ ≤ (q : ℝ)⁻¹ * (q * loss q len * bound) := by gcongr; exact long_interval _
    _ = _ := by field_simp

theorem rectangle (hq : 2 < q) (a b stride : ZMod q) (hs : stride ≠ 0) (len wid : ℕ) :
    ‖∑ j ∈ range len, ∑ k ∈ range wid, kernel (a + stride * (j : ZMod q)) (b + stride * (k : ZMod q))‖ ≤
      loss q len * (loss q wid * (2 * Real.sqrt q)) := by
  refine progression (fun u => ∑ k ∈ range wid, kernel u (b + stride * (k : ZMod q)))
    (mul_nonneg (loss_nonneg _) (by positivity)) (fun first => ?_) a stride hs len
  simp only [sum_mul]
  rw [sum_comm]
  refine progression (fun v => ∑ u : ZMod q, kernel u v * ZMod.stdAddChar (first*u))
    (by positivity) (fun second => ?_) b stride hs wid
  simp only [sum_mul, mul_assoc, ← AddChar.map_add_eq_mul]
  rw [sum_comm]
  exact transform_bound hq first second

end

end Conjectures.Goldbach.Anon12Artin_aux.Circle
