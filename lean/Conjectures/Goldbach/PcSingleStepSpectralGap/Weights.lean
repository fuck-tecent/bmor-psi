import Conjectures.Goldbach.PcSingleStepSpectralGap.Data

open Finset
noncomputable section
namespace CarryGap

namespace Params
variable (s : Params)

lemma prob_sum : ∑ r ∈ range (s.K+1), s.prob r = 1 := by
  have hr : s.r₀ ∈ range (s.K+1) := mem_range.mpr (Nat.lt_succ_of_le s.hr)
  have h (r : ℕ) : s.prob r = s.p / s.K +
      (if r = s.r₀ then 1-s.p-s.p / s.K else 0) := by
    unfold prob
    split <;> ring
  simp only [h,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_ite_eq',hr,
    ite_true,Nat.cast_add,Nat.cast_one]
  have := s.kpos
  field_simp
  ring

lemma w_sum : (∑ r ∈ range (s.K+1), s.w r) * (s.b:ℝ)^2 ≤ 4 := by
  calc
    _ ≤ ∑ r ∈ range (s.K+1), 4 * s.prob r := by
      rw [sum_mul]
      apply sum_le_sum
      intro r hr
      have h := Nat.le_of_lt_succ (mem_range.mp hr)
      have u : (s.b:ℝ) ≤ 2*(s.m r:ℝ) := by exact_mod_cast s.half h
      have g : (s.b:ℝ)^2 ≤ 4*(s.m r:ℝ)^2 := by
        nlinarith [s.bpos]
      unfold w
      rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos (s.m_pos h) 2)]
      linarith [mul_le_mul_of_nonneg_left g (s.prob_nn r)]
    _ = _ := by rw [← mul_sum,s.prob_sum,mul_one]

lemma w_scaled {A L : ℕ} (h : s.K ≤ A*L) :
    s.p*(∑ r ∈ range (s.K+1), s.w r) ≤ 16*A*L*s.lo := by
  have hb := s.bpos
  have hk := s.kpos
  have hp := s.hp
  unfold lo
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have ht : (s.K:ℝ) ≤ (A:ℝ)*L := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left s.w_sum (show 0 ≤ 4*s.p*s.K by positivity),
    mul_le_mul_of_nonneg_left ht hp.le]

lemma mass_nn (z : Pt) : 0 ≤ s.mass z := by
  apply sum_nonneg
  intro r _
  split
  · exact s.w_nn r
  · exact le_rfl

lemma mass_pos {z : Pt} (hz : z ∈ s.sqr 0) : 0 < s.mass z := by
  apply sum_pos'
  · intro r _
    split
    · exact s.w_nn r
    · exact le_rfl
  · refine ⟨0, mem_range.mpr (by omega),?_⟩
    rw [ite_eq_left ((s.mem_sqr z 0).mp hz)]
    exact s.lo_pos.trans_le (s.w_floor _ (Nat.zero_le _))

lemma mass_sum : ∑ z ∈ s.sqr 0, s.mass z = 1 := by
  unfold mass
  rw [sum_comm,← s.prob_sum]
  apply sum_congr rfl
  intro r hr
  have hs : (s.sqr 0).filter (s.ok r) = s.sqr r := by
    ext z
    simp only [mem_filter,s.mem_sqr,ok]
    have := s.m_mono r
    omega
  have hc : (s.sqr r).card = s.m r * s.m r := by simp [sqr]
  rw [← sum_filter,hs,sum_const,hc,nsmul_eq_mul,Nat.cast_mul,← sq,w]
  exact mul_div_cancel₀ _ (pow_ne_zero _ (s.m_pos (Nat.le_of_lt_succ (mem_range.mp hr))).ne')

end Params
end CarryGap
