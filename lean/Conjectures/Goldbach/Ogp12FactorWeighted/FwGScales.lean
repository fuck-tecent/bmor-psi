import Conjectures.Goldbach.Ogp12FactorWeighted.FwScale
import Conjectures.Goldbach.Ogp12FactorWeighted.FwGCapture
import Conjectures.Goldbach.Ogp12FiWeighted.PacketSaving

/- Scale bounds for the three order ranges. Adapted from
   Ogp12FiWeighted.Scales and Ogp12FiWeighted.PacketSaving. -/

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

variable {X R A B F L U : ℝ}

lemma ExtScale.absorb (s : ExtScale X R A B F L) (i j k : ℕ) (C : ℝ) (hc : C ≤ 1000000)
    (hi : i < 1000) (hj : j < k) : C * L ^ i * F ^ j ≤ F ^ k := by
  have hf := s.log_one.trans s.large
  exact (mul_le_mul_of_nonneg_right ((pow_coeff s.log hc hi).trans s.big) (by positivity : 0 ≤ F ^ j)).trans
    ((pow_succ' F j).symm.le.trans (pow_le_pow_right₀ hf hj))

set_option maxRecDepth 4096 in
lemma ExtScale.low (s : ExtScale X R A B F L) :
    LowOrders (B ^ 2) (F ^ 26 * R ^ 2) (L ^ 20) (L ^ 140) (L ^ 320) := by
  obtain ⟨hl, hf, hb, _, _, _⟩ := s.ones
  intro u h hu hu' hh he
  have ht := s.divisor _ hu (hu'.trans s.small)
  have hh' : 0 < (h : ℝ) := by positivity
  rcases he with h₁ | h₁
  · rcases le_or_gt (h : ℝ) (L ^ 140) with h₂ | h₂
    · right; refine ⟨h₁.trans ?_, h₂⟩
      calc
        _ ≤ 18 * L ^ 20 * (L ^ 140) ^ 2 := by gcongr
        _ = 18 * L ^ 300 := by ring
        _ ≤ _ := pow_coeff s.log (by norm_num) (by decide)
    left
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) hh'.le
    rw [mul_pow]
    calc
      _ ≤ (L ^ 20) ^ 4 * (L * (18 * L ^ 20 * (h : ℝ) ^ 2)) := by
        exact mul_le_mul_of_nonneg_left ((s.quarter u hu (hu'.trans s.small)).trans (mul_le_mul_of_nonneg_left h₁ (by positivity)))
          (by positivity)
      _ = 18 * L ^ 101 * (h : ℝ) ^ 2 := by ring
      _ ≤ (h : ℝ) ^ 2 * (h : ℝ) ^ 2 := by
        exact mul_le_mul_of_nonneg_right ((pow_coeff s.log (by norm_num) (by decide : 101 < 140)).trans
          (h₂.le.trans (le_self_pow₀ (Nat.one_le_cast.mpr hh) (by decide)))) (sq_nonneg _)
      _ = _ := by ring
  · left
    have he : 2 * L ^ 40 * F ^ 1 ≤ F ^ 5 := s.absorb 40 1 5 2 (by norm_num) (by decide) (by decide)
    rw [pow_one] at he
    have he' := (he.trans s.side).trans (le_self_pow₀ hb (by decide : (2 : ℕ) ≠ 0))
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * L ^ 20)).mp
    linarith only [he', h₁, mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * L ^ 40)]


lemma ExtScale.low_order (s : ExtScale X R A B F L) (h : AdmissibleOrder R A B F U) :
    LowOrders (B ^ 2) U (L ^ 20) (L ^ 140) (L ^ 320) :=
  fun u k hu hu' hk he => s.low u k hu (hu'.trans h.small) hk he

lemma ExtScale.width_le (s : ExtScale X R A B F L) : packetWidth R A B L ≤ 1 := by
  obtain ⟨hl, hf, hb, hr, ha, _⟩ := s.ones
  rw [packetWidth, div_le_iff₀ (by positivity), one_mul]
  exact le_trans (by gcongr; exact s.large.trans (le_self_pow₀ hf (by decide))) s.width

set_option maxRecDepth 4096 in
lemma ExtScale.long (s : ExtScale X R A B F L) (h : R * L ^ 16 < B) :
    LongRange R (B ^ 2) (packetWidth R A B L) (4 * B / R) (L ^ 10) (L ^ 20)
      (L ^ 23 * R ^ 2 / A) (L ^ 320) (L ^ 320 / A) := by
  obtain ⟨hl, hf, hb, hr, ha, _⟩ := s.ones
  have hl' := s.log
  have hR : R ≤ B := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)).trans h.le
  have hA : F ^ 100 * R ^ 2 ≤ A := by rw [sq, ← mul_assoc]; exact le_trans (by gcongr) s.width
  unfold packetWidth
  constructor
  · rw [Real.sqrt_sq (by positivity), mul_div_cancel₀ _ (by positivity)]
  · exact one_le_pow₀ hl
  · rw [lt_div_iff₀ (by positivity), mul_right_comm]
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 10 ≤ 16)) (by positivity : 0 ≤ R)
    linarith
  · exact pow_coeff hl' (by norm_num) (by decide)
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    have he := s.absorb 21 0 100 64 (by norm_num) (by decide) (by decide)
    linarith only [s.width, mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ R * B)]
  · field_simp
    nlinarith only [hl', sq_nonneg (L - 1)]
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    have he := s.absorb 123 0 100 98304 (by norm_num) (by decide) (by decide)
    linarith only [hA, mul_le_mul_of_nonneg_right he (sq_nonneg R)]
  · rw [show L ^ 320 = (L ^ 160) ^ 2 by ring, ← pow_mul]
    exact pow_le_pow_left₀ (by positivity) (pow_coeff hl' (by norm_num) (by decide)) _
  · field_simp
    exact hl'.trans (le_self_pow₀ hl (by decide)) |>.trans' (by norm_num)


lemma ExtScale.mid_size (s : ExtScale X R A B F L) (hm : B^3 ≤ R^2) :
    F^90 * R^3 ≤ A := by
  obtain ⟨_,hf,_,hr,_,_⟩ := s.ones
  exact le_trans (by gcongr;norm_num) (s.middle hm)

set_option maxRecDepth 4096 in
lemma ExtScale.crowd (s : ExtScale X R A B F L) (h : AdmissibleOrder R A B F U) :
    Crowd R U (F ^ 5 * R / A) F (L ^ 20) := by
  obtain ⟨hl,hf,hb,hr,ha,_⟩ := s.ones
  have hu := h.pos
  refine ⟨by positivity,by positivity,by positivity,by positivity,by positivity,?_,
    fun u hu hu' => s.divisor u hu (hu'.trans (h.small.trans s.small))⟩
  rw [div_mul_eq_mul_div, div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul]
  have hF : 6 < F := by linarith [s.log,s.large]
  have he : 6 * F ^ 10 < F ^ 100 := lt_of_lt_of_le (mul_lt_mul_of_pos_right hF (by positivity))
    ((pow_succ' F 10).symm.le.trans (pow_le_pow_right₀ hf (by decide)))
  linarith only [mul_lt_mul_of_pos_right he (by positivity : 0 < U*R^4),h.plane]

set_option maxRecDepth 4096 in
lemma ExtScale.medium (s : ExtScale X R A B F L) (h : B ≤ R * L ^ 16) (hm : B^3 ≤ R^2) (hw : 2 * R * L ^ 20 < B ^ 2) :
    MediumRange R (B ^ 2) (packetWidth R A B L) (F ^ 4 * R ^ 2) (F ^ 5 * R / A)
      (L ^ 20) (L ^ 140) (L ^ 320) (L ^ 320 / A) := by
  obtain ⟨hl, hf, hb, hr, ha, _⟩ := s.ones
  refine ⟨by positivity, hw, ?_, ?_, ?_, ?_, s.low_order (s.medium_order hm
    ((le_mul_of_one_le_right (by positivity : 0 ≤ R) (one_le_pow₀ hl (n := 20))).trans
      (by linarith [show 0 ≤ R * L^20 by positivity])))⟩
  · rw [packetWidth, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul]
    have he : 162 * L ^ 37 < F ^ 90 := lt_of_lt_of_le
      (mul_lt_mul_of_pos_right (by norm_num : (162 : ℝ) < 163) (by positivity)) (by
        simpa using s.absorb 37 0 90 163 (by norm_num) (by decide) (by decide))
    linarith only [s.mid_size hm, mul_lt_mul_of_pos_right he (by positivity : 0 < R ^ 3),
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 162 * L ^ 21 * R ^ 2)]
  · gcongr; simpa using s.absorb 20 0 4 18 (by norm_num) (by decide) (by decide)
  · rw [Real.sqrt_sq (by positivity), packetWidth]
    field_simp
    simpa using s.absorb 21 0 5 36 (by norm_num) (by decide) (by decide)
  · rw [Real.sqrt_sq (by positivity), packetWidth]
    field_simp
    exact le_trans (by norm_num : (36 : ℝ) ≤ 1000000) (s.log.trans (le_self_pow₀ hl (by decide)))

set_option maxRecDepth 4096 in
lemma ExtScale.short (s : ExtScale X R A B F L) (h : B ≤ R * L ^ 16) (hm : B^3 ≤ R^2) :
    ShortRange R (B ^ 2) (packetWidth R A B L) (R * F ^ 4) (F ^ 5 * R / A)
      (L ^ 20) (L ^ 140) (L ^ 320) (L ^ 320 / A) (R * F ^ 4) (L ^ 24 / A) := by
  obtain ⟨hl, hf, hb, hr, ha, _⟩ := s.ones
  have hA := s.mid_size hm
  have hl' := s.log
  have hF : 0 < F := by positivity
  refine ⟨by positivity, by positivity, le_rfl, ?_, ?_, ?_, ?_, s.low_order (s.small_order hm)⟩
  · field_simp; exact (pow_le_pow_right₀ hl (by decide : 24 ≤ 1000)).trans s.big
  · gcongr; norm_num
  · rw [div_mul_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul]
    have he := s.absorb 24 8 90 3 (by norm_num) (by decide) (by decide)
    linarith only [hA, mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ R ^ 3),
      (by positivity : 0 < F ^ 8 * R ^ 3 * L ^ 24)]
  · rw [Real.sqrt_sq (by positivity), packetWidth, div_mul_eq_mul_div, ← mul_div_assoc, ← add_div,
      ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul]
    have he := s.absorb 40 4 90 4 (by norm_num) (by decide) (by decide)
    have hL := le_self_pow₀ hl (by decide : (24 : ℕ) ≠ 0)
    linarith only [hA, mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ R ^ 3),
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3 * F ^ 4 * R ^ 2 * L ^ 24),
      mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ F ^ 4 * R ^ 2 * B),
      (by positivity : 0 < F ^ 4 * R ^ 3 * L ^ 40)]


set_option maxRecDepth 4096 in
lemma ExtScale.amplified (s : ExtScale X R A B F L) (hm : R^2 ≤ B^3)
    (hw : 50 * R * L ^ 20 < B ^ 2) :
    AmplifiedRange R (B ^ 2) (packetWidth R A B L) (bigOrder F R B) (F ^ 5 * R / A)
      (L ^ 20) (L ^ 140) (L ^ 320) (L ^ 320 / A) := by
  obtain ⟨hl,hf,hb,hr,ha,_⟩ := s.ones
  refine ⟨by positivity,hw,?_,?_,s.low_order (s.big_order hm)⟩
  · rw [Real.sqrt_sq (by positivity),packetWidth]
    field_simp
    simpa using s.absorb 21 0 5 36 (by norm_num) (by decide) (by decide)
  · rw [Real.sqrt_sq (by positivity),packetWidth]
    field_simp
    exact le_trans (by norm_num : (36 : ℝ) ≤ 1000000) (s.log.trans (le_self_pow₀ hl (by decide)))

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
