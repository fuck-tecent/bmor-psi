import Conjectures.Goldbach.Ogp12ErdosDistinct.DenseRows

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

structure Scales (X R A B F L : ℝ) : Prop where
  log : 1000000 ≤ L
  big : L ^ 1000 ≤ F
  side : F ^ 5 ≤ B
  moduli : 1 ≤ R
  width : F ^ 100 * R * B ≤ A
  fourth : F ^ 100 * R ^ 4 ≤ A * B
  size : A ^ 2 * B ^ 2 = X
  divisor : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ X → tau u ≤ F
  quarter : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ X → tau u ^ 4 ≤ L * u
  logs : 1 + Real.log X ≤ L
  physical : physLoss X ≤ L * X

variable {X R A B F L : ℝ}

lemma pow_coeff {C : ℝ} {i j : ℕ} (hl : 1000000 ≤ L) (hc : C ≤ 1000000) (hij : i < j) :
    C * L ^ i ≤ L ^ j := by
  have h₁ : 1 ≤ L := by linarith
  exact (mul_le_mul_of_nonneg_right (hc.trans hl) (by positivity : 0 ≤ L ^ i)).trans
    ((pow_succ' L i).symm.le.trans (pow_le_pow_right₀ h₁ hij))

lemma Scales.log_one (s : Scales X R A B F L) : 1 ≤ L := by linarith [s.log]

lemma Scales.large (s : Scales X R A B F L) : L ≤ F :=
  (le_self_pow₀ s.log_one (by decide : (1000 : ℕ) ≠ 0)).trans s.big

lemma Scales.ones (s : Scales X R A B F L) : 1 ≤ L ∧ 1 ≤ F ∧ 1 ≤ B ∧ 1 ≤ R ∧ 1 ≤ A ∧ 1 ≤ X := by
  have hl := s.log_one
  have hf := hl.trans s.large
  have hb := (one_le_pow₀ hf).trans s.side
  have hr := s.moduli
  have ha := (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hf) hr) hb).trans s.width
  exact ⟨hl, hf, hb, hr, ha, s.size ▸ one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (one_le_pow₀ hb)⟩

lemma Scales.absorb (s : Scales X R A B F L) (i j k : ℕ) (C : ℝ) (hc : C ≤ 1000000)
    (hi : i < 1000) (hj : j < k) : C * L ^ i * F ^ j ≤ F ^ k := by
  have hf := s.log_one.trans s.large
  exact (mul_le_mul_of_nonneg_right ((pow_coeff s.log hc hi).trans s.big) (by positivity : 0 ≤ F ^ j)).trans
    ((pow_succ' F j).symm.le.trans (pow_le_pow_right₀ hf hj))

lemma Scales.small (s : Scales X R A B F L) : F ^ 4 * R ^ 2 ≤ X := by
  obtain ⟨_, hf, hb, hr, ha, _⟩ := s.ones
  calc
    _ = (F ^ 2 * R) ^ 2 := by ring
    _ ≤ A ^ 2 * B ^ 2 := by
      refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg A) (one_le_pow₀ hb))
      refine pow_le_pow_left₀ (by positivity) (le_trans ?_ s.width) _
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ F ^ 100 * R) hb)
      gcongr; norm_num
    _ = _ := s.size

set_option maxRecDepth 4096 in
lemma Scales.low (s : Scales X R A B F L) :
    LowOrders (B ^ 2) (F ^ 4 * R ^ 2) (L ^ 20) (L ^ 140) (L ^ 320) := by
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

def packetWidth (R A B L : ℝ) := L * R * B / A

lemma Scales.width_le (s : Scales X R A B F L) : packetWidth R A B L ≤ 1 := by
  obtain ⟨hl, hf, hb, hr, ha, _⟩ := s.ones
  rw [packetWidth, div_le_iff₀ (by positivity), one_mul]
  exact le_trans (by gcongr; exact s.large.trans (le_self_pow₀ hf (by decide))) s.width

set_option maxRecDepth 4096 in
lemma Scales.long (s : Scales X R A B F L) (h : R * L ^ 16 < B) :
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

lemma Scales.mid_size (s : Scales X R A B F L) (h : B ≤ R * L ^ 16) : F ^ 90 * R ^ 3 ≤ A := by
  obtain ⟨hl, hf, hb, hr, ha, _⟩ := s.ones
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < B)).mp
  calc
    _ ≤ F ^ 90 * R ^ 3 * (R * L ^ 16) := by gcongr
    _ ≤ F ^ 100 * R ^ 4 := by
      linarith only [mul_le_mul_of_nonneg_right (s.absorb 16 90 100 1 (by norm_num) (by decide) (by decide))
        (by positivity : 0 ≤ R ^ 4)]
    _ ≤ _ := s.fourth

set_option maxRecDepth 4096 in
lemma Scales.crowd (s : Scales X R A B F L) (h : B ≤ R * L ^ 16) :
    Crowd R (F ^ 4 * R ^ 2) (F ^ 5 * R / A) F (L ^ 20) := by
  obtain ⟨hl, hf, hb, hr, ha, _⟩ := s.ones
  refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, ?_,
    fun u hu hu' => s.divisor u hu (hu'.trans s.small)⟩
  rw [div_mul_eq_mul_div, div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul]
  have hF : 6 < F := by linarith [s.log, s.large]
  have he : 6 * F ^ 14 < F ^ 180 := lt_of_lt_of_le (mul_lt_mul_of_pos_right hF (by positivity))
    ((pow_succ' F 14).symm.le.trans (pow_le_pow_right₀ hf (by decide)))
  linarith only [pow_le_pow_left₀ (by positivity) (s.mid_size h) 2,
    mul_lt_mul_of_pos_right he (by positivity : 0 < R ^ 6)]

set_option maxRecDepth 4096 in
lemma Scales.medium (s : Scales X R A B F L) (h : B ≤ R * L ^ 16) (hw : 2 * R * L ^ 20 < B ^ 2) :
    MediumRange R (B ^ 2) (packetWidth R A B L) (F ^ 4 * R ^ 2) (F ^ 5 * R / A)
      (L ^ 20) (L ^ 140) (L ^ 320) (L ^ 320 / A) := by
  obtain ⟨hl, hf, hb, hr, ha, _⟩ := s.ones
  refine ⟨by positivity, hw, ?_, ?_, ?_, ?_, s.low⟩
  · rw [packetWidth, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul]
    have he : 162 * L ^ 37 < F ^ 90 := lt_of_lt_of_le
      (mul_lt_mul_of_pos_right (by norm_num : (162 : ℝ) < 163) (by positivity)) (by
        simpa using s.absorb 37 0 90 163 (by norm_num) (by decide) (by decide))
    linarith only [s.mid_size h, mul_lt_mul_of_pos_right he (by positivity : 0 < R ^ 3),
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 162 * L ^ 21 * R ^ 2)]
  · gcongr; simpa using s.absorb 20 0 4 18 (by norm_num) (by decide) (by decide)
  · rw [Real.sqrt_sq (by positivity), packetWidth]
    field_simp
    simpa using s.absorb 21 0 5 36 (by norm_num) (by decide) (by decide)
  · rw [Real.sqrt_sq (by positivity), packetWidth]
    field_simp
    exact le_trans (by norm_num : (36 : ℝ) ≤ 1000000) (s.log.trans (le_self_pow₀ hl (by decide)))

set_option maxRecDepth 4096 in
lemma Scales.short (s : Scales X R A B F L) (h : B ≤ R * L ^ 16) :
    ShortRange R (B ^ 2) (packetWidth R A B L) (F ^ 4 * R ^ 2) (F ^ 5 * R / A)
      (L ^ 20) (L ^ 140) (L ^ 320) (L ^ 320 / A) (R * F ^ 4) (L ^ 24 / A) := by
  obtain ⟨hl, hf, hb, hr, ha, _⟩ := s.ones
  have hA := s.mid_size h
  have hl' := s.log
  have hF : 0 < F := by positivity
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, ?_, ?_, s.low⟩
  · rw [mul_comm]; gcongr; exact le_self_pow₀ hr (by decide)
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
lemma Scales.rows (s : Scales X R A B F L) (h : B ≤ R * L ^ 16) (hw : B ^ 2 ≤ 2 * R * L ^ 20) :
    RowsRange R (B ^ 2) (packetWidth R A B L) F (L ^ 20) (R * F ^ 4) (L ^ 24 / A) := by
  obtain ⟨hl, hf, hb, hr, ha, _⟩ := s.ones
  have hl' := s.log
  refine ⟨one_le_pow₀ hl, (pow_coeff hl' (by norm_num) (by decide : 20 < 1000)).trans s.big,
    ?_, ?_, ?_, le_rfl, ?_, ?_⟩
  · rw [Real.sqrt_sq (by positivity)]; exact (pow_le_pow_right₀ hf (by decide : 2 ≤ 5)).trans s.side
  · rw [packetWidth, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul]
    apply (mul_lt_mul_iff_left₀ (by positivity : 0 < B)).mp
    have he := s.absorb 21 2 100 13 (by norm_num) (by decide) (by decide)
    linarith only [s.fourth, mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ R ^ 4),
      mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 6 * F ^ 2 * L * R ^ 3),
      (by positivity : 0 < F ^ 2 * R ^ 4 * L ^ 21)]
  · rw [Real.sqrt_sq (by positivity), packetWidth, ← mul_div_assoc, div_mul_eq_mul_div,
      div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul]
    have he := s.absorb 21 4 90 21 (by norm_num) (by decide) (by decide)
    linarith only [s.mid_size h, mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ R ^ 3),
      mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 10 * F ^ 4 * L * R ^ 2),
      (by positivity : 0 < F ^ 4 * R ^ 3 * L ^ 21)]
  · rw [Real.sqrt_sq (by positivity), packetWidth]; field_simp
    exact le_trans (by norm_num : (32 : ℝ) ≤ 1000000) (hl'.trans (le_self_pow₀ hl (by decide)))
  · intro n hn hn'
    apply s.divisor n hn; refine hn'.trans (le_trans ?_ s.small)
    rw [show F ^ 2 * R * R = F ^ 2 * R ^ 2 by ring]; gcongr; norm_num

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
