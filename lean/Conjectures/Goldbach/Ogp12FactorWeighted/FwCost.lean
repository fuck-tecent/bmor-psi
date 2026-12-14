import Conjectures.Goldbach.Ogp12FactorWeighted.FwSuitable

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

variable {X R A B F L θ U : ℝ} {Q : Finset ℕ} {c : ℕ → ℕ} {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}

lemma ExtScale.tail (s : ExtScale X R A B F L) (p : FwBlock X θ R (B ^ 2) L (packetWidth R A B L) Q c W f) :
    R * (W.card * (1 / X ^ 16) ^ 2) ≤ B ^ 2 / L ^ 20 := by
  obtain ⟨hl, hf, hb, hr, ha, hx⟩ := s.ones
  have hw := fw_card (zero_le_one.trans hx) p.dirs
  have hL : L ≤ X := s.large.trans ((le_self_pow₀ hf (by decide : (26 : ℕ) ≠ 0)).trans
    ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)).trans s.small))
  calc
    _ ≤ X * (60 * X * (1 / X ^ 16) ^ 2) := by gcongr; exact p.upper
    _ ≤ 1 / X ^ 20 := by field_simp; exact le_trans (by linarith [s.log] : (60 : ℝ) ≤ X) (le_self_pow₀ hx (by decide))
    _ ≤ _ := by gcongr; exact one_le_pow₀ hb

lemma ExtScale.crowd_cost (s : ExtScale X R A B F L) (ho : AdmissibleOrder R A B F U) :
    crowdLoss X R (B ^ 2) U (F ^ 5 * R / A) F (L ^ 20) ≤ B ^ 2 / L ^ 17 := by
  obtain ⟨hl, hf, hb, hr, ha, hx⟩ := s.ones
  have hL := s.log
  have hu := ho.pos
  have hc : 8 * U * (F ^ 5 * R / A) * F ≤ 1 / L ^ 20 := by
    field_simp
    refine le_trans ?_ ho.rate
    linarith only [mul_le_mul_of_nonneg_right (s.absorb 20 6 100 8 (by norm_num) (by decide) (by decide))
      (by positivity : 0 ≤ U * R)]
  have he : 4 * U * (F ^ 5 * R / A * R) * F ≤ B ^ 2 / L ^ 20 := by
    field_simp
    linarith only [ho.tail, mul_le_mul_of_nonneg_right
      (s.absorb 20 6 100 4 (by norm_num) (by decide) (by decide)) (by positivity : 0 ≤ U * R ^ 2)]
  have he' : F ≤ B ^ 2 / L ^ 20 := by
    rw [le_div_iff₀ (by positivity), mul_comm]; apply le_trans _ (s.side.trans (le_self_pow₀ hb (by decide)))
    simpa using s.absorb 20 1 5 1 (by norm_num) (by decide) (by decide)
  unfold crowdLoss crowdRate
  rw [add_mul _ 1, one_mul]
  calc
    _ ≤ B ^ 2 * (1 / L ^ 20 + 1 / L ^ 20) * L + (B ^ 2 / L ^ 20 + B ^ 2 / L ^ 20) := by
      have := Real.log_nonneg hx
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hc _) (sq_nonneg _))
        s.logs (by positivity) (by positivity)) (add_le_add he he')
    _ ≤ _ := by
      field_simp
      linarith only [hl, le_self_pow₀ hl (by decide : (3 : ℕ) ≠ 0),
        pow_coeff hL (by norm_num : (4 : ℝ) ≤ 1000000) (by decide : 1 < 3)]

set_option maxRecDepth 4096 in
lemma ExtScale.block_cost (s : ExtScale X R A B F L) (p : FwBlock X θ R (B ^ 2) L (packetWidth R A B L) Q c W f)
    (ho : AdmissibleOrder R A B F U) : blockMinor X R (B ^ 2) L U (F ^ 5 * R / A)
      F (L ^ 20) (B ^ 2 / L ^ 20) (L ^ 4) W ≤ B ^ 2 / L ^ 5 := by
  obtain ⟨hl, hf, hb, hr, ha, hx⟩ := s.ones
  have hl' := s.log
  have ht := s.tail p
  unfold blockMinor freqMinor
  have ht' : 2 * R * W.card * (1 / X ^ 16) ^ 2 ≤ 2 * (B ^ 2 / L ^ 20) := by linarith only [ht]
  calc
    _ ≤ 2 * L ^ 4 * (B ^ 2 / L ^ 20 + 4 * L * (B ^ 2 / L ^ 17)) + B ^ 2 / L ^ 20 +
        (B ^ 2 / L ^ 20 * L ^ 4 + 2 * (B ^ 2 / L ^ 20)) := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left (s.crowd_cost ho) (by positivity)) _) (by positivity)) ht) (add_le_add_right ht' _)
    _ ≤ _ := by
      field_simp
      linarith only [one_le_pow₀ hl (n := 8), pow_le_pow_right₀ hl (by decide : 4 ≤ 8),
        pow_coeff hl' (by norm_num : (14 : ℝ) ≤ 1000000) (by decide : 8 < 15)]

lemma ExtScale.cap (s : ExtScale X R A B F L) (h : R * L ^ 16 < B) :
    R * capWeight R (B ^ 2) L ≤ 12 * L * B ^ 2 := by
  obtain ⟨hl, hf, hb, hr, ha, _⟩ := s.ones
  have hR : R ≤ B ^ 2 := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)).trans
    (h.le.trans (le_self_pow₀ hb (by decide)))
  unfold capWeight
  field_simp; linarith

lemma ExtScale.long_cost (s : ExtScale X R A B F L) (p : FwBlock X θ R (B ^ 2) L (packetWidth R A B L) Q c W f)
    (h : R * L ^ 16 < B) : longMinor X R (B ^ 2) L (4 * B / R) (L ^ 10) (L ^ 20) W ≤ B ^ 2 / L ^ 5 := by
  obtain ⟨hl, hf, hb, hr, ha, _⟩ := s.ones
  have hl' := s.log
  have hR : R ≤ B := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)).trans h.le
  unfold longMinor rareWeight
  rw [mul_add R, show (2 * L ^ 10 * R / L ^ 20) * capWeight R (B ^ 2) L =
    (2 * L ^ 10 / L ^ 20) * (R * capWeight R (B ^ 2) L) by ring]
  have hu : 4 * B / R + 1 ≤ 5 * B / R := by field_simp; linarith
  calc
    _ ≤ R * (L ^ 3 * R * (5 * B / R) * (4 * B / R) / L ^ 10) + B ^ 2 / L ^ 20 +
        2 * L ^ 10 / L ^ 20 * (12 * L * B ^ 2) := by
      exact add_le_add (add_le_add (by gcongr) (s.tail p)) (mul_le_mul_of_nonneg_left (s.cap h) (by positivity))
    _ ≤ _ := by
      field_simp
      linarith only [one_le_pow₀ hl (n := 13), pow_le_pow_right₀ hl (by decide : 11 ≤ 13),
        pow_coeff hl' (by norm_num : (45 : ℝ) ≤ 1000000) (by decide : 13 < 15)]

set_option maxRecDepth 4096 in
lemma ExtScale.disk_cost (s : ExtScale X R A B F L) :
    12 * L ^ 5 * B ^ 2 * packetDiskCost A L ≤ X / L ^ 3 := by
  obtain ⟨hl, _, hb, _, ha, _⟩ := s.ones
  rw [← s.size, packetDiskCost]
  field_simp
  exact le_trans (by norm_num) (s.log.trans (le_self_pow₀ hl (by decide)))

lemma ExtScale.final_cost (s : ExtScale X R A B F L) (hphy : physLoss X ≤ L * X) :
    B ^ 2 / L ^ 5 * (60 * A ^ 2) + X / L ^ 3 + physLoss X / L ^ 4 ≤ X / L := by
  obtain ⟨hl, _, hb, _, ha, hx⟩ := s.ones
  refine (add_le_add_right (div_le_div_of_nonneg_right hphy (by positivity)) _).trans ?_
  rw [← s.size]; field_simp
  linarith only [one_le_pow₀ hl (n := 2), pow_coeff s.log (by norm_num : (62 : ℝ) ≤ 1000000) (by decide : 2 < 4)]


end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
