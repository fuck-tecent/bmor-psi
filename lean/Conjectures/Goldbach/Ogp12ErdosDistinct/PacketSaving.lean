import Conjectures.Goldbach.Ogp12ErdosDistinct.Scales

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

variable {X R A B F L θ : ℝ} {Q : Finset ℕ} {c : ℕ → ℕ} {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}

lemma Scales.tail (s : Scales X R A B F L) (p : Block X θ R (B ^ 2) L (packetWidth R A B L) Q c W f) :
    R * (W.card * (1 / X ^ 16) ^ 2) ≤ B ^ 2 / L ^ 20 := by
  obtain ⟨hl, hf, hb, hr, ha, hx⟩ := s.ones
  have hw := (Nat.cast_le.mpr (card_le_card p.dirs)).trans (direction_card (zero_le_one.trans hx))
  have hL : L ≤ X := s.large.trans ((le_self_pow₀ hf (by decide : (4 : ℕ) ≠ 0)).trans
    ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)).trans s.small))
  calc
    _ ≤ X * (60 * X * (1 / X ^ 16) ^ 2) := by gcongr; exact p.upper
    _ ≤ 1 / X ^ 20 := by field_simp; exact le_trans (by linarith [s.log] : (60 : ℝ) ≤ X) (le_self_pow₀ hx (by decide))
    _ ≤ _ := by gcongr; exact one_le_pow₀ hb

lemma Scales.crowd_cost (s : Scales X R A B F L) (h : B ≤ R * L ^ 16) :
    crowdLoss X R (B ^ 2) (F ^ 4 * R ^ 2) (F ^ 5 * R / A) F (L ^ 20) ≤ B ^ 2 / L ^ 17 := by
  obtain ⟨hl, hf, hb, hr, ha, hx⟩ := s.ones
  have hL := s.log
  have hc : 8 * (F ^ 4 * R ^ 2) * (F ^ 5 * R / A) * F ≤ 1 / L ^ 20 := by
    field_simp
    refine le_trans ?_ (s.mid_size h)
    linarith only [mul_le_mul_of_nonneg_right (s.absorb 20 10 90 8 (by norm_num) (by decide) (by decide))
      (by positivity : 0 ≤ R ^ 3)]
  have he : 4 * (F ^ 4 * R ^ 2) * (F ^ 5 * R / A * R) * F ≤ B / L ^ 20 := by
    field_simp
    linarith only [s.fourth, mul_le_mul_of_nonneg_right
      (s.absorb 20 10 100 4 (by norm_num) (by decide) (by decide)) (by positivity : 0 ≤ R ^ 4)]
  have he' : F ≤ B / L ^ 20 := by
    rw [le_div_iff₀ (by positivity), mul_comm]; apply le_trans _ s.side
    simpa using s.absorb 20 1 5 1 (by norm_num) (by decide) (by decide)
  unfold crowdLoss crowdRate
  rw [add_mul _ 1, one_mul]
  calc
    _ ≤ B ^ 2 * (1 / L ^ 20 + 1 / L ^ 20) * L + (B / L ^ 20 + B / L ^ 20) := by
      have := Real.log_nonneg hx
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hc _) (sq_nonneg _))
        s.logs (by positivity) (by positivity)) (add_le_add he he')
    _ ≤ B ^ 2 * (1 / L ^ 20 + 1 / L ^ 20) * L + (B ^ 2 / L ^ 20 + B ^ 2 / L ^ 20) := by
      have hB := le_self_pow₀ hb (by decide : (2 : ℕ) ≠ 0)
      gcongr
    _ ≤ _ := by
      field_simp
      linarith only [hl, le_self_pow₀ hl (by decide : (3 : ℕ) ≠ 0),
        pow_coeff hL (by norm_num : (4 : ℝ) ≤ 1000000) (by decide : 1 < 3)]

set_option maxRecDepth 4096 in
lemma Scales.block_cost (s : Scales X R A B F L) (p : Block X θ R (B ^ 2) L (packetWidth R A B L) Q c W f)
    (h : B ≤ R * L ^ 16) : blockMinor X R (B ^ 2) L (F ^ 4 * R ^ 2) (F ^ 5 * R / A)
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
        (mul_le_mul_of_nonneg_left (s.crowd_cost h) (by positivity)) _) (by positivity)) ht) (add_le_add_right ht' _)
    _ ≤ _ := by
      field_simp
      linarith only [one_le_pow₀ hl (n := 8), pow_le_pow_right₀ hl (by decide : 4 ≤ 8),
        pow_coeff hl' (by norm_num : (14 : ℝ) ≤ 1000000) (by decide : 8 < 15)]

lemma Scales.cap (s : Scales X R A B F L) (h : R * L ^ 16 < B) :
    R * capWeight R (B ^ 2) L ≤ 12 * L * B ^ 2 := by
  obtain ⟨hl, hf, hb, hr, ha, _⟩ := s.ones
  have hR : R ≤ B ^ 2 := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)).trans
    (h.le.trans (le_self_pow₀ hb (by decide)))
  unfold capWeight
  field_simp; linarith

lemma Scales.long_cost (s : Scales X R A B F L) (p : Block X θ R (B ^ 2) L (packetWidth R A B L) Q c W f)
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

def packetDiskCost (A L : ℝ) := 36 * (L ^ 320) ^ 3 * (L ^ 320 / A) ^ 2 * (A ^ 2 / L ^ 1000) ^ 2

set_option maxRecDepth 4096 in
lemma Scales.disk_cost (s : Scales X R A B F L) :
    12 * L ^ 5 * B ^ 2 * packetDiskCost A L ≤ X / L ^ 3 := by
  obtain ⟨hl, _, hb, _, ha, _⟩ := s.ones
  rw [← s.size, packetDiskCost]
  field_simp
  exact le_trans (by norm_num) (s.log.trans (le_self_pow₀ hl (by decide)))

lemma Scales.final_cost (s : Scales X R A B F L) :
    B ^ 2 / L ^ 5 * (60 * A ^ 2) + X / L ^ 3 + physLoss X / L ^ 4 ≤ X / L := by
  obtain ⟨hl, _, hb, _, ha, hx⟩ := s.ones
  refine (add_le_add_right (div_le_div_of_nonneg_right s.physical (by positivity)) _).trans ?_
  rw [← s.size]; field_simp
  linarith only [one_le_pow₀ hl (n := 2), pow_coeff s.log (by norm_num : (62 : ℝ) ≤ 1000000) (by decide : 2 < 4)]

set_option maxRecDepth 4096 in
theorem packet_saving (s : Scales X R A B F L) (p : Block X θ R (B ^ 2) L (packetWidth R A B L) Q c W f)
    (hs : diskSaving (L ^ 320) (L ^ 320 / A) (A ^ 2 / L ^ 1000) f)
    (ha : (∑' z, ‖f z‖ ^ 2) ≤ 60 * A ^ 2) :
    totalEnergy Q c W (bandKernel X (packetWidth R A B L)) f ≤ X / L := by
  obtain ⟨hl, _, hb, hr, ha', hx⟩ := s.ones
  have hv := one_le_pow₀ hl (n := 320)
  have hρ : 0 < L ^ 320 / A := by positivity
  have hc : 0 ≤ packetDiskCost A L := by unfold packetDiskCost; positivity
  refine le_trans ?_ s.final_cost
  rcases lt_or_ge (R * L ^ 16) B with h | h
  · have hlog : 0 ≤ 1 + Real.log (10 * X) := by linarith [Real.log_nonneg (by linarith : 1 ≤ 10 * X)]
    apply le_add_of_le_of_nonneg _ (by unfold physLoss; positivity)
    refine (long_energy p.toPacket (s.long h) hv hρ hs ha).trans (add_le_add
      (mul_le_mul_of_nonneg_right (s.long_cost p h) (by positivity)) ?_)
    refine le_trans (mul_le_mul_of_nonneg_right ((s.cap h).trans ?_) hc) s.disk_cost
    gcongr; exact le_self_pow₀ hl (by decide)
  have hbudget (keep : ℝ × ℝ → Prop)
      (hg : Captured (B ^ 2) (packetWidth R A B L) (F ^ 4 * R ^ 2) (F ^ 5 * R / A) (L ^ 20)
        (L ^ 320) (L ^ 320 / A) Q W keep)
      (hk : scarce (B ^ 2 / L ^ 20) (packetWidth R A B L) Q W keep) :=
    cut_energy p (s.crowd h) hg (by positivity : 0 < L ^ 4) (by positivity) hk hv hρ hs ha
  have he : 8 * L ^ 5 * B ^ 2 * packetDiskCost A L ≤ X / L ^ 3 :=
    (mul_le_mul_of_nonneg_right (by gcongr; norm_num : 8 * L ^ 5 * B ^ 2 ≤ 12 * L ^ 5 * B ^ 2) hc).trans s.disk_cost
  refine le_trans ?_ (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right (s.block_cost p h)
    (by positivity : 0 ≤ 60 * A ^ 2)) he) (physLoss X / L ^ 4))
  rcases lt_or_ge (2 * R * L ^ 20) (B ^ 2) with hw | hw
  · exact hbudget _ (medium_capture p (s.medium h hw)) (fun _ ht hn => (hn ht).elim)
  · exact hbudget _ (short_capture p (s.short h)) (rows_scarce p.toPacket (s.rows h hw))

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
