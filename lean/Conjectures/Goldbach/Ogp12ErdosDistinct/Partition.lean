import Conjectures.Goldbach.Ogp12ErdosDistinct.Asymptotic

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
open scoped Classical
noncomputable section

def bin (G : ℝ) (n : ℕ) := ⌊G ^ 8 * Real.log n⌋₊
def bins (X G : ℝ) := range (⌊G ^ 8 * Real.log X⌋₊ + 1)
def cleanQ (X θ G : ℝ) (c : ℕ → ℕ) := (unitModuli X θ c).filter fun q => tau q ≤ G ^ 4
def cleanW (X θ G : ℝ) := (directions X θ).filter fun w => tau (rad w) ≤ G

variable {X θ G F L A B R : ℝ} {Q : Finset ℕ} {c : ℕ → ℕ} {W : Finset (ℤ × ℤ)}

lemma bin_mem {n : ℕ} (hn : 0 < n) (hn' : (n : ℝ) ≤ X) : bin G n ∈ bins X G :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) hn') (by positivity))))

lemma bin_lower (hg : 0 < G) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (he : bin G m = bin G n) :
    (n : ℝ) - n / G ^ 8 ≤ m := by
  have hp : 0 < (n : ℝ) := by positivity
  have hm' : 0 < (m : ℝ) := by positivity
  have h₁ := Nat.lt_floor_add_one (G ^ 8 * Real.log n)
  unfold bin at he
  rw [← he] at h₁
  have h₂ := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ G ^ 8)
    (Real.log_nonneg (Nat.one_le_cast.mpr hm : 1 ≤ (m : ℝ))))
  have h₃ := Real.log_le_sub_one_of_pos (div_pos hm' hp)
  rw [Real.log_div hm'.ne' hp.ne', le_sub_iff_add_le, le_div_iff₀ hp] at h₃
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ G ^ 8),
    mul_lt_mul_of_pos_right h₁ hp, mul_le_mul_of_nonneg_right h₂ hp.le]

lemma bins_size (hg : 1 ≤ G) (hl : 0 ≤ Real.log X) (hl' : Real.log X ≤ G) :
    ((bins X G).card : ℝ) ≤ 2 * G ^ 9 := by
  rw [bins, card_range, Nat.cast_add, Nat.cast_one]
  have h := (Nat.floor_le (by positivity : 0 ≤ G ^ 8 * Real.log X)).trans
    (mul_le_mul_of_nonneg_left hl' (by positivity))
  linarith [one_le_pow₀ hg (n := 9)]

lemma frozen_support (hs : A ^ 2 * B ^ 2 = X) {w z : ℤ × ℤ} (hw : (rad w : ℝ) ≤ B ^ 2)
    (hz : frozenBand X A z ≠ 0) : (rad w : ℝ) * rad z ≤ X := by
  have hn := mem_disc.mp (band_support_disc true (largeCut X) (Nat.floor_le (sq_nonneg A)) hz)
  exact (mul_le_mul hw ((Nat.cast_le.mpr hn).trans (Nat.floor_le (sq_nonneg A))) (by positivity)
    (sq_nonneg _)).trans_eq ((mul_comm _ _).trans hs)

lemma assemble_block (e : Ambient X θ G F L) (hθ : θ < 1 / 8) (s : Scales X R A B F L)
    (hQ : Q ⊆ cleanQ X θ G c) (hW : W ⊆ cleanW X θ G)
    (hr : ∀ q ∈ Q, R / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ R) (hR : R ≤ X)
    (hb : ∀ w ∈ W, (rad w : ℝ) ≤ B ^ 2) :
    Block X θ R (B ^ 2) L (packetWidth R A B L) Q c W (frozenBand X A) := by
  obtain ⟨hl, _, hb', hr', ha, hx⟩ := s.ones
  have hg := e.fine
  have hw : W ⊆ directions X θ := hW.trans (filter_subset _ _)
  have hq : Q ⊆ unitModuli X θ c := hQ.trans (filter_subset _ _)
  have hf (w : ℤ × ℤ) (hw : w ∈ W) (z : ℤ × ℤ) (hz : frozenBand X A z ≠ 0) :=
    frozen_support s.size (hb w hw) hz
  have he : 0 < packetWidth R A B L := by unfold packetWidth; positivity
  refine ⟨⟨hx, by positivity, sq_nonneg _, by positivity, he, ?_, ?_, ?_, ?_, ?_⟩,
    hθ, hR, hq, hw, band_bound _ _ _, hf⟩
  · exact fun w h => ⟨(direction_size (hw h)).1, hb w h,
      (mem_filter.mp (hW h)).2.trans ((le_self_pow₀ (by linarith : 1 ≤ G) (by decide : (4 : ℕ) ≠ 0)).trans e.cutoff)⟩
  · exact fun q h => ⟨hr q h, (mem_filter.mp (hq h)).2, (mem_filter.mp (hQ h)).2.trans e.cutoff⟩
  · intro q h w h'
    apply bandKernel_normal e.logs he s.width_le _ (by positivity)
    have hsq : Real.sqrt X = A * B := by rw [← s.size, ← mul_pow, Real.sqrt_sq (by positivity)]
    rw [hsq, packetWidth]
    have := e.logs
    exact (mul_le_mul (mul_le_mul e.log (hr q h).2 (by positivity) (by positivity)) (hb w h')
      (by positivity) (by positivity)).trans_eq (by field_simp)
  · apply band_support_disc
    exact (Nat.floor_le (sq_nonneg A)).trans ((le_mul_of_one_le_right (sq_nonneg _)
      (one_le_pow₀ hb')).trans_eq s.size)
  · intro q _ w h
    refine ⟨fun z => ?_, fun z hz => ⟨hf w h z (mask_ne hz).2, (mask_ne hz).1⟩⟩
    unfold mask; split
    · exact band_bound _ _ _ _
    · simp

def netCost (X G : ℝ) (q a : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) :=
  energy X q a w p - 2 * (dropped X G q a w).card

set_option maxRecDepth 4096 in
theorem narrow_packet (e : Ambient X θ G F L) (hθ : θ < 1 / 8)
    (hQ : Q ⊆ cleanQ X θ G c) (hW : W ⊆ cleanW X θ G)
    (hc : ∀ q ∈ Q, ∀ r ∈ Q, bin G q = bin G r)
    (hd : ∀ w ∈ W, ∀ v ∈ W, bin G (rad w) = bin G (rad v)) :
    ∃ p : ℤ → ℂ, (∀ q ∈ Q, ∀ w ∈ W, Kernel X q w p) ∧
      ∑ q ∈ Q, ∑ w ∈ W, netCost X G q (c q) w p ≤ 2 * X / L := by
  have hx := e.size
  have hl := e.large
  have hg := e.fine
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · exact ⟨idle, by simp, by simp; positivity⟩
  rcases W.eq_empty_or_nonempty with rfl | hne'
  · exact ⟨idle, by simp, by simp; positivity⟩
  obtain ⟨r, hr, hmax⟩ := exists_max_image Q id hne
  obtain ⟨v, hv, hvmax⟩ := exists_max_image W rad hne'
  have hq (q : ℕ) (h : q ∈ Q) : 1 ≤ q ∧ q ≤ ⌊X ^ θ⌋₊ :=
    mem_Icc.mp (mem_filter.mp (mem_filter.mp (hQ h)).1).1
  have hw (w : ℤ × ℤ) (h : w ∈ W) : w ∈ directions X θ := (mem_filter.mp (hW h)).1
  have hp (w : ℤ × ℤ) (h : w ∈ W) := (direction_size (hw w h)).1
  let R := (r : ℝ)
  let B := Real.sqrt (rad v)
  let A := Real.sqrt X / B
  have hr' : 1 ≤ R := Nat.one_le_cast.mpr (hq r hr).1
  have hv' := hp v hv
  have hB : 0 < B := by unfold B; positivity
  have hA : 0 < A := by unfold A; positivity
  have hR : R ≤ X ^ θ := (Nat.cast_le.mpr (hq r hr).2).trans (Nat.floor_le (by positivity))
  have hRX := hR.trans ((Real.rpow_le_rpow_of_exponent_le hx (by linarith : θ ≤ 1)).trans_eq (Real.rpow_one _))
  have hB₂ : B ^ 2 = rad v := Real.sq_sqrt (by positivity)
  have hs : A ^ 2 * B ^ 2 = X := by
    unfold A; rw [div_pow, div_mul_cancel₀ _ (by positivity), Real.sq_sqrt (by positivity)]
  obtain ⟨_, _, hlo, hhi⟩ := (mem_filter.mp (hw v hv)).2
  have hlo' : X ^ (1 / 8 - θ) ≤ B ^ 2 := by
    rw [hB₂]; exact ((Nat.floor_lt (by positivity : 0 ≤ X ^ (1 / 8 - θ))).mp hlo).le
  have hhi' : B ^ 2 ≤ X ^ (3 / 8 : ℝ) := by rw [hB₂]; exact hhi.le
  obtain ⟨s, ha⟩ := e.scales hθ hr' hR hA hB hs hlo' hhi'
  have hq' (q : ℕ) (h : q ∈ Q) : R / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ R := by
    refine ⟨?_, Nat.cast_le.mpr (hmax q h)⟩
    refine le_trans ?_ (bin_lower (by positivity) (hq q h).1 (hq r hr).1 (hc q h r hr))
    have h₂ : 2 ≤ G ^ 8 := hg.trans (le_self_pow₀ (by linarith : 1 ≤ G) (by decide))
    change R / 2 ≤ R - R / G ^ 8
    linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ R) (by norm_num) h₂]
  have hb (w : ℤ × ℤ) (h : w ∈ W) : (rad w : ℝ) ≤ B ^ 2 := by rw [hB₂]; exact Nat.cast_le.mpr (hvmax w h)
  have hlow (w : ℤ × ℤ) (h : w ∈ W) : B ^ 2 - B ^ 2 / G ^ 8 ≤ rad w := by
    rw [hB₂]; exact bin_lower (by positivity) (hp w h) hv' (hd w h v hv)
  have p := assemble_block e hθ s hQ hW hq' hRX hb
  have he := packet_saving s p (e.major A hA ha) ((band_energy _ _ _).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le (sq_nonneg A)) (by norm_num)))
  refine ⟨_, fun q h w h' => (p.normal q h w h').1, ?_⟩
  rw [mul_div_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2))
  rw [totalEnergy, mul_sum]
  refine sum_le_sum fun q h => ?_
  rw [mul_sum]
  exact sum_le_sum fun w h' => sub_le_iff_le_add.mpr (freeze_transfer (by linarith) hs (p.pos q h)
    (c q) (hp w h') (hb w h') (hlow w h') (p.normal q h w h'))

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
