import Conjectures.Goldbach.Anon12Artin.Middle
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

namespace Conjectures.Goldbach.Anon12Artin_aux

open Finset Filter AnalyticNumberTheory.PrimeDistribution

lemma reciprocal_band {low high : ℝ} (hl : 2 ≤ low) (hh : low ≤ high) :
    (∑ q ∈ band low high, (q : ℝ)⁻¹) ≤
      (Real.log high - Real.log low + 4 * mertensOneBound) / Real.log low := by
  have hsub : Nat.primesLE ⌊low⌋₊ ⊆ Nat.primesLE ⌊high⌋₊ := by
    intro q hq
    obtain ⟨hlo, hp⟩ := Nat.mem_primesLE.mp hq
    exact Nat.mem_primesLE.mpr ⟨hlo.trans (Nat.floor_mono hh), hp⟩
  have hband : band low high = Nat.primesLE ⌊high⌋₊ \ Nat.primesLE ⌊low⌋₊ := by
    ext q
    rw [band, mem_primes, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, ← not_le]
    tauto
  have hlog := Real.log_pos (show 1 < low by linarith)
  have hle := Real.log_le_log (by linarith) hh
  have hlog' := hlog.trans_le hle
  have hgap := Real.log_le_sub_one_of_pos (div_pos hlog' hlog)
  rw [Real.log_div hlog'.ne' hlog.ne'] at hgap
  have hcost : 2*mertensOneBound / Real.log high ≤ 2*mertensOneBound / Real.log low :=
    div_le_div_of_nonneg_left (by linarith [mertensOneBound_pos]) hlog hle
  rw [hband, sum_sdiff_eq_sub hsub]
  have heq : (Real.log high - Real.log low + 4*mertensOneBound) / Real.log low =
      Real.log high / Real.log low - 1 + 2*(2*mertensOneBound / Real.log low) := by
    field_simp
    ring
  rw [heq]
  linarith only [(abs_le.mp (abs_mertens_two_sub_le hl)).1,
    (abs_le.mp (abs_mertens_two_sub_le (hl.trans hh))).2, hcost, hgap]

lemma loglog_small {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, Real.log (Real.log X) ≤ δ * Real.log X := by
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun X : ℕ => Real.log (Real.log X) / Real.log X) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  filter_upwards [ht.eventually_gt_atTop 0, hz.eventually (gt_mem_nhds hd)] with X hx hlt
  exact ((div_lt_iff₀ hx).mp hlt).le

lemma reciprocal_window {ε : ℝ} (he : 0 < ε) : ∀ᶠ X : ℕ in atTop,
    (∑ q ∈ band (lowerEdge X) (upperEdge X), (q : ℝ)⁻¹) ≤ ε := by
  filter_upwards [eventually_ge_atTop 16, log_eventual 8,
    log_eventual (32*mertensOneBound/ε), loglog_small (show (0 : ℝ) < 1/24 by norm_num),
    loglog_small (show 0 < ε/64 by positivity)] with X hx hl hc hll hsmall
  have hx0 : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hl0 : 0 < Real.log X := by linarith
  have hm := Real.log_nonneg (show 1 ≤ Real.log X by linarith)
  have hlo : Real.log (lowerEdge X) = Real.log X / 2 - 6 * Real.log (Real.log X) := by
    rw [lowerEdge, cutoff, Real.log_div (by positivity) (by positivity), Real.log_sqrt hx0.le,
      Real.log_pow]
    norm_num
  have hhi : Real.log (upperEdge X) = Real.log X / 2 + 2 * Real.log (Real.log X) := by
    rw [upperEdge, Real.log_mul (by positivity) (by positivity), Real.log_sqrt hx0.le,
      Real.log_pow]
    norm_num
  have hlo0 : 0 < lowerEdge X := by unfold lowerEdge cutoff; positivity
  have hhi0 : 0 < upperEdge X := by unfold upperEdge; positivity
  have hlo2 : 2 ≤ lowerEdge X := by
    apply (Real.log_le_log_iff (by norm_num) hlo0).mp
    linarith [Real.log_two_lt_d9]
  have hle : lowerEdge X ≤ upperEdge X := by
    apply (Real.log_le_log_iff hlo0 hhi0).mp
    linarith
  refine (reciprocal_band hlo2 hle).trans ((div_le_iff₀ (Real.log_pos (by linarith))).mpr ?_)
  have hquarter : Real.log X / 4 ≤ Real.log (lowerEdge X) := by linarith
  linarith only [hlo, hhi, hsmall, (div_le_iff₀ he).mp hc, mul_le_mul_of_nonneg_left hquarter he.le]

def SmallSieve (b : ℤ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
  ∀ q ∈ band (2*b.natAbs+3 : ℕ) (cutoff X),
    count (block X) (offender b q) ≤ C * scale X * ((q : ℝ)^2)⁻¹

def WindowSieve : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
  ∀ q ∈ band (lowerEdge X) (upperEdge X),
    count (block X) (fun p => q ∣ p-1) ≤ C * scale X * (q : ℝ)⁻¹

lemma small_bound {b : ℤ} (hsieve : SmallSieve b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 2*b.natAbs+3 ≤ B → ∀ᶠ X : ℕ in atTop,
    faults b X (band B (cutoff X)) ≤ C/B * scale X := by
  obtain ⟨cost,hcost,hmain⟩ := hsieve
  refine ⟨cost, hcost, fun B hb => ?_⟩
  filter_upwards [hmain] with X hx
  have hsub : band B (cutoff X) ⊆ band (2*b.natAbs+3 : ℕ) (cutoff X) := by
    intro q hq
    simp only [band, mem_primes, Nat.floor_natCast] at hq ⊢
    exact ⟨⟨hb.trans_lt hq.1.1, hq.1.2⟩, hq.2⟩
  refine (sum_le_sum (s := band B (cutoff X)) (fun q hq => hx q (hsub hq))).trans ?_
  rw [← mul_sum, band, Nat.floor_natCast]
  refine (mul_le_mul_of_nonneg_left (prime_sum_sq (by omega : B ≠ 0))
    (mul_nonneg hcost.le (scale_nonneg X))).trans_eq ?_
  ring

lemma window_bound (hw : WindowSieve) (b : ℤ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, faults b X (band (lowerEdge X) (upperEdge X)) ≤ ε * scale X := by
  obtain ⟨cost,hcost,hmain⟩ := hw
  filter_upwards [hmain, reciprocal_window (show 0 < ε/cost by positivity)] with X hx hsum
  refine le_trans (sum_le_sum fun q hq => le_trans ?_ (hx q hq)) ?_
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hblock, hoff⟩ := mem_select.mp hp
    exact mem_select.mpr ⟨hblock, (order_divisibility (mem_block.mp hblock).2.2.1 hoff).1⟩
  · rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hsum (mul_nonneg hcost.le (scale_nonneg X))).trans_eq ?_
    field_simp

end Conjectures.Goldbach.Anon12Artin_aux
