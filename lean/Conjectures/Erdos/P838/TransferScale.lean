import Conjectures.Erdos.P838.TransferData

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace Erdos838

theorem eventually_linear_ge_log (c k : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ L : ℝ in atTop, c + k * Real.log L ≤ e * L := by
  have hx : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hc : Tendsto (fun L : ℝ => c / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h : Tendsto (fun L : ℝ => (c + k * Real.log L) / L) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using hc.add (hx.const_mul k)
  filter_upwards [h.eventually (gt_mem_nhds he), eventually_ge_atTop (1 : ℝ)] with L hL hL₁
  exact (div_lt_iff₀ (lt_of_lt_of_le zero_lt_one hL₁)).mp hL |>.le

theorem exists_band_step {w e : ℝ} (hw : 0 < w) (he : 0 < e) :
    ∃ β : ℝ, 0 < β ∧ 4 * w * (70 / β) ≤ e / 2 ∧
      (70 / β) * lnN (binCount β w) ≤ e / 2 := by
  let β := max 1 (560 * w / e)
  have hβ : 1 ≤ β := le_max_left _ _
  have hβw : 560 * w / e ≤ β := le_max_right _ _
  have hev := eventually_linear_ge_log (70 * Real.log (1 / w + 4)) 70
    (show 0 < e / 2 by positivity)
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.mp hev
  let b := max β β₀
  have hb₁ : 1 ≤ b := hβ.trans (le_max_left _ _)
  have hb : 0 < b := zero_lt_one.trans_le hb₁
  have hb₀ : 560 * w / e ≤ b := hβw.trans (le_max_left _ _)
  have hsize : (binCount b w : ℝ) ≤ b * (1 / w + 4) := by
    have hc := Nat.ceil_lt_add_one (div_nonneg hb.le hw.le : 0 ≤ b / w)
    unfold binCount
    push_cast
    have hmul : b * (1 / w + 4) = b / w + 4 * b := by ring
    rw [hmul]
    linarith
  have hlog : lnN (binCount b w) ≤ Real.log b + Real.log (1 / w + 4) := by
    have hpos : 0 < (binCount b w : ℝ) := by unfold binCount; positivity
    have hl := Real.log_le_log hpos hsize
    rw [Real.log_mul hb.ne' (by positivity : (1 / w + 4 : ℝ) ≠ 0)] at hl
    exact hl
  refine ⟨b, hb, ?_, ?_⟩
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hb).mpr
    have h := (div_le_iff₀ he).mp hb₀
    linarith only [h]
  · calc
      _ ≤ (70 / b) * (Real.log b + Real.log (1 / w + 4)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ _ := by
        have hh := hβ₀ b (le_max_right _ _)
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hb).mpr
        linarith only [hh]

theorem scaled_binCount (β w : ℝ) {L : ℝ} (hL : L ≠ 0) :
    binCount (β * L) (w * L) = binCount β w := by
  unfold binCount
  rw [mul_div_mul_right _ _ hL]

theorem band_preparation {e w β : ℝ} (he : 0 < e) (hw : 0 < w) (hwe : w < e)
    (hβ : 0 < β) (hβbudget : 4 * w * (70 / β) ≤ e / 2)
    (hβsize : (70 / β) * lnN (binCount β w) ≤ e / 2) :
    ∃ L₀ ≥ (1 : ℝ), ∀ P : Finset Pt, L₀ ≤ lnN P.card → Regular P → chainScore P ≤ 70 →
      ∃ S, BandData P S (β * lnN P.card) (e * lnN P.card) (w * lnN P.card) ∧
        (1 - 3 * e) * lnN P.card ≤ lnN S.card ∧
        (∑ r ∈ range (bandCount P (β * lnN P.card)),
          bandBudget P (β * lnN P.card) (w * lnN P.card) r) ≤
          (chainScore P + e) * lnN P.card ^ 2 := by
  let C := lnN (binCount β w)
  have hEv : ∀ᶠ L : ℝ in atTop, Real.log 72 + 2 * Real.log L ≤ e * L :=
    eventually_linear_ge_log (Real.log 72) 2 he
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.mp hEv
  let L₀ := max (max (max 1 (8 * w / e)) (2 * C / e)) l₀
  refine ⟨L₀, (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun P hPL hP hs => ?_⟩
  let L := lnN P.card
  let D := bandTotal P
  let q := bandCount P (β * L)
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hPL))
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hPne : P.Nonempty := by
    apply card_pos.mp
    by_contra! hn
    have hzero : P.card = 0 := Nat.le_zero.mp hn
    have h' : 0 < lnN P.card := hL
    simp [hzero, lnN] at h'
  have hD₀ : 0 ≤ D := bandTotal_nonneg hPne
  have hD : D = chainScore P * L ^ 2 := by
    change bandTotal P = _
    rw [bandTotal_eq_lnN_prodCount hPne, chainScore]
    exact (div_mul_cancel₀ _ (pow_ne_zero _ hL.ne')).symm
  have hDle : D ≤ 70 * L ^ 2 := hD.trans_le (mul_le_mul_of_nonneg_right hs (sq_nonneg L))
  have hStep : 0 < β * L := mul_pos hβ hL
  have hWidth : 0 < w * L := mul_pos hw hL
  obtain ⟨S, hd⟩ := exists_bandData hP hPne hStep hWidth (mul_lt_mul_of_pos_right hwe hL)
  have hq : (q : ℝ) ≤ (70 / β) * L + 1 := by
    have h := (Nat.ceil_lt_add_one (div_nonneg hD₀ hStep.le)).le
    change (q : ℝ) ≤ D / (β * L) + 1 at h
    refine h.trans ?_
    have hl : D / (β * L) ≤ (70 / β) * L := by
      apply (div_le_iff₀ hStep).mpr
      have heq : ((70 / β) * L) * (β * L) = 70 * L ^ 2 := by field_simp [hβ.ne']
      exact hDle.trans_eq heq.symm
    linarith
  have hThin : lnN (thinningCount P (e * L)) ≤ 2 * e * L := by
    let z := (D + 1) * Real.exp (e * L)
    have hz : 0 < z := mul_pos (by linarith) (Real.exp_pos _)
    have hexp : 1 ≤ Real.exp (e * L) := Real.one_le_exp (mul_nonneg he.le hL.le)
    have hn : (thinningCount P (e * L) : ℝ) ≤ (D + 2) * Real.exp (e * L) := by
      change (⌈z⌉₊ : ℝ) ≤ _
      have hh := Nat.ceil_lt_add_one hz.le
      dsimp [z] at hh
      linarith
    have hn₀ : 0 < (thinningCount P (e * L) : ℝ) :=
      Nat.cast_pos.mpr (Nat.ceil_pos.mpr hz)
    have hlog := Real.log_le_log hn₀ hn
    rw [Real.log_mul (by linarith : D + 2 ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hDL : D + 2 ≤ 72 * L ^ 2 := by
      have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hL₁ 2
      norm_num only [one_pow] at hh
      linarith
    have hlogD := Real.log_le_log (show 0 < D + 2 by linarith) hDL
    rw [Real.log_mul (by norm_num : (72 : ℝ) ≠ 0) (pow_ne_zero _ hL.ne'), Real.log_pow] at hlogD
    norm_num only [Nat.cast_ofNat] at hlogD
    have hl := hl₀ L ((le_max_right _ _).trans hPL)
    change Real.log (thinningCount P (e * L) : ℝ) ≤ _
    linarith
  have hScaledBin : binCount (β * L) (w * L) = binCount β w := scaled_binCount β w hL.ne'
  have hBin : (q : ℝ) * lnN (binCount (β * L) (w * L)) ≤ e * L := by
    have hC : C ≤ (e / 2) * L := by
      have hl : 2 * C / e ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hPL)
      have hh := (div_le_iff₀ he).mp hl
      linarith
    rw [hScaledBin]
    change (q : ℝ) * C ≤ e * L
    have hq' := mul_le_mul_of_nonneg_right hq (lnN_nonneg _ : 0 ≤ C)
    have hβ' := mul_le_mul_of_nonneg_right hβsize hL.le
    nlinarith
  have hThinPos : 0 < thinningCount P (e * L) := by
    unfold thinningCount
    apply Nat.ceil_pos.mpr
    exact mul_pos (show 0 < D + 1 by linarith) (Real.exp_pos _)
  have hBinPos : 0 < binCount (β * L) (w * L) := by unfold binCount; omega
  have hSize : (1 - 3 * e) * L ≤ lnN S.card := by
    have hh := lnN_mono hd.size
    change L ≤ lnN ((thinningCount P (e * L) * binCount (β * L) (w * L) ^ q) * S.card) at hh
    rw [lnN_mul (Nat.mul_pos hThinPos (pow_pos hBinPos _)) (card_pos.mpr hd.nonempty),
      lnN_mul hThinPos (pow_pos hBinPos _), lnN_pow] at hh
    linarith only [hh, hThin, hBin]
  have hBudget :
      (∑ r ∈ range q, bandBudget P (β * L) (w * L) r) ≤ (chainScore P + e) * L ^ 2 := by
    rw [sum_bandBudget hPne hStep]
    change D + 4 * (w * L) * q ≤ _
    have hL₄ : 8 * w / e ≤ L :=
      (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hPL))
    have h1 : 4 * w ≤ e / 2 * L := by have hh := (div_le_iff₀ he).mp hL₄; linarith
    have h2 := mul_le_mul_of_nonneg_right hβbudget (sq_nonneg L)
    have h3 := mul_le_mul_of_nonneg_right h1 hL.le
    have h4 := mul_le_mul_of_nonneg_left hq (show 0 ≤ 4 * (w * L) by positivity)
    nlinarith only [hD, h2, h3, h4]
  exact ⟨S, hd, hSize, hBudget⟩

end Erdos838
