import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsExcSpectral

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Unified master bilinear Kuznetsov bounds (`ScsMasterBilin`).

Combines:
- `ScsRegularSpectral` (`scsCanonBilin_split_le`, `scs_hol_channel_sum_le`, `scs_reg_channel_low_osc_le`)
- `ScsRegHighOsc` (`scs_reg_channel_high_osc_le`)
- `ScsExcKernel` (`scs_exc_kernel_triv_le`, `scs_exc_kernel_ibp4_le`, `card_primes_coprime_ge`)
- `ScsExcSpectral` (`prodCoeff_symm`, `coeffSq_prodCoeff_rpow_le`, `scs_exc_channel_no_prime_le`,
  `scs_exc_watt_2d_le`, `scs_canon_bilin_prime_split`, `scs_choose_prime_scale`, `scs_log_N_le_rpow`)

into two clean, order-independent (`1 ≤ F`, `1 ≤ M`) master bounds taking `min(No-Prime-Avg, Prime-Avg+Watt)`:
- `scs_canon_bilin_low_osc_le` (`|ε| = 1`, `0 < X ≤ Real.exp (-8)`),
- `scs_canon_bilin_high_osc_le` (`ε = -1`, `0 < X ≤ Real.exp (-8)`, `1 ≤ B_ψ ≤ |lam|`).
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped ComplexConjugate BigOperators ContDiff
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Watt

/-! ### 1. Symmetry, Parameter Helpers, and Unified Branch Splitting -/

/-- Exact symmetry of `scsCanonBilin` under swapping `(Φ, F) ↔ (W, M)`. -/
theorem scsCanonBilin_symm {A_set : Finset ℕ} {m₀ s_cusp h₁ : ℕ} {ε : ℤ} {X F M : ℝ}
    {Φ W φ : ℝ → ℂ} {W_a : ℕ → ℂ} (hF : 1 ≤ F) (hM : 1 ≤ M)
    (hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) :
    scsCanonBilin A_set m₀ s_cusp h₁ ε X Φ W F M W_a φ =
    scsCanonBilin A_set m₀ s_cusp h₁ ε X W Φ M F W_a φ := by
  unfold scsCanonBilin
  have hfl : ⌊4 * F * M⌋₊ = ⌊4 * M * F⌋₊ := by congr 1; ring
  rw [hfl]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [prodCoeff_symm hF hM hΦ_supp hW_supp n]

theorem scs_exp_neg8_le_half : Real.exp (-8) ≤ 1 / 2 := by
  rw [Real.exp_neg]
  have h2 : (2 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  exact (inv_le_comm₀ (Real.exp_pos 8) (by norm_num)).mpr (by norm_num; exact h2)

theorem scs_hol_channel_ne_one_eq_zero {r s : ℕ} [NeZero (r * s)] {ε : ℤ} {A : ℝ}
    (P : ScsAnyRes r s ε A) (hε1 : ε ≠ 1) {X : ℝ} {φ : ℝ → ℂ} {S_L S_R : Finset ℕ} {cL cR : ℕ → ℂ} (j : ℕ) :
    let _ := P.mΩ
    (∫ i, r7SpectralIntegral X φ (P.K i) *
      (conj (packet P.B S_L cL 0 i) * packet P.B' S_R cR 0 i) ∂P.μ_hol j) = 0 := by
  let _ : MeasurableSpace P.Ω := P.mΩ
  refine integral_eq_zero_of_ae ?_
  filter_upwards [P.hol_kernel j] with i hi
  have hK0 : ∀ x, P.K i x = 0 := by
    have h2 := hi.2; simp only [hε1, ↓reduceIte] at h2; exact h2
  have hsp0 : r7SpectralIntegral X φ (P.K i) = 0 := by
    unfold r7SpectralIntegral
    simp only [hK0, mul_zero, integral_zero]
  change r7SpectralIntegral X φ (P.K i) * _ = 0
  rw [hsp0, zero_mul]

theorem scs_div_min_le_max {Y Q_w Q_lev F : ℝ}
    (hY : 1 ≤ Y) (hQw : 0 < Q_w) (hQle : Q_w ≤ Q_lev) (hF : 0 < F) :
    Y / min Y (Q_lev / F) ≤ max 1 (Y * F / Q_w) := by
  have h1 : Q_w / F ≤ Q_lev / F := div_le_div_of_nonneg_right hQle hF.le
  have hmin_pos : 0 < min Y (Q_w / F) := lt_min (by linarith) (div_pos hQw hF)
  have h2 : min Y (Q_w / F) ≤ min Y (Q_lev / F) := le_min (min_le_left _ _) ((min_le_right _ _).trans h1)
  have h3 : Y / min Y (Q_lev / F) ≤ Y / min Y (Q_w / F) :=
    div_le_div_of_nonneg_left (by linarith) hmin_pos h2
  refine h3.trans ?_
  rcases le_total Y (Q_w / F) with hle | hge
  · rw [min_eq_left hle, div_self (by linarith)]; exact le_max_left _ _
  · rw [min_eq_right hge, div_div_eq_mul_div]; exact le_max_right _ _

theorem scs_pneed_watt_hyps {δ F M : ℝ} {A_lo m₀ P₀ : ℕ}
    (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10) (hAlo : 1 ≤ A_lo) (hm₀ : 0 < m₀) (hF : 1 ≤ F) (hFM : F ≤ M)
    (hP_ge : max 1 (max (4 * F / ((A_lo * m₀ : ℕ) : ℝ))
        (max (F * M / ((A_lo * m₀ : ℕ) : ℝ))
          ((F ^ 3 * M) ^ ((1 : ℝ) / (2 - δ)) / ((A_lo * m₀ : ℕ) : ℝ)))) ≤ (P₀ : ℝ)) :
    let Q₀ : ℝ := ((A_lo * m₀ : ℕ) : ℝ)
    let P_need : ℝ := max 1 (max (4 * F / Q₀) (max (F * M / Q₀) ((F ^ 3 * M) ^ ((1 : ℝ) / (2 - δ)) / Q₀)))
    let Q_lev : ℝ := Q₀ * (P₀ : ℝ)
    let T_aux : ℝ := max 16 (Q₀ * F * M)
    4 * F ≤ Q_lev ∧ F * M ≤ Q_lev ∧ F ^ 3 * M ≤ Q_lev ^ (2 - δ) ∧
      Q₀ * P_need ≤ Q_lev ∧ P_need ≤ 4 * T_aux ^ 2 := by
  intro Q₀ P_need Q_lev T_aux
  have hQ0_ge1 : 1 ≤ Q₀ := by dsimp only [Q₀]; exact_mod_cast Nat.mul_pos hAlo hm₀
  have hQ0_pos : 0 < Q₀ := by linarith
  have hM : 1 ≤ M := hF.trans hFM
  have hT_ge16 : 16 ≤ T_aux := le_max_left _ _
  have hT_geQFM : Q₀ * F * M ≤ T_aux := le_max_right _ _
  have h4F : 4 * F ≤ Q_lev := by
    have h1 : 4 * F / Q₀ ≤ (P₀ : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hP_ge
    exact (div_le_iff₀ hQ0_pos).mp h1 |>.trans_eq (by ring)
  have hFM_le : F * M ≤ Q_lev := by
    have h1 : F * M / Q₀ ≤ (P₀ : ℝ) :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hP_ge
    exact (div_le_iff₀ hQ0_pos).mp h1 |>.trans_eq (by ring)
  have hcube : F ^ 3 * M ≤ Q_lev ^ (2 - δ) := by
    have h1 : (F ^ 3 * M) ^ ((1 : ℝ) / (2 - δ)) / Q₀ ≤ (P₀ : ℝ) :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hP_ge
    have h2 : (F ^ 3 * M) ^ ((1 : ℝ) / (2 - δ)) ≤ Q_lev :=
      (div_le_iff₀ hQ0_pos).mp h1 |>.trans_eq (by ring)
    have h2d_pos : 0 < 2 - δ := by linarith
    calc F ^ 3 * M = ((F ^ 3 * M) ^ ((1 : ℝ) / (2 - δ))) ^ (2 - δ) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2d_pos.ne', Real.rpow_one]
      _ ≤ Q_lev ^ (2 - δ) := Real.rpow_le_rpow (by positivity) h2 h2d_pos.le
  have hQw_le : Q₀ * P_need ≤ Q_lev := mul_le_mul_of_nonneg_left hP_ge hQ0_pos.le
  have hPneed_le : P_need ≤ 4 * T_aux ^ 2 := by
    have hFM_T : F * M ≤ T_aux :=
      (le_mul_of_one_le_left (by positivity) hQ0_ge1).trans (by rw [← mul_assoc]; exact hT_geQFM)
    have hF_T : F ≤ T_aux := (le_mul_of_one_le_right (by linarith) hM).trans hFM_T
    refine max_le (by nlinarith only [hT_ge16]) (max_le ?_ (max_le ?_ ?_))
    · calc 4 * F / Q₀ ≤ 4 * F := div_le_self (by positivity) hQ0_ge1
        _ ≤ 4 * T_aux := by linarith
        _ ≤ 4 * T_aux ^ 2 := by nlinarith only [hT_ge16]
    · calc F * M / Q₀ ≤ F * M := div_le_self (by positivity) hQ0_ge1
        _ ≤ T_aux := hFM_T
        _ ≤ 4 * T_aux ^ 2 := by nlinarith only [hT_ge16]
    · have hF3M : F ^ 3 * M ≤ (F * M) ^ 2 := by nlinarith only [hF, hFM]
      have h1 : (F ^ 3 * M) ^ ((1 : ℝ) / (2 - δ)) ≤ (F * M) ^ 2 := by
        calc (F ^ 3 * M) ^ ((1 : ℝ) / (2 - δ))
            ≤ ((F * M) ^ 2) ^ ((1 : ℝ) / (2 - δ)) := Real.rpow_le_rpow (by positivity) hF3M (div_nonneg zero_le_one (by linarith))
          _ ≤ ((F * M) ^ 2) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
              (by have := one_le_mul_of_one_le_of_one_le hF hM; nlinarith)
              (by rw [div_le_one (by linarith)]; linarith)
          _ = (F * M) ^ 2 := Real.rpow_one _
      calc (F ^ 3 * M) ^ ((1 : ℝ) / (2 - δ)) / Q₀
          ≤ (F ^ 3 * M) ^ ((1 : ℝ) / (2 - δ)) := div_le_self (by positivity) hQ0_ge1
        _ ≤ (F * M) ^ 2 := h1
        _ ≤ T_aux ^ 2 := pow_le_pow_left₀ (by positivity) hFM_T 2
        _ ≤ 4 * T_aux ^ 2 := by nlinarith only [hT_ge16]
  exact ⟨h4F, hFM_le, hcube, hQw_le, hPneed_le⟩

theorem scs_coprime_card_ge_half {A_set : Finset ℕ} {A_lo m₀ P₀ : ℕ}
    (hAlo : 1 ≤ A_lo) (hm₀ : 0 < m₀)
    (hA_rng : ∀ a ∈ A_set, A_lo ≤ a ∧ a ≤ 2 * A_lo)
    (hcard_ge : (2 : ℝ) * (Nat.log 2 (2 * A_lo * m₀) : ℝ) ≤
      (((Finset.Icc P₀ (2 * P₀)).filter Nat.Prime).card : ℝ)) :
    let P_set := (Finset.Icc P₀ (2 * P₀)).filter Nat.Prime
    (2 : ℝ) ≤ (P_set.card : ℝ) ∧
    ∀ a ∈ A_set, (P_set.card : ℝ) / 2 ≤ ((P_set.filter (fun p => (a * m₀).Coprime p)).card : ℝ) ∧
      0 < (P_set.filter (fun p => (a * m₀).Coprime p)).card := by
  intro P_set
  have h2le : 2 ^ 1 ≤ 2 * A_lo * m₀ := by
    have h1 : 1 ≤ A_lo * m₀ := Nat.mul_pos hAlo hm₀
    calc 2 ^ 1 = 2 * 1 := by norm_num
      _ ≤ 2 * (A_lo * m₀) := Nat.mul_le_mul_left 2 h1
      _ = 2 * A_lo * m₀ := by ring
  have hlog_ge1 : 1 ≤ Nat.log 2 (2 * A_lo * m₀) := Nat.le_log_of_pow_le (by norm_num) h2le
  have hPcard2 : (2 : ℝ) ≤ (P_set.card : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Nat.log 2 (2 * A_lo * m₀) : ℝ) := by exact_mod_cast hlog_ge1
    linarith
  refine ⟨hPcard2, fun a ha => ?_⟩
  have ha_pos : 0 < a := by have := (hA_rng a ha).1; omega
  have hle_M : a * m₀ ≤ 2 * A_lo * m₀ := Nat.mul_le_mul_right m₀ (hA_rng a ha).2
  have hlog_le : Nat.log 2 (a * m₀) ≤ Nat.log 2 (2 * A_lo * m₀) := Nat.log_mono_right hle_M
  have hcop := card_primes_coprime_ge (P₀ := P₀) (Nat.mul_pos ha_pos hm₀)
  have hff : P_set.filter (fun p => (a * m₀).Coprime p) =
      (Finset.Icc P₀ (2 * P₀)).filter (fun p => Nat.Prime p ∧ (a * m₀).Coprime p) := by
    dsimp only [P_set]; rw [Finset.filter_filter]
  rw [hff]
  have hlog_R : (Nat.log 2 (a * m₀) : ℝ) ≤ (Nat.log 2 (2 * A_lo * m₀) : ℝ) := by exact_mod_cast hlog_le
  have hge_half : (P_set.card : ℝ) / 2 ≤
      (((Finset.Icc P₀ (2 * P₀)).filter (fun p => Nat.Prime p ∧ (a * m₀).Coprime p)).card : ℝ) := by
    dsimp only [P_set] at hcard_ge ⊢; linarith
  have hpos : 0 < ((Finset.Icc P₀ (2 * P₀)).filter (fun p => Nat.Prime p ∧ (a * m₀).Coprime p)).card := by
    by_contra h0
    have heq : ((Finset.Icc P₀ (2 * P₀)).filter (fun p => Nat.Prime p ∧ (a * m₀).Coprime p)).card = 0 := by omega
    rw [heq, Nat.cast_zero] at hge_half
    linarith
  exact ⟨hge_half, hpos⟩

private theorem scs_norm_tsum_le_of_le_sum {Ω : Type*} [MeasurableSpace Ω]
    {μ μ_tot : ℕ → Measure Ω} {f : Ω → ℂ}
    (hle : ∀ j, μ j ≤ μ_tot j) (hint : Integrable f (Measure.sum μ_tot)) :
    ‖∑' j : ℕ, ∫ i, f i ∂μ j‖ ≤ ∑' j : ℕ, ‖∫ i, f i ∂μ j‖ := by
  refine norm_tsum_le_tsum_norm ?_
  have hfin : (∑' j : ℕ, ∫⁻ i, ‖f i‖ₑ ∂μ j) < ⊤ := by
    have h1 := hint.2
    rw [HasFiniteIntegral, lintegral_sum_measure] at h1
    exact lt_of_le_of_lt (tsum_le_tsum fun j => lintegral_mono' (hle j) le_rfl) h1
  have hterm_fin : ∀ j : ℕ, (∫⁻ i, ‖f i‖ₑ ∂μ j) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top hfin.ne (Summable.le_tsum (f := fun k : ℕ => ∫⁻ i, ‖f i‖ₑ ∂μ k)
      CompleteLattice.summable j fun _ _ => bot_le)
  have hsumm_real : Summable (fun j : ℕ => (∫⁻ i, ‖f i‖ₑ ∂μ j).toReal) :=
    ENNReal.summable_toReal hfin.ne
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hsumm_real
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
    (hint.mono_measure ((hle j).trans (Measure.le_sum μ_tot j))).aestronglyMeasurable.norm]
  exact ENNReal.toReal_mono (hterm_fin j) (lintegral_mono fun i => by rw [ofReal_norm])

/-- Unified channel split for a prime-averaged branch (`isB1 = true` for Branch 1, `false` for Branch 2),
reindexing the exceptional channel onto `AP.attach` for direct input to `scs_exc_watt_2d_le`! -/
theorem scs_branch_split_le {A_set P_set : Finset ℕ} {m₀ h₁ : ℕ} {ε : ℤ} {X F M A_res : ℝ}
    {Φ W φ : ℝ → ℂ} {W_ap : ℕ → ℕ → ℂ} (isB1 : Bool)
    (hm₀ : 0 < m₀) (hh₁ : 0 < h₁) (hX : 0 < X)
    (hA_pos : ∀ a ∈ A_set, 0 < a) (hP_pos : ∀ p ∈ P_set, 0 < p)
    (hφ : ContDiff ℝ ∞ φ) (hsupp : Function.support φ ⊆ Set.Icc (-8 : ℝ) 8)
    (P_res : ∀ (ap : ℕ × ℕ) (hap : ap ∈ (A_set ×ˢ P_set).filter (fun ap => (ap.1 * m₀).Coprime ap.2)),
      let r_ap := if isB1 then ap.1 * (ap.2 * m₀) else ap.1 * m₀
      let s_ap := if isB1 then 1 else ap.2
      haveI : NeZero (r_ap * s_ap) := ⟨by
        have ha := hA_pos ap.1 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).1
        have hp := hP_pos ap.2 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).2
        dsimp only [r_ap, s_ap]
        cases isB1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' hm₀.ne') hp.ne'
        · exact Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' (Nat.mul_ne_zero hp.ne' hm₀.ne')) one_ne_zero⟩
      ScsAnyRes r_ap s_ap ε A_res) :
    let AP := (A_set ×ˢ P_set).filter (fun ap => (ap.1 * m₀).Coprime ap.2)
    let S_R : Finset ℕ := Finset.Icc 1 ⌊4 * F * M⌋₊
    let cR : ℕ → ℂ := prodCoeff 1 Φ W F M
    ‖∑ p ∈ P_set,
        scsCanonBilin (A_set.filter (fun a => (a * m₀).Coprime p))
          (if isB1 then p * m₀ else m₀) (if isB1 then 1 else p) (if isB1 then p * h₁ else h₁)
          ε X Φ W F M (fun a => W_ap a p) φ‖ ≤
      (∑ p ∈ P_set.attach,
        ∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
          let hap : (a.1, p.1) ∈ AP := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩
          let r_ap := if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀
          let s_ap := if isB1 then 1 else p.1
          let h_ap := if isB1 then p.1 * h₁ else h₁
          haveI : NeZero (r_ap * s_ap) := ⟨by
            have ha := hA_pos a.1 (Finset.mem_filter.mp a.2).1
            have hp := hP_pos p.1 p.2
            dsimp only [r_ap, s_ap]
            cases isB1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' hm₀.ne') hp.ne'
            · exact Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' (Nat.mul_ne_zero hp.ne' hm₀.ne')) one_ne_zero⟩
          let Pa := P_res (a.1, p.1) hap
          let _ := Pa.mΩ
          ‖W_ap a.1 p.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
            (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_hol j‖) +
      (∑ p ∈ P_set.attach,
        ∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
          let hap : (a.1, p.1) ∈ AP := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩
          let r_ap := if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀
          let s_ap := if isB1 then 1 else p.1
          let h_ap := if isB1 then p.1 * h₁ else h₁
          haveI : NeZero (r_ap * s_ap) := ⟨by
            have ha := hA_pos a.1 (Finset.mem_filter.mp a.2).1
            have hp := hP_pos p.1 p.2
            dsimp only [r_ap, s_ap]
            cases isB1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' hm₀.ne') hp.ne'
            · exact Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' (Nat.mul_ne_zero hp.ne' hm₀.ne')) one_ne_zero⟩
          let Pa := P_res (a.1, p.1) hap
          let _ := Pa.mΩ
          ‖W_ap a.1 p.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
            (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_reg j‖) +
      ‖∑ ap ∈ AP.attach,
          let r_ap := if isB1 then ap.1.1 * (ap.1.2 * m₀) else ap.1.1 * m₀
          let s_ap := if isB1 then 1 else ap.1.2
          let h_ap := if isB1 then ap.1.2 * h₁ else h₁
          haveI : NeZero (r_ap * s_ap) := ⟨by
            have ha := hA_pos ap.1.1 (Finset.mem_product.mp (Finset.mem_filter.mp ap.2).1).1
            have hp := hP_pos ap.1.2 (Finset.mem_product.mp (Finset.mem_filter.mp ap.2).1).2
            dsimp only [r_ap, s_ap]
            cases isB1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' hm₀.ne') hp.ne'
            · exact Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' (Nat.mul_ne_zero hp.ne' hm₀.ne')) one_ne_zero⟩
          let Pa := P_res ap.1 ap.2
          let _ := Pa.mΩ
          W_ap ap.1.1 ap.1.2 * ∫ i, r7SpectralIntegral X φ (Pa.K i) *
            (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_exc 0‖ := by
  intro AP S_R cR
  have hSR : ∀ n ∈ S_R, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  have hnz : ∀ ap ∈ AP,
      NeZero ((if isB1 then ap.1 * (ap.2 * m₀) else ap.1 * m₀) * (if isB1 then 1 else ap.2)) := fun ap hap =>
    ⟨by
      have ha := hA_pos ap.1 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).1
      have hp := hP_pos ap.2 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).2
      cases isB1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' hm₀.ne') hp.ne'
      · exact Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' (Nat.mul_ne_zero hp.ne' hm₀.ne')) one_ne_zero⟩
  let holT : {ap // ap ∈ AP} → ℂ := fun ap =>
    haveI := hnz ap.1 ap.2
    let Pa := P_res ap.1 ap.2
    let _ := Pa.mΩ
    let h_ap := if isB1 then ap.1.2 * h₁ else h₁
    W_ap ap.1.1 ap.1.2 * ∑' j : ℕ, ∫ i, r7SpectralIntegral X φ (Pa.K i) *
      (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_hol j
  let regT : {ap // ap ∈ AP} → ℂ := fun ap =>
    haveI := hnz ap.1 ap.2
    let Pa := P_res ap.1 ap.2
    let _ := Pa.mΩ
    let h_ap := if isB1 then ap.1.2 * h₁ else h₁
    W_ap ap.1.1 ap.1.2 * ∑' j : ℕ, ∫ i, r7SpectralIntegral X φ (Pa.K i) *
      (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_reg j
  let excT : {ap // ap ∈ AP} → ℂ := fun ap =>
    haveI := hnz ap.1 ap.2
    let Pa := P_res ap.1 ap.2
    let _ := Pa.mΩ
    let h_ap := if isB1 then ap.1.2 * h₁ else h₁
    W_ap ap.1.1 ap.1.2 * ∫ i, r7SpectralIntegral X φ (Pa.K i) *
      (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_exc 0
  have hper_p : ∀ p : {p // p ∈ P_set},
      scsCanonBilin (A_set.filter (fun a => (a * m₀).Coprime p.1))
        (if isB1 then p.1 * m₀ else m₀) (if isB1 then 1 else p.1) (if isB1 then p.1 * h₁ else h₁)
        ε X Φ W F M (fun a => W_ap a p.1) φ =
      (∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
        holT ⟨(a.1, p.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩⟩) +
      (∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
        regT ⟨(a.1, p.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩⟩) +
      (∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
        excT ⟨(a.1, p.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩⟩) := fun p => by
    unfold scsCanonBilin
    rw [← Finset.sum_attach (A_set.filter (fun a => (a * m₀).Coprime p.1)),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    let hap : (a.1, p.1) ∈ AP := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩
    have : NeZero ((if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀) * (if isB1 then 1 else p.1)) := hnz (a.1, p.1) hap
    let Pa := P_res (a.1, p.1) hap
    have hh_ap : 0 < (if isB1 then p.1 * h₁ else h₁) := by
      cases isB1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hh₁
      · exact Nat.mul_pos (hP_pos p.1 p.2) hh₁
    have hSL : ∀ m ∈ ({if isB1 then p.1 * h₁ else h₁} : Finset ℕ), 0 < m := fun m hm => by
      rw [Finset.mem_singleton.mp hm]; exact hh_ap
    have hsp := (scs_any_formula_split Pa hX hφ hsupp hSL hSR (fun _ => 1) cR).2.2.2
    simp only [Finset.sum_singleton, map_one, one_mul] at hsp
    have hr_eq : a.1 * (if isB1 then p.1 * m₀ else m₀) = if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀ := by
      cases isB1 <;> rfl
    rw [hr_eq, hsp]
    dsimp only [holT, regT, excT, Pa]
    ring
  have hsum_exc : (∑ p ∈ P_set.attach,
        ∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
          excT ⟨(a.1, p.1), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩⟩) =
      ∑ ap ∈ AP.attach, excT ap := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun x _ => ⟨(x.2.1, x.1.1), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp x.2.2).1, x.1.2⟩, (Finset.mem_filter.mp x.2.2).2⟩⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun x _ y _ h => by
        have hpair : (x.2.1, x.1.1) = (y.2.1, y.1.1) := congrArg Subtype.val h
        rcases x with ⟨⟨p1, hp1⟩, ⟨a1, ha1⟩⟩
        rcases y with ⟨⟨p2, hp2⟩, ⟨a2, ha2⟩⟩
        simp only [Prod.mk.injEq] at hpair
        obtain ⟨rfl, rfl⟩ := hpair
        rfl)
      (fun ap _ => by
        have hmem := Finset.mem_filter.mp ap.2
        have hpr := Finset.mem_product.mp hmem.1
        refine ⟨⟨⟨ap.1.2, hpr.2⟩, ⟨ap.1.1, Finset.mem_filter.mpr ⟨hpr.1, hmem.2⟩⟩⟩, ?_, ?_⟩
        · exact Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩
        · exact Subtype.ext (Prod.ext rfl rfl))
      (fun _ _ => rfl)
  have hrew : (∑ p ∈ P_set,
        scsCanonBilin (A_set.filter (fun a => (a * m₀).Coprime p))
          (if isB1 then p * m₀ else m₀) (if isB1 then 1 else p) (if isB1 then p * h₁ else h₁)
          ε X Φ W F M (fun a => W_ap a p) φ) =
      (∑ p ∈ P_set.attach, ∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
        holT ⟨(a.1, p.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩⟩) +
      (∑ p ∈ P_set.attach, ∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
        regT ⟨(a.1, p.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩⟩) +
      (∑ ap ∈ AP.attach, excT ap) := by
    rw [← Finset.sum_attach P_set, Finset.sum_congr rfl fun p _ => hper_p p,
      Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_exc]
  rw [hrew]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    dsimp only [holT]
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    let hap : (a.1, p.1) ∈ AP := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩
    have : NeZero ((if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀) * (if isB1 then 1 else p.1)) := hnz (a.1, p.1) hap
    let Pa := P_res (a.1, p.1) hap
    let _ := Pa.mΩ
    have hh_ap : 0 < (if isB1 then p.1 * h₁ else h₁) := by
      cases isB1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hh₁
      · exact Nat.mul_pos (hP_pos p.1 p.2) hh₁
    have hSL : ∀ m ∈ ({if isB1 then p.1 * h₁ else h₁} : Finset ℕ), 0 < m := fun m hm => by
      rw [Finset.mem_singleton.mp hm]; exact hh_ap
    have hint := (scs_any_formula_split Pa hX hφ hsupp hSL hSR (fun _ => 1) cR).1
    exact scs_norm_tsum_le_of_le_sum (fun j => Measure.le_add_right (Measure.le_add_right le_rfl)) hint
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    dsimp only [regT]
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    let hap : (a.1, p.1) ∈ AP := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩
    have : NeZero ((if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀) * (if isB1 then 1 else p.1)) := hnz (a.1, p.1) hap
    let Pa := P_res (a.1, p.1) hap
    let _ := Pa.mΩ
    have hh_ap : 0 < (if isB1 then p.1 * h₁ else h₁) := by
      cases isB1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hh₁
      · exact Nat.mul_pos (hP_pos p.1 p.2) hh₁
    have hSL : ∀ m ∈ ({if isB1 then p.1 * h₁ else h₁} : Finset ℕ), 0 < m := fun m hm => by
      rw [Finset.mem_singleton.mp hm]; exact hh_ap
    have hint := (scs_any_formula_split Pa hX hφ hsupp hSL hSR (fun _ => 1) cR).1
    exact scs_norm_tsum_le_of_le_sum (fun j => Measure.le_add_right (Measure.le_add_left le_rfl)) hint

/-! ### 2. Master Low-Oscillation Bilinear Bound (`|ε| = 1`) -/

set_option maxHeartbeats 4000000 in
private theorem scs_canon_bilin_low_osc_ordered {δ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10) :
    let m : ℕ := Nat.ceil (3 / δ) + 2
    ∃ C_lo : ℝ, 0 < C_lo ∧
      ∀ {A_set : Finset ℕ} {m₀ h₁ A_lo : ℕ} {ε : ℤ} {X M_wa M_φ B_φ F M KΦ KW : ℝ}
        {Φ W φ : ℝ → ℂ} {W_a : ℕ → ℂ},
        |ε| = 1 → 0 < m₀ → 0 < h₁ → 1 ≤ A_lo →
        0 < X → X ≤ Real.exp (-8) → 0 ≤ M_wa → 0 ≤ M_φ → 1 ≤ B_φ →
        1 ≤ F → F ≤ M → 0 ≤ KΦ → 0 ≤ KW →
        (∀ a ∈ A_set, A_lo ≤ a ∧ a ≤ 2 * A_lo) →
        (∀ a ∈ A_set, ‖W_a a‖ ≤ M_wa) →
        ContDiff ℝ 4 Φ → (∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ KΦ * F ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) →
        ContDiff ℝ ∞ φ → Function.support φ ⊆ Set.Icc (-8 : ℝ) 8 →
        (∀ k ≤ 2 * m, ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv k φ u‖ ≤ M_φ * B_φ ^ k) →
        let Q₀ : ℝ := ((A_lo * m₀ : ℕ) : ℝ)
        let A_c : ℝ := (A_set.card : ℝ)
        let T_aux : ℝ := max 16 (Q₀ * F * M)
        let Y_tot : ℝ := max 1 ((4 * Real.pi / X) ^ 2)
        let P_need : ℝ := max 1 (max (4 * F / Q₀) (max (F * M / Q₀) ((F ^ 3 * M) ^ ((1 : ℝ) / (2 - δ)) / Q₀)))
        let Q_w : ℝ := Q₀ * P_need
        let Y_L_w : ℝ := max 1 (Y_tot * F / Q_w)
        let B_np : ℝ :=
          (if ε = 1 then X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (1 + F * M / Q₀) * Real.sqrt (F * M) else 0) +
          Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * (1 + Real.sqrt (F * M / Q₀)) +
          Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M))
        let B_pa : ℝ :=
          (if ε = 1 then Real.sqrt P_need * X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (F * M) else 0) +
          Real.sqrt P_need * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) +
          Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (Q_w * F * M)
        ‖scsCanonBilin A_set m₀ 1 h₁ ε X Φ W F M W_a φ‖ ≤
          C_lo * M_wa * M_φ * KΦ * KW * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) * T_aux ^ (12 * δ) *
            min B_np B_pa := by
  intro m
  obtain ⟨A_res, hAres1, hres⟩ := scs_any_resolution
  obtain ⟨C_h, hCh_pos, hhol⟩ := scs_hol_channel_sum_le
  obtain ⟨C_r, hCr_pos, hreg⟩ := scs_reg_channel_low_osc_le hδ hδ10
  obtain ⟨C_np, hCnp_pos, hexc_np⟩ := scs_exc_channel_no_prime_le hδ
  obtain ⟨C_w2, hCw2_pos, hexc_w2⟩ := scs_exc_watt_2d_le hδ
  obtain ⟨C_cs, hCcs_pos, hcs⟩ := coeffSq_prodCoeff_rpow_le hδ
  obtain ⟨C_p, hCp1, hchoose⟩ := scs_choose_prime_scale hδ hδ10
  have hAres_pos : 0 < A_res := by linarith
  have hCp_pos : 0 < C_p := by linarith
  let C_log : ℝ := Real.sqrt (10 / δ)
  let C_base : ℝ := 10 ^ 5 * (C_h + C_r + C_np + C_w2) * A_res * (Real.sqrt C_cs + 1) * (C_log + 1) * C_p ^ 3
  refine ⟨C_base, by positivity, ?_⟩
  intro A_set m₀ h₁ A_lo ε X M_wa M_φ B_φ F M KΦ KW Φ W φ W_a
    hε hm₀ hh₁ hAlo hX hX8 hMwa hMφ hBφ hF hFM hKΦ hKW hA_rng hWa
    hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd hφ hsupp hφ_bd
    Q₀ A_c T_aux Y_tot P_need Q_w Y_L_w B_np B_pa
  have hM : 1 ≤ M := hF.trans hFM
  have hFM1 : 1 ≤ F * M := one_le_mul_of_one_le_of_one_le hF hM
  have hQ0_ge1 : 1 ≤ Q₀ := by dsimp only [Q₀]; exact_mod_cast Nat.mul_pos hAlo hm₀
  have hQ0_pos : 0 < Q₀ := by linarith
  have hT_ge16 : 16 ≤ T_aux := le_max_left _ _
  have hT_geQFM : Q₀ * F * M ≤ T_aux := le_max_right _ _
  have hFM_T : F * M ≤ T_aux :=
    (le_mul_of_one_le_left (by positivity) hQ0_ge1).trans (by rw [← mul_assoc]; exact hT_geQFM)
  have hT_pos : 0 < T_aux := by linarith
  have hX1 : X ≤ 1 := hX8.trans (scs_exp_neg8_le_half.trans (by norm_num))
  have hlogX_ge1 : 1 ≤ 1 + |Real.log X| := by linarith [abs_nonneg (Real.log X)]
  have hBφ_pow_ge1 : 1 ≤ B_φ ^ (3 + 3 * δ) := Real.one_le_rpow hBφ (by positivity)
  have hPneed_ge1 : 1 ≤ P_need := le_max_left _ _
  have hA_pos : ∀ a ∈ A_set, 0 < a := fun a ha => by have := (hA_rng a ha).1; omega
  have hφ_0 : ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖φ u‖ ≤ M_φ := fun u hu => by
    have h0 := hφ_bd 0 (Nat.zero_le _) u hu
    simpa only [iteratedDeriv_zero, pow_zero, mul_one] using h0
  set N : ℕ := ⌊4 * F * M⌋₊
  have hN_ge1 : 1 ≤ N := Nat.le_floor (by push_cast; nlinarith only [hFM1])
  have hN_le : (N : ℝ) ≤ 4 * F * M := Nat.floor_le (by positivity)
  have hlogN_sq : Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ C_log * T_aux ^ (δ / 2) := by
    have h1 := scs_log_N_le_rpow hδ (by linarith) hF hM
    have h2 : (F * M) ^ δ ≤ T_aux ^ δ := Real.rpow_le_rpow (by positivity) hFM_T hδ.le
    calc Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ)
        ≤ Real.sqrt ((10 / δ) * T_aux ^ δ) := Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
      _ = C_log * T_aux ^ (δ / 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (T_aux ^ δ), ← Real.rpow_mul hT_pos.le]
          congr 2; ring
  have hΦ_0 : ∀ x, ‖Φ x‖ ≤ KΦ := fun x => by
    have h0 := hΦ_bd 0 (by omega) x
    simpa only [iteratedDeriv_zero, Int.ofNat_zero, neg_zero, zpow_zero, mul_one] using h0
  have hW_0 : ∀ x, ‖W x‖ ≤ KW := fun x => by
    have h0 := hW_bd 0 (by omega) x
    simpa only [iteratedDeriv_zero, Int.ofNat_zero, neg_zero, zpow_zero, mul_one] using h0
  set cR : ℕ → ℂ := prodCoeff 1 Φ W F M
  have hcs_bd : coeffSq (Finset.Icc 1 N) cR ≤ C_cs * T_aux ^ δ * KΦ ^ 2 * KW ^ 2 * (F * M) := by
    have h1 := hcs hF hM hKΦ hKW hΦ_supp hΦ_0 hW_supp hW_0
    have h2 : (F * M) ^ δ ≤ T_aux ^ δ := Real.rpow_le_rpow (by positivity) hFM_T hδ.le
    calc coeffSq (Finset.Icc 1 N) cR
        ≤ C_cs * (F * M) ^ δ * KΦ ^ 2 * KW ^ 2 * F * M := h1
      _ ≤ C_cs * T_aux ^ δ * KΦ ^ 2 * KW ^ 2 * (F * M) := by
          rw [mul_assoc (C_cs * (F * M) ^ δ * KΦ ^ 2 * KW ^ 2) F M]; gcongr
  have hcs_sq : Real.sqrt (coeffSq (Finset.Icc 1 N) cR) ≤ Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (F * M) := by
    refine (Real.sqrt_le_sqrt hcs_bd).trans_eq ?_
    have hrew : C_cs * T_aux ^ δ * KΦ ^ 2 * KW ^ 2 * (F * M) =
        C_cs * ((T_aux ^ (δ / 2) * KΦ * KW) ^ 2 * (F * M)) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (T_aux ^ (δ / 2)) 2, ← Real.rpow_mul hT_pos.le]
      have : δ / 2 * ((2 : ℕ) : ℝ) = δ := by push_cast; ring
      rw [this]; ring
    rw [hrew, Real.sqrt_mul hCcs_pos.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  have hT_mono : ∀ {α β : ℝ}, 0 ≤ α → α ≤ β → T_aux ^ α ≤ T_aux ^ β := fun _ hab =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) hab
  set Pre : ℝ := M_wa * M_φ * KΦ * KW * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) * T_aux ^ (12 * δ)
  have hPre_nn : 0 ≤ Pre := by dsimp only [Pre]; positivity
  have hle_min : ‖scsCanonBilin A_set m₀ 1 h₁ ε X Φ W F M W_a φ‖ ≤ C_base * Pre * B_np ∧
      ‖scsCanonBilin A_set m₀ 1 h₁ ε X Φ W F M W_a φ‖ ≤ C_base * Pre * B_pa := by
    constructor
    · -- === PATH 1: NO-PRIME-AVG (`B_np`) ===
      let P_np : ∀ (a : ℕ) (ha : a ∈ A_set),
          haveI : NeZero (a * m₀ * 1) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') one_ne_zero⟩
          ScsAnyRes (a * m₀) 1 ε A_res := fun a ha =>
        haveI : NeZero (a * m₀ * 1) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') one_ne_zero⟩
        Classical.choice (hres (a * m₀) 1 (Nat.mul_pos (hA_pos a ha) hm₀) one_pos (Nat.coprime_one_right _) ε hε)
      have hsp := scsCanonBilin_split_le (K_d := F) (L_d := M) (Φ := Φ) (W := W) (W_a := W_a) hm₀ one_pos hh₁ hX hA_pos hφ hsupp P_np
      -- Channel 1: Holomorphic
      have hH : (∑ a ∈ A_set.attach,
            haveI : NeZero (a.1 * m₀ * 1) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') one_ne_zero⟩
            let Pa := P_np a.1 a.2
            let _ := Pa.mΩ
            ‖W_a a.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
              (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_hol j‖) ≤
          (100 * C_h * Real.sqrt C_cs * C_log) * Pre *
            (if ε = 1 then X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (1 + F * M / Q₀) * Real.sqrt (F * M) else 0) := by
        by_cases hε1 : ε = 1
        · rw [ite_eq_left hε1]
          have hh := hhol (cR := cR) hε hm₀ one_pos hh₁ hN_ge1 hAlo hX hX8 hMwa hMφ (fun a ha => (hA_rng a ha).1) hWa hφ_0 hφ hsupp P_np
          have hN_Q : 1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ) ≤ 4 * (1 + F * M / Q₀) := by
            simp only [mul_one]
            have : (N : ℝ) / Q₀ ≤ 4 * (F * M / Q₀) := by
              rw [show 4 * (F * M / Q₀) = 4 * F * M / Q₀ by ring]; exact div_le_div_of_nonneg_right hN_le hQ0_pos.le
            linarith
          have hsqR : Real.sqrt ((1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) ≤
              2 * Real.sqrt (1 + F * M / Q₀) * (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (F * M)) := by
            rw [Real.sqrt_mul (by positivity)]
            have h1 : Real.sqrt (1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ)) ≤ 2 * Real.sqrt (1 + F * M / Q₀) := by
              calc _ ≤ Real.sqrt (4 * (1 + F * M / Q₀)) := Real.sqrt_le_sqrt hN_Q
                _ = Real.sqrt 4 * Real.sqrt (1 + F * M / Q₀) := Real.sqrt_mul (by norm_num) _
                _ = 2 * Real.sqrt (1 + F * M / Q₀) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            exact mul_le_mul h1 hcs_sq (Real.sqrt_nonneg _) (by positivity)
          have hT1 : T_aux ^ (δ / 2) * T_aux ^ (δ / 2) ≤ T_aux ^ (12 * δ) := by
            rw [← Real.rpow_add hT_pos]; exact hT_mono (by positivity) (by linarith)
          refine hh.trans ?_
          simp only [mul_one]
          have hstep : C_h * M_wa * M_φ * X * Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) * A_c *
                Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt ((1 + (N : ℝ) / Q₀) * coeffSq (Finset.Icc 1 N) cR) ≤
              C_h * M_wa * M_φ * X * (C_log * T_aux ^ (δ / 2)) * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) *
                (2 * Real.sqrt (1 + F * M / Q₀) * (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (F * M))) := by
            gcongr
            simpa only [mul_one] using hsqR
          refine hstep.trans ?_
          have hrew : C_h * M_wa * M_φ * X * (C_log * T_aux ^ (δ / 2)) * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) *
                (2 * Real.sqrt (1 + F * M / Q₀) * (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (F * M))) =
              (2 * C_h * Real.sqrt C_cs * C_log) * (M_wa * M_φ * KΦ * KW) * (T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) *
                (X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (1 + F * M / Q₀) * Real.sqrt (F * M)) := by ring
          rw [hrew]
          have hmul : (2 * C_h * Real.sqrt C_cs * C_log) * (M_wa * M_φ * KΦ * KW) * (T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) ≤
              (100 * C_h * Real.sqrt C_cs * C_log) * Pre := by
            dsimp only [Pre]
            have h1 : 1 ≤ (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) := one_le_mul_of_one_le_of_one_le hlogX_ge1 hBφ_pow_ge1
            calc _ ≤ (100 * C_h * Real.sqrt C_cs * C_log) * (M_wa * M_φ * KΦ * KW) * T_aux ^ (12 * δ) := by gcongr; norm_num
              _ ≤ (100 * C_h * Real.sqrt C_cs * C_log) * (M_wa * M_φ * KΦ * KW) *
                    (((1 + |Real.log X|) * B_φ ^ (3 + 3 * δ)) * T_aux ^ (12 * δ)) := by
                  gcongr; exact le_mul_of_one_le_left (by positivity) h1
              _ = _ := by ring
          exact mul_le_mul_of_nonneg_right hmul (by positivity)
        · rw [ite_eq_right hε1, mul_zero]
          have hzero : ∀ a : {a // a ∈ A_set},
              haveI : NeZero (a.1 * m₀ * 1) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') one_ne_zero⟩
              let Pa := P_np a.1 a.2
              let _ := Pa.mΩ
              ‖W_a a.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
                (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_hol j‖ = 0 := fun a => by
            have : NeZero (a.1 * m₀ * 1) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') one_ne_zero⟩
            have h0 : ∀ j, ∫ i, r7SpectralIntegral X φ ((P_np a.1 a.2).K i) *
                (conj (packet (P_np a.1 a.2).B {h₁} (fun _ => 1) 0 i) *
                  packet (P_np a.1 a.2).B' (Finset.Icc 1 N) cR 0 i) ∂(P_np a.1 a.2).μ_hol j = 0 := fun j =>
              scs_hol_channel_ne_one_eq_zero (P_np a.1 a.2) hε1 j
            simp only [h0, norm_zero, tsum_zero, mul_zero]
          rw [Finset.sum_eq_zero fun a _ => hzero a]
      -- Channel 2: Regular
      have hR : (∑ a ∈ A_set.attach,
            haveI : NeZero (a.1 * m₀ * 1) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') one_ne_zero⟩
            let Pa := P_np a.1 a.2
            let _ := Pa.mΩ
            ‖W_a a.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
              (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) ≤
          (100 * C_r * A_res * Real.sqrt C_cs * C_log) * Pre *
            (Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * (1 + Real.sqrt (F * M / Q₀))) := by
        have hr := hreg (cR := cR) hε hm₀ one_pos hh₁ hN_ge1 hAlo hX hX1 hMwa hMφ hBφ hAres_pos.le hA_rng hWa hφ hsupp hφ_bd P_np
        have hN_mul : ((N : ℝ) * ((2 * A_lo * m₀ * 1 : ℕ) : ℝ)) ^ (δ / 2) ≤ 8 * T_aux ^ (δ / 2) := by
          have h1 : (N : ℝ) * ((2 * A_lo * m₀ * 1 : ℕ) : ℝ) ≤ 8 * T_aux := by
            have hcast : ((2 * A_lo * m₀ * 1 : ℕ) : ℝ) = 2 * Q₀ := by dsimp only [Q₀]; push_cast; ring
            rw [hcast]
            calc (N : ℝ) * (2 * Q₀) ≤ (4 * F * M) * (2 * Q₀) := mul_le_mul_of_nonneg_right hN_le (by positivity)
              _ = 8 * (Q₀ * F * M) := by ring
              _ ≤ 8 * T_aux := by linarith
          calc _ ≤ (8 * T_aux) ^ (δ / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
            _ = (8 : ℝ) ^ (δ / 2) * T_aux ^ (δ / 2) := Real.mul_rpow (by norm_num) hT_pos.le
            _ ≤ 8 * T_aux ^ (δ / 2) := mul_le_mul_of_nonneg_right
                ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : δ / 2 ≤ 1)).trans_eq (Real.rpow_one 8))
                (by positivity)
        have h1N : 1 + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ)) ≤ 2 * (1 + Real.sqrt (F * M / Q₀)) := by
          simp only [mul_one]
          have h1 : Real.sqrt ((N : ℝ) / Q₀) ≤ 2 * Real.sqrt (F * M / Q₀) := by
            calc Real.sqrt ((N : ℝ) / Q₀) ≤ Real.sqrt (4 * (F * M / Q₀)) :=
                  Real.sqrt_le_sqrt (by rw [show 4 * (F * M / Q₀) = 4 * F * M / Q₀ by ring]; exact div_le_div_of_nonneg_right hN_le hQ0_pos.le)
              _ = 2 * Real.sqrt (F * M / Q₀) := by
                  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
        have hsqA : Real.sqrt (A_c * coeffSq (Finset.Icc 1 N) cR) ≤
            Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
          exact (mul_le_mul_of_nonneg_left hcs_sq (Real.sqrt_nonneg _)).trans_eq (by ring)
        have hT3 : T_aux ^ (δ / 2) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2) ≤ T_aux ^ (12 * δ) := by
          rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; exact hT_mono (by positivity) (by linarith)
        refine hr.trans ?_
        have hstep : C_r * M_wa * M_φ * A_res * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) *
              ((N : ℝ) * ((2 * A_lo * m₀ * 1 : ℕ) : ℝ)) ^ (δ / 2) *
              Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
              Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) *
              Real.sqrt (A_c * coeffSq (Finset.Icc 1 N) cR) *
              (1 + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ))) ≤
            C_r * M_wa * M_φ * A_res * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) *
              (8 * T_aux ^ (δ / 2)) * (C_log * T_aux ^ (δ / 2)) *
              Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) *
              (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M))) *
              (2 * (1 + Real.sqrt (F * M / Q₀))) := by gcongr
        refine hstep.trans ?_
        have hrew : C_r * M_wa * M_φ * A_res * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) *
              (8 * T_aux ^ (δ / 2)) * (C_log * T_aux ^ (δ / 2)) *
              Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) *
              (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M))) *
              (2 * (1 + Real.sqrt (F * M / Q₀))) =
            (16 * C_r * A_res * Real.sqrt C_cs * C_log) *
              (M_wa * M_φ * KΦ * KW * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ)) *
              (T_aux ^ (δ / 2) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) *
              (Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * (1 + Real.sqrt (F * M / Q₀))) := by ring
        rw [hrew]
        have hmul : (16 * C_r * A_res * Real.sqrt C_cs * C_log) *
              (M_wa * M_φ * KΦ * KW * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ)) *
              (T_aux ^ (δ / 2) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) ≤
            (100 * C_r * A_res * Real.sqrt C_cs * C_log) * Pre := by
          dsimp only [Pre]
          calc _ ≤ (100 * C_r * A_res * Real.sqrt C_cs * C_log) *
                (M_wa * M_φ * KΦ * KW * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ)) * T_aux ^ (12 * δ) := by gcongr; norm_num
            _ = _ := by ring
        exact mul_le_mul_of_nonneg_right hmul (by positivity)
      -- Channel 3: Exceptional
      have hE : ‖∑ a ∈ A_set.attach,
            haveI : NeZero (a.1 * m₀ * 1) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') one_ne_zero⟩
            let Pa := P_np a.1 a.2
            let _ := Pa.mΩ
            W_a a.1 * ∫ i, r7SpectralIntegral X φ (Pa.K i) *
              (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_exc 0‖ ≤
          (1000 * C_np * A_res * Real.sqrt C_cs * C_log) * Pre *
            (Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M))) := by
        set K_fac : ℝ := 256 * M_φ * A_res * (1 + |Real.log X|)
        have he := hexc_np (cR := cR) (K_fac := K_fac) hε hm₀ one_pos hh₁ hN_ge1 hAlo hX hMwa (by dsimp only [K_fac]; positivity)
          (fun a ha => (hA_rng a ha).1) hWa hφ hsupp P_np
          (fun a ha => by
            have : NeZero (a * m₀ * 1) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') one_ne_zero⟩
            exact scs_exc_kernel_triv_le (P_np a ha) hX hX1 hMφ hAres_pos.le hφ_0)
        have hN_Q : 1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ) ≤ 4 * (1 + F * M / Q₀) := by
          simp only [mul_one]
          have : (N : ℝ) / Q₀ ≤ 4 * (F * M / Q₀) := by
            rw [show 4 * (F * M / Q₀) = 4 * F * M / Q₀ by ring]; exact div_le_div_of_nonneg_right hN_le hQ0_pos.le
          linarith
        have hsqR : Real.sqrt (A_c * (1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) ≤
            2 * Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M)) := by
          have h1 : Real.sqrt (A_c * (1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ))) ≤
              2 * Real.sqrt (A_c * (1 + F * M / Q₀)) := by
            calc _ ≤ Real.sqrt (4 * (A_c * (1 + F * M / Q₀))) := Real.sqrt_le_sqrt (by nlinarith only [hN_Q, (Nat.cast_nonneg (α := ℝ) A_set.card : 0 ≤ A_c)])
              _ = 2 * Real.sqrt (A_c * (1 + F * M / Q₀)) := by
                  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have hnnL : 0 ≤ A_c * (1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ)) :=
            mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          have hnnR : 0 ≤ A_c * (1 + F * M / Q₀) :=
            mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (div_nonneg (mul_nonneg (by linarith) (by linarith)) hQ0_pos.le))
          calc Real.sqrt (A_c * (1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR)
              = Real.sqrt (A_c * (1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ))) * Real.sqrt (coeffSq (Finset.Icc 1 N) cR) :=
                Real.sqrt_mul hnnL _
            _ ≤ (2 * Real.sqrt (A_c * (1 + F * M / Q₀))) * (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (F * M)) :=
                mul_le_mul h1 hcs_sq (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
            _ = 2 * Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * (Real.sqrt (A_c * (1 + F * M / Q₀)) * Real.sqrt (F * M)) := by ring
            _ = 2 * Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M)) := by
                rw [← Real.sqrt_mul hnnR]
        have hT2 : T_aux ^ (δ / 2) * T_aux ^ (δ / 2) ≤ T_aux ^ (12 * δ) := by
          rw [← Real.rpow_add hT_pos]; exact hT_mono (by positivity) (by linarith)
        refine he.trans ?_
        have hstep : C_np * M_wa * K_fac * Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
              Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
              Real.sqrt (A_c * (1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) ≤
            C_np * M_wa * K_fac * (C_log * T_aux ^ (δ / 2)) *
              Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
              (2 * Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M))) := by gcongr
        refine hstep.trans ?_
        have hrew : C_np * M_wa * K_fac * (C_log * T_aux ^ (δ / 2)) *
              Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
              (2 * Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M))) =
            (512 * C_np * A_res * Real.sqrt C_cs * C_log) *
              (M_wa * M_φ * KΦ * KW * (1 + |Real.log X|)) * (T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) *
              (Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M))) := by
          dsimp only [K_fac]; ring
        rw [hrew]
        have hmul : (512 * C_np * A_res * Real.sqrt C_cs * C_log) *
              (M_wa * M_φ * KΦ * KW * (1 + |Real.log X|)) * (T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) ≤
            (1000 * C_np * A_res * Real.sqrt C_cs * C_log) * Pre := by
          dsimp only [Pre]
          calc _ ≤ (1000 * C_np * A_res * Real.sqrt C_cs * C_log) *
                (M_wa * M_φ * KΦ * KW * (1 + |Real.log X|)) * T_aux ^ (12 * δ) := by gcongr; norm_num
            _ ≤ (1000 * C_np * A_res * Real.sqrt C_cs * C_log) *
                (M_wa * M_φ * KΦ * KW * (1 + |Real.log X|)) * (B_φ ^ (3 + 3 * δ) * T_aux ^ (12 * δ)) := by
                gcongr; exact le_mul_of_one_le_left (by positivity) hBφ_pow_ge1
            _ = _ := by ring
        exact mul_le_mul_of_nonneg_right hmul (by positivity)
      -- Combine Hol + Reg + Exc into `C_base * Pre * B_np`!
      have hcH : 100 * C_h * Real.sqrt C_cs * C_log ≤ C_base := by
        dsimp only [C_base]
        have h1 : C_h ≤ C_h + C_r + C_np + C_w2 := by linarith
        have h2 : Real.sqrt C_cs ≤ Real.sqrt C_cs + 1 := by linarith
        have h3 : C_log ≤ C_log + 1 := by linarith
        have h4 : 1 ≤ A_res * C_p ^ 3 := one_le_mul_of_one_le_of_one_le hAres1 (one_le_pow₀ hCp1)
        calc 100 * C_h * Real.sqrt C_cs * C_log
            ≤ 10 ^ 5 * (C_h + C_r + C_np + C_w2) * (Real.sqrt C_cs + 1) * (C_log + 1) := by gcongr; norm_num
          _ ≤ (10 ^ 5 * (C_h + C_r + C_np + C_w2) * (Real.sqrt C_cs + 1) * (C_log + 1)) * (A_res * C_p ^ 3) :=
              le_mul_of_one_le_right (by positivity) h4
          _ = _ := by ring
      have hcR : 100 * C_r * A_res * Real.sqrt C_cs * C_log ≤ C_base := by
        dsimp only [C_base]
        have h1 : C_r ≤ C_h + C_r + C_np + C_w2 := by linarith
        have h2 : Real.sqrt C_cs ≤ Real.sqrt C_cs + 1 := by linarith
        have h3 : C_log ≤ C_log + 1 := by linarith
        have h4 : 1 ≤ C_p ^ 3 := one_le_pow₀ hCp1
        calc 100 * C_r * A_res * Real.sqrt C_cs * C_log
            ≤ 10 ^ 5 * (C_h + C_r + C_np + C_w2) * A_res * (Real.sqrt C_cs + 1) * (C_log + 1) := by gcongr; norm_num
          _ ≤ _ * C_p ^ 3 := le_mul_of_one_le_right (by positivity) h4
      have hcE : 1000 * C_np * A_res * Real.sqrt C_cs * C_log ≤ C_base := by
        dsimp only [C_base]
        have h1 : C_np ≤ C_h + C_r + C_np + C_w2 := by linarith
        have h2 : Real.sqrt C_cs ≤ Real.sqrt C_cs + 1 := by linarith
        have h3 : C_log ≤ C_log + 1 := by linarith
        have h4 : 1 ≤ C_p ^ 3 := one_le_pow₀ hCp1
        calc 1000 * C_np * A_res * Real.sqrt C_cs * C_log
            ≤ 10 ^ 5 * (C_h + C_r + C_np + C_w2) * A_res * (Real.sqrt C_cs + 1) * (C_log + 1) := by gcongr; norm_num
          _ ≤ _ * C_p ^ 3 := le_mul_of_one_le_right (by positivity) h4
      refine hsp.trans ?_
      have ht1 : (100 * C_h * Real.sqrt C_cs * C_log) * Pre *
            (if ε = 1 then X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (1 + F * M / Q₀) * Real.sqrt (F * M) else 0) ≤
          C_base * Pre *
            (if ε = 1 then X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (1 + F * M / Q₀) * Real.sqrt (F * M) else 0) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcH hPre_nn) (by
          split_ifs
          · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hX.le (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
          · exact le_rfl)
      have ht2 : (100 * C_r * A_res * Real.sqrt C_cs * C_log) * Pre *
            (Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * (1 + Real.sqrt (F * M / Q₀))) ≤
          C_base * Pre *
            (Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * (1 + Real.sqrt (F * M / Q₀))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcR hPre_nn)
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (add_nonneg zero_le_one (Real.sqrt_nonneg _)))
      have ht3 : (1000 * C_np * A_res * Real.sqrt C_cs * C_log) * Pre *
            (Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M))) ≤
          C_base * Pre *
            (Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcE hPre_nn)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      calc _ ≤ C_base * Pre * (if ε = 1 then X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (1 + F * M / Q₀) * Real.sqrt (F * M) else 0) +
              C_base * Pre * (Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * (1 + Real.sqrt (F * M / Q₀))) +
              C_base * Pre * (Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M))) :=
            by exact add_le_add (add_le_add (hH.trans ht1) (hR.trans ht2)) (hE.trans ht3)
        _ = C_base * Pre * B_np := by dsimp only [B_np]; ring
    · -- === PATH 2: PRIME-AVG + WATT (`B_pa`) ===
      obtain ⟨P₀, hP₀_ge2, hP₀_ge, hP₀_le, hlog_card, hsq_ratio⟩ := hchoose hAlo hm₀ hF hFM
      set P_set : Finset ℕ := (Finset.Icc P₀ (2 * P₀)).filter Nat.Prime
      have hP_prime : ∀ p ∈ P_set, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
      have hP_rng : ∀ p ∈ P_set, P₀ ≤ p ∧ p ≤ 2 * P₀ := fun p hp => Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hP_pos : ∀ p ∈ P_set, 0 < p := fun p hp => (hP_prime p hp).pos
      obtain ⟨hPcard2, hSa⟩ := scs_coprime_card_ge_half hAlo hm₀ hA_rng hlog_card
      obtain ⟨h4F, hFM_Q, hcube, hQw_le, hPneed_le⟩ := scs_pneed_watt_hyps hδ hδ10 hAlo hm₀ hF hFM hP₀_ge
      set Q_lev : ℝ := Q₀ * (P₀ : ℝ)
      have hQlev_pos : 0 < Q_lev := by dsimp only [Q_lev]; positivity
      have hQlev_le : Q_lev ≤ C_p * Q_w * T_aux ^ δ := by
        dsimp only [Q_lev, Q_w]
        calc Q₀ * (P₀ : ℝ) ≤ Q₀ * (C_p * P_need * T_aux ^ δ) := mul_le_mul_of_nonneg_left hP₀_le hQ0_pos.le
          _ = C_p * (Q₀ * P_need) * T_aux ^ δ := by ring
      have hQlev_T4 : Q_lev ≤ 4 * C_p * T_aux ^ 4 := by
        have hQ0_T : Q₀ ≤ T_aux := (le_mul_of_one_le_right hQ0_pos.le hFM1).trans (by rw [← mul_assoc]; exact hT_geQFM)
        have hTd_le : T_aux ^ δ ≤ T_aux := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_one _)
        calc Q_lev ≤ C_p * (Q₀ * P_need) * T_aux ^ δ := hQlev_le
          _ ≤ C_p * (T_aux * (4 * T_aux ^ 2)) * T_aux := by gcongr
          _ = 4 * C_p * T_aux ^ 4 := by ring
      have hQlev_2d : Q_lev ^ (2 * δ) ≤ 4 * C_p * T_aux ^ (8 * δ) := by
        calc Q_lev ^ (2 * δ) ≤ (4 * C_p * T_aux ^ 4) ^ (2 * δ) := Real.rpow_le_rpow hQlev_pos.le hQlev_T4 (by positivity)
          _ = (4 * C_p) ^ (2 * δ) * (T_aux ^ (4 : ℕ)) ^ (2 * δ) := Real.mul_rpow (by positivity) (by positivity)
          _ ≤ (4 * C_p) * T_aux ^ (8 * δ) := by
              rw [← Real.rpow_natCast T_aux 4, ← Real.rpow_mul hT_pos.le,
                show ((4 : ℕ) : ℝ) * (2 * δ) = 8 * δ by push_cast; ring]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hCp1]) (by linarith only [hδ10] : 2 * δ ≤ 1)).trans_eq (Real.rpow_one _)
      have hP0_pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (show 0 < P₀ by omega)
      have hPcard_pos : (0 : ℝ) < (P_set.card : ℝ) := by linarith
      set S_a : ℕ → Finset ℕ := fun a => P_set.filter (fun p => (a * m₀).Coprime p)
      let W_b1 : ℕ → ℕ → ℂ := fun a p => (Real.sqrt (p : ℝ) : ℂ) * W_a a / ((S_a a).card : ℂ)
      let W_b2 : ℕ → ℕ → ℂ := fun a _ => W_a a / ((S_a a).card : ℂ)
      set M_w1 : ℝ := 2 * Real.sqrt 2 * (Real.sqrt (P₀ : ℝ) / (P_set.card : ℝ)) * M_wa
      have hMw1_nn : 0 ≤ M_w1 := by dsimp only [M_w1]; positivity
      have hW_bd_both : ∀ (isB1 : Bool) (a : ℕ), a ∈ A_set → ∀ p ∈ P_set,
          ‖if isB1 then W_b1 a p else W_b2 a p‖ ≤ M_w1 := fun isB1 a ha p hp => by
        have hcard_lo := (hSa a ha).1
        have hcard_pos : (0 : ℝ) < ((S_a a).card : ℝ) := by linarith
        have hp_le : (p : ℝ) ≤ 2 * (P₀ : ℝ) := by exact_mod_cast (hP_rng p hp).2
        have hsq_p : Real.sqrt (p : ℝ) ≤ Real.sqrt 2 * Real.sqrt (P₀ : ℝ) := by
          calc Real.sqrt (p : ℝ) ≤ Real.sqrt (2 * (P₀ : ℝ)) := Real.sqrt_le_sqrt hp_le
            _ = Real.sqrt 2 * Real.sqrt (P₀ : ℝ) := Real.sqrt_mul (by norm_num) _
        have h1_le : (1 : ℝ) ≤ Real.sqrt 2 * Real.sqrt (P₀ : ℝ) := by
          have : (1 : ℝ) ≤ Real.sqrt (P₀ : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ P₀ by omega))
          have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          nlinarith
        cases isB1
        · simp only [Bool.false_eq_true, ↓reduceIte, W_b2, norm_div, Complex.norm_natCast]
          calc ‖W_a a‖ / ((S_a a).card : ℝ) ≤ M_wa / ((P_set.card : ℝ) / 2) :=
                div_le_div₀ hMwa (hWa a ha) (by positivity) hcard_lo
            _ = 2 / (P_set.card : ℝ) * M_wa := by ring
            _ ≤ (2 * (Real.sqrt 2 * Real.sqrt (P₀ : ℝ))) / (P_set.card : ℝ) * M_wa := by gcongr; nlinarith
            _ = M_w1 := by dsimp only [M_w1]; ring
        · simp only [↓reduceIte, W_b1, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_natCast]
          calc Real.sqrt (p : ℝ) * ‖W_a a‖ / ((S_a a).card : ℝ)
              ≤ (Real.sqrt 2 * Real.sqrt (P₀ : ℝ) * M_wa) / ((P_set.card : ℝ) / 2) :=
                div_le_div₀ (by positivity) (mul_le_mul hsq_p (hWa a ha) (norm_nonneg _) (by positivity))
                  (by positivity) hcard_lo
            _ = M_w1 := by dsimp only [M_w1]; ring
      -- Unified bound for BOTH Branch 1 (`isB1 = true`) and Branch 2 (`isB1 = false`)!
      have hbranch : ∀ isB1 : Bool,
          ‖∑ p ∈ P_set,
              scsCanonBilin (A_set.filter (fun a => (a * m₀).Coprime p))
                (if isB1 then p * m₀ else m₀) (if isB1 then 1 else p) (if isB1 then p * h₁ else h₁)
                ε X Φ W F M (fun a => if isB1 then W_b1 a p else W_b2 a p) φ‖ ≤
            (C_base / 2) * Pre * B_pa := fun isB1 => by
        set AP := (A_set ×ˢ P_set).filter (fun ap => (ap.1 * m₀).Coprime ap.2)
        have hnz : ∀ ap ∈ AP,
            NeZero ((if isB1 then ap.1 * (ap.2 * m₀) else ap.1 * m₀) * (if isB1 then 1 else ap.2)) := fun ap hap =>
          ⟨by
            have ha := hA_pos ap.1 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).1
            have hp := hP_pos ap.2 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).2
            cases isB1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' hm₀.ne') hp.ne'
            · exact Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' (Nat.mul_ne_zero hp.ne' hm₀.ne')) one_ne_zero⟩
        let P_res : ∀ (ap : ℕ × ℕ) (hap : ap ∈ AP),
            let r_ap := if isB1 then ap.1 * (ap.2 * m₀) else ap.1 * m₀
            let s_ap := if isB1 then 1 else ap.2
            haveI : NeZero (r_ap * s_ap) := hnz ap hap
            ScsAnyRes r_ap s_ap ε A_res := fun ap hap => by
          have ha := hA_pos ap.1 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).1
          have hp := hP_pos ap.2 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).2
          have hcop : (ap.1 * m₀).Coprime ap.2 := (Finset.mem_filter.mp hap).2
          cases isB1
          · haveI : NeZero (ap.1 * m₀ * ap.2) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' hm₀.ne') hp.ne'⟩
            exact Classical.choice (hres (ap.1 * m₀) ap.2 (Nat.mul_pos ha hm₀) hp hcop ε hε)
          · haveI : NeZero (ap.1 * (ap.2 * m₀) * 1) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' (Nat.mul_ne_zero hp.ne' hm₀.ne')) one_ne_zero⟩
            exact Classical.choice (hres (ap.1 * (ap.2 * m₀)) 1
              (Nat.mul_pos ha (Nat.mul_pos hp hm₀)) one_pos (Nat.coprime_one_right _) ε hε)
        have hsp := scs_branch_split_le (F := F) (M := M) (Φ := Φ) (W := W) (W_ap := fun a p => if isB1 then W_b1 a p else W_b2 a p)
          isB1 hm₀ hh₁ hX hA_pos hP_pos hφ hsupp P_res
        -- Shared helper bounds on `P_set.card * M_w1`, `h_eff`, `N / Q_lev`:
        have hcard_Mw1 : (P_set.card : ℝ) * M_w1 ≤ 2 * Real.sqrt 2 * Real.sqrt C_p * T_aux ^ (δ / 2) * Real.sqrt P_need * M_wa := by
          have heq : (P_set.card : ℝ) * M_w1 = 2 * Real.sqrt 2 * Real.sqrt (P₀ : ℝ) * M_wa := by
            dsimp only [M_w1]
            calc (P_set.card : ℝ) * (2 * Real.sqrt 2 * (Real.sqrt (P₀ : ℝ) / (P_set.card : ℝ)) * M_wa)
                = 2 * Real.sqrt 2 * ((P_set.card : ℝ) * (Real.sqrt (P₀ : ℝ) / (P_set.card : ℝ))) * M_wa := by ring
              _ = 2 * Real.sqrt 2 * Real.sqrt (P₀ : ℝ) * M_wa := by rw [mul_div_cancel₀ _ hPcard_pos.ne']
          rw [heq]
          have hsqP : Real.sqrt (P₀ : ℝ) ≤ Real.sqrt C_p * Real.sqrt P_need * T_aux ^ (δ / 2) := by
            calc Real.sqrt (P₀ : ℝ) ≤ Real.sqrt (C_p * P_need * T_aux ^ δ) := Real.sqrt_le_sqrt hP₀_le
              _ = Real.sqrt C_p * Real.sqrt P_need * T_aux ^ (δ / 2) := by
                  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCp_pos.le,
                    Real.sqrt_eq_rpow (T_aux ^ δ), ← Real.rpow_mul hT_pos.le, show δ * (1 / 2 : ℝ) = δ / 2 by ring]
          calc 2 * Real.sqrt 2 * Real.sqrt (P₀ : ℝ) * M_wa
              ≤ 2 * Real.sqrt 2 * (Real.sqrt C_p * Real.sqrt P_need * T_aux ^ (δ / 2)) * M_wa := by gcongr
            _ = _ := by ring
        have h2P0_pow : (2 * (P₀ : ℝ)) ^ (1 / 2 + δ) ≤ 2 * C_p * T_aux ^ δ * P_need ^ (1 / 2 + δ) := by
          calc (2 * (P₀ : ℝ)) ^ (1 / 2 + δ)
              ≤ (2 * C_p * T_aux ^ δ * P_need) ^ (1 / 2 + δ) :=
                Real.rpow_le_rpow (by positivity) (by linarith only [hP₀_le, show 2 * (C_p * P_need * T_aux ^ δ) = 2 * C_p * T_aux ^ δ * P_need by ring]) (by positivity)
            _ = (2 * C_p * T_aux ^ δ) ^ (1 / 2 + δ) * P_need ^ (1 / 2 + δ) := Real.mul_rpow (by positivity) (by positivity)
            _ ≤ (2 * C_p * T_aux ^ δ) * P_need ^ (1 / 2 + δ) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hge1 : 1 ≤ 2 * C_p * T_aux ^ δ := by
                  have hTd1 : 1 ≤ T_aux ^ δ := Real.one_le_rpow (by linarith only [hT_ge16]) hδ.le
                  nlinarith only [hCp1, hTd1]
                exact (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith : 1 / 2 + δ ≤ 1)).trans_eq (Real.rpow_one _)
            _ = 2 * C_p * T_aux ^ δ * P_need ^ (1 / 2 + δ) := by ring
        -- Branch Channel 1: Holomorphic
        have hH_b : (∑ p ∈ P_set.attach,
              ∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
                let hap : (a.1, p.1) ∈ AP := Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩
                let r_ap := if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀
                let s_ap := if isB1 then 1 else p.1
                let h_ap := if isB1 then p.1 * h₁ else h₁
                haveI : NeZero (r_ap * s_ap) := hnz (a.1, p.1) hap
                let Pa := P_res (a.1, p.1) hap
                let _ := Pa.mΩ
                ‖if isB1 then W_b1 a.1 p.1 else W_b2 a.1 p.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
                  (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_hol j‖) ≤
            (100 * C_h * Real.sqrt C_cs * C_log * Real.sqrt C_p) * Pre *
              (if ε = 1 then Real.sqrt P_need * X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (F * M) else 0) := by
          by_cases hε1 : ε = 1
          · rw [ite_eq_left hε1]
            have hper : ∀ p : {p // p ∈ P_set},
                (∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
                  let hap : (a.1, p.1) ∈ AP := Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩
                  let r_ap := if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀
                  let s_ap := if isB1 then 1 else p.1
                  let h_ap := if isB1 then p.1 * h₁ else h₁
                  haveI : NeZero (r_ap * s_ap) := hnz (a.1, p.1) hap
                  let Pa := P_res (a.1, p.1) hap
                  let _ := Pa.mΩ
                  ‖if isB1 then W_b1 a.1 p.1 else W_b2 a.1 p.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
                    (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_hol j‖) ≤
                C_h * M_w1 * M_φ * X * (C_log * T_aux ^ (δ / 2)) * A_c *
                  Real.sqrt (1 + (h₁ : ℝ) / Q₀) * (3 * Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (F * M)) := fun p => by
              let m' := if isB1 then p.1 * m₀ else m₀
              let s' := if isB1 then 1 else p.1
              let h' := if isB1 then p.1 * h₁ else h₁
              have hm' : 0 < m' := by cases isB1 <;> simp only [m', Bool.false_eq_true, ↓reduceIte] <;> [exact hm₀; exact Nat.mul_pos (hP_pos p.1 p.2) hm₀]
              have hs' : 0 < s' := by cases isB1 <;> simp only [s', Bool.false_eq_true, ↓reduceIte] <;> [exact hP_pos p.1 p.2; exact one_pos]
              have hh' : 0 < h' := by cases isB1 <;> simp only [h', Bool.false_eq_true, ↓reduceIte] <;> [exact hh₁; exact Nat.mul_pos (hP_pos p.1 p.2) hh₁]
              have hhp : (∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
                    let hap : (a.1, p.1) ∈ AP := Finset.mem_filter.mpr
                      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩
                    let r_ap := if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀
                    let s_ap := if isB1 then 1 else p.1
                    let h_ap := if isB1 then p.1 * h₁ else h₁
                    haveI : NeZero (r_ap * s_ap) := hnz (a.1, p.1) hap
                    let Pa := P_res (a.1, p.1) hap
                    let _ := Pa.mΩ
                    ‖if isB1 then W_b1 a.1 p.1 else W_b2 a.1 p.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
                      (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_hol j‖) ≤
                  C_h * M_w1 * M_φ * X * Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
                    ((A_set.filter (fun a => (a * m₀).Coprime p.1)).card : ℝ) *
                    Real.sqrt (1 + (h' : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ)) *
                    Real.sqrt ((1 + (N : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) := by
                cases isB1
                · exact hhol hε hm₀ (hP_pos p.1 p.2) hh₁ hN_ge1 hAlo hX hX8 hMw1_nn hMφ
                    (fun a ha => (hA_rng a (Finset.mem_filter.mp ha).1).1)
                    (fun a ha => hW_bd_both false a (Finset.mem_filter.mp ha).1 p.1 p.2) hφ_0 hφ hsupp
                    (fun a ha => P_res (a, p.1) (Finset.mem_filter.mpr
                      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).1, p.2⟩, (Finset.mem_filter.mp ha).2⟩))
                · exact hhol hε (Nat.mul_pos (hP_pos p.1 p.2) hm₀) one_pos (Nat.mul_pos (hP_pos p.1 p.2) hh₁)
                    hN_ge1 hAlo hX hX8 hMw1_nn hMφ
                    (fun a ha => (hA_rng a (Finset.mem_filter.mp ha).1).1)
                    (fun a ha => hW_bd_both true a (Finset.mem_filter.mp ha).1 p.1 p.2) hφ_0 hφ hsupp
                    (fun a ha => P_res (a, p.1) (Finset.mem_filter.mpr
                      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).1, p.2⟩, (Finset.mem_filter.mp ha).2⟩))
              refine hhp.trans ?_
              have hcard_le : ((A_set.filter (fun a => (a * m₀).Coprime p.1)).card : ℝ) ≤ A_c := by
                dsimp only [A_c]; exact_mod_cast Finset.card_filter_le A_set _
              have hmod_eq : ((A_lo * m' * s' : ℕ) : ℝ) = Q₀ * (p.1 : ℝ) := by
                cases isB1 <;> simp only [m', s', Q₀, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
              have hmod_ge : Q_lev ≤ ((A_lo * m' * s' : ℕ) : ℝ) := by
                rw [hmod_eq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hP_rng p.1 p.2).1) hQ0_pos.le
              have hh_ratio : (h' : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ) ≤ (h₁ : ℝ) / Q₀ := by
                rw [hmod_eq]
                cases isB1 <;> simp only [h', Bool.false_eq_true, ↓reduceIte]
                · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hQ0_pos
                    (le_mul_of_one_le_right hQ0_pos.le (by exact_mod_cast (show 1 ≤ p.1 by have := (hP_rng p.1 p.2).1; omega)))
                · push_cast
                  rw [mul_comm Q₀ (p.1 : ℝ), mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (hP_pos p.1 p.2).ne')]
              have hN_ratio : 1 + (N : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ) ≤ 9 := by
                have h1 : (N : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ) ≤ 4 := by
                  calc (N : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ) ≤ (4 * F * M) / Q_lev :=
                        div_le_div₀ (by positivity) hN_le hQlev_pos hmod_ge
                    _ ≤ 4 := (div_le_iff₀ hQlev_pos).mpr (by linarith only [hFM_Q])
                linarith
              have hsq9 : Real.sqrt ((1 + (N : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) ≤
                  3 * Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (F * M) := by
                rw [Real.sqrt_mul (by positivity)]
                have h3 : Real.sqrt (1 + (N : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ)) ≤ 3 := by
                  calc _ ≤ Real.sqrt 9 := Real.sqrt_le_sqrt hN_ratio
                    _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                exact (mul_le_mul h3 hcs_sq (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by ring)
              have hpre_nn : 0 ≤ C_h * M_w1 * M_φ * X :=
                mul_nonneg (mul_nonneg (mul_nonneg hCh_pos.le hMw1_nn) hMφ) hX.le
              have hClog_nn : 0 ≤ C_log := Real.sqrt_nonneg _
              have hT2_nn : 0 ≤ T_aux ^ (δ / 2) := Real.rpow_nonneg hT_pos.le _
              have hAc_nn : 0 ≤ A_c := Nat.cast_nonneg _
              have hsq_hh : Real.sqrt (1 + (h' : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ)) ≤ Real.sqrt (1 + (h₁ : ℝ) / Q₀) :=
                Real.sqrt_le_sqrt (by linarith only [hh_ratio])
              have h12 : C_h * M_w1 * M_φ * X * Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
                    ((A_set.filter (fun a => (a * m₀).Coprime p.1)).card : ℝ) ≤
                  C_h * M_w1 * M_φ * X * (C_log * T_aux ^ (δ / 2)) * A_c :=
                mul_le_mul (mul_le_mul_of_nonneg_left hlogN_sq hpre_nn) hcard_le (Nat.cast_nonneg _)
                  (mul_nonneg hpre_nn (mul_nonneg hClog_nn hT2_nn))
              have h123 : C_h * M_w1 * M_φ * X * Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
                    ((A_set.filter (fun a => (a * m₀).Coprime p.1)).card : ℝ) *
                    Real.sqrt (1 + (h' : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ)) ≤
                  C_h * M_w1 * M_φ * X * (C_log * T_aux ^ (δ / 2)) * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) :=
                mul_le_mul h12 hsq_hh (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg hpre_nn (mul_nonneg hClog_nn hT2_nn)) hAc_nn)
              exact mul_le_mul h123 hsq9 (Real.sqrt_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg hpre_nn (mul_nonneg hClog_nn hT2_nn)) hAc_nn) (Real.sqrt_nonneg _))
            refine (Finset.sum_le_sum fun p _ => hper p).trans ?_
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
            have hT3 : T_aux ^ (δ / 2) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2) ≤ T_aux ^ (12 * δ) := by
              rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; exact hT_mono (by positivity) (by linarith)
            have h1 : 1 ≤ (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) := one_le_mul_of_one_le_of_one_le hlogX_ge1 hBφ_pow_ge1
            have hsq2 : Real.sqrt 2 ≤ 2 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
            have hClog_nn : 0 ≤ C_log := Real.sqrt_nonneg _
            have hT2_nn : 0 ≤ T_aux ^ (δ / 2) := Real.rpow_nonneg hT_pos.le _
            have hAc_nn : 0 ≤ A_c := Nat.cast_nonneg _
            have hright_nn : 0 ≤ 3 * C_h * Real.sqrt C_cs * C_log * M_φ * KΦ * KW *
                (T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) * (X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (F * M)) :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
                (by norm_num) hCh_pos.le) (Real.sqrt_nonneg _)) hClog_nn) hMφ) hKΦ) hKW) (mul_nonneg hT2_nn hT2_nn))
                (mul_nonneg (mul_nonneg (mul_nonneg hX.le hAc_nn) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
            have htail_nn : 0 ≤ Real.sqrt P_need * X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (F * M) :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hX.le) hAc_nn) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
            have hrew : (P_set.card : ℝ) * (C_h * M_w1 * M_φ * X * (C_log * T_aux ^ (δ / 2)) * A_c *
                  Real.sqrt (1 + (h₁ : ℝ) / Q₀) * (3 * Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (F * M))) =
                ((P_set.card : ℝ) * M_w1) * (3 * C_h * Real.sqrt C_cs * C_log * M_φ * KΦ * KW *
                  (T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) * (X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (F * M))) := by ring
            rw [hrew]
            calc _ ≤ (2 * Real.sqrt 2 * Real.sqrt C_p * T_aux ^ (δ / 2) * Real.sqrt P_need * M_wa) *
                    (3 * C_h * Real.sqrt C_cs * C_log * M_φ * KΦ * KW *
                      (T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) * (X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (F * M))) :=
                  mul_le_mul_of_nonneg_right hcard_Mw1 hright_nn
              _ = (6 * Real.sqrt 2 * C_h * Real.sqrt C_cs * C_log * Real.sqrt C_p) *
                    (M_wa * M_φ * KΦ * KW) * (T_aux ^ (δ / 2) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) *
                    (Real.sqrt P_need * X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (F * M)) := by ring
              _ ≤ (100 * C_h * Real.sqrt C_cs * C_log * Real.sqrt C_p) * Pre *
                    (Real.sqrt P_need * X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (F * M)) := by
                  refine mul_le_mul_of_nonneg_right ?_ htail_nn
                  dsimp only [Pre]
                  have hc6 : 6 * Real.sqrt 2 * C_h * Real.sqrt C_cs * C_log * Real.sqrt C_p ≤
                      100 * C_h * Real.sqrt C_cs * C_log * Real.sqrt C_p := by
                    have h6le : 6 * Real.sqrt 2 ≤ 100 := by linarith
                    have hnn : 0 ≤ C_h * Real.sqrt C_cs * C_log * Real.sqrt C_p :=
                      mul_nonneg (mul_nonneg (mul_nonneg hCh_pos.le (Real.sqrt_nonneg _)) hClog_nn) (Real.sqrt_nonneg _)
                    calc 6 * Real.sqrt 2 * C_h * Real.sqrt C_cs * C_log * Real.sqrt C_p
                        = (6 * Real.sqrt 2) * (C_h * Real.sqrt C_cs * C_log * Real.sqrt C_p) := by ring
                      _ ≤ 100 * (C_h * Real.sqrt C_cs * C_log * Real.sqrt C_p) := mul_le_mul_of_nonneg_right h6le hnn
                      _ = _ := by ring
                  have hM_nn : 0 ≤ M_wa * M_φ * KΦ * KW := mul_nonneg (mul_nonneg (mul_nonneg hMwa hMφ) hKΦ) hKW
                  have hC100_nn : 0 ≤ 100 * C_h * Real.sqrt C_cs * C_log * Real.sqrt C_p :=
                    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCh_pos.le) (Real.sqrt_nonneg _)) hClog_nn) (Real.sqrt_nonneg _)
                  calc _ ≤ (100 * C_h * Real.sqrt C_cs * C_log * Real.sqrt C_p) * (M_wa * M_φ * KΦ * KW) * T_aux ^ (12 * δ) :=
                        mul_le_mul (mul_le_mul_of_nonneg_right hc6 hM_nn) hT3
                          (mul_nonneg (mul_nonneg hT2_nn hT2_nn) hT2_nn) (mul_nonneg hC100_nn hM_nn)
                    _ ≤ (100 * C_h * Real.sqrt C_cs * C_log * Real.sqrt C_p) * (M_wa * M_φ * KΦ * KW) *
                          (((1 + |Real.log X|) * B_φ ^ (3 + 3 * δ)) * T_aux ^ (12 * δ)) :=
                        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.rpow_nonneg hT_pos.le _) h1) (mul_nonneg hC100_nn hM_nn)
                    _ = _ := by ring
          · rw [ite_eq_right hε1, mul_zero]
            refine (Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun a _ => ?_).le
            have hap : (a.1, p.1) ∈ AP := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩
            have : NeZero ((if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀) * (if isB1 then 1 else p.1)) := hnz (a.1, p.1) hap
            have h0 : ∀ j, ∫ i, r7SpectralIntegral X φ ((P_res (a.1, p.1) hap).K i) *
                (conj (packet (P_res (a.1, p.1) hap).B {if isB1 then p.1 * h₁ else h₁} (fun _ => 1) 0 i) *
                  packet (P_res (a.1, p.1) hap).B' (Finset.Icc 1 N) cR 0 i) ∂(P_res (a.1, p.1) hap).μ_hol j = 0 := fun j =>
              scs_hol_channel_ne_one_eq_zero (P_res (a.1, p.1) hap) hε1 j
            simp only [h0, norm_zero, tsum_zero, mul_zero]
        -- Branch Channel 2: Regular
        have hR_b : (∑ p ∈ P_set.attach,
              ∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
                let hap : (a.1, p.1) ∈ AP := Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩
                let r_ap := if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀
                let s_ap := if isB1 then 1 else p.1
                let h_ap := if isB1 then p.1 * h₁ else h₁
                haveI : NeZero (r_ap * s_ap) := hnz (a.1, p.1) hap
                let Pa := P_res (a.1, p.1) hap
                let _ := Pa.mΩ
                ‖if isB1 then W_b1 a.1 p.1 else W_b2 a.1 p.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
                  (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) ≤
            (4000 * C_r * A_res * Real.sqrt C_cs * C_log * C_p ^ 2) * Pre *
              (Real.sqrt P_need * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M))) := by
          have hper : ∀ p : {p // p ∈ P_set},
              (∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
                let hap : (a.1, p.1) ∈ AP := Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩
                let r_ap := if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀
                let s_ap := if isB1 then 1 else p.1
                let h_ap := if isB1 then p.1 * h₁ else h₁
                haveI : NeZero (r_ap * s_ap) := hnz (a.1, p.1) hap
                let Pa := P_res (a.1, p.1) hap
                let _ := Pa.mΩ
                ‖if isB1 then W_b1 a.1 p.1 else W_b2 a.1 p.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
                  (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) ≤
              C_r * M_w1 * M_φ * A_res * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) *
                (64 * C_p * T_aux ^ (3 * δ)) * (C_log * T_aux ^ (δ / 2)) *
                (Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))) *
                (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M))) * 3 := fun p => by
            let m' := if isB1 then p.1 * m₀ else m₀
            let s' := if isB1 then 1 else p.1
            let h' := if isB1 then p.1 * h₁ else h₁
            have hm' : 0 < m' := by cases isB1 <;> simp only [m', Bool.false_eq_true, ↓reduceIte] <;> [exact hm₀; exact Nat.mul_pos (hP_pos p.1 p.2) hm₀]
            have hs' : 0 < s' := by cases isB1 <;> simp only [s', Bool.false_eq_true, ↓reduceIte] <;> [exact hP_pos p.1 p.2; exact one_pos]
            have hh' : 0 < h' := by cases isB1 <;> simp only [h', Bool.false_eq_true, ↓reduceIte] <;> [exact hh₁; exact Nat.mul_pos (hP_pos p.1 p.2) hh₁]
            have hrp : (∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
                  let hap : (a.1, p.1) ∈ AP := Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩
                  let r_ap := if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀
                  let s_ap := if isB1 then 1 else p.1
                  let h_ap := if isB1 then p.1 * h₁ else h₁
                  haveI : NeZero (r_ap * s_ap) := hnz (a.1, p.1) hap
                  let Pa := P_res (a.1, p.1) hap
                  let _ := Pa.mΩ
                  ‖if isB1 then W_b1 a.1 p.1 else W_b2 a.1 p.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
                    (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) ≤
                C_r * M_w1 * M_φ * A_res * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) *
                  ((N : ℝ) * ((2 * A_lo * m' * s' : ℕ) : ℝ)) ^ (δ / 2) *
                  Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
                  Real.sqrt (((A_set.filter (fun a => (a * m₀).Coprime p.1)).card : ℝ) + (h' : ℝ) ^ (1 / 2 + δ)) *
                  Real.sqrt (((A_set.filter (fun a => (a * m₀).Coprime p.1)).card : ℝ) * coeffSq (Finset.Icc 1 N) cR) *
                  (1 + Real.sqrt ((N : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ))) := by
              cases isB1
              · exact hreg hε hm₀ (hP_pos p.1 p.2) hh₁ hN_ge1 hAlo hX hX1 hMw1_nn hMφ hBφ hAres_pos.le
                  (fun a ha => hA_rng a (Finset.mem_filter.mp ha).1)
                  (fun a ha => hW_bd_both false a (Finset.mem_filter.mp ha).1 p.1 p.2) hφ hsupp hφ_bd
                  (fun a ha => P_res (a, p.1) (Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).1, p.2⟩, (Finset.mem_filter.mp ha).2⟩))
              · exact hreg hε (Nat.mul_pos (hP_pos p.1 p.2) hm₀) one_pos (Nat.mul_pos (hP_pos p.1 p.2) hh₁)
                  hN_ge1 hAlo hX hX1 hMw1_nn hMφ hBφ hAres_pos.le
                  (fun a ha => hA_rng a (Finset.mem_filter.mp ha).1)
                  (fun a ha => hW_bd_both true a (Finset.mem_filter.mp ha).1 p.1 p.2) hφ hsupp hφ_bd
                  (fun a ha => P_res (a, p.1) (Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).1, p.2⟩, (Finset.mem_filter.mp ha).2⟩))
            refine hrp.trans ?_
            have hcard_le : ((A_set.filter (fun a => (a * m₀).Coprime p.1)).card : ℝ) ≤ A_c := by
              dsimp only [A_c]; exact_mod_cast Finset.card_filter_le A_set _
            have hmod_eq : ((A_lo * m' * s' : ℕ) : ℝ) = Q₀ * (p.1 : ℝ) := by
              cases isB1 <;> simp only [m', s', Q₀, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
            have hmod_ge : Q_lev ≤ ((A_lo * m' * s' : ℕ) : ℝ) := by
              rw [hmod_eq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hP_rng p.1 p.2).1) hQ0_pos.le
            have hmod_hi : ((2 * A_lo * m' * s' : ℕ) : ℝ) ≤ 4 * Q_lev := by
              have hcast : ((2 * A_lo * m' * s' : ℕ) : ℝ) = 2 * Q₀ * (p.1 : ℝ) := by
                cases isB1 <;> simp only [m', s', Q₀, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
              rw [hcast]
              have hp_le : (p.1 : ℝ) ≤ 2 * (P₀ : ℝ) := by exact_mod_cast (hP_rng p.1 p.2).2
              dsimp only [Q_lev]; nlinarith only [hQ0_pos, hp_le]
            have hN_mul : ((N : ℝ) * ((2 * A_lo * m' * s' : ℕ) : ℝ)) ^ (δ / 2) ≤ 64 * C_p * T_aux ^ (3 * δ) := by
              have h1 : (N : ℝ) * ((2 * A_lo * m' * s' : ℕ) : ℝ) ≤ 64 * C_p * T_aux ^ 5 := by
                calc (N : ℝ) * ((2 * A_lo * m' * s' : ℕ) : ℝ) ≤ (4 * F * M) * (4 * Q_lev) :=
                      mul_le_mul hN_le hmod_hi (Nat.cast_nonneg _) (by positivity)
                  _ = (4 * (F * M)) * (4 * Q_lev) := by ring
                  _ ≤ (4 * T_aux) * (4 * (4 * C_p * T_aux ^ 4)) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hFM_T (by norm_num))
                        (mul_le_mul_of_nonneg_left hQlev_T4 (by norm_num)) (by positivity) (by positivity)
                  _ = 64 * C_p * T_aux ^ 5 := by ring
              calc _ ≤ (64 * C_p * T_aux ^ 5) ^ (δ / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
                _ = (64 * C_p) ^ (δ / 2) * (T_aux ^ (5 : ℕ)) ^ (δ / 2) := Real.mul_rpow (by positivity) (by positivity)
                _ ≤ (64 * C_p) * T_aux ^ (3 * δ) := by
                    rw [← Real.rpow_natCast T_aux 5, ← Real.rpow_mul hT_pos.le]
                    exact mul_le_mul
                      ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hCp1]) (by linarith only [hδ10] : δ / 2 ≤ 1)).trans_eq (Real.rpow_one _))
                      (hT_mono (by positivity) (by push_cast; linarith only [hδ])) (by positivity) (by positivity)
            have hh'_le : (h' : ℝ) ≤ 2 * (P₀ : ℝ) * (h₁ : ℝ) := by
              cases isB1 <;> simp only [h', Bool.false_eq_true, ↓reduceIte]
              · have : (1 : ℝ) ≤ 2 * (P₀ : ℝ) := by linarith
                nlinarith only [this, show (0 : ℝ) ≤ (h₁ : ℝ) by positivity]
              · push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hP_rng p.1 p.2).2) (Nat.cast_nonneg _)
            have hsqL : Real.sqrt (((A_set.filter (fun a => (a * m₀).Coprime p.1)).card : ℝ) + (h' : ℝ) ^ (1 / 2 + δ)) ≤
                Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) := by
              have h1 : (h' : ℝ) ^ (1 / 2 + δ) ≤ (2 * C_p * T_aux ^ δ) * (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ) := by
                calc (h' : ℝ) ^ (1 / 2 + δ) ≤ (2 * (P₀ : ℝ) * (h₁ : ℝ)) ^ (1 / 2 + δ) :=
                      Real.rpow_le_rpow (Nat.cast_nonneg _) hh'_le (by positivity)
                  _ = (2 * (P₀ : ℝ)) ^ (1 / 2 + δ) * (h₁ : ℝ) ^ (1 / 2 + δ) := Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
                  _ ≤ (2 * C_p * T_aux ^ δ * P_need ^ (1 / 2 + δ)) * (h₁ : ℝ) ^ (1 / 2 + δ) :=
                      mul_le_mul_of_nonneg_right h2P0_pow (by positivity)
                  _ = (2 * C_p * T_aux ^ δ) * (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ) := by
                      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]; ring
              have hge1 : 1 ≤ 2 * C_p * T_aux ^ δ := by
                have hTd1 : 1 ≤ T_aux ^ δ := Real.one_le_rpow (by linarith only [hT_ge16]) hδ.le
                nlinarith only [hCp1, hTd1]
              calc Real.sqrt (((A_set.filter (fun a => (a * m₀).Coprime p.1)).card : ℝ) + (h' : ℝ) ^ (1 / 2 + δ))
                  ≤ Real.sqrt ((2 * C_p * T_aux ^ δ) * (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))) :=
                    Real.sqrt_le_sqrt (by nlinarith only [hcard_le, h1, hge1, (Nat.cast_nonneg (α := ℝ) A_set.card : 0 ≤ A_c)])
                _ = Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) := by
                    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
                      Real.sqrt_eq_rpow (T_aux ^ δ), ← Real.rpow_mul hT_pos.le, show δ * (1 / 2 : ℝ) = δ / 2 by ring]
            have hsqA : Real.sqrt (((A_set.filter (fun a => (a * m₀).Coprime p.1)).card : ℝ) * coeffSq (Finset.Icc 1 N) cR) ≤
                Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M)) := by
              calc _ ≤ Real.sqrt (A_c * coeffSq (Finset.Icc 1 N) cR) :=
                    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                _ = Real.sqrt A_c * Real.sqrt (coeffSq (Finset.Icc 1 N) cR) := Real.sqrt_mul (Nat.cast_nonneg _) _
                _ ≤ Real.sqrt A_c * (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (F * M)) :=
                    mul_le_mul_of_nonneg_left hcs_sq (Real.sqrt_nonneg _)
                _ = Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M)) := by
                    rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
            have h1N : 1 + Real.sqrt ((N : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ)) ≤ 3 := by
              have h1 : (N : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ) ≤ 4 := by
                calc _ ≤ (4 * F * M) / Q_lev := div_le_div₀ (by positivity) hN_le hQlev_pos hmod_ge
                  _ ≤ 4 := (div_le_iff₀ hQlev_pos).mpr (by linarith only [hFM_Q])
              have h2 : Real.sqrt ((N : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ)) ≤ 2 := by
                calc _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h1
                  _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              linarith
            have hClog_nn : 0 ≤ C_log := Real.sqrt_nonneg _
            have hT2_nn : 0 ≤ T_aux ^ (δ / 2) := Real.rpow_nonneg hT_pos.le _
            have hT3_nn : 0 ≤ T_aux ^ (3 * δ) := Real.rpow_nonneg hT_pos.le _
            have hbase_nn : 0 ≤ C_r * M_w1 * M_φ * A_res * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCr_pos.le hMw1_nn) hMφ) hAres_pos.le) (by linarith only [hlogX_ge1])) (by linarith only [hBφ_pow_ge1])
            have hb1 : C_r * M_w1 * M_φ * A_res * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) *
                  ((N : ℝ) * ((2 * A_lo * m' * s' : ℕ) : ℝ)) ^ (δ / 2) ≤
                C_r * M_w1 * M_φ * A_res * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) * (64 * C_p * T_aux ^ (3 * δ)) :=
              mul_le_mul_of_nonneg_left hN_mul hbase_nn
            have hb1_nn : 0 ≤ C_r * M_w1 * M_φ * A_res * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) * (64 * C_p * T_aux ^ (3 * δ)) :=
              mul_nonneg hbase_nn (mul_nonneg (mul_nonneg (by norm_num) hCp_pos.le) hT3_nn)
            have hb2 := mul_le_mul hb1 hlogN_sq (Real.sqrt_nonneg _) hb1_nn
            have hb2_nn := mul_nonneg hb1_nn (mul_nonneg hClog_nn hT2_nn)
            have hb3 := mul_le_mul hb2 hsqL (Real.sqrt_nonneg _) hb2_nn
            have hb3_nn := mul_nonneg hb2_nn (mul_nonneg (mul_nonneg (Real.sqrt_nonneg (2 * C_p)) hT2_nn) (Real.sqrt_nonneg (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))))
            have hb4 := mul_le_mul hb3 hsqA (Real.sqrt_nonneg _) hb3_nn
            have hb4_nn := mul_nonneg hb3_nn (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg C_cs) hT2_nn) hKΦ) hKW) (Real.sqrt_nonneg (A_c * (F * M))))
            exact mul_le_mul hb4 h1N (add_nonneg zero_le_one (Real.sqrt_nonneg _)) hb4_nn
          refine (Finset.sum_le_sum fun p _ => hper p).trans ?_
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
          have hT5 : T_aux ^ (δ / 2) * T_aux ^ (3 * δ) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2) ≤ T_aux ^ (12 * δ) := by
            rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
            exact hT_mono (by positivity) (by linarith)
          have hconst_le : 2 * Real.sqrt 2 * Real.sqrt C_p * (64 * C_p) * Real.sqrt (2 * C_p) * 3 ≤ 4000 * C_p ^ 2 := by
            have hsq : Real.sqrt 2 * Real.sqrt (2 * C_p) * Real.sqrt C_p = 2 * C_p := by
              rw [Real.sqrt_mul (by norm_num), show Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt C_p) * Real.sqrt C_p =
                (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt C_p * Real.sqrt C_p) by ring,
                Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt hCp_pos.le]
            calc 2 * Real.sqrt 2 * Real.sqrt C_p * (64 * C_p) * Real.sqrt (2 * C_p) * 3
                = 384 * C_p * (Real.sqrt 2 * Real.sqrt (2 * C_p) * Real.sqrt C_p) := by ring
              _ = 768 * C_p ^ 2 := by rw [hsq]; ring
              _ ≤ 4000 * C_p ^ 2 := by nlinarith only [hCp1]
          have hClog_nn : 0 ≤ C_log := Real.sqrt_nonneg _
          have hT2_nn : 0 ≤ T_aux ^ (δ / 2) := Real.rpow_nonneg hT_pos.le _
          have hT3_nn : 0 ≤ T_aux ^ (3 * δ) := Real.rpow_nonneg hT_pos.le _
          have hright_nn : 0 ≤ C_r * M_φ * A_res * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) *
              (64 * C_p * T_aux ^ (3 * δ)) * (C_log * T_aux ^ (δ / 2)) *
              (Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))) *
              (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M))) * 3 :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
              hCr_pos.le hMφ) hAres_pos.le) (by linarith only [hlogX_ge1])) (by linarith only [hBφ_pow_ge1]))
              (mul_nonneg (mul_nonneg (by norm_num) hCp_pos.le) hT3_nn))
              (mul_nonneg hClog_nn hT2_nn))
              (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hT2_nn) (Real.sqrt_nonneg _)))
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hT2_nn) hKΦ) hKW) (Real.sqrt_nonneg _)))
              (by norm_num)
          have hrew : (P_set.card : ℝ) * (C_r * M_w1 * M_φ * A_res * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) *
                (64 * C_p * T_aux ^ (3 * δ)) * (C_log * T_aux ^ (δ / 2)) *
                (Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))) *
                (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M))) * 3) =
              ((P_set.card : ℝ) * M_w1) * (C_r * M_φ * A_res * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) *
                (64 * C_p * T_aux ^ (3 * δ)) * (C_log * T_aux ^ (δ / 2)) *
                (Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))) *
                (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M))) * 3) := by ring
          rw [hrew]
          calc _ ≤ (2 * Real.sqrt 2 * Real.sqrt C_p * T_aux ^ (δ / 2) * Real.sqrt P_need * M_wa) * _ :=
                mul_le_mul_of_nonneg_right hcard_Mw1 hright_nn
            _ = (2 * Real.sqrt 2 * Real.sqrt C_p * (64 * C_p) * Real.sqrt (2 * C_p) * 3) *
                  (C_r * A_res * Real.sqrt C_cs * C_log) *
                  (M_wa * M_φ * KΦ * KW * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ)) *
                  (T_aux ^ (δ / 2) * T_aux ^ (3 * δ) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) *
                  (Real.sqrt P_need * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M))) := by ring
            _ ≤ (4000 * C_p ^ 2) * (C_r * A_res * Real.sqrt C_cs * C_log) *
                  (M_wa * M_φ * KΦ * KW * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ)) * T_aux ^ (12 * δ) *
                  (Real.sqrt P_need * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M))) := by
                have hfac1 : 0 ≤ C_r * A_res * Real.sqrt C_cs * C_log :=
                  mul_nonneg (mul_nonneg (mul_nonneg hCr_pos.le hAres_pos.le) (Real.sqrt_nonneg _)) hClog_nn
                have hfac2 : 0 ≤ M_wa * M_φ * KΦ * KW * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) :=
                  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hMwa hMφ) hKΦ) hKW) (by linarith only [hlogX_ge1])) (by linarith only [hBφ_pow_ge1])
                have hfac3 : 0 ≤ T_aux ^ (δ / 2) * T_aux ^ (3 * δ) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2) :=
                  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hT2_nn hT3_nn) hT2_nn) hT2_nn) hT2_nn
                have htail : 0 ≤ Real.sqrt P_need * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) :=
                  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le hfac1) hfac2) hT5 hfac3
                    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C_p)) hfac1) hfac2)) htail
            _ = _ := by dsimp only [Pre]; ring
        -- Branch Channel 3: Exceptional (Watt 2D!)
        have hE_b : ‖∑ ap ∈ AP.attach,
              let r_ap := if isB1 then ap.1.1 * (ap.1.2 * m₀) else ap.1.1 * m₀
              let s_ap := if isB1 then 1 else ap.1.2
              let h_ap := if isB1 then ap.1.2 * h₁ else h₁
              haveI : NeZero (r_ap * s_ap) := hnz ap.1 ap.2
              let Pa := P_res ap.1 ap.2
              let _ := Pa.mΩ
              (if isB1 then W_b1 ap.1.1 ap.1.2 else W_b2 ap.1.1 ap.1.2) *
                ∫ i, r7SpectralIntegral X φ (Pa.K i) *
                  (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_exc 0‖ ≤
            (5000 * C_w2 * A_res * C_p ^ 3) * Pre *
              (Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (Q_w * F * M)) := by
          set K_fac : ℝ := 256 * M_φ * A_res * (1 + |Real.log X|)
          have hw := hexc_w2 (M_w := M_w1) (K_fac := K_fac) (W_ap := fun a p => if isB1 then W_b1 a p else W_b2 a p) isB1
            hε hm₀ hh₁ hAlo hP₀_ge2 hX hMw1_nn (by dsimp only [K_fac]; positivity) hF hM hKΦ hKW
            hA_rng hP_rng (fun a ha p hp => hW_bd_both isB1 a ha p hp)
            h4F hFM_Q hcube hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd hφ hsupp P_res
            (fun ap hap => by
              have := hnz ap hap
              exact scs_exc_kernel_triv_le (P_res ap hap) hX hX1 hMφ hAres_pos.le hφ_0)
          set Y_R : ℝ := min Y_tot (Q_lev / F)
          set Y_L : ℝ := Y_tot / Y_R
          set h_eff : ℝ := if isB1 then 2 * (P₀ : ℝ) * (h₁ : ℝ) else (h₁ : ℝ)
          have hYL_le : Y_L ≤ Y_L_w := scs_div_min_le_max (le_max_left _ _) (by dsimp only [Q_w]; positivity) hQw_le (by linarith)
          have hheff_le : h_eff ≤ 2 * (P₀ : ℝ) * (h₁ : ℝ) := by
            cases isB1 <;> simp only [h_eff, Bool.false_eq_true, ↓reduceIte]
            · have : (1 : ℝ) ≤ 2 * (P₀ : ℝ) := by linarith
              nlinarith only [this, show (0 : ℝ) ≤ (h₁ : ℝ) by positivity]
            · exact le_rfl
          have hMw1_sqP : M_w1 * Real.sqrt (P_set.card : ℝ) ≤ 2 * Real.sqrt 2 * C_p * T_aux ^ δ * M_wa := by
            have heq : M_w1 * Real.sqrt (P_set.card : ℝ) =
                2 * Real.sqrt 2 * (Real.sqrt (P₀ : ℝ) / Real.sqrt (P_set.card : ℝ)) * M_wa := by
              dsimp only [M_w1]
              have hsq : Real.sqrt (P_set.card : ℝ) * Real.sqrt (P_set.card : ℝ) = (P_set.card : ℝ) :=
                Real.mul_self_sqrt hPcard_pos.le
              have hsq_ne : Real.sqrt (P_set.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hPcard_pos).ne'
              have hdiv : (Real.sqrt (P₀ : ℝ) / (P_set.card : ℝ)) * Real.sqrt (P_set.card : ℝ) =
                  Real.sqrt (P₀ : ℝ) / Real.sqrt (P_set.card : ℝ) := by
                calc (Real.sqrt (P₀ : ℝ) / (P_set.card : ℝ)) * Real.sqrt (P_set.card : ℝ)
                    = Real.sqrt (P₀ : ℝ) / (Real.sqrt (P_set.card : ℝ) * Real.sqrt (P_set.card : ℝ)) *
                        Real.sqrt (P_set.card : ℝ) := by rw [hsq]
                  _ = Real.sqrt (P₀ : ℝ) / Real.sqrt (P_set.card : ℝ) := by rw [← div_div, div_mul_cancel₀ _ hsq_ne]
              calc 2 * Real.sqrt 2 * (Real.sqrt (P₀ : ℝ) / (P_set.card : ℝ)) * M_wa * Real.sqrt (P_set.card : ℝ)
                  = 2 * Real.sqrt 2 * ((Real.sqrt (P₀ : ℝ) / (P_set.card : ℝ)) * Real.sqrt (P_set.card : ℝ)) * M_wa := by ring
                _ = 2 * Real.sqrt 2 * (Real.sqrt (P₀ : ℝ) / Real.sqrt (P_set.card : ℝ)) * M_wa := by rw [hdiv]
            rw [heq]
            calc _ ≤ 2 * Real.sqrt 2 * (C_p * T_aux ^ δ) * M_wa := by gcongr
              _ = _ := by ring
          have hsqL : Real.sqrt (A_c + (Y_L * h_eff) ^ (1 / 2 + δ)) ≤
              Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) := by
            have h1 : (Y_L * h_eff) ^ (1 / 2 + δ) ≤ (2 * C_p * T_aux ^ δ) * (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ) := by
              calc (Y_L * h_eff) ^ (1 / 2 + δ)
                  ≤ (Y_L_w * (2 * (P₀ : ℝ) * (h₁ : ℝ))) ^ (1 / 2 + δ) :=
                    Real.rpow_le_rpow (by dsimp only [Y_L, Y_R, h_eff]; positivity)
                      (mul_le_mul hYL_le hheff_le (by dsimp only [h_eff]; positivity) (by dsimp only [Y_L_w]; positivity)) (by positivity)
                _ = (2 * (P₀ : ℝ)) ^ (1 / 2 + δ) * (Y_L_w * (h₁ : ℝ)) ^ (1 / 2 + δ) := by
                    have hYLw_nn : 0 ≤ Y_L_w := le_trans zero_le_one (le_max_left _ _)
                    rw [show Y_L_w * (2 * (P₀ : ℝ) * (h₁ : ℝ)) = (2 * (P₀ : ℝ)) * (Y_L_w * (h₁ : ℝ)) by ring,
                      Real.mul_rpow (by positivity) (mul_nonneg hYLw_nn (Nat.cast_nonneg _))]
                _ ≤ (2 * C_p * T_aux ^ δ * P_need ^ (1 / 2 + δ)) * (Y_L_w * (h₁ : ℝ)) ^ (1 / 2 + δ) :=
                    mul_le_mul_of_nonneg_right h2P0_pow (by positivity)
                _ = (2 * C_p * T_aux ^ δ) * (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ) := by
                    have hP_nn : 0 ≤ P_need := le_trans zero_le_one (le_max_left _ _)
                    have hYLw_nn : 0 ≤ Y_L_w := le_trans zero_le_one (le_max_left _ _)
                    have h1' : (P_need * (Y_L_w * (h₁ : ℝ))) ^ (1 / 2 + δ) =
                        P_need ^ (1 / 2 + δ) * (Y_L_w * (h₁ : ℝ)) ^ (1 / 2 + δ) :=
                      Real.mul_rpow hP_nn (mul_nonneg hYLw_nn (Nat.cast_nonneg _))
                    rw [show Y_L_w * P_need * (h₁ : ℝ) = P_need * (Y_L_w * (h₁ : ℝ)) by ring, h1']; ring
            have hge1 : 1 ≤ 2 * C_p * T_aux ^ δ := by
              have hTd1 : 1 ≤ T_aux ^ δ := Real.one_le_rpow (by linarith only [hT_ge16]) hδ.le
              nlinarith only [hCp1, hTd1]
            calc Real.sqrt (A_c + (Y_L * h_eff) ^ (1 / 2 + δ))
                ≤ Real.sqrt ((2 * C_p * T_aux ^ δ) * (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))) :=
                  Real.sqrt_le_sqrt (by nlinarith only [h1, hge1, (Nat.cast_nonneg (α := ℝ) A_set.card : 0 ≤ A_c)])
              _ = Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) := by
                  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
                    Real.sqrt_eq_rpow (T_aux ^ δ), ← Real.rpow_mul hT_pos.le, show δ * (1 / 2 : ℝ) = δ / 2 by ring]
          have hsqQ : Real.sqrt (Q_lev * F * M) ≤ Real.sqrt C_p * T_aux ^ (δ / 2) * Real.sqrt (Q_w * F * M) := by
            calc Real.sqrt (Q_lev * F * M) ≤ Real.sqrt ((C_p * T_aux ^ δ) * (Q_w * F * M)) :=
                  Real.sqrt_le_sqrt (by
                    calc Q_lev * F * M ≤ (C_p * Q_w * T_aux ^ δ) * F * M := by gcongr
                      _ = (C_p * T_aux ^ δ) * (Q_w * F * M) := by ring)
              _ = Real.sqrt C_p * T_aux ^ (δ / 2) * Real.sqrt (Q_w * F * M) := by
                  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCp_pos.le,
                    Real.sqrt_eq_rpow (T_aux ^ δ), ← Real.rpow_mul hT_pos.le, show δ * (1 / 2 : ℝ) = δ / 2 by ring]
          have hT10 : T_aux ^ δ * T_aux ^ (8 * δ) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2) ≤ T_aux ^ (12 * δ) := by
            rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
            exact hT_mono (by positivity) (by linarith)
          refine hw.trans ?_
          rw [Real.sqrt_mul (Nat.cast_nonneg _)]
          have hrew1 : C_w2 * M_w1 * K_fac * KΦ * KW * Q_lev ^ (2 * δ) *
                (Real.sqrt (P_set.card : ℝ) * Real.sqrt (A_c + (Y_L * h_eff) ^ (1 / 2 + δ))) * Real.sqrt (Q_lev * F * M) =
              C_w2 * (M_w1 * Real.sqrt (P_set.card : ℝ)) * K_fac * KΦ * KW * Q_lev ^ (2 * δ) *
                Real.sqrt (A_c + (Y_L * h_eff) ^ (1 / 2 + δ)) * Real.sqrt (Q_lev * F * M) := by ring
          rw [hrew1]
          have hstep : C_w2 * (M_w1 * Real.sqrt (P_set.card : ℝ)) * K_fac * KΦ * KW * Q_lev ^ (2 * δ) *
                Real.sqrt (A_c + (Y_L * h_eff) ^ (1 / 2 + δ)) * Real.sqrt (Q_lev * F * M) ≤
              C_w2 * (2 * Real.sqrt 2 * C_p * T_aux ^ δ * M_wa) * K_fac * KΦ * KW * (4 * C_p * T_aux ^ (8 * δ)) *
                (Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))) *
                (Real.sqrt C_p * T_aux ^ (δ / 2) * Real.sqrt (Q_w * F * M)) := by
            have hK_nn : 0 ≤ K_fac := by dsimp only [K_fac]; positivity
            have hTd_nn : 0 ≤ T_aux ^ δ := Real.rpow_nonneg hT_pos.le _
            have hT8_nn : 0 ≤ T_aux ^ (8 * δ) := Real.rpow_nonneg hT_pos.le _
            have hT2_nn : 0 ≤ T_aux ^ (δ / 2) := Real.rpow_nonneg hT_pos.le _
            have ha1 : C_w2 * (M_w1 * Real.sqrt (P_set.card : ℝ)) * K_fac * KΦ * KW ≤
                C_w2 * (2 * Real.sqrt 2 * C_p * T_aux ^ δ * M_wa) * K_fac * KΦ * KW :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hMw1_sqP hCw2_pos.le) hK_nn) hKΦ) hKW
            have ha1_nn : 0 ≤ C_w2 * (2 * Real.sqrt 2 * C_p * T_aux ^ δ * M_wa) * K_fac * KΦ * KW :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCw2_pos.le
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hCp_pos.le) hTd_nn) hMwa))
                hK_nn) hKΦ) hKW
            have ha2 := mul_le_mul ha1 hQlev_2d (Real.rpow_nonneg hQlev_pos.le _) ha1_nn
            have ha2_nn := mul_nonneg ha1_nn (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) hCp_pos.le) hT8_nn)
            have ha3 := mul_le_mul ha2 hsqL (Real.sqrt_nonneg _) ha2_nn
            have ha3_nn := mul_nonneg ha2_nn (mul_nonneg (mul_nonneg (Real.sqrt_nonneg (2 * C_p)) hT2_nn) (Real.sqrt_nonneg (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))))
            exact mul_le_mul ha3 hsqQ (Real.sqrt_nonneg _) ha3_nn
          refine hstep.trans ?_
          have hsqCp : Real.sqrt 2 * Real.sqrt (2 * C_p) * Real.sqrt C_p = 2 * C_p := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt C_p) * Real.sqrt C_p =
                (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt C_p * Real.sqrt C_p) by ring,
              Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt hCp_pos.le]
          have hrew2 : C_w2 * (2 * Real.sqrt 2 * C_p * T_aux ^ δ * M_wa) * K_fac * KΦ * KW * (4 * C_p * T_aux ^ (8 * δ)) *
                (Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))) *
                (Real.sqrt C_p * T_aux ^ (δ / 2) * Real.sqrt (Q_w * F * M)) =
              (2048 * C_w2 * A_res * C_p ^ 2 * (Real.sqrt 2 * Real.sqrt (2 * C_p) * Real.sqrt C_p)) *
                (M_wa * M_φ * KΦ * KW * (1 + |Real.log X|)) *
                (T_aux ^ δ * T_aux ^ (8 * δ) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) *
                (Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (Q_w * F * M)) := by
            dsimp only [K_fac]; ring
          rw [hrew2, hsqCp]
          have hmul : (2048 * C_w2 * A_res * C_p ^ 2 * (2 * C_p)) *
                (M_wa * M_φ * KΦ * KW * (1 + |Real.log X|)) *
                (T_aux ^ δ * T_aux ^ (8 * δ) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) ≤
              (5000 * C_w2 * A_res * C_p ^ 3) * Pre := by
            dsimp only [Pre]
            have hC5000_nn : 0 ≤ 5000 * C_w2 * A_res * C_p ^ 3 := by positivity
            have h4096 : 2048 * C_w2 * A_res * C_p ^ 2 * (2 * C_p) ≤ 5000 * C_w2 * A_res * C_p ^ 3 := by
              have h1 : 2048 * C_w2 * A_res * C_p ^ 2 * (2 * C_p) = 4096 * (C_w2 * A_res * C_p ^ 3) := by ring
              have h2 : 5000 * C_w2 * A_res * C_p ^ 3 = 5000 * (C_w2 * A_res * C_p ^ 3) := by ring
              have hpos : 0 ≤ C_w2 * A_res * C_p ^ 3 := by positivity
              linarith only [h1, h2, hpos]
            have hM_nn : 0 ≤ M_wa * M_φ * KΦ * KW * (1 + |Real.log X|) :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hMwa hMφ) hKΦ) hKW) (by linarith only [hlogX_ge1])
            have hTprod_nn : 0 ≤ T_aux ^ δ * T_aux ^ (8 * δ) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2) :=
              mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hT_pos.le _) (Real.rpow_nonneg hT_pos.le _))
                (Real.rpow_nonneg hT_pos.le _)) (Real.rpow_nonneg hT_pos.le _)
            calc _ ≤ (5000 * C_w2 * A_res * C_p ^ 3) * (M_wa * M_φ * KΦ * KW * (1 + |Real.log X|)) * T_aux ^ (12 * δ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right h4096 hM_nn) hT10 hTprod_nn (mul_nonneg hC5000_nn hM_nn)
              _ ≤ (5000 * C_w2 * A_res * C_p ^ 3) * (M_wa * M_φ * KΦ * KW * (1 + |Real.log X|)) *
                    (B_φ ^ (3 + 3 * δ) * T_aux ^ (12 * δ)) :=
                  mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.rpow_nonneg hT_pos.le _) hBφ_pow_ge1)
                    (mul_nonneg hC5000_nn hM_nn)
              _ = _ := by ring
          exact mul_le_mul_of_nonneg_right hmul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        -- Combine Branch Hol + Reg + Exc into `(C_base / 2) * Pre * B_pa`!
        have hClog_nn' : 0 ≤ C_log := Real.sqrt_nonneg _
        have hCsum_nn : 0 ≤ C_h + C_r + C_np + C_w2 := by linarith only [hCh_pos, hCr_pos, hCnp_pos, hCw2_pos]
        have hcs1_nn : 0 ≤ Real.sqrt C_cs + 1 := add_nonneg (Real.sqrt_nonneg _) zero_le_one
        have hcl1_nn : 0 ≤ C_log + 1 := add_nonneg hClog_nn' zero_le_one
        have hcHb : 100 * C_h * Real.sqrt C_cs * C_log * Real.sqrt C_p ≤ C_base / 2 := by
          dsimp only [C_base]
          have h1 : 100 * C_h ≤ (10 ^ 5 / 2) * (C_h + C_r + C_np + C_w2) := by
            linarith only [hCh_pos, hCr_pos, hCnp_pos, hCw2_pos]
          have h2 : Real.sqrt C_cs ≤ Real.sqrt C_cs + 1 := le_add_of_nonneg_right zero_le_one
          have h3 : C_log ≤ C_log + 1 := le_add_of_nonneg_right zero_le_one
          have h4 : Real.sqrt C_p ≤ C_p ^ 3 := by
            have hsq : Real.sqrt C_p ≤ C_p := by
              calc Real.sqrt C_p ≤ Real.sqrt (C_p ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hCp1])
                _ = C_p := Real.sqrt_sq hCp_pos.le
            exact hsq.trans (le_self_pow₀ hCp1 (by norm_num))
          have hm1 := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hCsum_nn)
          have hm2 := mul_le_mul hm1 h3 hClog_nn' (mul_nonneg (mul_nonneg (by norm_num) hCsum_nn) hcs1_nn)
          have hm3 := mul_le_mul hm2 h4 (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCsum_nn) hcs1_nn) hcl1_nn)
          calc 100 * C_h * Real.sqrt C_cs * C_log * Real.sqrt C_p
              ≤ (10 ^ 5 / 2) * (C_h + C_r + C_np + C_w2) * (Real.sqrt C_cs + 1) * (C_log + 1) * C_p ^ 3 := hm3
            _ ≤ ((10 ^ 5 / 2) * (C_h + C_r + C_np + C_w2) * (Real.sqrt C_cs + 1) * (C_log + 1) * C_p ^ 3) * A_res :=
                le_mul_of_one_le_right (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCsum_nn) hcs1_nn) hcl1_nn) (pow_nonneg hCp_pos.le 3)) hAres1
            _ = _ := by ring
        have hcRb : 4000 * C_r * A_res * Real.sqrt C_cs * C_log * C_p ^ 2 ≤ C_base / 2 := by
          dsimp only [C_base]
          have h1 : 4000 * C_r ≤ (10 ^ 5 / 2) * (C_h + C_r + C_np + C_w2) := by
            linarith only [hCh_pos, hCr_pos, hCnp_pos, hCw2_pos]
          have h2 : Real.sqrt C_cs ≤ Real.sqrt C_cs + 1 := le_add_of_nonneg_right zero_le_one
          have h3 : C_log ≤ C_log + 1 := le_add_of_nonneg_right zero_le_one
          have h4 : C_p ^ 2 ≤ C_p ^ 3 := by nlinarith only [hCp1]
          have hm0 := mul_le_mul_of_nonneg_right h1 hAres_pos.le
          have hm1 := mul_le_mul hm0 h2 (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hCsum_nn) hAres_pos.le)
          have hm2 := mul_le_mul hm1 h3 hClog_nn' (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCsum_nn) hAres_pos.le) hcs1_nn)
          have hm3 := mul_le_mul hm2 h4 (sq_nonneg C_p) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCsum_nn) hAres_pos.le) hcs1_nn) hcl1_nn)
          exact hm3.trans_eq (by ring)
        have hcEb : 5000 * C_w2 * A_res * C_p ^ 3 ≤ C_base / 2 := by
          dsimp only [C_base]
          have h1 : 5000 * C_w2 ≤ (10 ^ 5 / 2) * (C_h + C_r + C_np + C_w2) := by
            linarith only [hCh_pos, hCr_pos, hCnp_pos, hCw2_pos]
          have h2 : 1 ≤ (Real.sqrt C_cs + 1) * (C_log + 1) :=
            one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (le_add_of_nonneg_left hClog_nn')
          have hm0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hAres_pos.le) (pow_nonneg hCp_pos.le 3)
          calc 5000 * C_w2 * A_res * C_p ^ 3
              ≤ (10 ^ 5 / 2) * (C_h + C_r + C_np + C_w2) * A_res * C_p ^ 3 := hm0
            _ ≤ ((10 ^ 5 / 2) * (C_h + C_r + C_np + C_w2) * A_res * C_p ^ 3) * ((Real.sqrt C_cs + 1) * (C_log + 1)) :=
                le_mul_of_one_le_right (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCsum_nn) hAres_pos.le) (pow_nonneg hCp_pos.le 3)) h2
            _ = _ := by ring
        refine hsp.trans ?_
        have ht1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcHb hPre_nn)
          (show 0 ≤ (if ε = 1 then Real.sqrt P_need * X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (F * M) else 0) by
            split_ifs
            · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hX.le) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
            · exact le_rfl)
        have ht2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcRb hPre_nn)
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg P_need) (Real.sqrt_nonneg (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)))) (Real.sqrt_nonneg (A_c * (F * M))))
        have ht3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcEb hPre_nn)
          (mul_nonneg (Real.sqrt_nonneg (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))) (Real.sqrt_nonneg (Q_w * F * M)))
        calc _ ≤ (C_base / 2) * Pre * (if ε = 1 then Real.sqrt P_need * X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (F * M) else 0) +
                (C_base / 2) * Pre * (Real.sqrt P_need * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M))) +
                (C_base / 2) * Pre * (Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (Q_w * F * M)) :=
              by exact add_le_add (add_le_add (hH_b.trans ht1) (hR_b.trans ht2)) (hE_b.trans ht3)
          _ = (C_base / 2) * Pre * B_pa := by dsimp only [B_pa]; ring
      -- Combine Branch 1 + Branch 2 via `scs_canon_bilin_prime_split`!
      rw [scs_canon_bilin_prime_split hm₀ hh₁ hX hA_pos hP_prime hsupp (fun a ha => (hSa a ha).2)]
      refine (norm_add_le _ _).trans ?_
      have h1 := hbranch true
      have h2 := hbranch false
      simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
      linarith only [h1, h2]
  have hmin := le_min hle_min.1 hle_min.2
  rw [← mul_min_of_nonneg _ _ (mul_nonneg (by positivity) hPre_nn)] at hmin
  exact hmin.trans_eq (by dsimp only [Pre]; ring)

/-- **Public Master Low-Oscillation Bilinear Bound (`|ε| = 1`, arbitrary `1 ≤ F`, `1 ≤ M`)**:
takes `min(No-Prime-Avg, Prime-Avg+Watt)` automatically in terms of `F_min = min F M`, `M_max = max F M`! -/
theorem scs_canon_bilin_low_osc_le {δ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10) :
    let m : ℕ := Nat.ceil (3 / δ) + 2
    ∃ C_lo : ℝ, 0 < C_lo ∧
      ∀ {A_set : Finset ℕ} {m₀ h₁ A_lo : ℕ} {ε : ℤ} {X M_wa M_φ B_φ F M KΦ KW : ℝ}
        {Φ W φ : ℝ → ℂ} {W_a : ℕ → ℂ},
        |ε| = 1 → 0 < m₀ → 0 < h₁ → 1 ≤ A_lo →
        0 < X → X ≤ Real.exp (-8) → 0 ≤ M_wa → 0 ≤ M_φ → 1 ≤ B_φ →
        1 ≤ F → 1 ≤ M → 0 ≤ KΦ → 0 ≤ KW →
        (∀ a ∈ A_set, A_lo ≤ a ∧ a ≤ 2 * A_lo) →
        (∀ a ∈ A_set, ‖W_a a‖ ≤ M_wa) →
        ContDiff ℝ 4 Φ → (∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ KΦ * F ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) →
        ContDiff ℝ ∞ φ → Function.support φ ⊆ Set.Icc (-8 : ℝ) 8 →
        (∀ k ≤ 2 * m, ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv k φ u‖ ≤ M_φ * B_φ ^ k) →
        let Q₀ : ℝ := ((A_lo * m₀ : ℕ) : ℝ)
        let A_c : ℝ := (A_set.card : ℝ)
        let F_min : ℝ := min F M
        let M_max : ℝ := max F M
        let T_aux : ℝ := max 16 (Q₀ * F * M)
        let Y_tot : ℝ := max 1 ((4 * Real.pi / X) ^ 2)
        let P_need : ℝ := max 1 (max (4 * F_min / Q₀) (max (F * M / Q₀) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) / Q₀)))
        let Q_w : ℝ := Q₀ * P_need
        let Y_L_w : ℝ := max 1 (Y_tot * F_min / Q_w)
        let B_np : ℝ :=
          (if ε = 1 then X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (1 + F * M / Q₀) * Real.sqrt (F * M) else 0) +
          Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * (1 + Real.sqrt (F * M / Q₀)) +
          Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M))
        let B_pa : ℝ :=
          (if ε = 1 then Real.sqrt P_need * X * A_c * Real.sqrt (1 + (h₁ : ℝ) / Q₀) * Real.sqrt (F * M) else 0) +
          Real.sqrt P_need * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) +
          Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (Q_w * F * M)
        ‖scsCanonBilin A_set m₀ 1 h₁ ε X Φ W F M W_a φ‖ ≤
          C_lo * M_wa * M_φ * KΦ * KW * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) * T_aux ^ (12 * δ) *
            min B_np B_pa := by
  intro m
  obtain ⟨C_lo, hClo_pos, hord⟩ := scs_canon_bilin_low_osc_ordered hδ hδ10
  refine ⟨C_lo, hClo_pos, ?_⟩
  intro A_set m₀ h₁ A_lo ε X M_wa M_φ B_φ F M KΦ KW Φ W φ W_a
    hε hm₀ hh₁ hAlo hX hX8 hMwa hMφ hBφ hF hM hKΦ hKW hA_rng hWa
    hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd hφ hsupp hφ_bd
    Q₀ A_c F_min M_max T_aux Y_tot P_need Q_w Y_L_w B_np B_pa
  rcases le_total F M with hFM | hMF
  · have hmin : min F M = F := min_eq_left hFM
    have hmax : max F M = M := max_eq_right hFM
    have hbd := hord hε hm₀ hh₁ hAlo hX hX8 hMwa hMφ hBφ hF hFM hKΦ hKW hA_rng hWa
      hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd hφ hsupp hφ_bd
    dsimp only [Q₀, A_c, F_min, M_max, T_aux, Y_tot, P_need, Q_w, Y_L_w, B_np, B_pa]
    rw [hmin, hmax]
    exact hbd
  · have hmin : min F M = M := min_eq_right hMF
    have hmax : max F M = F := max_eq_left hMF
    rw [scsCanonBilin_symm hF hM hΦ_supp hW_supp]
    have hbd := hord hε hm₀ hh₁ hAlo hX hX8 hMwa hMφ hBφ hM hMF hKW hKΦ hA_rng hWa
      hW_sm hW_supp hW_bd hΦ_sm hΦ_supp hΦ_bd hφ hsupp hφ_bd
    refine hbd.trans_eq ?_
    dsimp only [Q₀, A_c, F_min, M_max, T_aux, Y_tot, P_need, Q_w, Y_L_w, B_np, B_pa]
    rw [hmin, hmax]
    have h1 : M * F = F * M := mul_comm M F
    have h2 : ((A_lo * m₀ : ℕ) : ℝ) * M * F = ((A_lo * m₀ : ℕ) : ℝ) * F * M := by ring
    have h3 : C_lo * M_wa * M_φ * KW * KΦ = C_lo * M_wa * M_φ * KΦ * KW := by ring
    have h4 : ∀ p : ℝ, ((A_lo * m₀ : ℕ) : ℝ) * p * M * F = ((A_lo * m₀ : ℕ) : ℝ) * p * F * M := fun p => by ring
    rw [h3, h2, h1, h4]

end Bfi47Scs
