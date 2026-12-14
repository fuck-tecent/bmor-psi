import Conjectures.Tfc.Tf034.Case2Defs
import Conjectures.Tfc.Tf022Part04

open MeasureTheory Set Filter TF022Prior
open scoped Topology

namespace Tf034Case2

private lemma bubbleScale_pos {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ)) :
    0 < bubbleScale N α := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hαN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hCgam_pos : 0 < Real.Gamma (((N : ℝ) - α) / 2) /
      ((2 : ℝ) ^ α * Real.Gamma (((N : ℝ) + α) / 2)) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith)))
  exact Real.rpow_pos_of_pos hCgam_pos _

private lemma bubbleV_weighted_dilate_tendsto {N : ℕ} {m a₀ : ℝ}
    (hm : 0 < m) (ha₀ : 0 < a₀) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 1)) :
    ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, ∀ x : Euc N,
      (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) *
        |(1 + ‖τ j • x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2) -
          (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2)| < e := by
  intro e he
  let C₀ : ℝ := max 1 (a₀ ^ (2 : ℕ))
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hratio_cont : Tendsto (fun t : ℝ => max (|t ^ (-m) - 1|) (|t ^ m - 1|)) (𝓝 1) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => |t ^ (-m) - 1|) (𝓝 1) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => |t ^ (-m) - 1|) 1 :=
        ((Real.continuousAt_rpow_const 1 (-m) (Or.inl one_ne_zero)).sub continuousAt_const).abs
      simpa using hc.tendsto
    have h2 : Tendsto (fun t : ℝ => |t ^ m - 1|) (𝓝 1) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => |t ^ m - 1|) 1 :=
        ((Real.continuousAt_rpow_const 1 m (Or.inl one_ne_zero)).sub continuousAt_const).abs
      simpa using hc.tendsto
    simpa using h1.max h2
  have hcomp := hratio_cont.comp hτ
  filter_upwards [hτ.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
    hcomp.eventually (Iio_mem_nhds (div_pos he (Real.rpow_pos_of_pos hC₀ (m / 2))))] with j hτ_pos hsmall x
  have hτ0 : 0 < τ j := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hτ_pos
  have hbr_le : 1 + ‖x‖ ^ (2 : ℕ) ≤ C₀ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
    have h1 : 1 ≤ C₀ := le_max_left _ _
    have h2 : a₀ ^ (2 : ℕ) ≤ C₀ := le_max_right _ _
    rw [mul_add, mul_one]
    have h3 : ‖x‖ ^ (2 : ℕ) ≤ C₀ * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
      rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos ha₀), mul_comm C₀]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    linarith
  have hwt_v₀ : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2) ≤
      C₀ ^ (m / 2) := by
    calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2)
        ≤ (C₀ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) ^ (m / 2) *
            (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2) := by
          gcongr
      _ = C₀ ^ (m / 2) * ((1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2) *
            (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2)) := by
          rw [Real.mul_rpow hC₀.le (by positivity)]; ring
      _ = C₀ ^ (m / 2) := by
          rw [← Real.rpow_add (by positivity), show m / 2 + -m / 2 = 0 by ring, Real.rpow_zero, mul_one]
  let A : ℝ := 1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)
  let B : ℝ := 1 + ‖τ j • x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hB_eq : B = 1 + (τ j) ^ (2 : ℕ) * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
    dsimp only [B]
    rw [norm_smul, Real.norm_of_nonneg hτ0.le, mul_pow, mul_div_assoc]
  have hratio_bd : min 1 ((τ j) ^ (2 : ℕ)) ≤ B / A ∧ B / A ≤ max 1 ((τ j) ^ (2 : ℕ)) := by
    rw [le_div_iff₀ hA_pos, div_le_iff₀ hA_pos, hB_eq]
    dsimp only [A]
    constructor
    · rw [mul_add, mul_one]
      exact add_le_add (min_le_left _ _)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    · rw [mul_add, mul_one]
      exact add_le_add (le_max_left _ _)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hdiff_factor : |B ^ (-m / 2) - A ^ (-m / 2)| = |(B / A) ^ (-m / 2) - 1| * A ^ (-m / 2) := by
    calc |B ^ (-m / 2) - A ^ (-m / 2)|
        = |((B / A) ^ (-m / 2) - 1) * A ^ (-m / 2)| := by
          congr 1
          rw [Real.div_rpow hB_pos.le hA_pos.le, sub_mul,
            div_mul_cancel₀ _ (Real.rpow_pos_of_pos hA_pos _).ne', one_mul]
      _ = |(B / A) ^ (-m / 2) - 1| * A ^ (-m / 2) := by
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hA_pos _)]
  have hrpow_err : |(B / A) ^ (-m / 2) - 1| ≤ max (|(τ j) ^ (-m) - 1|) (|(τ j) ^ m - 1|) := by
    have hτ2_pow : ((τ j) ^ (2 : ℕ)) ^ (-m / 2) = (τ j) ^ (-m) := by
      rw [← Real.rpow_natCast (τ j) 2, ← Real.rpow_mul hτ0.le]; congr 1; ring
    rcases le_total (τ j) 1 with hτ_le | hτ_ge
    · have hτ2_le : (τ j) ^ (2 : ℕ) ≤ 1 := by nlinarith
      have hlo : (τ j) ^ (2 : ℕ) ≤ B / A := by
        have := hratio_bd.1; rwa [min_eq_right hτ2_le] at this
      have hhi : B / A ≤ 1 := by
        have := hratio_bd.2; rwa [max_eq_left hτ2_le] at this
      have h1 : 1 ≤ (B / A) ^ (-m / 2) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos hB_pos hA_pos) hhi (by linarith)
      have h2 : (B / A) ^ (-m / 2) ≤ (τ j) ^ (-m) := by
        rw [← hτ2_pow]
        exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hτ0) hlo (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      exact (sub_le_sub_right h2 1).trans ((le_abs_self _).trans (le_max_left _ _))
    · have hτ2_ge : 1 ≤ (τ j) ^ (2 : ℕ) := by nlinarith
      have hlo : 1 ≤ B / A := by
        have := hratio_bd.1; rwa [min_eq_left hτ2_ge] at this
      have hhi : B / A ≤ (τ j) ^ (2 : ℕ) := by
        have := hratio_bd.2; rwa [max_eq_right hτ2_ge] at this
      have h1 : (B / A) ^ (-m / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hlo (by linarith)
      have h2 : (τ j) ^ (-m) ≤ (B / A) ^ (-m / 2) := by
        rw [← hτ2_pow]
        exact Real.rpow_le_rpow_of_nonpos (div_pos hB_pos hA_pos) hhi (by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
      have h3 : 1 - (B / A) ^ (-m / 2) ≤ 1 - (τ j) ^ (-m) := by linarith
      have h4 : 1 - (τ j) ^ (-m) = |(τ j) ^ (-m) - 1| := by
        rw [abs_of_nonpos (by linarith : (τ j) ^ (-m) - 1 ≤ 0)]; ring
      exact h3.trans (h4.le.trans (le_max_left _ _))
  calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |B ^ (-m / 2) - A ^ (-m / 2)|
      = |(B / A) ^ (-m / 2) - 1| * ((1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * A ^ (-m / 2)) := by
        rw [hdiff_factor]; ring
    _ ≤ max (|(τ j) ^ (-m) - 1|) (|(τ j) ^ m - 1|) * C₀ ^ (m / 2) :=
        mul_le_mul hrpow_err hwt_v₀ (by positivity) (le_trans (abs_nonneg _) (le_max_left _ _))
    _ < (e / C₀ ^ (m / 2)) * C₀ ^ (m / 2) :=
        mul_lt_mul_of_pos_right hsmall (Real.rpow_pos_of_pos hC₀ (m / 2))
    _ = e := div_mul_cancel₀ e (Real.rpow_pos_of_pos hC₀ (m / 2)).ne'

private lemma joint_aligned_equations
    {N : ℕ} {α : ℝ} (hα0 : 0 < α)
    {p q : ℕ → ℝ} {u₁ u₂ : ℕ → Euc N → ℝ}
    (hp : ∀ j, 2 < p j)
    (B₁ : JointBubbleOutput N α p q u₁) (B₂ : JointBubbleOutput N α p q u₂) (j : ℕ) :
    let M₁ := essSup (u₁ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p j) / α)
    let lam := B₂.R j / B₁.R j
    let ρ := B₁.R j / ℓ₁
    let μ := M₁ ^ (2 - q j)
    let w₁ := fun y => B₁.v j (ℓ₁ • y) / M₁
    let w₂ := fun y => B₂.v j ((lam * ℓ₁) • y) / M₁
    let Φ₁ := fun y => TfcTf000.potential ⟨N, α, p j, q j⟩ w₁ y
    let Φ₂ := fun y => lam ^ α * TfcTf000.potential ⟨N, α, p j, q j⟩ w₂ y
    (∀ x : Euc N, 0 < ‖x‖ → ‖x‖ < ρ →
      TfcTf023.scaledJump (p j) (q j) μ ≤ w₁ x ∧
      TfcTf023.scaledJump (p j) (q j) μ ≤ w₂ x ∧
      TfcTf023.scaledBoundary (p j) (q j) μ (w₁ x) = Φ₁ x ∧
      TfcTf023.scaledBoundary (p j) (q j) μ (w₂ x) = Φ₂ x) ∧
    (∀ x : Euc N, ρ ≤ ‖x‖ → w₁ x = 0 ∧ w₂ x = 0) ∧
    (∀ x : Euc N, ‖x‖ = ρ → Φ₁ x = Φ₂ x) := by
  intro M₁ ℓ₁ lam ρ μ w₁ w₂ Φ₁ Φ₂
  have hM₁ : 0 < M₁ := B₁.hM_pos j
  have hR₁ : 0 < B₁.R j := (B₁.hW j).2.2.2.1
  have hR₂ : 0 < B₂.R j := (B₂.hW j).2.2.2.1
  have hℓ₁ : 0 < ℓ₁ := Real.rpow_pos_of_pos hM₁ _
  have hlam : 0 < lam := div_pos hR₂ hR₁
  have hpj : 2 < p j := hp j
  have hpq : p j < q j := (B₁.hW j).2.2.2.2.2.2.1.isAdmissible.q_gt_p
  have hΦ₁_eq : ∀ x : Euc N,
      Φ₁ x = M₁ ^ (p j - q j) * TfcTf000.potential ⟨N, α, p j, q j⟩ (B₁.v j) (ℓ₁ • x) :=
    fun x => CriticalScale.peak_scale_field ⟨N, α, p j, q j⟩ (B₁.v j) hM₁ hα0 x
  have hΦ₂_eq : ∀ x : Euc N,
      Φ₂ x = M₁ ^ (p j - q j) * TfcTf000.potential ⟨N, α, p j, q j⟩ (B₂.v j) ((lam * ℓ₁) • x) := by
    intro x
    dsimp only [Φ₂, w₂]
    rw [CriticalScale.scaled_potential ⟨N, α, p j, q j⟩ (B₂.v j) hM₁ (mul_pos hlam hℓ₁) x,
      Real.mul_rpow hlam.le hℓ₁.le]
    have hℓ₁_pow : ℓ₁ ^ (-α) = M₁ ^ (2 * p j - q j) := by
      dsimp only [ℓ₁]; rw [← Real.rpow_mul hM₁.le]; congr 1; field_simp [hα0.ne']; ring
    have hlam_cancel : lam ^ α * lam ^ (-α) = 1 := by
      rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero]
    have hM_pow : M₁ ^ (-p j) * M₁ ^ (2 * p j - q j) = M₁ ^ (p j - q j) := by
      rw [← Real.rpow_add hM₁]; congr 1; ring
    rw [hℓ₁_pow]
    calc lam ^ α * (M₁ ^ (-p j) * (lam ^ (-α) * M₁ ^ (2 * p j - q j)) *
          TfcTf000.potential ⟨N, α, p j, q j⟩ (B₂.v j) ((lam * ℓ₁) • x))
        = (lam ^ α * lam ^ (-α)) * (M₁ ^ (-p j) * M₁ ^ (2 * p j - q j)) *
          TfcTf000.potential ⟨N, α, p j, q j⟩ (B₂.v j) ((lam * ℓ₁) • x) := by ring
      _ = M₁ ^ (p j - q j) * TfcTf000.potential ⟨N, α, p j, q j⟩ (B₂.v j) ((lam * ℓ₁) • x) := by
          rw [hlam_cancel, hM_pow, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx0 hxρ
    have h1_pos : 0 < ‖ℓ₁ • x‖ := by rw [norm_smul, Real.norm_of_nonneg hℓ₁.le]; exact mul_pos hℓ₁ hx0
    have h1_lt : ‖ℓ₁ • x‖ < B₁.R j := by
      rw [norm_smul, Real.norm_of_nonneg hℓ₁.le, mul_comm]; exact (lt_div_iff₀ hℓ₁).mp hxρ
    have h2_pos : 0 < ‖(lam * ℓ₁) • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_pos hlam hℓ₁).le]; exact mul_pos (mul_pos hlam hℓ₁) hx0
    have h2_lt : ‖(lam * ℓ₁) • x‖ < B₂.R j := by
      rw [norm_smul, Real.norm_of_nonneg (mul_pos hlam hℓ₁).le]
      calc lam * ℓ₁ * ‖x‖ = lam * (‖x‖ * ℓ₁) := by ring
        _ < lam * B₁.R j := mul_lt_mul_of_pos_left ((lt_div_iff₀ hℓ₁).mp hxρ) hlam
        _ = B₂.R j := div_mul_cancel₀ _ hR₁.ne'
    have hfl₁ : TfcTf000.BoundaryScalar.jumpValue (p j) (q j) ≤ B₁.v j (ℓ₁ • x) :=
      (B₁.hW j).2.2.2.2.2.2.2.2.2 _ h1_lt
    have hfl₂ : TfcTf000.BoundaryScalar.jumpValue (p j) (q j) ≤ B₂.v j ((lam * ℓ₁) • x) :=
      (B₂.hW j).2.2.2.2.2.2.2.2.2 _ h2_lt
    have hw₁_ge : TfcTf023.scaledJump (p j) (q j) μ ≤ w₁ x := by
      rw [TfcTf023.scaledJump_eq_div hpj hpq hM₁]; exact div_le_div_of_nonneg_right hfl₁ hM₁.le
    have hw₂_ge : TfcTf023.scaledJump (p j) (q j) μ ≤ w₂ x := by
      rw [TfcTf023.scaledJump_eq_div hpj hpq hM₁]; exact div_le_div_of_nonneg_right hfl₂ hM₁.le
    have hw₁_pos : 0 < w₁ x := (TfcTf023.scaledJump_pos hpj hpq (Real.rpow_pos_of_pos hM₁ _)).trans_le hw₁_ge
    have hw₂_pos : 0 < w₂ x := (TfcTf023.scaledJump_pos hpj hpq (Real.rpow_pos_of_pos hM₁ _)).trans_le hw₂_ge
    have hrow₁ := T24.row hpj (B₁.hW j) (ℓ₁ • x) h1_pos h1_lt
    have hrow₂ := T24.row hpj (B₂.hW j) ((lam * ℓ₁) • x) h2_pos h2_lt
    refine ⟨hw₁_ge, hw₂_ge, ?_, ?_⟩
    · rw [TfcTf023.scaledBoundary_eq_rescaled hM₁ hw₁_pos, hΦ₁_eq x, hrow₁]
      congr 2; dsimp only [w₁]; exact mul_div_cancel₀ _ hM₁.ne'
    · rw [TfcTf023.scaledBoundary_eq_rescaled hM₁ hw₂_pos, hΦ₂_eq x, hrow₂]
      congr 2; dsimp only [w₂]; exact mul_div_cancel₀ _ hM₁.ne'
  · intro x hxρ
    have h1_ge : B₁.R j ≤ ‖ℓ₁ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hℓ₁.le, mul_comm]; exact (div_le_iff₀ hℓ₁).mp hxρ
    have h2_ge : B₂.R j ≤ ‖(lam * ℓ₁) • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_pos hlam hℓ₁).le]
      calc B₂.R j = lam * B₁.R j := (div_mul_cancel₀ _ hR₁.ne').symm
        _ ≤ lam * (‖x‖ * ℓ₁) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hℓ₁).mp hxρ) hlam.le
        _ = lam * ℓ₁ * ‖x‖ := by ring
    exact ⟨div_eq_zero_iff.mpr (Or.inl ((B₁.hW j).2.2.2.2.2.1 _ h1_ge)),
      div_eq_zero_iff.mpr (Or.inl ((B₂.hW j).2.2.2.2.2.1 _ h2_ge))⟩
  · intro x hxρ
    have h1_eq : ‖ℓ₁ • x‖ = B₁.R j := by
      rw [norm_smul, Real.norm_of_nonneg hℓ₁.le, hxρ, mul_div_cancel₀ _ hℓ₁.ne']
    have h2_eq : ‖(lam * ℓ₁) • x‖ = B₂.R j := by
      rw [norm_smul, Real.norm_of_nonneg (mul_pos hlam hℓ₁).le, hxρ]
      dsimp only [lam, ρ]; field_simp [hR₁.ne', hℓ₁.ne']
    rw [hΦ₁_eq x, hΦ₂_eq x, (B₁.hW j).2.2.2.2.2.2.2.2.1 _ h1_eq,
      (B₂.hW j).2.2.2.2.2.2.2.2.1 _ h2_eq]

private lemma joint_aligned_nontrivial_diff
    {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα0 : 0 < α)
    {p q : ℕ → ℝ} {u₁ u₂ : ℕ → Euc N → ℝ}
    (hp : ∀ j, 2 < p j)
    (hne : ∀ j, ¬ (∃ a : Euc N, ∀ᵐ x ∂volume, u₁ j x = u₂ j (x - a)))
    (B₁ : JointBubbleOutput N α p q u₁) (B₂ : JointBubbleOutput N α p q u₂) (j : ℕ) :
    let M₁ := essSup (u₁ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p j) / α)
    let lam := B₂.R j / B₁.R j
    let w₁ := fun y => B₁.v j (ℓ₁ • y) / M₁
    let w₂ := fun y => B₂.v j ((lam * ℓ₁) • y) / M₁
    let Φ₁ := fun y => TfcTf000.potential ⟨N, α, p j, q j⟩ w₁ y
    let Φ₂ := fun y => lam ^ α * TfcTf000.potential ⟨N, α, p j, q j⟩ w₂ y
    ¬ (lam = 1 ∧ ∀ x : Euc N, Φ₁ x = Φ₂ x) := by
  intro M₁ ℓ₁ lam w₁ w₂ Φ₁ Φ₂ ⟨hlam1, hΦ⟩
  have hM₁ : 0 < M₁ := B₁.hM_pos j
  have hℓ₁ : 0 < ℓ₁ := Real.rpow_pos_of_pos hM₁ _
  have hpq : p j < q j := (B₁.hW j).2.2.2.2.2.2.1.isAdmissible.q_gt_p
  have heqs := joint_aligned_equations hα0 hp B₁ B₂ j
  have hw_ae : w₁ =ᵐ[volume] w₂ := by
    let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    filter_upwards [(volume : Measure (Euc N)).ae_ne (0 : Euc N)] with x hx
    rcases lt_or_ge ‖x‖ (B₁.R j / ℓ₁) with hlt | hge
    · obtain ⟨hge₁, hge₂, hb₁, hb₂⟩ := heqs.1 x (norm_pos_iff.mpr hx) hlt
      exact (TfcTf023.scaledBoundary_strictMono (hp j) hpq (Real.rpow_pos_of_pos hM₁ _)).injOn hge₁ hge₂
        (hb₁.trans ((hΦ x).trans hb₂.symm))
    · obtain ⟨hz₁, hz₂⟩ := heqs.2.1 x hge
      exact hz₁.trans hz₂.symm
  have hv_ae : B₁.v j =ᵐ[volume] B₂.v j := by
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Euc N)) (inv_ne_zero hℓ₁.ne')
    filter_upwards [hqmp.ae hw_ae] with y hy
    dsimp only [w₁, w₂] at hy
    rw [hlam1, one_mul, smul_inv_smul₀ hℓ₁.ne'] at hy
    exact (div_left_inj₀ hM₁.ne').mp hy
  apply hne j
  refine ⟨B₁.z j - B₂.z j, ?_⟩
  have hqmp₁ : QuasiMeasurePreserving (fun x : Euc N => x - B₁.z j) volume volume :=
    (measurePreserving_sub_right volume (B₁.z j)).quasiMeasurePreserving
  filter_upwards [hqmp₁.ae (B₁.hW j).1, hqmp₁.ae (B₂.hW j).1, hqmp₁.ae hv_ae] with x h1 h2 h12
  have hadd1 : x - B₁.z j + B₁.z j = x := sub_add_cancel x (B₁.z j)
  have hadd2 : x - B₁.z j + B₂.z j = x - (B₁.z j - B₂.z j) := by abel
  rw [hadd1] at h1
  rw [hadd2] at h2
  exact h1.symm.trans (h12.trans h2)

private lemma joint_pointwise_profile_lim
    {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ} {u₁ : ℕ → Euc N → ℝ}
    (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (B₁ : JointBubbleOutput N α p q u₁)
    {x : Euc N} {w_seq Φ_seq : ℕ → ℝ}
    (hΦ_lim : Tendsto Φ_seq atTop (𝓝 (bubbleV N α x)))
    (h_ev : ∀ᶠ j in atTop,
      let M₁ := essSup (u₁ j) volume
      let μ := M₁ ^ (2 - q j)
      TfcTf023.scaledJump (p j) (q j) μ ≤ w_seq j ∧
      TfcTf023.scaledBoundary (p j) (q j) μ (w_seq j) = Φ_seq j) :
    Tendsto w_seq atTop (𝓝 (bubbleW N α x)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hαN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hm_pos : 0 < (N : ℝ) - α := sub_pos.mpr hαN
  have hNa_pos : 0 < (N : ℝ) + α := by linarith
  have ha₀_pos : 0 < bubbleScale N α := bubbleScale_pos hN hα0 hαn
  let b0 : ℝ := 2 * ((N : ℝ) - α) / ((N : ℝ) + α)
  have hb0_pos : 0 < b0 := div_pos (mul_pos two_pos hm_pos) hNa_pos
  have hr0_sub : 4 * (N : ℝ) / ((N : ℝ) + α) - 2 = b0 := by
    dsimp only [b0]; field_simp [hNa_pos.ne']; ring
  have hqp_lim : Tendsto (fun j => q j - p j) atTop (𝓝 b0) := by
    simpa only [hr0_sub] using hq_lim.sub hp_lim
  have hpq_neg_lim : Tendsto (fun j => p j - q j) atTop (𝓝 (-b0)) := by
    have h1 : (2 : ℝ) - 4 * (N : ℝ) / ((N : ℝ) + α) = -b0 := by linarith [hr0_sub]
    simpa only [h1] using hp_lim.sub hq_lim
  have hM_pow_zero : Tendsto (fun j => (essSup (u₁ j) volume) ^ (p j - q j)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun j => (essSup (u₁ j) volume) ^ (-(b0 / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity : 0 < b0 / 2)).comp B₁.hM_top
    refine squeeze_zero' (Eventually.of_forall fun j => Real.rpow_nonneg (B₁.hM_pos j).le _) ?_ hupper
    filter_upwards [B₁.hM_top.eventually_ge_atTop 1,
      hpq_neg_lim.eventually (Iic_mem_nhds (by linarith : -b0 < -(b0 / 2)))] with j hM_ge hexp_le
    exact Real.rpow_le_rpow_of_exponent_le hM_ge hexp_le
  have hbound_zero : Tendsto (fun j => (essSup (u₁ j) volume) ^ (p j - q j) *
      TF022B.edgeValue (p j) (q j)) atTop (𝓝 0) := by
    simpa using hM_pow_zero.mul B₁.h_edge_lim
  have herr_zero : Tendsto (fun j => (essSup (u₁ j) volume) ^ (2 - q j) *
      (w_seq j) ^ (2 - p j)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hbound_zero
    · filter_upwards [h_ev] with j hj
      have hM₁ : 0 < essSup (u₁ j) volume := B₁.hM_pos j
      have hpqj : p j < q j := (B₁.hW j).2.2.2.2.2.2.1.isAdmissible.q_gt_p
      have hw_pos : 0 < w_seq j :=
        (TfcTf023.scaledJump_pos (hp j) hpqj (Real.rpow_pos_of_pos hM₁ _)).trans_le hj.1
      positivity
    · filter_upwards [h_ev] with j hj
      let M₁ := essSup (u₁ j) volume
      let μ := M₁ ^ (2 - q j)
      have hM₁ : 0 < M₁ := B₁.hM_pos j
      have hμ : 0 < μ := Real.rpow_pos_of_pos hM₁ _
      have hpj : 2 < p j := hp j
      have hpqj : p j < q j := (B₁.hW j).2.2.2.2.2.2.1.isAdmissible.q_gt_p
      have hJ_pos : 0 < TfcTf023.scaledJump (p j) (q j) μ := TfcTf023.scaledJump_pos hpj hpqj hμ
      have hpow_le : (w_seq j) ^ (2 - p j) ≤ (TfcTf023.scaledJump (p j) (q j) μ) ^ (2 - p j) :=
        Real.rpow_le_rpow_of_nonpos hJ_pos hj.1 (by linarith)
      have hJ0_pos : 0 < TfcTf000.BoundaryScalar.jumpValue (p j) (q j) := T24.jump_pos hpj hpqj
      have hcalc : μ * (TfcTf023.scaledJump (p j) (q j) μ) ^ (2 - p j) =
          M₁ ^ (p j - q j) * (TfcTf000.BoundaryScalar.jumpValue (p j) (q j)) ^ (2 - p j) := by
        rw [TfcTf023.scaledJump_eq_div hpj hpqj hM₁, Real.div_rpow hJ0_pos.le hM₁.le]
        calc M₁ ^ (2 - q j) * ((TfcTf000.BoundaryScalar.jumpValue (p j) (q j)) ^ (2 - p j) /
              M₁ ^ (2 - p j))
            = (M₁ ^ (2 - q j) / M₁ ^ (2 - p j)) *
              (TfcTf000.BoundaryScalar.jumpValue (p j) (q j)) ^ (2 - p j) := by ring
          _ = M₁ ^ (p j - q j) *
              (TfcTf000.BoundaryScalar.jumpValue (p j) (q j)) ^ (2 - p j) := by
              rw [← Real.rpow_sub hM₁]; congr 2; ring
      have hedge_ge : (TfcTf000.BoundaryScalar.jumpValue (p j) (q j)) ^ (2 - p j) ≤
          TF022B.edgeValue (p j) (q j) := by
        unfold TF022B.edgeValue TfcTf000.BoundaryScalar.jumpValue
        exact le_add_of_nonneg_right (Real.rpow_nonneg hJ0_pos.le _)
      calc μ * (w_seq j) ^ (2 - p j)
          ≤ μ * (TfcTf023.scaledJump (p j) (q j) μ) ^ (2 - p j) :=
            mul_le_mul_of_nonneg_left hpow_le hμ.le
        _ = M₁ ^ (p j - q j) * (TfcTf000.BoundaryScalar.jumpValue (p j) (q j)) ^ (2 - p j) := hcalc
        _ ≤ M₁ ^ (p j - q j) * TF022B.edgeValue (p j) (q j) :=
            mul_le_mul_of_nonneg_left hedge_ge (Real.rpow_nonneg hM₁.le _)
  have hw_pow_lim : Tendsto (fun j => (w_seq j) ^ (q j - p j)) atTop (𝓝 (bubbleV N α x)) := by
    have hsub := hΦ_lim.sub herr_zero
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [h_ev] with j hj
    have hbd := hj.2
    unfold TfcTf023.scaledBoundary at hbd
    linarith
  have hV_pos : 0 < bubbleV N α x := by unfold bubbleV; positivity
  have hinv_lim : Tendsto (fun j => 1 / (q j - p j)) atTop (𝓝 (1 / b0)) :=
    tendsto_const_nhds.div hqp_lim hb0_pos.ne'
  have hroot := Filter.Tendsto.rpow hw_pow_lim hinv_lim (Or.inl hV_pos.ne')
  have hW_eq : (bubbleV N α x) ^ (1 / b0) = bubbleW N α x := by
    unfold bubbleV bubbleW
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    dsimp only [b0]
    field_simp [hm_pos.ne', hNa_pos.ne']
    ring
  rw [hW_eq] at hroot
  refine hroot.congr' ?_
  filter_upwards [h_ev] with j hj
  have hpqj : p j < q j := (B₁.hW j).2.2.2.2.2.2.1.isAdmissible.q_gt_p
  have hw_pos : 0 < w_seq j :=
    (TfcTf023.scaledJump_pos (hp j) hpqj (Real.rpow_pos_of_pos (B₁.hM_pos j) _)).trans_le hj.1
  rw [← Real.rpow_mul hw_pos.le, mul_one_div_cancel (sub_pos.mpr hpqj).ne', Real.rpow_one]

set_option maxHeartbeats 800000 in
theorem build_joint_aligned_data
    {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ} {u₁ u₂ : ℕ → Euc N → ℝ}
    (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ j, 2 * (N : ℝ) * p j / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (hne : ∀ j, ¬ (∃ a : Euc N, ∀ᵐ x ∂volume, u₁ j x = u₂ j (x - a)))
    (B₁ : JointBubbleOutput N α p q u₁) (B₂ : JointBubbleOutput N α p q u₂)
    (E₁ : JointEnvelopeOutput N α p q u₁ B₁) (E₂ : JointEnvelopeOutput N α p q u₂ B₂)
    (hM_ratio : Tendsto (fun j => essSup (u₁ j) volume / essSup (u₂ j) volume) atTop (𝓝 1)) :
    Nonempty (JointAlignedData N α p q u₁ u₂) := by
  let _ := hq
  let m : ℝ := (N : ℝ) - α
  let a₀ : ℝ := bubbleScale N α
  let r0 : ℝ := 4 * (N : ℝ) / ((N : ℝ) + α)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hαN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hm_pos : 0 < m := sub_pos.mpr hαN
  have ha₀_pos : 0 < a₀ := bubbleScale_pos hN hα0 hαn
  have hlam_lim : Tendsto (fun j => B₂.R j / B₁.R j) atTop (𝓝 1) := by
    have hdiv := E₂.hR_lim.div E₁.hR_lim ha₀_pos.ne'
    rw [div_self ha₀_pos.ne'] at hdiv
    have hp_div : Tendsto (fun j => p j / ((N : ℝ) + α)) atTop (𝓝 (2 / ((N : ℝ) + α))) :=
      hp_lim.div_const ((N : ℝ) + α)
    have hM_pow : Tendsto (fun j => (essSup (u₁ j) volume / essSup (u₂ j) volume) ^
        (p j / ((N : ℝ) + α))) atTop (𝓝 1) := by
      simpa using Filter.Tendsto.rpow hM_ratio hp_div (Or.inl one_ne_zero)
    have hprod := hdiv.mul hM_pow
    rw [mul_one] at hprod
    refine hprod.congr' (Eventually.of_forall fun j => ?_)
    dsimp only [Pi.mul_apply, Pi.div_apply]
    rw [Real.div_rpow (B₁.hM_pos j).le (B₂.hM_pos j).le]
    have h1 : (essSup (u₁ j) volume) ^ (p j / ((N : ℝ) + α)) ≠ 0 :=
      (Real.rpow_pos_of_pos (B₁.hM_pos j) _).ne'
    have h2 : (essSup (u₂ j) volume) ^ (p j / ((N : ℝ) + α)) ≠ 0 :=
      (Real.rpow_pos_of_pos (B₂.hM_pos j) _).ne'
    field_simp [h1, h2, (B₁.hW j).2.2.2.1.ne']
  have hmass_eq : ∀ j, TfcTf000.massL2 (B₁.v j) = TfcTf000.massL2 (B₂.v j) := fun j =>
    (B₁.hW j).2.2.2.2.2.2.1.common_massL2 (B₂.hW j).2.2.2.2.2.2.1
  let τ : ℕ → ℝ := fun j =>
    (B₂.R j / B₁.R j) * (essSup (u₁ j) volume) ^ ((q j - 2 * p j) / α) /
      (essSup (u₂ j) volume) ^ ((q j - 2 * p j) / α)
  have hτ_lim : Tendsto τ atTop (𝓝 1) := by
    have hexp_lim : Tendsto (fun j => (q j - 2 * p j) / α) atTop (𝓝 ((r0 - 2 * 2) / α)) :=
      (hq_lim.sub (hp_lim.const_mul 2)).div_const α
    have hpow_lim : Tendsto (fun j => (essSup (u₁ j) volume / essSup (u₂ j) volume) ^
        ((q j - 2 * p j) / α)) atTop (𝓝 1) := by
      simpa using Filter.Tendsto.rpow hM_ratio hexp_lim (Or.inl one_ne_zero)
    have hprod := hlam_lim.mul hpow_lim
    rw [mul_one] at hprod
    refine hprod.congr' (Eventually.of_forall fun j => ?_)
    dsimp only [τ]
    rw [Real.div_rpow (B₁.hM_pos j).le (B₂.hM_pos j).le, mul_div_assoc]
  have hpot₂_rel : ∀ j x,
      let M₁ := essSup (u₁ j) volume
      let M₂ := essSup (u₂ j) volume
      let ℓ₁ := M₁ ^ ((q j - 2 * p j) / α)
      let ℓ₂ := M₂ ^ ((q j - 2 * p j) / α)
      let lam := B₂.R j / B₁.R j
      let w₂ := fun y => B₂.v j ((lam * ℓ₁) • y) / M₁
      let w₂_self := fun y => B₂.v j (ℓ₂ • y) / M₂
      TfcTf000.potential ⟨N, α, p j, q j⟩ w₂ x =
        lam ^ (-α) * (M₂ / M₁) ^ (q j - p j) *
          TfcTf000.potential ⟨N, α, p j, q j⟩ w₂_self (τ j • x) := by
    intro j x
    let M₁ := essSup (u₁ j) volume
    let M₂ := essSup (u₂ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p j) / α)
    let ℓ₂ := M₂ ^ ((q j - 2 * p j) / α)
    let lam := B₂.R j / B₁.R j
    have hℓ₁ : 0 < ℓ₁ := Real.rpow_pos_of_pos (B₁.hM_pos j) _
    have hℓ₂ : 0 < ℓ₂ := Real.rpow_pos_of_pos (B₂.hM_pos j) _
    have hlam : 0 < lam := div_pos (B₂.hW j).2.2.2.1 (B₁.hW j).2.2.2.1
    have hpot_v₂ : TfcTf000.potential ⟨N, α, p j, q j⟩ (fun y => B₂.v j ((lam * ℓ₁) • y) / M₁) x =
        M₁ ^ (-p j) * (lam * ℓ₁) ^ (-α) *
          TfcTf000.potential ⟨N, α, p j, q j⟩ (B₂.v j) ((lam * ℓ₁) • x) :=
      CriticalScale.scaled_potential ⟨N, α, p j, q j⟩ (B₂.v j) (B₁.hM_pos j) (mul_pos hlam hℓ₁) x
    have hpot_v₂' : TfcTf000.potential ⟨N, α, p j, q j⟩ (fun y => B₂.v j (ℓ₂ • y) / M₂) (τ j • x) =
        M₂ ^ (p j - q j) * TfcTf000.potential ⟨N, α, p j, q j⟩ (B₂.v j) (ℓ₂ • (τ j • x)) :=
      CriticalScale.peak_scale_field ⟨N, α, p j, q j⟩ (B₂.v j) (B₂.hM_pos j) hα0 (τ j • x)
    have hsmul_eq : ℓ₂ • (τ j • x) = (lam * ℓ₁) • x := by
      rw [smul_smul]; congr 1
      dsimp only [τ, lam, ℓ₁, ℓ₂]
      exact mul_div_cancel₀ _ hℓ₂.ne'
    rw [hsmul_eq] at hpot_v₂'
    dsimp only
    rw [hpot_v₂, hpot_v₂']
    have hℓ₁_pow : ℓ₁ ^ (-α) = M₁ ^ (2 * p j - q j) := by
      dsimp only [ℓ₁]; rw [← Real.rpow_mul (B₁.hM_pos j).le]; congr 1; field_simp [hα0.ne']; ring
    rw [Real.mul_rpow hlam.le hℓ₁.le, hℓ₁_pow, Real.div_rpow (B₂.hM_pos j).le (B₁.hM_pos j).le]
    have h1 : M₁ ^ (-p j) * M₁ ^ (2 * p j - q j) = M₁ ^ (p j - q j) := by
      rw [← Real.rpow_add (B₁.hM_pos j)]; congr 1; ring
    have h2 : M₂ ^ (q j - p j) * M₂ ^ (p j - q j) = 1 := by
      rw [← Real.rpow_add (B₂.hM_pos j), show q j - p j + (p j - q j) = 0 by ring, Real.rpow_zero]
    have h3 : (M₁ ^ (q j - p j))⁻¹ = M₁ ^ (p j - q j) := by
      rw [← Real.rpow_neg (B₁.hM_pos j).le]; congr 1; ring
    calc M₁ ^ (-p j) * (lam ^ (-α) * M₁ ^ (2 * p j - q j)) *
          TfcTf000.potential ⟨N, α, p j, q j⟩ (B₂.v j) ((lam * ℓ₁) • x)
        = lam ^ (-α) * (M₁ ^ (-p j) * M₁ ^ (2 * p j - q j)) *
          TfcTf000.potential ⟨N, α, p j, q j⟩ (B₂.v j) ((lam * ℓ₁) • x) := by ring
      _ = lam ^ (-α) * (M₁ ^ (q j - p j))⁻¹ *
          TfcTf000.potential ⟨N, α, p j, q j⟩ (B₂.v j) ((lam * ℓ₁) • x) := by rw [h1, h3]
      _ = lam ^ (-α) * (M₂ ^ (q j - p j) / M₁ ^ (q j - p j)) *
          (M₂ ^ (p j - q j) * TfcTf000.potential ⟨N, α, p j, q j⟩ (B₂.v j) ((lam * ℓ₁) • x)) := by
          rw [div_eq_mul_inv]
          calc lam ^ (-α) * (M₁ ^ (q j - p j))⁻¹ *
                TfcTf000.potential ⟨N, α, p j, q j⟩ (B₂.v j) ((lam * ℓ₁) • x)
              = lam ^ (-α) * (M₁ ^ (q j - p j))⁻¹ * (M₂ ^ (q j - p j) * M₂ ^ (p j - q j)) *
                TfcTf000.potential ⟨N, α, p j, q j⟩ (B₂.v j) ((lam * ℓ₁) • x) := by rw [h2, mul_one]
            _ = _ := by ring
  have hM_inv : Tendsto (fun j => essSup (u₂ j) volume / essSup (u₁ j) volume) atTop (𝓝 1) := by
    simpa [inv_div] using hM_ratio.inv₀ one_ne_zero
  have hMqp : Tendsto (fun j => (essSup (u₂ j) volume / essSup (u₁ j) volume) ^ (q j - p j))
      atTop (𝓝 1) := by
    simpa using Filter.Tendsto.rpow hM_inv (hq_lim.sub hp_lim) (Or.inl one_ne_zero)
  have hV₂_lim : ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, ∀ x : Euc N,
      let M₁ := essSup (u₁ j) volume
      let ℓ₁ := M₁ ^ ((q j - 2 * p j) / α)
      let lam := B₂.R j / B₁.R j
      let w₂ := fun y => B₂.v j ((lam * ℓ₁) • y) / M₁
      (1 + ‖x‖ ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2) *
        |TfcTf000.potential ⟨N, α, p j, q j⟩ w₂ x - bubbleV N α x| < e := by
    intro e he
    let coeff : ℕ → ℝ := fun j =>
      (B₂.R j / B₁.R j) ^ (-α) * (essSup (u₂ j) volume / essSup (u₁ j) volume) ^ (q j - p j)
    have hcoeff_lim : Tendsto coeff atTop (𝓝 1) := by
      have h1 : Tendsto (fun j => (B₂.R j / B₁.R j) ^ (-α)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.one_rpow] using
          (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto.comp hlam_lim
      simpa [coeff] using h1.mul hMqp
    let C₀ : ℝ := max 1 (a₀ ^ (2 : ℕ))
    have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let Cwt : ℝ := C₀ ^ (m / 2)
    have hCwt : 0 < Cwt := Real.rpow_pos_of_pos hC₀ _
    let δ₁ : ℝ := e / (8 * (4 : ℝ) ^ (m / 2))
    have hδ₁ : 0 < δ₁ := by positivity
    filter_upwards [E₂.hV_Xm δ₁ hδ₁,
      bubbleV_weighted_dilate_tendsto (N := N) hm_pos ha₀_pos hτ_lim (e / 4) (by positivity),
      hτ_lim.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
      hcoeff_lim.eventually (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
      (Metric.tendsto_nhds.mp hcoeff_lim) (e / (4 * Cwt)) (by positivity)] with
      j hjV₂ hjdil hτ_half hcoeff_bd hcoeff_err x
    dsimp only
    rw [hpot₂_rel j x]
    let Vtilde := TfcTf000.potential ⟨N, α, p j, q j⟩
      (fun y => B₂.v j ((essSup (u₂ j) volume) ^ ((q j - 2 * p j) / α) • y) / essSup (u₂ j) volume)
      (τ j • x)
    let v0x := bubbleV N α x
    let v0tx := bubbleV N α (τ j • x)
    have hbr_ratio : 1 + ‖x‖ ^ (2 : ℕ) ≤ 4 * (1 + ‖τ j • x‖ ^ (2 : ℕ)) := by
      have hτ_ge : (1 : ℝ) / 2 ≤ τ j := (Set.mem_Ioi.mp hτ_half).le
      have hτ2 : (1 : ℝ) / 4 ≤ (τ j) ^ (2 : ℕ) := by nlinarith
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mul_pow]
      nlinarith [sq_nonneg ‖x‖]
    have hwt_comp : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) ≤ (4 : ℝ) ^ (m / 2) * (1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (m / 2) := by
      calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2)
          ≤ (4 * (1 + ‖τ j • x‖ ^ (2 : ℕ))) ^ (m / 2) :=
            Real.rpow_le_rpow (by positivity) hbr_ratio (by positivity)
        _ = (4 : ℝ) ^ (m / 2) * (1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (m / 2) :=
            Real.mul_rpow (by norm_num) (by positivity)
    have hc2 : |coeff j| ≤ 2 := by rw [abs_of_pos hcoeff_bd.1]; exact hcoeff_bd.2.le
    have hterm1 : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (|coeff j| * |Vtilde - v0tx|) < e / 4 := by
      have hV_est : (1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (m / 2) * |Vtilde - v0tx| < δ₁ := by
        simpa [Vtilde, v0tx, m] using hjV₂ (τ j • x)
      calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (|coeff j| * |Vtilde - v0tx|)
          ≤ ((4 : ℝ) ^ (m / 2) * (1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (m / 2)) * (2 * |Vtilde - v0tx|) := by gcongr
        _ = 2 * (4 : ℝ) ^ (m / 2) * ((1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (m / 2) * |Vtilde - v0tx|) := by ring
        _ < 2 * (4 : ℝ) ^ (m / 2) * δ₁ := by gcongr
        _ = e / 4 := by dsimp only [δ₁]; field_simp; ring
    have hterm2 : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (|coeff j - 1| * v0x) < e / 4 := by
      have hbr_le : 1 + ‖x‖ ^ (2 : ℕ) ≤ C₀ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
        have h1 : 1 ≤ C₀ := le_max_left _ _
        have h2 : a₀ ^ (2 : ℕ) ≤ C₀ := le_max_right _ _
        rw [mul_add, mul_one]
        have h3 : ‖x‖ ^ (2 : ℕ) ≤ C₀ * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
          rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos ha₀_pos), mul_comm C₀]
          exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        linarith
      have hv0x_nn : 0 ≤ v0x := by dsimp only [v0x, bubbleV]; positivity
      have hwt_v₀ : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * v0x ≤ Cwt := by
        calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * v0x
            ≤ (C₀ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) ^ (m / 2) * v0x := by gcongr
          _ = Cwt * ((1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2) *
                (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2)) := by
              dsimp only [Cwt, v0x, bubbleV, a₀, m]
              rw [Real.mul_rpow hC₀.le (by positivity)]; ring
          _ = Cwt := by
              rw [← Real.rpow_add (by positivity), show m / 2 + -m / 2 = 0 by ring, Real.rpow_zero, mul_one]
      have herr : |coeff j - 1| < e / (4 * Cwt) := by simpa [Real.dist_eq] using hcoeff_err
      calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (|coeff j - 1| * v0x)
          = |coeff j - 1| * ((1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * v0x) := by ring
        _ ≤ |coeff j - 1| * Cwt := mul_le_mul_of_nonneg_left hwt_v₀ (abs_nonneg _)
        _ < (e / (4 * Cwt)) * Cwt := mul_lt_mul_of_pos_right herr hCwt
        _ = e / 4 := by field_simp [hCwt.ne']
    have hterm3 : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (|coeff j| * |v0tx - v0x|) < e / 2 := by
      calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (|coeff j| * |v0tx - v0x|)
          ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (2 * |v0tx - v0x|) := by gcongr
        _ = 2 * ((1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |v0tx - v0x|) := by ring
        _ < 2 * (e / 4) := by gcongr; simpa [v0tx, v0x, bubbleV, a₀, m] using hjdil x
        _ = e / 2 := by ring
    have htri : |coeff j * Vtilde - v0x| ≤
        |coeff j| * |Vtilde - v0tx| + |coeff j - 1| * v0x + |coeff j| * |v0tx - v0x| := by
      have hsp : coeff j * Vtilde - v0x =
          coeff j * (Vtilde - v0tx) + (coeff j - 1) * v0x + coeff j * (v0tx - v0x) := by ring
      rw [hsp]
      calc |coeff j * (Vtilde - v0tx) + (coeff j - 1) * v0x + coeff j * (v0tx - v0x)|
          ≤ |coeff j * (Vtilde - v0tx) + (coeff j - 1) * v0x| + |coeff j * (v0tx - v0x)| := abs_add_le _ _
        _ ≤ |coeff j * (Vtilde - v0tx)| + |(coeff j - 1) * v0x| + |coeff j * (v0tx - v0x)| := by
            linarith [abs_add_le (coeff j * (Vtilde - v0tx)) ((coeff j - 1) * v0x)]
        _ = |coeff j| * |Vtilde - v0tx| + |coeff j - 1| * v0x + |coeff j| * |v0tx - v0x| := by
            have hv0_pos : 0 < v0x := by dsimp only [v0x, bubbleV]; positivity
            rw [abs_mul (coeff j), abs_mul (coeff j - 1), abs_mul (coeff j), abs_of_pos hv0_pos]
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2))
    change (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |coeff j * Vtilde - v0x| < e
    linarith
  have hdecay : ∃ β C : ℝ, (N : ℝ) < β ∧ 0 < C ∧ ∀ᶠ j in atTop, ∀ x : Euc N,
      let M₁ := essSup (u₁ j) volume
      let ℓ₁ := M₁ ^ ((q j - 2 * p j) / α)
      let lam := B₂.R j / B₁.R j
      let w₁ := fun y => B₁.v j (ℓ₁ • y) / M₁
      let w₂ := fun y => B₂.v j ((lam * ℓ₁) • y) / M₁
      let Φ₁ := fun y => TfcTf000.potential ⟨N, α, p j, q j⟩ w₁ y
      let Φ₂ := fun y => lam ^ α * TfcTf000.potential ⟨N, α, p j, q j⟩ w₂ y
      (w₁ x) ^ (p j) ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) ∧
      (w₂ x) ^ (p j) ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) ∧
      Φ₁ x ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) - α) / 2) ∧
      Φ₂ x ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) - α) / 2) := by
    obtain ⟨β₁, C₁, hβ₁, hC₁, hdom₁⟩ := E₁.hdecay
    obtain ⟨β₂, C₂, hβ₂, hC₂, hdom₂⟩ := E₂.hdecay
    let β := min β₁ β₂
    have hβ : (N : ℝ) < β := lt_min hβ₁ hβ₂
    have hβ₂_pos : 0 < β₂ := hNpos.trans hβ₂
    let C := max C₁ (max (2 * C₂ * (4 : ℝ) ^ (β₂ / 2)) (2 * C₂ * (4 : ℝ) ^ (m / 2)))
    have hC_pos : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
    refine ⟨β, C, hβ, hC_pos, ?_⟩
    have hMp : Tendsto (fun j => (essSup (u₂ j) volume / essSup (u₁ j) volume) ^ (p j))
        atTop (𝓝 1) := by
      simpa using Filter.Tendsto.rpow hM_inv hp_lim (Or.inl one_ne_zero)
    filter_upwards [hdom₁, hdom₂,
      hτ_lim.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
      hMp.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hMqp.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with
      j hj₁ hj₂ hτ_half hMp_lt2 hMqp_lt2 x
    let M₁ := essSup (u₁ j) volume
    let M₂ := essSup (u₂ j) volume
    let ℓ₁ := M₁ ^ ((q j - 2 * p j) / α)
    let ℓ₂ := M₂ ^ ((q j - 2 * p j) / α)
    let lam := B₂.R j / B₁.R j
    have hℓ₂ : 0 < ℓ₂ := Real.rpow_pos_of_pos (B₂.hM_pos j) _
    have hlam : 0 < lam := div_pos (B₂.hW j).2.2.2.1 (B₁.hW j).2.2.2.1
    have hM21_nn : 0 ≤ M₂ / M₁ := (div_pos (B₂.hM_pos j) (B₁.hM_pos j)).le
    have hτ_ge : (1 : ℝ) / 2 ≤ τ j := (Set.mem_Ioi.mp hτ_half).le
    have hbr_quarter : ((1 : ℝ) / 4) * (1 + ‖x‖ ^ (2 : ℕ)) ≤ 1 + ‖τ j • x‖ ^ (2 : ℕ) := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mul_pow]
      have hτ2 : (1 : ℝ) / 4 ≤ (τ j) ^ (2 : ℕ) := by nlinarith
      nlinarith [sq_nonneg ‖x‖]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hexp : (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β₁ / 2) ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) (by linarith [min_le_left β₁ β₂])
      calc (B₁.v j (ℓ₁ • x) / M₁) ^ (p j)
          ≤ C₁ * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β₁ / 2) := (hj₁ x).1
        _ ≤ C₁ * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) := mul_le_mul_of_nonneg_left hexp hC₁.le
        _ ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hsmul : (lam * ℓ₁) • x = ℓ₂ • (τ j • x) := by
        rw [smul_smul]; congr 1; dsimp only [τ, lam, ℓ₁, ℓ₂]; exact (mul_div_cancel₀ _ hℓ₂.ne').symm
      have hnn_rhs : 0 ≤ B₂.v j (ℓ₂ • (τ j • x)) / M₂ := by
        refine div_nonneg ?_ (B₂.hM_pos j).le
        rcases lt_or_ge ‖ℓ₂ • (τ j • x)‖ (B₂.R j) with hlt | hge
        · exact ((B₂.hW j).2.2.2.2.1 _ hlt).le
        · rw [(B₂.hW j).2.2.2.2.2.1 _ hge]
      have hstep : (1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (-β₂ / 2) ≤
          (4 : ℝ) ^ (β₂ / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) := by
        have hs := Real.rpow_le_rpow_of_nonpos (by positivity) hbr_quarter (by linarith : -β₂ / 2 ≤ 0)
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hs
        have h4 : ((1 : ℝ) / 4) ^ (-β₂ / 2) = (4 : ℝ) ^ (β₂ / 2) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
        rw [h4] at hs
        exact hs.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) (by linarith [min_le_right β₁ β₂]))
          (by positivity))
      have hMp_le : (M₂ / M₁) ^ (p j) ≤ 2 := (Set.mem_Iio.mp hMp_lt2).le
      calc (B₂.v j ((lam * ℓ₁) • x) / M₁) ^ (p j)
          = ((M₂ / M₁) * (B₂.v j (ℓ₂ • (τ j • x)) / M₂)) ^ (p j) := by
            rw [hsmul]; congr 1
            rw [div_mul_div_comm, mul_comm M₂, mul_div_mul_right _ _ (B₂.hM_pos j).ne']
        _ = (M₂ / M₁) ^ (p j) * (B₂.v j (ℓ₂ • (τ j • x)) / M₂) ^ (p j) :=
            Real.mul_rpow hM21_nn hnn_rhs
        _ ≤ (M₂ / M₁) ^ (p j) * (C₂ * (1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (-β₂ / 2)) :=
            mul_le_mul_of_nonneg_left (hj₂ (τ j • x)).1 (Real.rpow_nonneg hM21_nn _)
        _ ≤ 2 * (C₂ * (1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (-β₂ / 2)) :=
            mul_le_mul_of_nonneg_right hMp_le (by positivity)
        _ ≤ 2 * (C₂ * ((4 : ℝ) ^ (β₂ / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2))) := by gcongr
        _ = (2 * C₂ * (4 : ℝ) ^ (β₂ / 2)) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) := by ring
        _ ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
    · exact (hj₁ x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · change lam ^ α * TfcTf000.potential ⟨N, α, p j, q j⟩ (fun y => B₂.v j ((lam * ℓ₁) • y) / M₁) x ≤ _
      rw [hpot₂_rel j x]
      have hlam_cancel : lam ^ α * (lam ^ (-α) * (M₂ / M₁) ^ (q j - p j)) = (M₂ / M₁) ^ (q j - p j) := by
        rw [← mul_assoc, ← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [← mul_assoc, hlam_cancel]
      have hstep : (1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (-m / 2) ≤ (4 : ℝ) ^ (m / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
        have hs := Real.rpow_le_rpow_of_nonpos (by positivity) hbr_quarter (by linarith : -m / 2 ≤ 0)
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hs
        have h4 : ((1 : ℝ) / 4) ^ (-m / 2) = (4 : ℝ) ^ (m / 2) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
        rwa [h4] at hs
      have hMqp_le : (M₂ / M₁) ^ (q j - p j) ≤ 2 := (Set.mem_Iio.mp hMqp_lt2).le
      calc (M₂ / M₁) ^ (q j - p j) *
            TfcTf000.potential ⟨N, α, p j, q j⟩ (fun y => B₂.v j (ℓ₂ • y) / M₂) (τ j • x)
          ≤ (M₂ / M₁) ^ (q j - p j) * (C₂ * (1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (-m / 2)) :=
            mul_le_mul_of_nonneg_left (hj₂ (τ j • x)).2 (Real.rpow_nonneg hM21_nn _)
        _ ≤ 2 * (C₂ * (1 + ‖τ j • x‖ ^ (2 : ℕ)) ^ (-m / 2)) :=
            mul_le_mul_of_nonneg_right hMqp_le (by positivity)
        _ ≤ 2 * (C₂ * ((4 : ℝ) ^ (m / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2))) := by gcongr
        _ = (2 * C₂ * (4 : ℝ) ^ (m / 2)) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by ring
        _ ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  have h_eq := joint_aligned_equations hα0 hp B₁ B₂
  have h_nontriv := joint_aligned_nontrivial_diff hN hα0 hp hne B₁ B₂
  have h_w_lim : ∀ x : Euc N, x ≠ 0 →
      Tendsto (fun j => B₁.v j ((essSup (u₁ j) volume ^ ((q j - 2 * p j) / α)) • x) / essSup (u₁ j) volume)
        atTop (𝓝 (bubbleW N α x)) ∧
      Tendsto (fun j => B₂.v j (((B₂.R j / B₁.R j) * (essSup (u₁ j) volume ^ ((q j - 2 * p j) / α))) • x) /
          essSup (u₁ j) volume)
        atTop (𝓝 (bubbleW N α x)) := by
    intro x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hwt_ge : (1 : ℝ) ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) :=
      Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)
    have hΦ₁_lim : Tendsto (fun j =>
        TfcTf000.potential ⟨N, α, p j, q j⟩
          (fun y => B₁.v j ((essSup (u₁ j) volume ^ ((q j - 2 * p j) / α)) • y) / essSup (u₁ j) volume) x)
        atTop (𝓝 (bubbleV N α x)) := by
      rw [Metric.tendsto_nhds]
      intro e he
      filter_upwards [E₁.hV_Xm e he] with j hj
      rw [Real.dist_eq]
      exact (le_mul_of_one_le_left (abs_nonneg _) hwt_ge).trans_lt (hj x)
    have hΦ₂_lim : Tendsto (fun j =>
        (B₂.R j / B₁.R j) ^ α *
          TfcTf000.potential ⟨N, α, p j, q j⟩
            (fun y => B₂.v j (((B₂.R j / B₁.R j) * (essSup (u₁ j) volume ^ ((q j - 2 * p j) / α))) • y) /
              essSup (u₁ j) volume) x)
        atTop (𝓝 (bubbleV N α x)) := by
      have hV₂_pt : Tendsto (fun j =>
          TfcTf000.potential ⟨N, α, p j, q j⟩
            (fun y => B₂.v j (((B₂.R j / B₁.R j) * (essSup (u₁ j) volume ^ ((q j - 2 * p j) / α))) • y) /
              essSup (u₁ j) volume) x)
          atTop (𝓝 (bubbleV N α x)) := by
        rw [Metric.tendsto_nhds]
        intro e he
        filter_upwards [hV₂_lim e he] with j hj
        rw [Real.dist_eq]
        exact (le_mul_of_one_le_left (abs_nonneg _) hwt_ge).trans_lt (hj x)
      have hlam_pow : Tendsto (fun j => (B₂.R j / B₁.R j) ^ α) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.one_rpow] using
          (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp hlam_lim
      simpa using hlam_pow.mul hV₂_pt
    have hρ_gt : ∀ᶠ j in atTop, ‖x‖ < B₁.R j / (essSup (u₁ j) volume) ^ ((q j - 2 * p j) / α) :=
      B₁.hS_top.eventually_gt_atTop ‖x‖
    constructor
    · refine joint_pointwise_profile_lim hN hα0 hαn hp hp_lim hq_lim B₁ hΦ₁_lim ?_
      filter_upwards [hρ_gt] with j hj
      obtain ⟨hge₁, _, hb₁, _⟩ := (h_eq j).1 x hx_pos hj
      exact ⟨hge₁, hb₁⟩
    · refine joint_pointwise_profile_lim hN hα0 hαn hp hp_lim hq_lim B₁ hΦ₂_lim ?_
      filter_upwards [hρ_gt] with j hj
      obtain ⟨_, hge₂, _, hb₂⟩ := (h_eq j).1 x hx_pos hj
      exact ⟨hge₂, hb₂⟩
  exact ⟨⟨B₁.z, B₁.v, B₁.R, B₂.z, B₂.v, B₂.R, B₁.hW, B₂.hW,
    B₁.hM_pos, B₂.hM_pos, B₁.hM_top, B₂.hM_top, hM_ratio,
    E₁.hR_lim, E₂.hR_lim, hlam_lim, B₁.hS_top, B₁.hlog,
    hmass_eq, hdecay, E₁.hV_Xm, hV₂_lim, h_w_lim, B₁.h_bubble_pde,
    h_eq, h_nontriv⟩⟩

end Tf034Case2
