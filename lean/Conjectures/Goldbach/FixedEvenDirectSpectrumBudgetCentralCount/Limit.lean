import Mathlib
import Conjectures.Goldbach.FixedEvenStripTwoBoundaryLogarithms

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal

noncomputable section
namespace FixedEvenDirectSpectrumBudgetCentralCount.Limit

/-!
### 1. Budget pigeonhole on unit frequency segments
-/

lemma budget_pigeonhole {ε θ : ℝ} (hε : 0 < ε) (_hθ0 : 0 ≤ θ) (hθ2 : θ < 2) :
    ∃ (η γ δ₂ B₀ : ℝ), 0 < η ∧ η < 1 / 2 ∧ 0 < γ ∧ 0 < δ₂ ∧ 2 ≤ B₀ ∧
      ∀ (B : ℝ) (F : ℝ → ℂ), B₀ ≤ B →
        Measurable (fun u => ‖F u‖) →
        Integrable (fun u : ℝ => max 0 (Real.log ((1 + u ^ 2) * ‖F u‖ / B ^ θ))) →
        (∫ u : ℝ, max 0 (Real.log ((1 + u ^ 2) * ‖F u‖ / B ^ θ))) ≤
          (8 - 4 * θ - ε) * B * Real.log B →
        ∃ u₀ : ℝ, η * B ≤ |u₀| ∧ |u₀| ≤ (2 - η) * B ∧
          ENNReal.ofReal δ₂ ≤
            volume {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ‖F (u₀ + t)‖ < B ^ (-γ)} := by
  have h2θ : 0 < 2 - θ := by linarith
  set η : ℝ := min (1 / 4) (ε / (32 * (2 - θ)))
  set γ : ℝ := min ((2 - θ) / 4) (ε / 32)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hη_lt_half : η < 1 / 2 := lt_of_le_of_lt hη_le_quarter (by norm_num)
  have hη_eps : 4 * η * (2 - θ) ≤ ε / 8 := by
    have h1 : η ≤ ε / (32 * (2 - θ)) := min_le_right _ _
    have h2 : 4 * η * (2 - θ) ≤ 4 * (ε / (32 * (2 - θ))) * (2 - θ) := by nlinarith
    have h3 : 4 * (ε / (32 * (2 - θ))) * (2 - θ) = ε / 8 := by field_simp; ring
    linarith
  have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  have hγ_le_q : γ ≤ (2 - θ) / 4 := min_le_left _ _
  have hγ_eps : 4 * γ ≤ ε / 8 := by linarith [min_le_right ((2 - θ) / 4) (ε / 32)]
  have hc_pos : 0 < 2 - θ - γ := by linarith
  have hprod : 8 - 4 * θ - ε / 4 ≤ (4 - 4 * η) * (2 - θ - γ) := by
    nlinarith [mul_nonneg hη_pos.le hγ_pos.le]
  set δ₁ : ℝ := ε / (8 * (2 - θ))
  set δ₂ : ℝ := δ₁ / 4
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hB_ev : ∀ᶠ B : ℝ in atTop,
      2 ≤ B ∧
      2 ≤ (2 - 2 * η) * B ∧
      0 < (2 - θ - γ) * Real.log B + 2 * Real.log η ∧
      ((4 - 4 * η) * B - 2) * ((2 - θ - γ) * Real.log B + 2 * Real.log η) -
        (8 - 4 * θ - ε) * B * Real.log B ≥
        δ₁ * B * ((2 - θ - γ) * Real.log B + 2 * Real.log η) := by
    have h1 : ∀ᶠ B : ℝ in atTop, (2 : ℝ) ≤ B := eventually_ge_atTop 2
    have h2 : ∀ᶠ B : ℝ in atTop, (2 : ℝ) ≤ (2 - 2 * η) * B := by
      have hpos : 0 < 2 - 2 * η := by linarith
      exact (tendsto_id.const_mul_atTop hpos).eventually (eventually_ge_atTop 2)
    have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have h3 : ∀ᶠ B : ℝ in atTop, 0 < (2 - θ - γ) * Real.log B + 2 * Real.log η := by
      have ht : Tendsto (fun B : ℝ => (2 - θ - γ) * Real.log B + 2 * Real.log η) atTop atTop :=
        (hlog.const_mul_atTop hc_pos).atTop_add tendsto_const_nhds
      exact ht.eventually (eventually_gt_atTop 0)
    have h4 : ∀ᶠ B : ℝ in atTop,
        ((4 - 4 * η) * B - 2) * ((2 - θ - γ) * Real.log B + 2 * Real.log η) -
          (8 - 4 * θ - ε) * B * Real.log B ≥
          δ₁ * B * ((2 - θ - γ) * Real.log B + 2 * Real.log η) := by
      have hratio : Tendsto (fun B : ℝ =>
          (((4 - 4 * η) - 2 / B) - δ₁) * ((2 - θ - γ) + 2 * Real.log η / Real.log B) -
            (8 - 4 * θ - ε)) atTop
          (𝓝 (((4 - 4 * η) - δ₁) * (2 - θ - γ) - (8 - 4 * θ - ε))) := by
        have hinvB : Tendsto (fun B : ℝ => (2 : ℝ) / B) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hinvL : Tendsto (fun B : ℝ => 2 * Real.log η / Real.log B) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hlog
        have ha : Tendsto (fun B : ℝ => (4 - 4 * η) - 2 / B - δ₁) atTop
            (𝓝 ((4 - 4 * η) - 0 - δ₁)) :=
          (tendsto_const_nhds.sub hinvB).sub tendsto_const_nhds
        have hb : Tendsto (fun B : ℝ => (2 - θ - γ) + 2 * Real.log η / Real.log B) atTop
            (𝓝 ((2 - θ - γ) + 0)) :=
          tendsto_const_nhds.add hinvL
        simpa [sub_zero, add_zero] using (ha.mul hb).sub tendsto_const_nhds
      have hlim_pos : 0 < ((4 - 4 * η) - δ₁) * (2 - θ - γ) - (8 - 4 * θ - ε) := by
        have hδc : δ₁ * (2 - θ - γ) ≤ ε / 8 := by
          have : δ₁ * (2 - θ) = ε / 8 := by
            unfold δ₁; field_simp
          nlinarith
        nlinarith
      filter_upwards [hratio.eventually (eventually_gt_nhds hlim_pos),
        eventually_gt_atTop (1 : ℝ)] with B hB hB1
      have hBlog_pos : 0 < B * Real.log B := mul_pos (by linarith) (Real.log_pos hB1)
      have hmul := mul_nonneg hB.le hBlog_pos.le
      have hlog_ne : Real.log B ≠ 0 := (Real.log_pos hB1).ne'
      have hB_ne : B ≠ 0 := by linarith
      have hid : (((4 - 4 * η) - 2 / B - δ₁) * ((2 - θ - γ) + 2 * Real.log η / Real.log B) -
          (8 - 4 * θ - ε)) * (B * Real.log B) =
          (((4 - 4 * η) * B - 2) * ((2 - θ - γ) * Real.log B + 2 * Real.log η) -
            (8 - 4 * θ - ε) * B * Real.log B) -
          δ₁ * B * ((2 - θ - γ) * Real.log B + 2 * Real.log η) := by
        field_simp [hB_ne, hlog_ne]; ring
      linarith
    filter_upwards [h1, h2, h3, h4] with B h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rcases eventually_atTop.mp hB_ev with ⟨B₀', hB₀'⟩
  refine ⟨η, γ, δ₂, max 2 B₀', hη_pos, hη_lt_half, hγ_pos, hδ₂_pos, le_max_left _ _, ?_⟩
  intro B F hB hFmeas hFint hbudget
  obtain ⟨hB2, hlen, hL0_pos, hineq⟩ := hB₀' B (le_trans (le_max_right _ _) hB)
  have hB_pos : 0 < B := by linarith
  set M : ℕ := Nat.floor ((2 - 2 * η) * B)
  have hM_ge : (2 - 2 * η) * B - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
  have hM_le : (M : ℝ) ≤ (2 - 2 * η) * B := Nat.floor_le (by linarith)
  have hM_pos : 1 ≤ M := by
    have : (1 : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ M)
  let starts : Fin (2 * M) → ℝ := fun idx =>
    if idx.val < M then η * B + (idx.val : ℝ)
    else -(2 - η) * B + ((idx.val - M : ℕ) : ℝ)
  let seg : Fin (2 * M) → Set ℝ := fun idx => Ico (starts idx) (starts idx + 1)
  have hηB_pos : 0 < η * B := mul_pos hη_pos hB_pos
  have hstarts_abs : ∀ idx : Fin (2 * M), η * B ≤ |starts idx| ∧ |starts idx| ≤ (2 - η) * B := by
    intro idx
    by_cases hlt : idx.val < M
    · have hs : starts idx = η * B + (idx.val : ℝ) := by simp [starts, hlt]
      have hidx_le : (idx.val : ℝ) ≤ (M : ℝ) - 1 := by
        have : idx.val + 1 ≤ M := hlt
        exact_mod_cast (by omega : (idx.val : ℤ) ≤ M - 1)
      rw [hs, abs_of_nonneg (by positivity)]
      constructor <;> linarith
    · have hs : starts idx = -(2 - η) * B + ((idx.val - M : ℕ) : ℝ) := by simp [starts, hlt]
      have hsub_lt : idx.val - M < M := by omega
      have hsub_le : ((idx.val - M : ℕ) : ℝ) ≤ (M : ℝ) - 1 := by
        have : idx.val - M + 1 ≤ M := hsub_lt
        exact_mod_cast (by omega : ((idx.val - M : ℕ) : ℤ) ≤ M - 1)
      have hneg : starts idx ≤ -η * B - 1 := by rw [hs]; linarith
      rw [abs_of_nonpos (by linarith)]
      constructor <;> rw [hs] <;> linarith
  have hseg_abs : ∀ idx : Fin (2 * M), ∀ u ∈ seg idx, η * B ≤ |u| := by
    intro idx u hu
    by_cases hlt : idx.val < M
    · have hs : starts idx = η * B + (idx.val : ℝ) := by simp [starts, hlt]
      have h1 : η * B ≤ u := by
        have := hu.1; rw [hs] at this; linarith [Nat.cast_nonneg (α := ℝ) idx.val]
      exact h1.trans (le_abs_self u)
    · have hs : starts idx = -(2 - η) * B + ((idx.val - M : ℕ) : ℝ) := by simp [starts, hlt]
      have hsub_lt : idx.val - M < M := by omega
      have hsub_le : ((idx.val - M : ℕ) : ℝ) ≤ (M : ℝ) - 1 := by
        exact_mod_cast (by omega : ((idx.val - M : ℕ) : ℤ) ≤ M - 1)
      have h1 : u ≤ -η * B := by
        have := hu.2; rw [hs] at this; linarith
      rw [abs_of_nonpos (by linarith)]; linarith
  have hseg_disj : Pairwise (fun i j : Fin (2 * M) => Disjoint (seg i) (seg j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro u hui huj
    by_cases hi : i.val < M <;> by_cases hj : j.val < M
    · have hsi : starts i = η * B + (i.val : ℝ) := by simp [starts, hi]
      have hsj : starts j = η * B + (j.val : ℝ) := by simp [starts, hj]
      simp only [seg, hsi, mem_Ico] at hui; simp only [seg, hsj, mem_Ico] at huj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
        linarith [hui.2, huj.1]
      · have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
        linarith [huj.2, hui.1]
    · have hsi : starts i = η * B + (i.val : ℝ) := by simp [starts, hi]
      have hsj : starts j = -(2 - η) * B + ((j.val - M : ℕ) : ℝ) := by simp [starts, hj]
      have hsub_le : ((j.val - M : ℕ) : ℝ) ≤ (M : ℝ) - 1 := by
        exact_mod_cast (by omega : ((j.val - M : ℕ) : ℤ) ≤ M - 1)
      simp only [seg, hsi, mem_Ico] at hui; simp only [seg, hsj, mem_Ico] at huj
      linarith [hui.1, huj.2, Nat.cast_nonneg (α := ℝ) i.val]
    · have hsi : starts i = -(2 - η) * B + ((i.val - M : ℕ) : ℝ) := by simp [starts, hi]
      have hsj : starts j = η * B + (j.val : ℝ) := by simp [starts, hj]
      have hsub_le : ((i.val - M : ℕ) : ℝ) ≤ (M : ℝ) - 1 := by
        exact_mod_cast (by omega : ((i.val - M : ℕ) : ℤ) ≤ M - 1)
      simp only [seg, hsi, mem_Ico] at hui; simp only [seg, hsj, mem_Ico] at huj
      linarith [huj.1, hui.2, Nat.cast_nonneg (α := ℝ) j.val]
    · have hsi : starts i = -(2 - η) * B + ((i.val - M : ℕ) : ℝ) := by simp [starts, hi]
      have hsj : starts j = -(2 - η) * B + ((j.val - M : ℕ) : ℝ) := by simp [starts, hj]
      simp only [seg, hsi, mem_Ico] at hui; simp only [seg, hsj, mem_Ico] at huj
      have hne : i.val - M ≠ j.val - M := by omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((i.val - M : ℕ) : ℝ) + 1 ≤ ((j.val - M : ℕ) : ℝ) := by exact_mod_cast hlt
        linarith [hui.2, huj.1]
      · have : ((j.val - M : ℕ) : ℝ) + 1 ≤ ((i.val - M : ℕ) : ℝ) := by exact_mod_cast hgt
        linarith [huj.2, hui.1]
  let U : Set ℝ := ⋃ idx : Fin (2 * M), seg idx
  let S : Set ℝ := U ∩ {u : ℝ | ‖F u‖ < B ^ (-γ)}
  let T : Set ℝ := U ∩ {u : ℝ | B ^ (-γ) ≤ ‖F u‖}
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion (fun _ => measurableSet_Ico)
  have hS_meas : MeasurableSet S :=
    hU_meas.inter (measurableSet_lt hFmeas measurable_const)
  have hT_meas : MeasurableSet T :=
    hU_meas.inter (measurableSet_le measurable_const hFmeas)
  have hU_vol : volume U = ENNReal.ofReal ((2 * M : ℕ) : ℝ) := by
    rw [measure_iUnion hseg_disj (fun _ => measurableSet_Ico)]
    simp only [seg, Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one, tsum_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ENNReal.ofReal_natCast]
  have hU_lt_top : volume U < ⊤ := by rw [hU_vol]; exact ENNReal.ofReal_lt_top
  have hST_union : S ∪ T = U := by
    ext u; simp only [S, T, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases lt_or_ge ‖F u‖ (B ^ (-γ)) with hlt | hge
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hge⟩
  have hST_disj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro u huS huT
    have h1 : ‖F u‖ < B ^ (-γ) := huS.2
    have h2 : B ^ (-γ) ≤ ‖F u‖ := huT.2
    linarith
  have hvol_add : volume S + volume T = volume U := by
    rw [← measure_union hST_disj hT_meas, hST_union]
  set L₀ : ℝ := (2 - θ - γ) * Real.log B + 2 * Real.log η
  have hT_lower : ∀ u ∈ T, L₀ ≤ max 0 (Real.log ((1 + u ^ 2) * ‖F u‖ / B ^ θ)) := by
    intro u hu
    rcases mem_iUnion.mp hu.1 with ⟨idx, hidx⟩
    have hu_abs : η * B ≤ |u| := hseg_abs idx u hidx
    have hu_sq : (η * B) ^ 2 ≤ 1 + u ^ 2 := by
      have h1 : (η * B) ^ 2 ≤ u ^ 2 := by
        rw [← sq_abs u]
        exact pow_le_pow_left₀ (by positivity) hu_abs 2
      linarith
    have hFu : B ^ (-γ) ≤ ‖F u‖ := hu.2
    have hrhs_pos : 0 < η ^ 2 * B ^ (2 - θ - γ) := by positivity
    have harg_le : η ^ 2 * B ^ (2 - θ - γ) ≤ (1 + u ^ 2) * ‖F u‖ / B ^ θ := by
      have hmul : (η * B) ^ 2 * B ^ (-γ) ≤ (1 + u ^ 2) * ‖F u‖ :=
        mul_le_mul hu_sq hFu (by positivity) (by positivity)
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ B ^ θ)
      refine le_trans (le_of_eq ?_) hdiv
      rw [mul_pow, mul_assoc, mul_div_assoc]
      congr 1
      rw [← Real.rpow_natCast B 2, ← Real.rpow_add hB_pos, ← Real.rpow_sub hB_pos]
      congr 1; norm_num; ring
    have hlog_eq : Real.log (η ^ 2 * B ^ (2 - θ - γ)) = L₀ := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hB_pos]
      unfold L₀; ring
    refine le_trans ?_ (le_max_right 0 _)
    rw [← hlog_eq]
    exact Real.log_le_log hrhs_pos harg_le
  have hT_lt_top : volume T < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_left) hU_lt_top
  have hT_int_bound : L₀ * (volume T).toReal ≤
      ∫ u : ℝ, max 0 (Real.log ((1 + u ^ 2) * ‖F u‖ / B ^ θ)) := by
    have h1 : (∫ _ in T, L₀) ≤ ∫ u in T, max 0 (Real.log ((1 + u ^ 2) * ‖F u‖ / B ^ θ)) :=
      setIntegral_mono_on (integrableOn_const hT_lt_top.ne) hFint.integrableOn hT_meas hT_lower
    have h2 : (∫ u in T, max 0 (Real.log ((1 + u ^ 2) * ‖F u‖ / B ^ θ))) ≤
        ∫ u : ℝ, max 0 (Real.log ((1 + u ^ 2) * ‖F u‖ / B ^ θ)) :=
      setIntegral_le_integral hFint (Eventually.of_forall fun _ => le_max_left _ _)
    rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] at h1
    exact h1.trans h2
  have hS_lt_top : volume S < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_left) hU_lt_top
  have htoReal_add : (volume S).toReal + (volume T).toReal = ((2 * M : ℕ) : ℝ) := by
    have := congrArg ENNReal.toReal hvol_add
    rw [ENNReal.toReal_add hS_lt_top.ne hT_lt_top.ne, hU_vol,
      ENNReal.toReal_ofReal (Nat.cast_nonneg _)] at this
    exact this
  have h2M_ge : (4 - 4 * η) * B - 2 ≤ ((2 * M : ℕ) : ℝ) := by
    push_cast; linarith
  have hS_real_ge : δ₁ * B ≤ (volume S).toReal := by
    have hT_ub : L₀ * (volume T).toReal ≤ (8 - 4 * θ - ε) * B * Real.log B :=
      hT_int_bound.trans hbudget
    have hU_lb : ((4 - 4 * η) * B - 2) * L₀ ≤ ((2 * M : ℕ) : ℝ) * L₀ :=
      mul_le_mul_of_nonneg_right h2M_ge hL0_pos.le
    have hS_mul : δ₁ * B * L₀ ≤ (volume S).toReal * L₀ := by
      have : (volume S).toReal * L₀ = ((2 * M : ℕ) : ℝ) * L₀ - L₀ * (volume T).toReal := by
        linear_combination L₀ * htoReal_add
      linarith
    exact le_of_mul_le_mul_right hS_mul hL0_pos
  have hS_decomp : volume S = ∑ idx : Fin (2 * M), volume (seg idx ∩ {u : ℝ | ‖F u‖ < B ^ (-γ)}) := by
    have hEq : S = ⋃ idx : Fin (2 * M), (seg idx ∩ {u : ℝ | ‖F u‖ < B ^ (-γ)}) := by
      simp only [S, U, iUnion_inter]
    rw [hEq, measure_iUnion]
    · rw [tsum_fintype]
    · intro i j hij
      exact (hseg_disj hij).mono inter_subset_left inter_subset_left
    · intro _
      exact measurableSet_Ico.inter (measurableSet_lt hFmeas measurable_const)
  have h2M_le : ((2 * M : ℕ) : ℝ) ≤ 4 * B := by
    push_cast; nlinarith
  have hex : ∃ idx : Fin (2 * M),
      ENNReal.ofReal δ₂ ≤ volume (seg idx ∩ {u : ℝ | ‖F u‖ < B ^ (-γ)}) := by
    by_contra! hall
    have hlt_real : ∀ idx : Fin (2 * M),
        (volume (seg idx ∩ {u : ℝ | ‖F u‖ < B ^ (-γ)})).toReal < δ₂ := fun idx =>
      ENNReal.toReal_lt_of_lt_ofReal (hall idx)
    have hfin : ∀ idx : Fin (2 * M), volume (seg idx ∩ {u : ℝ | ‖F u‖ < B ^ (-γ)}) ≠ ⊤ :=
      fun idx => ne_top_of_lt ((hall idx).trans ENNReal.ofReal_lt_top)
    have hsum_real : (volume S).toReal =
        ∑ idx : Fin (2 * M), (volume (seg idx ∩ {u : ℝ | ‖F u‖ < B ^ (-γ)})).toReal := by
      rw [hS_decomp, ENNReal.toReal_sum (fun idx _ => hfin idx)]
    have hsum_lt : (volume S).toReal < ∑ _idx : Fin (2 * M), δ₂ := by
      rw [hsum_real]
      exact Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun idx _ => hlt_real idx)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    have hle2 : ((2 * M : ℕ) : ℝ) * δ₂ ≤ δ₁ * B := by
      unfold δ₂; nlinarith
    linarith
  rcases hex with ⟨idx, hidx⟩
  refine ⟨starts idx, (hstarts_abs idx).1, (hstarts_abs idx).2, ?_⟩
  have htrans : volume (seg idx ∩ {u : ℝ | ‖F u‖ < B ^ (-γ)}) =
      volume {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ ‖F (starts idx + t)‖ < B ^ (-γ)} := by
    have hpre : {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ ‖F (starts idx + t)‖ < B ^ (-γ)} =
        (fun t => starts idx + t) ⁻¹' (seg idx ∩ {u : ℝ | ‖F u‖ < B ^ (-γ)}) := by
      ext t
      simp only [seg, mem_preimage, mem_inter_iff, mem_Ico, mem_ofPred_eq]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
    rw [hpre, MeasureTheory.measure_preimage_add]
  rw [htrans] at hidx
  refine hidx.trans (measure_mono ?_)
  intro t ht
  exact ⟨Ico_subset_Icc_self ht.1, ht.2⟩

/-!
### 2. Dirichlet series limit and boundary-vanishing contradiction
-/

def dirFn (d : ℕ → ℂ) (ω : ℂ) (ζ : ℂ) : ℂ :=
  (1 - (((2 : ℝ) ^ (-(101 / 100 : ℝ)) : ℝ) : ℂ) * ω * (2 : ℂ) ^ (-Complex.I * ζ)) *
    ∑' k : ℕ, d k * ((k + 1 : ℕ) : ℂ) ^ (-Complex.I * ζ)

private lemma norm_cpow_neg_I_mul (n : ℕ) (hn : 0 < n) (ζ : ℂ) :
    ‖(n : ℂ) ^ (-Complex.I * ζ)‖ = (n : ℝ) ^ ζ.im := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← Complex.ofReal_natCast n, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
  congr 1
  simp [Complex.mul_re]

private lemma norm_cpow_neg_I_mul_le_one (n : ℕ) (hn : 0 < n) {ζ : ℂ} (hζ : ζ.im ≤ 0) :
    ‖(n : ℂ) ^ (-Complex.I * ζ)‖ ≤ 1 := by
  rw [norm_cpow_neg_I_mul n hn ζ]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact Real.rpow_le_one_of_one_le_of_nonpos hn1 hζ

private lemma dirSum_eq_LSeries {d : ℕ → ℂ} {w : ℕ → ℝ} (hw : Summable w)
    (hd : ∀ k, ‖d k‖ ≤ w k) {ζ : ℂ} (hζ : ζ.im ≤ 0) :
    (∑' k : ℕ, d k * ((k + 1 : ℕ) : ℂ) ^ (-Complex.I * ζ)) =
      LSeries (fun n => if n = 0 then 0 else d (n - 1)) (Complex.I * ζ) := by
  let c : ℕ → ℂ := fun n => if n = 0 then 0 else d (n - 1)
  have hsumL : Summable (LSeries.term c (Complex.I * ζ)) := by
    have hdom : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else w (n - 1)) :=
      (summable_nat_add_iff 1).mp (by simpa using hw)
    refine hdom.of_norm_bounded fun n => ?_
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ite_false, c]
      have hre : 0 ≤ (Complex.I * ζ).re := by simp [hζ]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hpow : (1 : ℝ) ≤ (n : ℝ) ^ (Complex.I * ζ).re := Real.one_le_rpow hn1 hre
      exact (div_le_self (norm_nonneg _) hpow).trans (hd (n - 1))
  rw [LSeries, hsumL.tsum_eq_zero_add]
  have h0 : LSeries.term c (Complex.I * ζ) 0 = 0 := by simp [LSeries.term_def]
  rw [h0, zero_add]
  congr 1
  funext k
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k)]
  simp only [c, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
  rw [div_eq_mul_inv, ← Complex.cpow_neg, neg_mul]

private lemma dirFn_continuousOn {d : ℕ → ℂ} {w : ℕ → ℝ} (hw : Summable w)
    (hd : ∀ k, ‖d k‖ ≤ w k) (ω : ℂ) (b : ℝ) :
    ContinuousOn (dirFn d ω) {ζ : ℂ | -b ≤ ζ.im ∧ ζ.im ≤ 0} := by
  have h1 : ContinuousOn (fun ζ : ℂ =>
      1 - (((2 : ℝ) ^ (-(101 / 100 : ℝ)) : ℝ) : ℂ) * ω * (2 : ℂ) ^ (-Complex.I * ζ))
      {ζ : ℂ | -b ≤ ζ.im ∧ ζ.im ≤ 0} := by
    refine Continuous.continuousOn ?_
    refine continuous_const.sub (continuous_const.mul ?_)
    exact (continuous_const.mul continuous_id).const_cpow (.inl (by norm_num))
  have h2 : ContinuousOn (fun ζ : ℂ => ∑' k : ℕ, d k * ((k + 1 : ℕ) : ℂ) ^ (-Complex.I * ζ))
      {ζ : ℂ | -b ≤ ζ.im ∧ ζ.im ≤ 0} := by
    refine continuousOn_tsum (u := w) ?_ hw ?_
    · intro k
      refine Continuous.continuousOn ?_
      refine continuous_const.mul ?_
      exact (continuous_const.mul continuous_id).const_cpow
        (.inl (by exact_mod_cast Nat.succ_ne_zero k))
    · intro k ζ hζ
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (norm_cpow_neg_I_mul_le_one (k + 1) (Nat.succ_pos k) hζ.2)).trans (hd k)
  exact h1.mul h2

private lemma dirFn_differentiableOn {d : ℕ → ℂ} {w : ℕ → ℝ} (hw : Summable w)
    (hd : ∀ k, ‖d k‖ ≤ w k) (ω : ℂ) (b : ℝ) :
    DifferentiableOn ℂ (dirFn d ω) {ζ : ℂ | -b < ζ.im ∧ ζ.im < 0} := by
  let T : Set ℂ := {ζ : ℂ | -b < ζ.im ∧ ζ.im < 0}
  have h1 : DifferentiableOn ℂ (fun ζ : ℂ =>
      1 - (((2 : ℝ) ^ (-(101 / 100 : ℝ)) : ℝ) : ℂ) * ω * (2 : ℂ) ^ (-Complex.I * ζ)) T := by
    refine Differentiable.differentiableOn ?_
    refine (differentiable_const _).sub ((differentiable_const _).mul ?_)
    exact ((differentiable_const _).mul differentiable_id).const_cpow (.inl (by norm_num))
  have h2 : DifferentiableOn ℂ
      (fun ζ : ℂ => ∑' k : ℕ, d k * ((k + 1 : ℕ) : ℂ) ^ (-Complex.I * ζ)) T := by
    let c : ℕ → ℂ := fun n => if n = 0 then 0 else d (n - 1)
    have hLsum : LSeriesSummable c 0 := by
      have hdom : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else w (n - 1)) :=
        (summable_nat_add_iff 1).mp (by simpa using hw)
      refine hdom.of_norm_bounded fun n => ?_
      rw [LSeries.norm_term_eq]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ite_false, c, Complex.zero_re, Real.rpow_zero, div_one]
        exact hd (n - 1)
    have habs : LSeries.abscissaOfAbsConv c ≤ (0 : EReal) := hLsum.abscissaOfAbsConv_le
    intro ζ hζ
    have hre : (0 : ℝ) < (Complex.I * ζ).re := by simp [hζ.2]
    have hlt : LSeries.abscissaOfAbsConv c < ((Complex.I * ζ).re : EReal) :=
      habs.trans_lt (EReal.coe_lt_coe_iff.mpr hre)
    have hd_L : DifferentiableAt ℂ (fun z => LSeries c (Complex.I * z)) ζ :=
      (LSeries_hasDerivAt hlt).differentiableAt.comp ζ
        ((differentiableAt_const Complex.I).mul differentiableAt_id)
    refine hd_L.differentiableWithinAt.congr (fun z hz => dirSum_eq_LSeries hw hd hz.2.le)
      (dirSum_eq_LSeries hw hd hζ.2.le)
  exact h1.mul h2

private lemma dirFn_bounded {d : ℕ → ℂ} {w : ℕ → ℝ} (hw : Summable w)
    (hd : ∀ k, ‖d k‖ ≤ w k) {ω : ℂ} (hω : ‖ω‖ ≤ 1) :
    ∀ ζ : ℂ, ζ.im ≤ 0 → ‖dirFn d ω ζ‖ ≤ 2 * (∑' k : ℕ, w k) := by
  intro ζ hζ
  unfold dirFn
  rw [norm_mul]
  have hfac : ‖1 - (((2 : ℝ) ^ (-(101 / 100 : ℝ)) : ℝ) : ℂ) * ω * (2 : ℂ) ^ (-Complex.I * ζ)‖ ≤ 2 := by
    have h2pow : (2 : ℝ) ^ (-(101 / 100 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have h2pos : 0 ≤ (2 : ℝ) ^ (-(101 / 100 : ℝ)) := by positivity
    have hnorm2 : ‖(2 : ℂ) ^ (-Complex.I * ζ)‖ ≤ 1 :=
      norm_cpow_neg_I_mul_le_one 2 (by norm_num) hζ
    calc
      ‖1 - (((2 : ℝ) ^ (-(101 / 100 : ℝ)) : ℝ) : ℂ) * ω * (2 : ℂ) ^ (-Complex.I * ζ)‖
          ≤ ‖(1 : ℂ)‖ + ‖(((2 : ℝ) ^ (-(101 / 100 : ℝ)) : ℝ) : ℂ) * ω * (2 : ℂ) ^ (-Complex.I * ζ)‖ :=
            norm_sub_le _ _
      _ = 1 + (2 : ℝ) ^ (-(101 / 100 : ℝ)) * ‖ω‖ * ‖(2 : ℂ) ^ (-Complex.I * ζ)‖ := by
            rw [norm_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2pos]
      _ ≤ 1 + 1 * 1 * 1 := by
            gcongr
      _ = 2 := by norm_num
  have hsum : ‖∑' k : ℕ, d k * ((k + 1 : ℕ) : ℂ) ^ (-Complex.I * ζ)‖ ≤ ∑' k : ℕ, w k := by
    have hterm_le : ∀ k : ℕ, ‖d k * ((k + 1 : ℕ) : ℂ) ^ (-Complex.I * ζ)‖ ≤ w k := fun k => by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (norm_cpow_neg_I_mul_le_one (k + 1) (Nat.succ_pos k) hζ)).trans (hd k)
    have hterm_sum : Summable (fun k : ℕ => ‖d k * ((k + 1 : ℕ) : ℂ) ^ (-Complex.I * ζ)‖) :=
      hw.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
    exact (norm_tsum_le_tsum_norm hterm_sum).trans (Summable.tsum_le_tsum hterm_le hterm_sum hw)
  exact mul_le_mul hfac hsum (norm_nonneg _) (by norm_num)

private lemma dirFn_exists_ne_zero {d : ℕ → ℂ} {w : ℕ → ℝ} (hw : Summable w)
    (hd : ∀ k, ‖d k‖ ≤ w k) {ω : ℂ} (hω : ‖ω‖ ≤ 1) {k₀ : ℕ} (hk₀ : d k₀ ≠ 0) :
    ∃ y : ℝ, 0 < y ∧ dirFn d ω (-Complex.I * (y : ℂ)) ≠ 0 := by
  let c : ℕ → ℂ := fun n => if n = 0 then 0 else d (n - 1)
  have hLsum : LSeriesSummable c 0 := by
    have hdom : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else w (n - 1)) :=
      (summable_nat_add_iff 1).mp (by simpa using hw)
    refine hdom.of_norm_bounded fun n => ?_
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ite_false, c, Complex.zero_re, Real.rpow_zero, div_one]
      exact hd (n - 1)
  have habs : LSeries.abscissaOfAbsConv c ≠ ⊤ :=
    (hLsum.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top 0)).ne
  by_contra! hall
  have hev : (fun x : ℝ => LSeries c (x : ℂ)) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have h0 := hall y hy
    have hζ : (-Complex.I * (y : ℂ)).im ≤ 0 := by simp [hy.le]
    have hIz : Complex.I * (-Complex.I * (y : ℂ)) = (y : ℂ) := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [dirFn, dirSum_eq_LSeries hw hd hζ, hIz] at h0
    have hfac_ne : 1 - (((2 : ℝ) ^ (-(101 / 100 : ℝ)) : ℝ) : ℂ) * ω *
        (2 : ℂ) ^ (-Complex.I * (-Complex.I * (y : ℂ))) ≠ 0 := by
      intro heq
      have hnorm_lt : ‖(((2 : ℝ) ^ (-(101 / 100 : ℝ)) : ℝ) : ℂ) * ω *
          (2 : ℂ) ^ (-Complex.I * (-Complex.I * (y : ℂ)))‖ < 1 := by
        have h2lt : (2 : ℝ) ^ (-(101 / 100 : ℝ)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
        have h2pos : 0 ≤ (2 : ℝ) ^ (-(101 / 100 : ℝ)) := by positivity
        have hnorm2 : ‖(2 : ℂ) ^ (-Complex.I * (-Complex.I * (y : ℂ)))‖ ≤ 1 :=
          norm_cpow_neg_I_mul_le_one 2 (by norm_num) hζ
        calc
          ‖(((2 : ℝ) ^ (-(101 / 100 : ℝ)) : ℝ) : ℂ) * ω *
              (2 : ℂ) ^ (-Complex.I * (-Complex.I * (y : ℂ)))‖
              = (2 : ℝ) ^ (-(101 / 100 : ℝ)) * ‖ω‖ *
                  ‖(2 : ℂ) ^ (-Complex.I * (-Complex.I * (y : ℂ)))‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2pos]
          _ ≤ (2 : ℝ) ^ (-(101 / 100 : ℝ)) * 1 * 1 := by gcongr
          _ < 1 := by linarith
      rw [sub_eq_zero] at heq
      rw [← heq, norm_one] at hnorm_lt
      exact lt_irrefl 1 hnorm_lt
    exact (mul_eq_zero.mp h0).resolve_left hfac_ne
  have hzero := ((LSeries_eventually_eq_zero_iff'.mp hev).resolve_right habs) (k₀ + 1) (Nat.succ_ne_zero k₀)
  simp only [c, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hzero
  exact hk₀ hzero

lemma dirichlet_limit_contradiction
    {w : ℕ → ℝ} (hw : Summable w) (hw_nn : ∀ k, 0 ≤ w k)
    {d : ℕ → ℕ → ℂ} {ω : ℕ → ℂ} {N : ℕ → ℕ}
    {E : ℕ → Set ℝ} {k₀ : ℕ} {m₀ δ₂ : ℝ}
    (hm₀ : 0 < m₀) (hδ₂ : 0 < δ₂)
    (hN : Tendsto N atTop atTop)
    (hω : ∀ n, ‖ω n‖ ≤ 1)
    (hd_le : ∀ n k, k < N n → ‖d n k‖ ≤ w k)
    (hd_tail : Tendsto (fun n => ∑' k : ℕ, if N n ≤ k then ‖d n k‖ else 0) atTop (𝓝 0))
    (hd_sum : ∀ n, Summable (fun k : ℕ => ‖d n k‖))
    (hd_k₀ : ∀ n, m₀ ≤ ‖d n k₀‖)
    (hE_sub : ∀ n, E n ⊆ Icc (0 : ℝ) 1)
    (hE_vol : ∀ n, ENNReal.ofReal δ₂ ≤ volume (E n))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ E n, ‖dirFn (d n) (ω n) (t : ℂ)‖ < ε) :
    False := by
  -- Truncate d n to k < N n so every coordinate lies in the compact product ∏ closedBall 0 (w k)
  let d' : ℕ → ℕ → ℂ := fun n k => if k < N n then d n k else 0
  have hd'_le : ∀ n k, ‖d' n k‖ ≤ w k := by
    intro n k
    by_cases h : k < N n
    · simp only [d', h, ite_true]; exact hd_le n k h
    · simp only [d', h, ite_false, norm_zero]; exact hw_nn k
  let X : Set (ℕ → ℂ) := Set.pi univ (fun k => closedBall (0 : ℂ) (w k))
  have hcomp : IsCompact (X ×ˢ closedBall (0 : ℂ) 1) :=
    (isCompact_univ_pi (fun k => isCompact_closedBall (0 : ℂ) (w k))).prod
      (isCompact_closedBall (0 : ℂ) 1)
  have hmem : ∀ n, (d' n, ω n) ∈ X ×ˢ closedBall (0 : ℂ) 1 := fun n =>
    ⟨fun k _ => by simpa [mem_closedBall, dist_zero_right] using hd'_le n k,
     by simpa [mem_closedBall, dist_zero_right] using hω n⟩
  obtain ⟨⟨dlim, ωlim⟩, ⟨hdlim_mem, hωlim_mem⟩, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hmem
  have hdlim : ∀ k, ‖dlim k‖ ≤ w k := fun k => by
    simpa [mem_closedBall, dist_zero_right] using hdlim_mem k (mem_univ k)
  have hωlim : ‖ωlim‖ ≤ 1 := by
    simpa [mem_closedBall, dist_zero_right] using hωlim_mem
  have hdlim_tend : Tendsto (fun j => d' (φ j)) atTop (𝓝 dlim) :=
    (continuous_fst.tendsto (dlim, ωlim)).comp hlim
  have hωlim_tend : Tendsto (fun j => ω (φ j)) atTop (𝓝 ωlim) :=
    (continuous_snd.tendsto (dlim, ωlim)).comp hlim
  -- Show dlim k₀ ≠ 0 since eventually k₀ < N (φ j), hence d' (φ j) k₀ = d (φ j) k₀
  have hdlim_k₀ : dlim k₀ ≠ 0 := by
    have hnorm_lim : Tendsto (fun j => ‖d' (φ j) k₀‖) atTop (𝓝 ‖dlim k₀‖) :=
      ((tendsto_pi_nhds.mp hdlim_tend) k₀).norm
    have hev : ∀ᶠ j in atTop, m₀ ≤ ‖d' (φ j) k₀‖ := by
      filter_upwards [(hN.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop k₀)] with j hj
      have hk : k₀ < N (φ j) := hj
      have heq : d' (φ j) k₀ = d (φ j) k₀ := by simp [d', hk]
      rw [heq]
      exact hd_k₀ (φ j)
    have hge : m₀ ≤ ‖dlim k₀‖ := ge_of_tendsto hnorm_lim hev
    exact norm_pos_iff.mp (lt_of_lt_of_le hm₀ hge)
  -- Show uniform convergence on ℝ: sup_{t : ℝ} ‖dirFn (d (φ j)) (ω (φ j)) t - dirFn dlim ωlim t‖ → 0
  have hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t : ℝ,
      ‖dirFn (d (φ j)) (ω (φ j)) (t : ℂ) - dirFn dlim ωlim (t : ℂ)‖ < ε := by
    intro ε hε
    -- First show ∑' k, ‖d (φ j) k - dlim k‖ → 0
    have hdiff_d' : Tendsto (fun j => ∑' k : ℕ, ‖d' (φ j) k - dlim k‖) atTop (𝓝 0) := by
      have h0 := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
        (f := fun j k => ‖d' (φ j) k - dlim k‖) (g := fun _ => (0 : ℝ))
        (bound := fun k => 2 * w k) (hw.mul_left 2)
        (fun k => by
          have hk := (tendsto_pi_nhds.mp hdlim_tend) k
          simpa using (hk.sub (tendsto_const_nhds (x := dlim k))).norm)
        (Eventually.of_forall fun j k => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          calc ‖d' (φ j) k - dlim k‖ ≤ ‖d' (φ j) k‖ + ‖dlim k‖ := norm_sub_le _ _
            _ ≤ w k + w k := add_le_add (hd'_le (φ j) k) (hdlim k)
            _ = 2 * w k := by ring)
      simpa using h0
    have htail_sub : Tendsto (fun j => ∑' k : ℕ, if N (φ j) ≤ k then ‖d (φ j) k‖ else 0)
        atTop (𝓝 0) := hd_tail.comp hφ.tendsto_atTop
    have hdiff_d : Tendsto (fun j => ∑' k : ℕ, ‖d (φ j) k - dlim k‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun j => tsum_nonneg fun k => norm_nonneg _) (fun j => ?_)
        (by simpa using hdiff_d'.add htail_sub)
      have hs1 : Summable (fun k : ℕ => ‖d' (φ j) k - dlim k‖) :=
        (hw.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
          calc ‖d' (φ j) k - dlim k‖ ≤ ‖d' (φ j) k‖ + ‖dlim k‖ := norm_sub_le _ _
            _ ≤ w k + w k := add_le_add (hd'_le (φ j) k) (hdlim k)
            _ = 2 * w k := by ring)
      have hs2 : Summable (fun k : ℕ => if N (φ j) ≤ k then ‖d (φ j) k‖ else 0) :=
        (hd_sum (φ j)).of_nonneg_of_le (fun k => by split_ifs <;> positivity)
          (fun k => by split_ifs <;> [exact le_rfl; exact norm_nonneg _])
      rw [← hs1.tsum_add hs2]
      refine Summable.tsum_le_tsum (fun k => ?_) ?_ (hs1.add hs2)
      · by_cases hk : k < N (φ j)
        · have hge : ¬ N (φ j) ≤ k := not_le.mpr hk
          simp [d', hk, hge]
        · have hge : N (φ j) ≤ k := le_of_not_gt hk
          simp only [d', hk, ite_false, hge, ite_true, zero_sub, norm_neg]
          linarith [norm_sub_le (d (φ j) k) (dlim k)]
      · refine (hs1.add hs2).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        by_cases hk : k < N (φ j)
        · have hge : ¬ N (φ j) ≤ k := not_le.mpr hk
          simp [d', hk, hge]
        · have hge : N (φ j) ≤ k := le_of_not_gt hk
          simp only [d', hk, ite_false, hge, ite_true, zero_sub, norm_neg]
          linarith [norm_sub_le (d (φ j) k) (dlim k)]
    -- Now bound ‖dirFn (d (φ j)) (ω (φ j)) t - dirFn dlim ωlim t‖ uniformly in t : ℝ
    set S_w : ℝ := ∑' k : ℕ, w k
    have hSw_nn : 0 ≤ S_w := tsum_nonneg hw_nn
    have hcomb : Tendsto (fun j => 2 * (∑' k : ℕ, ‖d (φ j) k - dlim k‖) +
        ‖ω (φ j) - ωlim‖ * S_w) atTop (𝓝 0) := by
      have h1 := hdiff_d.const_mul 2
      have h2 := (hωlim_tend.sub (tendsto_const_nhds (x := ωlim))).norm.mul_const S_w
      simpa using h1.add h2
    filter_upwards [hcomb.eventually (gt_mem_nhds hε)] with j hj t
    -- Split (A₁ * B₁ - A₂ * B₂) = A₁ * (B₁ - B₂) + (A₁ - A₂) * B₂
    let A₁ : ℂ := 1 - (((2 : ℝ) ^ (-(101 / 100 : ℝ)) : ℝ) : ℂ) * ω (φ j) *
      (2 : ℂ) ^ (-Complex.I * (t : ℂ))
    let A₂ : ℂ := 1 - (((2 : ℝ) ^ (-(101 / 100 : ℝ)) : ℝ) : ℂ) * ωlim *
      (2 : ℂ) ^ (-Complex.I * (t : ℂ))
    let B₁ : ℂ := ∑' k : ℕ, d (φ j) k * ((k + 1 : ℕ) : ℂ) ^ (-Complex.I * (t : ℂ))
    let B₂ : ℂ := ∑' k : ℕ, dlim k * ((k + 1 : ℕ) : ℂ) ^ (-Complex.I * (t : ℂ))
    change ‖A₁ * B₁ - A₂ * B₂‖ < ε
    have hsplit : A₁ * B₁ - A₂ * B₂ = A₁ * (B₁ - B₂) + (A₁ - A₂) * B₂ := by ring
    rw [hsplit]
    have ht_im : ((t : ℂ)).im ≤ 0 := by simp
    have hA1 : ‖A₁‖ ≤ 2 := by
      have h2le : (2 : ℝ) ^ (-(101 / 100 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      have h2pos : 0 ≤ (2 : ℝ) ^ (-(101 / 100 : ℝ)) := by positivity
      have h2c : ‖(2 : ℂ) ^ (-Complex.I * (t : ℂ))‖ ≤ 1 :=
        norm_cpow_neg_I_mul_le_one 2 (by norm_num) ht_im
      calc ‖A₁‖ ≤ ‖(1 : ℂ)‖ + ‖(((2 : ℝ) ^ (-(101 / 100 : ℝ)) : ℝ) : ℂ) * ω (φ j) *
              (2 : ℂ) ^ (-Complex.I * (t : ℂ))‖ := norm_sub_le _ _
        _ = 1 + (2 : ℝ) ^ (-(101 / 100 : ℝ)) * ‖ω (φ j)‖ * ‖(2 : ℂ) ^ (-Complex.I * (t : ℂ))‖ := by
              rw [norm_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2pos]
        _ ≤ 1 + 1 * 1 * 1 := by gcongr; exact hω (φ j)
        _ = 2 := by norm_num
    have hA_diff : ‖A₁ - A₂‖ ≤ ‖ω (φ j) - ωlim‖ := by
      have hsub : A₁ - A₂ = -((((2 : ℝ) ^ (-(101 / 100 : ℝ)) : ℝ) : ℂ) *
          (ω (φ j) - ωlim) * (2 : ℂ) ^ (-Complex.I * (t : ℂ))) := by unfold A₁ A₂; ring
      rw [hsub, norm_neg, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (-(101 / 100 : ℝ)))]
      have h2le : (2 : ℝ) ^ (-(101 / 100 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      have h2c : ‖(2 : ℂ) ^ (-Complex.I * (t : ℂ))‖ ≤ 1 :=
        norm_cpow_neg_I_mul_le_one 2 (by norm_num) ht_im
      calc (2 : ℝ) ^ (-(101 / 100 : ℝ)) * ‖ω (φ j) - ωlim‖ * ‖(2 : ℂ) ^ (-Complex.I * (t : ℂ))‖
          ≤ 1 * ‖ω (φ j) - ωlim‖ * 1 := by gcongr
        _ = ‖ω (φ j) - ωlim‖ := by ring
    have hB1_sum : Summable (fun k : ℕ => d (φ j) k * ((k + 1 : ℕ) : ℂ) ^ (-Complex.I * (t : ℂ))) :=
      (hd_sum (φ j)).of_norm_bounded fun k => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (norm_cpow_neg_I_mul_le_one (k + 1) (Nat.succ_pos k) ht_im)
    have hB2_sum : Summable (fun k : ℕ => dlim k * ((k + 1 : ℕ) : ℂ) ^ (-Complex.I * (t : ℂ))) :=
      hw.of_norm_bounded fun k => by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (norm_cpow_neg_I_mul_le_one (k + 1) (Nat.succ_pos k) ht_im)).trans (hdlim k)
    have hB_diff : ‖B₁ - B₂‖ ≤ ∑' k : ℕ, ‖d (φ j) k - dlim k‖ := by
      have hsub : B₁ - B₂ =
          ∑' k : ℕ, (d (φ j) k - dlim k) * ((k + 1 : ℕ) : ℂ) ^ (-Complex.I * (t : ℂ)) := by
        unfold B₁ B₂
        rw [← hB1_sum.tsum_sub hB2_sum]
        congr 1; funext k; ring
      rw [hsub]
      have hsum_norm : Summable (fun k : ℕ => ‖d (φ j) k - dlim k‖) :=
        ((hd_sum (φ j)).add hw).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k =>
          (norm_sub_le _ _).trans (add_le_add le_rfl (hdlim k)))
      have hterm_le : ∀ k : ℕ,
          ‖(d (φ j) k - dlim k) * ((k + 1 : ℕ) : ℂ) ^ (-Complex.I * (t : ℂ))‖ ≤
            ‖d (φ j) k - dlim k‖ := fun k => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (norm_cpow_neg_I_mul_le_one (k + 1) (Nat.succ_pos k) ht_im)
      have hterm_sum : Summable (fun k : ℕ =>
          ‖(d (φ j) k - dlim k) * ((k + 1 : ℕ) : ℂ) ^ (-Complex.I * (t : ℂ))‖) :=
        hsum_norm.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
      exact (norm_tsum_le_tsum_norm hterm_sum).trans
        (Summable.tsum_le_tsum hterm_le hterm_sum hsum_norm)
    have hB2_le : ‖B₂‖ ≤ S_w := by
      refine (norm_tsum_le_tsum_norm hB2_sum.norm).trans ?_
      refine Summable.tsum_le_tsum (fun k => ?_) hB2_sum.norm hw
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (norm_cpow_neg_I_mul_le_one (k + 1) (Nat.succ_pos k) ht_im)).trans (hdlim k)
    calc ‖A₁ * (B₁ - B₂) + (A₁ - A₂) * B₂‖
        ≤ ‖A₁‖ * ‖B₁ - B₂‖ + ‖A₁ - A₂‖ * ‖B₂‖ := by
          simpa [norm_mul] using norm_add_le (A₁ * (B₁ - B₂)) ((A₁ - A₂) * B₂)
      _ ≤ 2 * (∑' k : ℕ, ‖d (φ j) k - dlim k‖) + ‖ω (φ j) - ωlim‖ * S_w := by
          gcongr
      _ < ε := hj
  -- Now deduce volume {t ∈ Icc 0 1 | dirFn dlim ωlim t = 0} ≥ δ₂ > 0
  let U : ℕ → Set ℝ := fun m => {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧
    ‖dirFn dlim ωlim (t : ℂ)‖ < 1 / ((m + 1 : ℕ) : ℝ)}
  have hU_ge : ∀ m : ℕ, ENNReal.ofReal δ₂ ≤ volume (U m) := by
    intro m
    have hpos : (0 : ℝ) < 1 / (2 * ((m + 1 : ℕ) : ℝ)) := by positivity
    have h1 := hunif _ hpos
    have h2 : ∀ᶠ j in atTop, ∀ t ∈ E (φ j),
        ‖dirFn (d (φ j)) (ω (φ j)) (t : ℂ)‖ < 1 / (2 * ((m + 1 : ℕ) : ℝ)) :=
      hφ.tendsto_atTop.eventually (hsmall _ hpos)
    rcases (h1.and h2).exists with ⟨j, hj1, hj2⟩
    refine (hE_vol (φ j)).trans (measure_mono fun t ht => ?_)
    refine ⟨hE_sub (φ j) ht, ?_⟩
    have ha := hj1 t
    have hb := hj2 t ht
    have htri : ‖dirFn dlim ωlim (t : ℂ)‖ ≤
        ‖dirFn (d (φ j)) (ω (φ j)) (t : ℂ)‖ +
        ‖dirFn (d (φ j)) (ω (φ j)) (t : ℂ) - dirFn dlim ωlim (t : ℂ)‖ := by
      have := norm_sub_le (dirFn (d (φ j)) (ω (φ j)) (t : ℂ))
        (dirFn (d (φ j)) (ω (φ j)) (t : ℂ) - dirFn dlim ωlim (t : ℂ))
      simpa using this
    have hhalf : 1 / (2 * ((m + 1 : ℕ) : ℝ)) + 1 / (2 * ((m + 1 : ℕ) : ℝ)) =
        1 / ((m + 1 : ℕ) : ℝ) := by ring
    linarith
  have hU_anti : Antitone U := by
    intro m₁ m₂ hm t ht
    refine ⟨ht.1, ht.2.trans_le ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  have hcont_R : Continuous (fun t : ℝ => ‖dirFn dlim ωlim (t : ℂ)‖) := by
    have hcontS := dirFn_continuousOn hw hdlim ωlim 1
    have hcompC : Continuous (fun t : ℝ => dirFn dlim ωlim (t : ℂ)) :=
      hcontS.comp_continuous Complex.continuous_ofReal (fun t => by simp)
    exact hcompC.norm
  have hU_meas : ∀ m, NullMeasurableSet (U m) volume := fun m =>
    (measurableSet_Icc.inter (measurableSet_lt hcont_R.measurable measurable_const)).nullMeasurableSet
  have hU0_fin : volume (U 0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (fun t ht => ht.1))
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne
  have hInter_eq : (⋂ m : ℕ, U m) = {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ dirFn dlim ωlim (t : ℂ) = 0} := by
    ext t
    simp only [U, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨(h 0).1, norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))⟩
      by_contra! hpos
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      exact not_lt_of_ge hm.le (by simpa [Nat.cast_add, Nat.cast_one] using (h m).2)
    · rintro ⟨ht1, ht0⟩ m
      exact ⟨ht1, by rw [ht0, norm_zero]; positivity⟩
  have hvol_zero_ge : ENNReal.ofReal δ₂ ≤
      volume {t : ℝ | dirFn dlim ωlim (t : ℂ) = 0} := by
    have htend := MeasureTheory.tendsto_measure_iInter_atTop hU_meas hU_anti ⟨0, hU0_fin⟩
    have hlim_ge : ENNReal.ofReal δ₂ ≤ volume (⋂ m : ℕ, U m) :=
      ge_of_tendsto htend (Eventually.of_forall hU_ge)
    rw [hInter_eq] at hlim_ge
    exact hlim_ge.trans (measure_mono fun t ht => ht.2)
  -- Now contradict via FixedEvenStripTwoBoundaryLogarithms!
  obtain ⟨y, hy_pos, hne⟩ := dirFn_exists_ne_zero hw hdlim hωlim hdlim_k₀
  have hstrip := Conjectures.Goldbach.FixedEvenStripTwoBoundaryLogarithms
    (2 * y) (1 / 2) 0 (dirFn dlim ωlim)
    (by linarith) (by norm_num) (by norm_num)
    (dirFn_continuousOn hw hdlim ωlim (2 * y))
    (dirFn_differentiableOn hw hdlim ωlim (2 * y))
    ⟨2 * (∑' k : ℕ, w k), fun ζ hζ => dirFn_bounded hw hdlim hωlim ζ hζ.2⟩
    (by
      dsimp only
      have harg : (((0 + 0 : ℝ) : ℂ) - Complex.I * ((1 / 2 * (2 * y) : ℝ) : ℂ)) =
          -Complex.I * (y : ℂ) := by push_cast; ring
      rw [harg]
      exact hne)
  have hvol0 : volume {t : ℝ | dirFn dlim ωlim (t : ℂ) = 0} = 0 := by
    have h := hstrip.2.2.2.2.1
    simpa only [zero_add, Complex.ofReal_zero, mul_zero, sub_zero] using h
  rw [hvol0] at hvol_zero_ge
  have hpos_enn : (0 : ℝ≥0∞) < ENNReal.ofReal δ₂ := ENNReal.ofReal_pos.mpr hδ₂
  exact not_lt_of_ge hvol_zero_ge hpos_enn

end FixedEvenDirectSpectrumBudgetCentralCount.Limit
