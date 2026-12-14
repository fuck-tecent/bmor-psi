import Conjectures.Tfc.Tf049.Defs

open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.RadialBoundary
open scoped ENNReal

noncomputable section
namespace TF049

/-! ### Auxiliary kernel, radial lintegral, and decay helpers -/

private lemma coeff_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (hαN : α < (N : ℝ)) :
    0 < TF046M.coeff N α := by
  unfold TF046M.coeff
  have h1 : 0 < Real.Gamma (((N : ℝ) - α) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

private lemma K_eq_coeff_mul {N : ℕ} {α : ℝ} (hαN : α < (N : ℝ)) (z : X N) :
    K N α z = TF046M.coeff N α * ‖z‖ ^ (α - (N : ℝ)) := by
  change TF046.riesz N α z = TF046M.coeff N α * ‖z‖ ^ (α - (N : ℝ))
  unfold TF046.riesz TF046M.coeff
  by_cases hz : z = 0
  · subst hz
    simp only [ite_true, norm_zero]
    rw [Real.zero_rpow (by linarith : α - (N : ℝ) ≠ 0), mul_zero]
  · simp only [hz, ite_false]

private lemma K_nonneg {N : ℕ} {α : ℝ} (hα : 0 < α) (hαN : α < (N : ℝ)) (z : X N) :
    0 ≤ K N α z :=
  TF046S.riesz_pos hα hαN z

private lemma powCut_nonneg {N : ℕ} (t : ℝ) (s : Set ℝ) (x : X N) :
    0 ≤ TF046M.powCut N t s x := by
  unfold TF046M.powCut
  split
  · exact le_rfl
  · by_cases hx : ‖x‖ ∈ s
    · rw [Set.indicator_of_mem hx]
      exact Real.rpow_nonneg (norm_nonneg x) _
    · rw [Set.indicator_of_notMem hx]

private lemma lintegral_norm_rpow_eq_powCut {N : ℕ} (hN : 2 ≤ N) (t : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ x in {x : X N | ‖x‖ ∈ s}, ENNReal.ofReal (‖x‖ ^ (t - (N : ℝ)))) =
      ∫⁻ x : X N, ENNReal.ofReal (TF046M.powCut N t s x) := by
  let _ : NeZero N := ⟨by omega⟩
  have hS : MeasurableSet {x : X N | ‖x‖ ∈ s} := measurableSet_preimage measurable_norm hs
  rw [← lintegral_indicator hS]
  apply lintegral_congr_ae
  have hae : ∀ᵐ x : X N ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hae] with x hx
  unfold TF046M.powCut
  simp only [hx, ite_false]
  by_cases hmem : ‖x‖ ∈ s
  · simp [Set.indicator_of_mem, hmem]
  · simp [Set.indicator_of_notMem, hmem]

private lemma lintegral_norm_rpow_Iic {N : ℕ} (hN : 2 ≤ N) {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) :
    (∫⁻ x in {x : X N | ‖x‖ ≤ r}, ENNReal.ofReal (‖x‖ ^ (t - (N : ℝ)))) =
      ENNReal.ofReal (TF046M.area N * r ^ t / t) := by
  have hval : (∫ x : X N, TF046M.powCut N t (Iic r) x) = TF046M.area N * r ^ t / t := by
    rw [TF046M.cut_int hN t measurableSet_Iic]
    have hset : Ioi (0 : ℝ) ∩ Iic r = Ioc 0 r := rfl
    rw [hset]
    have hi := integral_rpow (a := (0 : ℝ)) (b := r) (r := t - 1) (Or.inl (by linarith))
    rw [intervalIntegral.integral_of_le hr.le, sub_add_cancel, Real.zero_rpow ht.ne',
      sub_zero] at hi
    rw [hi]
    ring
  have hpos : 0 < TF046M.area N * r ^ t / t := by
    have ha := TF046M.area_pos hN
    positivity
  have hint : Integrable (TF046M.powCut N t (Iic r)) volume := by
    by_contra hnot
    exact hpos.ne' (hval.symm.trans (integral_undef hnot))
  have hl : (∫⁻ x : X N, ENNReal.ofReal (TF046M.powCut N t (Iic r) x)) =
      ENNReal.ofReal (TF046M.area N * r ^ t / t) := by
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (.of_forall (powCut_nonneg t (Iic r)))]
  simpa [Set.mem_Iic] using (lintegral_norm_rpow_eq_powCut hN t measurableSet_Iic).trans hl

private lemma lintegral_norm_rpow_Iio {N : ℕ} (hN : 2 ≤ N) {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) :
    (∫⁻ x in {x : X N | ‖x‖ < r}, ENNReal.ofReal (‖x‖ ^ (t - (N : ℝ)))) ≤
      ENNReal.ofReal (TF046M.area N * r ^ t / t) := by
  calc
    (∫⁻ x in {x : X N | ‖x‖ < r}, ENNReal.ofReal (‖x‖ ^ (t - (N : ℝ))))
      ≤ ∫⁻ x in {x : X N | ‖x‖ ≤ r}, ENNReal.ofReal (‖x‖ ^ (t - (N : ℝ))) :=
        lintegral_mono_set fun x (hx : ‖x‖ < r) => hx.le
    _ = ENNReal.ofReal (TF046M.area N * r ^ t / t) := lintegral_norm_rpow_Iic hN ht hr

private lemma lintegral_norm_rpow_Ici {N : ℕ} (hN : 2 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) :
    (∫⁻ x in {x : X N | r ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ (-s - (N : ℝ)))) =
      ENNReal.ofReal (TF046M.area N * r ^ (-s) / s) := by
  have hval : (∫ x : X N, TF046M.powCut N (-s) (Ici r) x) =
      TF046M.area N * r ^ (-s) / s := by
    rw [TF046M.cut_int hN (-s) measurableSet_Ici]
    have hsub : Ici r ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hr hx
    rw [inter_eq_right.mpr hsub, integral_Ici_eq_integral_Ioi,
      integral_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) hr, sub_add_cancel,
      neg_div_neg_eq]
    ring
  have hpos : 0 < TF046M.area N * r ^ (-s) / s := by
    have ha := TF046M.area_pos hN
    positivity
  have hint : Integrable (TF046M.powCut N (-s) (Ici r)) volume := by
    by_contra hnot
    exact hpos.ne' (hval.symm.trans (integral_undef hnot))
  have hl : (∫⁻ x : X N, ENNReal.ofReal (TF046M.powCut N (-s) (Ici r) x)) =
      ENNReal.ofReal (TF046M.area N * r ^ (-s) / s) := by
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (.of_forall (powCut_nonneg (-s) (Ici r)))]
  simpa [Set.mem_Ici] using (lintegral_norm_rpow_eq_powCut hN (-s) measurableSet_Ici).trans hl

private lemma lintegral_sub_norm_rpow_Iic {N : ℕ} (hN : 2 ≤ N) {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (y : X N) :
    (∫⁻ x in {x : X N | ‖x - y‖ ≤ r}, ENNReal.ofReal (‖x - y‖ ^ (t - (N : ℝ)))) =
      ENNReal.ofReal (TF046M.area N * r ^ t / t) := by
  have hS : MeasurableSet {z : X N | ‖z‖ ≤ r} :=
    measurableSet_preimage measurable_norm measurableSet_Iic
  have hSy : MeasurableSet {x : X N | ‖x - y‖ ≤ r} :=
    measurableSet_preimage (measurable_norm.comp (measurable_id.sub measurable_const))
      measurableSet_Iic
  rw [← lintegral_indicator hSy]
  have htrans : (∫⁻ x : X N, {x : X N | ‖x - y‖ ≤ r}.indicator
        (fun x => ENNReal.ofReal (‖x - y‖ ^ (t - (N : ℝ)))) x) =
      ∫⁻ z : X N, {z : X N | ‖z‖ ≤ r}.indicator
        (fun z => ENNReal.ofReal (‖z‖ ^ (t - (N : ℝ)))) z := by
    let g : X N → ℝ≥0∞ :=
      {z : X N | ‖z‖ ≤ r}.indicator (fun z => ENNReal.ofReal (‖z‖ ^ (t - (N : ℝ))))
    have heq : (fun x : X N => {x : X N | ‖x - y‖ ≤ r}.indicator
        (fun x => ENNReal.ofReal (‖x - y‖ ^ (t - (N : ℝ)))) x) = fun x => g (x - y) := by
      funext x
      by_cases hx : ‖x - y‖ ≤ r
      · simp [g, Set.indicator_of_mem, hx]
      · simp [g, Set.indicator_of_notMem, hx]
    rw [heq]
    exact lintegral_sub_right_eq_self g y
  rw [htrans, lintegral_indicator hS]
  exact lintegral_norm_rpow_Iic hN ht hr

private lemma lintegral_sub_norm_rpow_Iio {N : ℕ} (hN : 2 ≤ N) {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (y : X N) :
    (∫⁻ x in {x : X N | ‖x - y‖ < r}, ENNReal.ofReal (‖x - y‖ ^ (t - (N : ℝ)))) ≤
      ENNReal.ofReal (TF046M.area N * r ^ t / t) := by
  calc
    (∫⁻ x in {x : X N | ‖x - y‖ < r}, ENNReal.ofReal (‖x - y‖ ^ (t - (N : ℝ))))
      ≤ ∫⁻ x in {x : X N | ‖x - y‖ ≤ r}, ENNReal.ofReal (‖x - y‖ ^ (t - (N : ℝ))) :=
        lintegral_mono_set fun x (hx : ‖x - y‖ < r) => hx.le
    _ = ENNReal.ofReal (TF046M.area N * r ^ t / t) := lintegral_sub_norm_rpow_Iic hN ht hr y

private lemma lintegral_sub_norm_rpow_Ici {N : ℕ} (hN : 2 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (y : X N) :
    (∫⁻ x in {x : X N | r ≤ ‖x - y‖}, ENNReal.ofReal (‖x - y‖ ^ (-s - (N : ℝ)))) =
      ENNReal.ofReal (TF046M.area N * r ^ (-s) / s) := by
  have hS : MeasurableSet {z : X N | r ≤ ‖z‖} :=
    measurableSet_preimage measurable_norm measurableSet_Ici
  have hSy : MeasurableSet {x : X N | r ≤ ‖x - y‖} :=
    measurableSet_preimage (measurable_norm.comp (measurable_id.sub measurable_const))
      measurableSet_Ici
  rw [← lintegral_indicator hSy]
  have htrans : (∫⁻ x : X N, {x : X N | r ≤ ‖x - y‖}.indicator
        (fun x => ENNReal.ofReal (‖x - y‖ ^ (-s - (N : ℝ)))) x) =
      ∫⁻ z : X N, {z : X N | r ≤ ‖z‖}.indicator
        (fun z => ENNReal.ofReal (‖z‖ ^ (-s - (N : ℝ)))) z := by
    let g : X N → ℝ≥0∞ :=
      {z : X N | r ≤ ‖z‖}.indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-s - (N : ℝ))))
    have heq : (fun x : X N => {x : X N | r ≤ ‖x - y‖}.indicator
        (fun x => ENNReal.ofReal (‖x - y‖ ^ (-s - (N : ℝ)))) x) = fun x => g (x - y) := by
      funext x
      by_cases hx : r ≤ ‖x - y‖
      · simp [g, Set.indicator_of_mem, hx]
      · simp [g, Set.indicator_of_notMem, hx]
    rw [heq]
    exact lintegral_sub_right_eq_self g y
  rw [htrans, lintegral_indicator hS]
  exact lintegral_norm_rpow_Ici hN hs hr

private lemma lintegral_tri_union_le {N : ℕ} (F : X N → ℝ≥0∞) (S₁ S₂ S₃ : Set (X N)) :
    (∫⁻ x in S₁ ∪ (S₂ ∪ S₃), F x) ≤
      (∫⁻ x in S₁, F x) + (∫⁻ x in S₂, F x) + ∫⁻ x in S₃, F x := by
  have h1 := lintegral_union_le (μ := volume) F S₁ (S₂ ∪ S₃)
  have h2 := lintegral_union_le (μ := volume) F S₂ S₃
  calc
    (∫⁻ x in S₁ ∪ (S₂ ∪ S₃), F x)
      ≤ (∫⁻ x in S₁, F x) + ∫⁻ x in S₂ ∪ S₃, F x := h1
    _ ≤ (∫⁻ x in S₁, F x) + ((∫⁻ x in S₂, F x) + ∫⁻ x in S₃, F x) := add_le_add le_rfl h2
    _ = (∫⁻ x in S₁, F x) + (∫⁻ x in S₂, F x) + ∫⁻ x in S₃, F x := (add_assoc _ _ _).symm

private lemma div_rpow_neg {u c β : ℝ} (hu : 0 < u) (hc : 0 < c) :
    (u / c) ^ (-β) = c ^ β * u ^ (-β) := by
  rw [Real.div_rpow hu.le hc.le, Real.rpow_neg hc.le, div_inv_eq_mul, mul_comm]

private lemma decay_of_far_decay {N : ℕ} {a : X N → ℝ} {γ B : ℝ}
    (hγ : 0 < γ) (hB : 0 < B) (ha0 : 0 < a 0)
    (hmono : ∀ x : X N, a x ≤ a 0)
    (hfar : ∀ x : X N, 1 ≤ ‖x‖ → a x ≤ B * ‖x‖ ^ (-γ)) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ x : X N, a x ≤ K₀ * (1 + ‖x‖) ^ (-γ) := by
  refine ⟨max (a 0 * (2 : ℝ) ^ γ) (B * (2 : ℝ) ^ γ), by positivity, fun x => ?_⟩
  by_cases hx : 1 ≤ ‖x‖
  · have h2x : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
    have hpow : (2 * ‖x‖) ^ (-γ) ≤ (1 + ‖x‖) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h2x (by linarith)
    have hmul : ‖x‖ ^ (-γ) = (2 : ℝ) ^ γ * (2 * ‖x‖) ^ (-γ) := by
      rw [Real.mul_rpow (by positivity) (norm_nonneg x), ← mul_assoc,
        ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    calc
      a x ≤ B * ‖x‖ ^ (-γ) := hfar x hx
      _ = B * (2 : ℝ) ^ γ * (2 * ‖x‖) ^ (-γ) := by rw [hmul]; ring
      _ ≤ B * (2 : ℝ) ^ γ * (1 + ‖x‖) ^ (-γ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ max (a 0 * (2 : ℝ) ^ γ) (B * (2 : ℝ) ^ γ) * (1 + ‖x‖) ^ (-γ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
  · have h2 : 1 + ‖x‖ ≤ 2 := by linarith
    have hpow : (2 : ℝ) ^ (-γ) ≤ (1 + ‖x‖) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
    have hone : (1 : ℝ) = (2 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) := by
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    calc
      a x ≤ a 0 := hmono x
      _ = a 0 * (2 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) := by
        calc
          a 0 = a 0 * 1 := (mul_one _).symm
          _ = a 0 * ((2 : ℝ) ^ γ * (2 : ℝ) ^ (-γ)) := by rw [← hone]
          _ = a 0 * (2 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) := by ring
      _ ≤ a 0 * (2 : ℝ) ^ γ * (1 + ‖x‖) ^ (-γ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ max (a 0 * (2 : ℝ) ^ γ) (B * (2 : ℝ) ^ γ) * (1 + ‖x‖) ^ (-γ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)

private lemma pot_decay_of_rho_decay {N : ℕ} {α γ Kγ : ℝ}
    (hN : 2 ≤ N) (hα : 0 < α) (hαγ : α < γ) (hγN : γ < (N : ℝ)) (hKγ : 0 < Kγ)
    {a : X N → ℝ} (ha_pos : ∀ x, 0 < a x)
    (ha_dec : ∀ y : X N, a y ≤ Kγ * (1 + ‖y‖) ^ (-γ)) :
    ∃ C_tot : ℝ, 0 < C_tot ∧ ∀ x : X N, 1 ≤ ‖x‖ →
      (∫⁻ y : X N, ENNReal.ofReal (K N α (x - y) * a y)) ≤
        ENNReal.ofReal (C_tot * ‖x‖ ^ (α - γ)) := by
  let _ : NeZero N := ⟨by omega⟩
  have hαN : α < (N : ℝ) := hαγ.trans hγN
  have hc_pos : 0 < TF046M.coeff N α := coeff_pos hα hαN
  have harea_pos : 0 < TF046M.area N := TF046M.area_pos hN
  let C₁ : ℝ := TF046M.coeff N α * Kγ * TF046M.area N / α * (1 / 2 : ℝ) ^ (α - γ)
  let C₂ : ℝ := TF046M.coeff N α * Kγ * TF046M.area N / ((N : ℝ) - γ) *
    (1 / 2 : ℝ) ^ (α - (N : ℝ)) * (2 : ℝ) ^ ((N : ℝ) - γ)
  let C₃ : ℝ := TF046M.coeff N α * Kγ * TF046M.area N / (γ - α) *
    (1 / 2 : ℝ) ^ (α - (N : ℝ)) * (2 : ℝ) ^ (α - γ)
  have hC₁ : 0 < C₁ := by unfold C₁; positivity
  have hC₂ : 0 < C₂ := by
    unfold C₂
    have : 0 < (N : ℝ) - γ := sub_pos.mpr hγN
    positivity
  have hC₃ : 0 < C₃ := by
    unfold C₃
    have : 0 < γ - α := sub_pos.mpr hαγ
    positivity
  refine ⟨C₁ + C₂ + C₃, by positivity, fun x hx => ?_⟩
  let r : ℝ := ‖x‖
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hx
  have hr2 : 0 < r / 2 := half_pos hr
  have h2r : 0 < 2 * r := by positivity
  let S₁ : Set (X N) := {y : X N | ‖x - y‖ ≤ r / 2}
  let S₂ : Set (X N) := {y : X N | r / 2 < ‖x - y‖ ∧ ‖y‖ ≤ 2 * r}
  let S₃ : Set (X N) := {y : X N | 2 * r < ‖y‖}
  have hcov : (univ : Set (X N)) ⊆ S₁ ∪ (S₂ ∪ S₃) := by
    intro y _
    by_cases h1 : ‖x - y‖ ≤ r / 2
    · exact Or.inl h1
    · by_cases h2 : ‖y‖ ≤ 2 * r
      · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h2⟩)
      · exact Or.inr (Or.inr (lt_of_not_ge h2))
  let F : X N → ℝ≥0∞ := fun y => ENNReal.ofReal (K N α (x - y) * a y)
  have hsplit : (∫⁻ y : X N, F y) ≤
      (∫⁻ y in S₁, F y) + (∫⁻ y in S₂, F y) + (∫⁻ y in S₃, F y) :=
    calc
      (∫⁻ y : X N, F y) = ∫⁻ y in univ, F y := (setLIntegral_univ F).symm
      _ ≤ ∫⁻ y in S₁ ∪ (S₂ ∪ S₃), F y := lintegral_mono_set hcov
      _ ≤ (∫⁻ y in S₁, F y) + (∫⁻ y in S₂, F y) + ∫⁻ y in S₃, F y :=
        lintegral_tri_union_le F S₁ S₂ S₃
  -- Piece 1: ‖x - y‖ ≤ r / 2
  have hP₁ : (∫⁻ y in S₁, F y) ≤ ENNReal.ofReal (C₁ * r ^ (α - γ)) := by
    have hpt : ∀ y ∈ S₁, F y ≤
        ENNReal.ofReal (TF046M.coeff N α * Kγ * (r / 2) ^ (-γ)) *
          ENNReal.ofReal (‖y - x‖ ^ (α - (N : ℝ))) := by
      intro y hy
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hyr : r / 2 ≤ ‖y‖ := by
        have htri : r ≤ ‖x - y‖ + ‖y‖ := by
          have := norm_le_norm_sub_add x y
          simpa [r] using this
        linarith [show ‖x - y‖ ≤ r / 2 from hy]
      have hay : a y ≤ Kγ * (r / 2) ^ (-γ) := by
        calc
          a y ≤ Kγ * (1 + ‖y‖) ^ (-γ) := ha_dec y
          _ ≤ Kγ * (r / 2) ^ (-γ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hr2 (by linarith) (by linarith)) hKγ.le
      rw [K_eq_coeff_mul hαN (x - y), norm_sub_rev]
      calc
        TF046M.coeff N α * ‖y - x‖ ^ (α - (N : ℝ)) * a y
          ≤ TF046M.coeff N α * ‖y - x‖ ^ (α - (N : ℝ)) * (Kγ * (r / 2) ^ (-γ)) :=
            mul_le_mul_of_nonneg_left hay (by positivity)
        _ = TF046M.coeff N α * Kγ * (r / 2) ^ (-γ) * ‖y - x‖ ^ (α - (N : ℝ)) := by ring
    have hS1eq : S₁ = {y : X N | ‖y - x‖ ≤ r / 2} := by
      ext y; simp [S₁, norm_sub_rev]
    calc
      (∫⁻ y in S₁, F y)
        ≤ ∫⁻ y in S₁, ENNReal.ofReal (TF046M.coeff N α * Kγ * (r / 2) ^ (-γ)) *
            ENNReal.ofReal (‖y - x‖ ^ (α - (N : ℝ))) := setLIntegral_mono' (by
              rw [hS1eq]
              exact measurableSet_preimage (measurable_norm.comp (measurable_id.sub measurable_const))
                measurableSet_Iic) hpt
      _ = ENNReal.ofReal (TF046M.coeff N α * Kγ * (r / 2) ^ (-γ)) *
            ∫⁻ y in {y : X N | ‖y - x‖ ≤ r / 2}, ENNReal.ofReal (‖y - x‖ ^ (α - (N : ℝ))) := by
        rw [hS1eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (TF046M.coeff N α * Kγ * (r / 2) ^ (-γ)) *
            ENNReal.ofReal (TF046M.area N * (r / 2) ^ α / α) := by
        rw [lintegral_sub_norm_rpow_Iic hN hα hr2 x]
      _ = ENNReal.ofReal (C₁ * r ^ (α - γ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpow : (r / 2) ^ (-γ) * (r / 2) ^ α = (1 / 2 : ℝ) ^ (α - γ) * r ^ (α - γ) := by
          rw [← Real.rpow_add hr2, show -γ + α = α - γ by ring,
            show r / 2 = (1 / 2 : ℝ) * r by ring, Real.mul_rpow (by positivity) hr.le]
        unfold C₁
        calc
          TF046M.coeff N α * Kγ * (r / 2) ^ (-γ) * (TF046M.area N * (r / 2) ^ α / α)
            = TF046M.coeff N α * Kγ * TF046M.area N / α * ((r / 2) ^ (-γ) * (r / 2) ^ α) := by ring
          _ = TF046M.coeff N α * Kγ * TF046M.area N / α * ((1 / 2 : ℝ) ^ (α - γ) * r ^ (α - γ)) := by
            rw [hpow]
          _ = TF046M.coeff N α * Kγ * TF046M.area N / α * (1 / 2 : ℝ) ^ (α - γ) * r ^ (α - γ) := by
            ring
  -- Piece 2: r / 2 < ‖x - y‖ ∧ ‖y‖ ≤ 2 * r
  have hP₂ : (∫⁻ y in S₂, F y) ≤ ENNReal.ofReal (C₂ * r ^ (α - γ)) := by
    have hae : ∀ᵐ y : X N ∂(volume.restrict S₂), y ≠ 0 := by
      have h0 : ∀ᵐ y : X N ∂volume, y ≠ 0 := by simp [ae_iff]
      exact ae_restrict_of_ae h0
    have hpt : ∀ᵐ y ∂(volume.restrict S₂), F y ≤
        ENNReal.ofReal (TF046M.coeff N α * (r / 2) ^ (α - (N : ℝ)) * Kγ) *
          ENNReal.ofReal (‖y‖ ^ (((N : ℝ) - γ) - (N : ℝ))) := by
      have hS2 : MeasurableSet S₂ :=
        (measurableSet_preimage (measurable_norm.comp (measurable_const.sub measurable_id))
          measurableSet_Ioi).inter (measurableSet_preimage measurable_norm measurableSet_Iic)
      filter_upwards [hae, ae_restrict_mem hS2] with y hy0 hy
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hk : K N α (x - y) ≤ TF046M.coeff N α * (r / 2) ^ (α - (N : ℝ)) := by
        rw [K_eq_coeff_mul hαN]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hr2 hy.1.le (by linarith)) hc_pos.le
      have hay : a y ≤ Kγ * ‖y‖ ^ (-γ) := by
        have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        calc
          a y ≤ Kγ * (1 + ‖y‖) ^ (-γ) := ha_dec y
          _ ≤ Kγ * ‖y‖ ^ (-γ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hyn (by linarith) (by linarith)) hKγ.le
      rw [show ((N : ℝ) - γ) - (N : ℝ) = -γ by ring]
      calc
        K N α (x - y) * a y
          ≤ TF046M.coeff N α * (r / 2) ^ (α - (N : ℝ)) * (Kγ * ‖y‖ ^ (-γ)) :=
            mul_le_mul hk hay (ha_pos y).le (by positivity)
        _ = TF046M.coeff N α * (r / 2) ^ (α - (N : ℝ)) * Kγ * ‖y‖ ^ (-γ) := by ring
    calc
      (∫⁻ y in S₂, F y)
        ≤ ∫⁻ y in S₂, ENNReal.ofReal (TF046M.coeff N α * (r / 2) ^ (α - (N : ℝ)) * Kγ) *
            ENNReal.ofReal (‖y‖ ^ (((N : ℝ) - γ) - (N : ℝ))) := lintegral_mono_ae hpt
      _ ≤ ∫⁻ y in {y : X N | ‖y‖ ≤ 2 * r},
            ENNReal.ofReal (TF046M.coeff N α * (r / 2) ^ (α - (N : ℝ)) * Kγ) *
              ENNReal.ofReal (‖y‖ ^ (((N : ℝ) - γ) - (N : ℝ))) :=
        lintegral_mono_set fun _ hy => hy.2
      _ = ENNReal.ofReal (TF046M.coeff N α * (r / 2) ^ (α - (N : ℝ)) * Kγ) *
            ∫⁻ y in {y : X N | ‖y‖ ≤ 2 * r},
              ENNReal.ofReal (‖y‖ ^ (((N : ℝ) - γ) - (N : ℝ))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (TF046M.coeff N α * (r / 2) ^ (α - (N : ℝ)) * Kγ) *
            ENNReal.ofReal (TF046M.area N * (2 * r) ^ ((N : ℝ) - γ) / ((N : ℝ) - γ)) := by
        rw [lintegral_norm_rpow_Iic hN (sub_pos.mpr hγN) h2r]
      _ = ENNReal.ofReal (C₂ * r ^ (α - γ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpow : (r / 2) ^ (α - (N : ℝ)) * (2 * r) ^ ((N : ℝ) - γ) =
            (1 / 2 : ℝ) ^ (α - (N : ℝ)) * (2 : ℝ) ^ ((N : ℝ) - γ) * r ^ (α - γ) := by
          rw [show r / 2 = (1 / 2 : ℝ) * r by ring,
            Real.mul_rpow (by positivity) hr.le, Real.mul_rpow (by positivity) hr.le]
          have hrpow : r ^ (α - (N : ℝ)) * r ^ ((N : ℝ) - γ) = r ^ (α - γ) := by
            rw [← Real.rpow_add hr]; congr 1; ring
          calc
            (1 / 2 : ℝ) ^ (α - (N : ℝ)) * r ^ (α - (N : ℝ)) *
                ((2 : ℝ) ^ ((N : ℝ) - γ) * r ^ ((N : ℝ) - γ))
              = (1 / 2 : ℝ) ^ (α - (N : ℝ)) * (2 : ℝ) ^ ((N : ℝ) - γ) *
                  (r ^ (α - (N : ℝ)) * r ^ ((N : ℝ) - γ)) := by ring
            _ = (1 / 2 : ℝ) ^ (α - (N : ℝ)) * (2 : ℝ) ^ ((N : ℝ) - γ) * r ^ (α - γ) := by
              rw [hrpow]
        unfold C₂
        calc
          TF046M.coeff N α * (r / 2) ^ (α - (N : ℝ)) * Kγ *
              (TF046M.area N * (2 * r) ^ ((N : ℝ) - γ) / ((N : ℝ) - γ))
            = TF046M.coeff N α * Kγ * TF046M.area N / ((N : ℝ) - γ) *
                ((r / 2) ^ (α - (N : ℝ)) * (2 * r) ^ ((N : ℝ) - γ)) := by ring
          _ = TF046M.coeff N α * Kγ * TF046M.area N / ((N : ℝ) - γ) *
                ((1 / 2 : ℝ) ^ (α - (N : ℝ)) * (2 : ℝ) ^ ((N : ℝ) - γ) * r ^ (α - γ)) := by
            rw [hpow]
          _ = TF046M.coeff N α * Kγ * TF046M.area N / ((N : ℝ) - γ) *
                (1 / 2 : ℝ) ^ (α - (N : ℝ)) * (2 : ℝ) ^ ((N : ℝ) - γ) * r ^ (α - γ) := by ring
  -- Piece 3: 2 * r < ‖y‖
  have hP₃ : (∫⁻ y in S₃, F y) ≤ ENNReal.ofReal (C₃ * r ^ (α - γ)) := by
    have hS3 : MeasurableSet S₃ := measurableSet_preimage measurable_norm measurableSet_Ioi
    have hpt : ∀ y ∈ S₃, F y ≤
        ENNReal.ofReal (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * Kγ) *
          ENNReal.ofReal (‖y‖ ^ (-(γ - α) - (N : ℝ))) := by
      intro y hy
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hy_pos : 0 < ‖y‖ := lt_trans h2r hy
      have hxy : ‖y‖ / 2 ≤ ‖x - y‖ := by
        have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := norm_le_norm_sub_add y x
        rw [norm_sub_rev] at htri
        linarith [show 2 * r < ‖y‖ from hy]
      have hk : K N α (x - y) ≤
          TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * ‖y‖ ^ (α - (N : ℝ)) := by
        rw [K_eq_coeff_mul hαN]
        have hpow : ‖x - y‖ ^ (α - (N : ℝ)) ≤ (‖y‖ / 2) ^ (α - (N : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hxy (by linarith)
        rw [show ‖y‖ / 2 = (1 / 2 : ℝ) * ‖y‖ by ring,
          Real.mul_rpow (by positivity) hy_pos.le] at hpow
        calc
          TF046M.coeff N α * ‖x - y‖ ^ (α - (N : ℝ))
            ≤ TF046M.coeff N α * ((1 / 2 : ℝ) ^ (α - (N : ℝ)) * ‖y‖ ^ (α - (N : ℝ))) :=
              mul_le_mul_of_nonneg_left hpow hc_pos.le
          _ = TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * ‖y‖ ^ (α - (N : ℝ)) := by ring
      have hay : a y ≤ Kγ * ‖y‖ ^ (-γ) := by
        calc
          a y ≤ Kγ * (1 + ‖y‖) ^ (-γ) := ha_dec y
          _ ≤ Kγ * ‖y‖ ^ (-γ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hy_pos (by linarith) (by linarith)) hKγ.le
      have hcombine : ‖y‖ ^ (α - (N : ℝ)) * ‖y‖ ^ (-γ) = ‖y‖ ^ (-(γ - α) - (N : ℝ)) := by
        rw [← Real.rpow_add hy_pos]; congr 1; ring
      calc
        K N α (x - y) * a y
          ≤ (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * ‖y‖ ^ (α - (N : ℝ))) *
              (Kγ * ‖y‖ ^ (-γ)) := mul_le_mul hk hay (ha_pos y).le (by positivity)
        _ = TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * Kγ *
              (‖y‖ ^ (α - (N : ℝ)) * ‖y‖ ^ (-γ)) := by ring
        _ = TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * Kγ *
              ‖y‖ ^ (-(γ - α) - (N : ℝ)) := by rw [hcombine]
    calc
      (∫⁻ y in S₃, F y)
        ≤ ∫⁻ y in S₃, ENNReal.ofReal (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * Kγ) *
            ENNReal.ofReal (‖y‖ ^ (-(γ - α) - (N : ℝ))) := setLIntegral_mono' hS3 hpt
      _ ≤ ∫⁻ y in {y : X N | 2 * r ≤ ‖y‖},
            ENNReal.ofReal (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * Kγ) *
              ENNReal.ofReal (‖y‖ ^ (-(γ - α) - (N : ℝ))) :=
        lintegral_mono_set fun y (hy : 2 * r < ‖y‖) => hy.le
      _ = ENNReal.ofReal (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * Kγ) *
            ∫⁻ y in {y : X N | 2 * r ≤ ‖y‖},
              ENNReal.ofReal (‖y‖ ^ (-(γ - α) - (N : ℝ))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * Kγ) *
            ENNReal.ofReal (TF046M.area N * (2 * r) ^ (-(γ - α)) / (γ - α)) := by
        rw [lintegral_norm_rpow_Ici hN (sub_pos.mpr hαγ) h2r]
      _ = ENNReal.ofReal (C₃ * r ^ (α - γ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpow : (2 * r) ^ (-(γ - α)) = (2 : ℝ) ^ (α - γ) * r ^ (α - γ) := by
          rw [show -(γ - α) = α - γ by ring, Real.mul_rpow (by positivity) hr.le]
        unfold C₃
        rw [hpow]
        ring
  calc
    (∫⁻ y : X N, F y)
      ≤ (∫⁻ y in S₁, F y) + (∫⁻ y in S₂, F y) + ∫⁻ y in S₃, F y := hsplit
    _ ≤ ENNReal.ofReal (C₁ * r ^ (α - γ)) + ENNReal.ofReal (C₂ * r ^ (α - γ)) +
          ENNReal.ofReal (C₃ * r ^ (α - γ)) :=
        by exact add_le_add (add_le_add hP₁ hP₂) hP₃
    _ = ENNReal.ofReal ((C₁ + C₂ + C₃) * r ^ (α - γ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-! ### Theorem 1: Per-state L1 integrability of normalized density -/

theorem actual_rho_integrable {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) (hα : 0 < α) (hαb : α < bound N p)
    {u : X N → ℝ} (hu : actual N α p q u) :
    Integrable (TF046Ann.ρ p q u) volume := by
  let a := TF046Ann.ρ p q u
  let m : ℝ := 2 / p
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith
  have hm_gt1 : 1 < m := by unfold m; rw [one_lt_div hp0]; exact hp2
  have hm_lt2 : m < 2 := by unfold m; rw [div_lt_iff₀ hp0]; linarith
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm_gt1
  have h2m_pos : 0 < 2 - m := sub_pos.mpr hm_lt2
  have hαN : α < (N : ℝ) := lt_of_lt_of_le hαb bound_le_N
  have hαβ : α < (N : ℝ) * (p - 1) := lt_of_lt_of_le hαb bound_le_beta
  have ha_pos : ∀ x, 0 < a x := actual_rho_pos hN hp hp2 hq hu
  have ha_cont : Continuous a := actual_rho_cont hN hp hp2 hq hu
  have ha_mono : ∀ x y : X N, ‖x‖ ≤ ‖y‖ → a y ≤ a x :=
    fun x y hxy => actual_rho_mono hN hp hp2 hq hu hxy
  have ha_m_int : (∫ x : X N, (a x) ^ m) = 1 :=
    (actual_scale_length_pos hN hp hp2 hq hu).2.2.1
  have hC_pos : 0 < Cval N α p q u := actual_Cval_pos hN hp hp2 hq hα hαb hu
  obtain ⟨ht_pos, ht_le_θ, hθ_le_1⟩ := TF046.theta_range hNpos hp hq hα hαβ
  have hθ_pos : 0 < TF046Ann.θ N p q α := by
    change 0 < (q * ((N : ℝ) + α) - 2 * (N : ℝ) * p) / ((N : ℝ) * p * (q - 2))
    exact lt_of_lt_of_le ht_pos ht_le_θ
  have hθ_le : TF046Ann.θ N p q α ≤ 1 := by
    change (q * ((N : ℝ) + α) - 2 * (N : ℝ) * p) / ((N : ℝ) * p * (q - 2)) ≤ 1
    exact hθ_le_1
  have hpot_ge : ∀ x : X N,
      Cval N α p q u * TF046Ann.θ N p q α * (a x) ^ (m - 1) ≤ pot N α p q u x := by
    intro x
    rw [actual_pot_euler hN hp hp2 hq hα hαb hu x]
    have hrem : 0 ≤ (1 - TF046Ann.θ N p q α) * (a x) ^ (q / p - 1) :=
      mul_nonneg (sub_nonneg.mpr hθ_le) (Real.rpow_nonneg (ha_pos x).le _)
    have h1 : TF046Ann.θ N p q α * (a x) ^ (m - 1) ≤
        TF046Ann.θ N p q α * (a x) ^ (2 / p - 1) +
          (1 - TF046Ann.θ N p q α) * (a x) ^ (q / p - 1) := by
      dsimp only [m]
      linarith
    calc
      Cval N α p q u * TF046Ann.θ N p q α * (a x) ^ (m - 1)
        = Cval N α p q u * (TF046Ann.θ N p q α * (a x) ^ (m - 1)) := by ring
      _ ≤ Cval N α p q u * (TF046Ann.θ N p q α * (a x) ^ (2 / p - 1) +
            (1 - TF046Ann.θ N p q α) * (a x) ^ (q / p - 1)) :=
          mul_le_mul_of_nonneg_left h1 hC_pos.le
  -- Single bootstrap step: decay γ ∈ (α, N) yields decay γ' for any 0 < γ' ≤ (γ - α) / (m - 1)
  have hstep : ∀ {γ γ' : ℝ}, α < γ → γ < (N : ℝ) → 0 < γ' → γ' ≤ (γ - α) / (m - 1) →
      (∃ Kγ : ℝ, 0 < Kγ ∧ ∀ y : X N, a y ≤ Kγ * (1 + ‖y‖) ^ (-γ)) →
      ∃ K' : ℝ, 0 < K' ∧ ∀ x : X N, a x ≤ K' * (1 + ‖x‖) ^ (-γ') := by
    intro γ γ' hαγ hγN hγ'0 hγ'le ⟨Kγ, hKγ, hdec⟩
    obtain ⟨C_tot, hCtot, hpot_bd⟩ := pot_decay_of_rho_decay hN hα hαγ hγN hKγ ha_pos hdec
    have hCθ : 0 < Cval N α p q u * TF046Ann.θ N p q α := mul_pos hC_pos hθ_pos
    apply decay_of_far_decay hγ'0 (Real.rpow_pos_of_pos (div_pos hCtot hCθ) (1 / (m - 1)))
      (ha_pos 0) (fun x => ha_mono 0 x (by simp))
    intro x hx
    have hpot_pos : 0 < pot N α p q u x :=
      lt_of_lt_of_le (mul_pos hCθ (Real.rpow_pos_of_pos (ha_pos x) _)) (hpot_ge x)
    have hpot_int : Integrable (fun y : X N => K N α (x - y) * a y) volume := by
      by_contra hnot
      exact hpot_pos.ne' (integral_undef hnot)
    have hpot_le : pot N α p q u x ≤ C_tot * ‖x‖ ^ (α - γ) := by
      have h1 : ENNReal.ofReal (pot N α p q u x) ≤ ENNReal.ofReal (C_tot * ‖x‖ ^ (α - γ)) := by
        have heq : ENNReal.ofReal (pot N α p q u x) =
            ∫⁻ y : X N, ENNReal.ofReal (K N α (x - y) * a y) :=
          ofReal_integral_eq_lintegral_ofReal hpot_int
            (.of_forall fun y => mul_nonneg (K_nonneg hα hαN _) (ha_pos y).le)
        rw [heq]
        exact hpot_bd x hx
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hpow_le : (a x) ^ (m - 1) ≤ (C_tot / (Cval N α p q u * TF046Ann.θ N p q α)) *
        ‖x‖ ^ (α - γ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hCθ, mul_comm ((a x) ^ (m - 1))]
      exact (hpot_ge x).trans hpot_le
    have hax_le : a x ≤ (C_tot / (Cval N α p q u * TF046Ann.θ N p q α)) ^ (1 / (m - 1)) *
        ‖x‖ ^ (-((γ - α) / (m - 1))) := by
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg (ha_pos x).le _) hpow_le
        (show 0 ≤ 1 / (m - 1) by positivity)
      rw [← Real.rpow_mul (ha_pos x).le, mul_one_div_cancel hm1_pos.ne', Real.rpow_one,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg x) _),
        ← Real.rpow_mul (norm_nonneg x)] at hr
      have hexp : (α - γ) * (1 / (m - 1)) = -((γ - α) / (m - 1)) := by ring
      rwa [hexp] at hr
    calc
      a x ≤ (C_tot / (Cval N α p q u * TF046Ann.θ N p q α)) ^ (1 / (m - 1)) *
            ‖x‖ ^ (-((γ - α) / (m - 1))) := hax_le
      _ ≤ (C_tot / (Cval N α p q u * TF046Ann.θ N p q α)) ^ (1 / (m - 1)) *
            ‖x‖ ^ (-γ') := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hγ'le)) (by positivity)
  -- Base decay with γ₀ = N / m = N * p / 2
  let γ₀ : ℝ := (N : ℝ) / m
  have hγ₀_eq : γ₀ = (N : ℝ) * p / 2 := by
    unfold γ₀ m
    field_simp
  have hbase : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ x : X N, a x ≤ K₀ * (1 + ‖x‖) ^ (-γ₀) := by
    have henv_pos : 0 < TF046P.envelope N m := by
      unfold TF046P.envelope
      have hb : 0 < volume.real (Metric.closedBall (0 : X N) 1) :=
        ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ zero_lt_one).ne'
          measure_closedBall_lt_top.ne
      positivity
    exact decay_of_far_decay (by unfold γ₀; positivity) henv_pos (ha_pos 0)
      (fun x => ha_mono 0 x (by simp))
      (fun x hx => TF046P.envelope_bound hm_pos ha_pos ha_mono ha_m_int hx)
  -- Iteration up to N - ε
  let ε : ℝ := ((N : ℝ) * (2 - m) - α) / 2
  have hN2m : (N : ℝ) * (2 - m) = (N : ℝ) * (p - 1) * (2 / p) := by
    unfold m
    field_simp
  have hε_pos : 0 < ε := by
    unfold ε
    have hgt : (N : ℝ) * (p - 1) < (N : ℝ) * (2 - m) := by
      rw [hN2m]
      have h1 : 1 < 2 / p := by rw [one_lt_div hp0]; exact hp2
      have h2 : 0 < (N : ℝ) * (p - 1) := mul_pos hNpos (sub_pos.mpr hp)
      nlinarith
    linarith
  have hαγ₀ : α < γ₀ := by
    rw [hγ₀_eq]
    have h1 : (N : ℝ) * (p - 1) < (N : ℝ) * p / 2 := by nlinarith
    linarith
  have hαNe : α < (N : ℝ) - ε := by
    have heq : (N : ℝ) - ε = ((N : ℝ) * m + α) / 2 := by unfold ε; ring
    rw [heq]
    have h1 : (N : ℝ) < (N : ℝ) * m := by nlinarith
    linarith
  let step : ℝ := ((N : ℝ) * (p - 1) - α) / (m - 1)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hαβ) hm1_pos
  have hstep_eq : ((2 - m) * γ₀ - α) / (m - 1) = step := by
    unfold step
    congr 1
    rw [hγ₀_eq]
    unfold m
    field_simp
  let fγ : ℕ → ℝ := fun k => min (γ₀ + (k : ℝ) * step) ((N : ℝ) - ε)
  have hNe_step : ((N : ℝ) - ε - α) / (m - 1) = (N : ℝ) + ε / (m - 1) := by
    have hnum : (N : ℝ) - ε - α = (N : ℝ) * (m - 1) + ε := by unfold ε; ring
    rw [hnum, add_div, mul_div_cancel_right₀ _ hm1_pos.ne']
  have hind : ∀ k : ℕ, ∃ Kk : ℝ, 0 < Kk ∧ ∀ x : X N, a x ≤ Kk * (1 + ‖x‖) ^ (-fγ k) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨K₀, hK₀, hdec₀⟩ := hbase
      refine ⟨K₀, hK₀, fun x => ?_⟩
      have hle : fγ 0 ≤ γ₀ := by
        dsimp only [fγ]
        simp
      calc
        a x ≤ K₀ * (1 + ‖x‖) ^ (-γ₀) := hdec₀ x
        _ ≤ K₀ * (1 + ‖x‖) ^ (-fγ 0) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (neg_le_neg hle))
          hK₀.le
    | succ k ih =>
      have hfk_gt_α : α < fγ k := by
        dsimp only [fγ]
        exact lt_min (by linarith [mul_nonneg (Nat.cast_nonneg k) hstep_pos.le]) hαNe
      have hfk_lt_N : fγ k < (N : ℝ) := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hfk1_pos : 0 < fγ (k + 1) := by
        dsimp only [fγ]
        exact lt_min (by linarith [mul_nonneg (Nat.cast_nonneg (k + 1)) hstep_pos.le])
          (hα.trans hαNe)
      have hfk1_le : fγ (k + 1) ≤ (fγ k - α) / (m - 1) := by
        by_cases hc : γ₀ + (k : ℝ) * step ≤ (N : ℝ) - ε
        · have hfk : fγ k = γ₀ + (k : ℝ) * step := min_eq_left hc
          have hge_γ₀ : γ₀ ≤ fγ k := by linarith [mul_nonneg (Nat.cast_nonneg k) hstep_pos.le]
          have hinc : step ≤ (fγ k - α) / (m - 1) - fγ k := by
            have hdiff : (fγ k - α) / (m - 1) - fγ k = ((2 - m) * fγ k - α) / (m - 1) := by
              field_simp [hm1_pos.ne']
              ring
            rw [hdiff, ← hstep_eq]
            apply div_le_div_of_nonneg_right _ hm1_pos.le
            nlinarith
          have hnext : fγ (k + 1) ≤ fγ k + step := by
            rw [hfk]
            dsimp only [fγ]
            rw [Nat.cast_add, Nat.cast_one]
            exact (min_le_left _ _).trans (le_of_eq (by ring))
          linarith
        · have hfk : fγ k = (N : ℝ) - ε := min_eq_right (le_of_not_ge hc)
          have hfk1 : fγ (k + 1) ≤ (N : ℝ) - ε := min_le_right _ _
          rw [hfk, hNe_step]
          have : 0 < ε / (m - 1) := div_pos hε_pos hm1_pos
          linarith
      exact hstep hfk_gt_α hfk_lt_N hfk1_pos hfk1_le ih
  -- Reach N - ε and perform one final bootstrap step to γ_fin > N
  obtain ⟨k, hk⟩ := exists_nat_gt (((N : ℝ) - ε - γ₀) / step)
  have hreach : fγ k = (N : ℝ) - ε := by
    apply min_eq_right
    have := (div_lt_iff₀ hstep_pos).mp hk
    linarith
  have hdec_Ne : ∃ Kk : ℝ, 0 < Kk ∧ ∀ x : X N, a x ≤ Kk * (1 + ‖x‖) ^ (-((N : ℝ) - ε)) := by
    simpa [hreach] using hind k
  let γ_fin : ℝ := (N : ℝ) + ε / (m - 1)
  have hγ_fin_gt_N : (N : ℝ) < γ_fin := by
    unfold γ_fin
    linarith [div_pos hε_pos hm1_pos]
  obtain ⟨K_fin, hK_fin, hdec_fin⟩ :=
    hstep hαNe (by linarith) (hNpos.trans hγ_fin_gt_N) hNe_step.ge hdec_Ne
  -- Conclude Integrable a volume from decay exponent γ_fin > N
  refine ⟨ha_cont.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hnorm_eq : (∫⁻ x : X N, ‖a x‖ₑ) = ∫⁻ x : X N, ENNReal.ofReal (a x) := by
    congr 1
    funext x
    exact Real.eNorm_eq_ofReal (ha_pos x).le
  rw [hnorm_eq]
  have hcov : (univ : Set (X N)) ⊆ {x : X N | ‖x‖ < 1} ∪ {x : X N | 1 ≤ ‖x‖} := by
    intro x _
    exact lt_or_ge ‖x‖ 1
  have hnear : (∫⁻ x in {x : X N | ‖x‖ < 1}, ENNReal.ofReal (a x)) < ⊤ := by
    have hpt : ∀ x ∈ {x : X N | ‖x‖ < 1}, ENNReal.ofReal (a x) ≤ ENNReal.ofReal (a 0) :=
      fun x _ => ENNReal.ofReal_le_ofReal (ha_mono 0 x (by simp))
    have hball : {x : X N | ‖x‖ < 1} = Metric.ball (0 : X N) 1 := by
      ext x; simp [Metric.mem_ball]
    calc
      (∫⁻ x in {x : X N | ‖x‖ < 1}, ENNReal.ofReal (a x))
        ≤ ∫⁻ _x in {x : X N | ‖x‖ < 1}, ENNReal.ofReal (a 0) :=
          setLIntegral_mono' (measurableSet_preimage measurable_norm measurableSet_Iio) hpt
      _ = ENNReal.ofReal (a 0) * volume (Metric.ball (0 : X N) 1) := by
        rw [setLIntegral_const, hball]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) measure_closedBall_lt_top)
  have hfar : (∫⁻ x in {x : X N | 1 ≤ ‖x‖}, ENNReal.ofReal (a x)) < ⊤ := by
    have hpt : ∀ x ∈ {x : X N | 1 ≤ ‖x‖},
        ENNReal.ofReal (a x) ≤
          ENNReal.ofReal K_fin * ENNReal.ofReal (‖x‖ ^ (-(γ_fin - (N : ℝ)) - (N : ℝ))) := by
      intro x hx
      rw [← ENNReal.ofReal_mul hK_fin.le]
      apply ENNReal.ofReal_le_ofReal
      rw [show -(γ_fin - (N : ℝ)) - (N : ℝ) = -γ_fin by ring]
      have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
      calc
        a x ≤ K_fin * (1 + ‖x‖) ^ (-γ_fin) := hdec_fin x
        _ ≤ K_fin * ‖x‖ ^ (-γ_fin) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hxpos (by linarith) (by linarith)) hK_fin.le
    calc
      (∫⁻ x in {x : X N | 1 ≤ ‖x‖}, ENNReal.ofReal (a x))
        ≤ ∫⁻ x in {x : X N | 1 ≤ ‖x‖},
            ENNReal.ofReal K_fin * ENNReal.ofReal (‖x‖ ^ (-(γ_fin - (N : ℝ)) - (N : ℝ))) :=
          setLIntegral_mono' (measurableSet_preimage measurable_norm measurableSet_Ici) hpt
      _ = ENNReal.ofReal K_fin *
            ∫⁻ x in {x : X N | 1 ≤ ‖x‖},
              ENNReal.ofReal (‖x‖ ^ (-(γ_fin - (N : ℝ)) - (N : ℝ))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal K_fin *
            ENNReal.ofReal (TF046M.area N * (1 : ℝ) ^ (-(γ_fin - (N : ℝ))) / (γ_fin - (N : ℝ))) := by
        rw [lintegral_norm_rpow_Ici hN (sub_pos.mpr hγ_fin_gt_N) zero_lt_one]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  calc
    (∫⁻ x : X N, ENNReal.ofReal (a x))
      = ∫⁻ x in univ, ENNReal.ofReal (a x) := (setLIntegral_univ _).symm
    _ ≤ ∫⁻ x in {x : X N | ‖x‖ < 1} ∪ {x : X N | 1 ≤ ‖x‖}, ENNReal.ofReal (a x) :=
      lintegral_mono_set hcov
    _ ≤ (∫⁻ x in {x : X N | ‖x‖ < 1}, ENNReal.ofReal (a x)) +
          ∫⁻ x in {x : X N | 1 ≤ ‖x‖}, ENNReal.ofReal (a x) :=
      lintegral_union_le _ _ _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hnear, hfar⟩

/-! ### Uniform mass bound and α-independent far convolution bound -/

private lemma mass_uniform_bound {N : ℕ} {β : ℝ} (hN : 2 ≤ N) (hβ0 : 0 < β) (hβN : β < (N : ℝ)) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ α : ℝ, 0 < α → α ≤ β / 2 → TF046M.mass N α ≤ M₀ := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hgm (r : ℝ) (hr : 0 < r) : ContinuousAt Real.Gamma r :=
    (Real.differentiableAt_Gamma (fun n => ne_of_gt
      ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans_lt hr))).continuousAt
  have hcont : ContinuousOn (TF046M.mass N) (Icc 0 (β / 2)) := by
    intro a ha
    have ha0 : 0 ≤ a := ha.1
    have haβ : a ≤ β / 2 := ha.2
    have hnum_pos : 0 < ((N : ℝ) - a) / 2 := by linarith
    have hden_pos : 0 < a / 2 + 1 := by linarith
    have hgn_pos : 0 < Real.Gamma ((N : ℝ) / 2) := Real.Gamma_pos_of_pos (half_pos hNpos)
    have hga_pos : 0 < Real.Gamma (a / 2 + 1) := Real.Gamma_pos_of_pos hden_pos
    have hnum : ContinuousAt (fun t : ℝ => Real.Gamma (((N : ℝ) - t) / 2)) a :=
      (hgm _ hnum_pos).comp (f := fun t : ℝ => ((N : ℝ) - t) / 2)
        (show ContinuousAt (fun t : ℝ => ((N : ℝ) - t) / 2) a by fun_prop)
    have hden : ContinuousAt (fun t : ℝ => Real.Gamma (t / 2 + 1)) a :=
      (hgm _ hden_pos).comp (f := fun t : ℝ => t / 2 + 1)
        (show ContinuousAt (fun t : ℝ => t / 2 + 1) a by fun_prop)
    have hpow : ContinuousAt (fun t : ℝ => (2 : ℝ) ^ t) a :=
      Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)
    have hfull : ContinuousAt (TF046M.mass N) a := by
      unfold TF046M.mass
      exact hnum.div ((continuousAt_const.mul hpow).mul hden) (by positivity)
    exact hfull.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun α hα hαβ => ?_⟩
  have hmem : α ∈ Icc 0 (β / 2) := ⟨hα.le, hαβ⟩
  exact (le_abs_self _).trans ((hC α hmem).trans (le_max_left C 1))

private lemma far_conv_bound {N : ℕ} {β : ℝ} (hN : 2 ≤ N) (hβ0 : 0 < β) (hβN : β < (N : ℝ)) :
    ∃ I₀ : ℝ, 0 < I₀ ∧ ∀ y : X N,
      (∫⁻ x in {x : X N | 1 ≤ ‖x - y‖},
        ENNReal.ofReal (‖x - y‖ ^ (β / 2 - (N : ℝ)) * (1 + ‖x‖) ^ (-β))) ≤
      ENNReal.ofReal I₀ := by
  let _ : NeZero N := ⟨by omega⟩
  let A : ℝ := TF046M.area N
  have hA : 0 < A := TF046M.area_pos hN
  have hβ2 : 0 < β / 2 := half_pos hβ0
  have hNβ : 0 < (N : ℝ) - β := sub_pos.mpr hβN
  let I₀ : ℝ := A / ((N : ℝ) - β) + (2 : ℝ) ^ β * A / (β / 2) + (4 : ℝ) ^ β * A / (β / 2)
  have hI₀ : 0 < I₀ := by unfold I₀; positivity
  refine ⟨I₀, hI₀, fun y => ?_⟩
  let F : X N → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (‖x - y‖ ^ (β / 2 - (N : ℝ)) * (1 + ‖x‖) ^ (-β))
  by_cases hy2 : ‖y‖ ≤ 2
  · have hS : MeasurableSet {x : X N | 1 ≤ ‖x - y‖} :=
      measurableSet_preimage (measurable_norm.comp (measurable_id.sub measurable_const))
        measurableSet_Ici
    have hpt : ∀ x ∈ {x : X N | 1 ≤ ‖x - y‖},
        F x ≤ ENNReal.ofReal ((3 : ℝ) ^ β) *
          ENNReal.ofReal (‖x - y‖ ^ (-(β / 2) - (N : ℝ))) := by
      intro x hx
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le zero_lt_one hx
      have h3 : ‖x - y‖ / 3 ≤ 1 + ‖x‖ := by
        have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        linarith [norm_nonneg x]
      have hpow : (1 + ‖x‖) ^ (-β) ≤ (3 : ℝ) ^ β * ‖x - y‖ ^ (-β) := by
        calc
          (1 + ‖x‖) ^ (-β) ≤ (‖x - y‖ / 3) ^ (-β) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
          _ = (3 : ℝ) ^ β * ‖x - y‖ ^ (-β) := div_rpow_neg hxy_pos (by norm_num)
      have hcomb : ‖x - y‖ ^ (β / 2 - (N : ℝ)) * ‖x - y‖ ^ (-β) =
          ‖x - y‖ ^ (-(β / 2) - (N : ℝ)) := by
        rw [← Real.rpow_add hxy_pos]; congr 1; ring
      calc
        ‖x - y‖ ^ (β / 2 - (N : ℝ)) * (1 + ‖x‖) ^ (-β)
          ≤ ‖x - y‖ ^ (β / 2 - (N : ℝ)) * ((3 : ℝ) ^ β * ‖x - y‖ ^ (-β)) :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (norm_nonneg _) _)
        _ = (3 : ℝ) ^ β * (‖x - y‖ ^ (β / 2 - (N : ℝ)) * ‖x - y‖ ^ (-β)) := by ring
        _ = (3 : ℝ) ^ β * ‖x - y‖ ^ (-(β / 2) - (N : ℝ)) := by rw [hcomb]
    calc
      (∫⁻ x in {x : X N | 1 ≤ ‖x - y‖}, F x)
        ≤ ∫⁻ x in {x : X N | 1 ≤ ‖x - y‖},
            ENNReal.ofReal ((3 : ℝ) ^ β) * ENNReal.ofReal (‖x - y‖ ^ (-(β / 2) - (N : ℝ))) :=
          setLIntegral_mono' hS hpt
      _ = ENNReal.ofReal ((3 : ℝ) ^ β) *
            ∫⁻ x in {x : X N | 1 ≤ ‖x - y‖},
              ENNReal.ofReal (‖x - y‖ ^ (-(β / 2) - (N : ℝ))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((3 : ℝ) ^ β) *
            ENNReal.ofReal (A * (1 : ℝ) ^ (-(β / 2)) / (β / 2)) := by
        rw [lintegral_sub_norm_rpow_Ici hN hβ2 zero_lt_one y]
      _ = ENNReal.ofReal ((3 : ℝ) ^ β * A / (β / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), Real.one_rpow, mul_one, mul_div_assoc]
      _ ≤ ENNReal.ofReal I₀ := by
        apply ENNReal.ofReal_le_ofReal
        have h34 : (3 : ℝ) ^ β ≤ (4 : ℝ) ^ β :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) hβ0.le
        have hterm : (3 : ℝ) ^ β * A / (β / 2) ≤ (4 : ℝ) ^ β * A / (β / 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h34 hA.le) hβ2.le
        unfold I₀
        have hp1 : 0 ≤ A / ((N : ℝ) - β) := by positivity
        have hp2 : 0 ≤ (2 : ℝ) ^ β * A / (β / 2) := by positivity
        linarith
  · let r : ℝ := ‖y‖
    have hr2 : 2 < r := lt_of_not_ge hy2
    have hr : 0 < r := by linarith
    have hr_half : 1 < r / 2 := by linarith
    have hr_half_pos : 0 < r / 2 := by linarith
    let Sa : Set (X N) := {x : X N | 1 ≤ ‖x - y‖ ∧ ‖x‖ ≤ r / 2}
    let Sb : Set (X N) := {x : X N | 1 ≤ ‖x - y‖ ∧ r / 2 < ‖x‖ ∧ ‖x - y‖ ≤ r}
    let Sc : Set (X N) := {x : X N | 1 ≤ ‖x - y‖ ∧ r / 2 < ‖x‖ ∧ r < ‖x - y‖}
    have hcov : {x : X N | 1 ≤ ‖x - y‖} ⊆ Sa ∪ (Sb ∪ Sc) := by
      intro x hx
      by_cases h1 : ‖x‖ ≤ r / 2
      · exact Or.inl ⟨hx, h1⟩
      · by_cases h2 : ‖x - y‖ ≤ r
        · exact Or.inr (Or.inl ⟨hx, lt_of_not_ge h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hx, lt_of_not_ge h1, lt_of_not_ge h2⟩)
    have hsplit : (∫⁻ x in {x : X N | 1 ≤ ‖x - y‖}, F x) ≤
        (∫⁻ x in Sa, F x) + (∫⁻ x in Sb, F x) + (∫⁻ x in Sc, F x) :=
      calc
        (∫⁻ x in {x : X N | 1 ≤ ‖x - y‖}, F x)
          ≤ ∫⁻ x in Sa ∪ (Sb ∪ Sc), F x := lintegral_mono_set hcov
        _ ≤ (∫⁻ x in Sa, F x) + (∫⁻ x in Sb, F x) + ∫⁻ x in Sc, F x :=
          lintegral_tri_union_le F Sa Sb Sc
    -- Piece (a): ‖x‖ ≤ r / 2
    have hPa : (∫⁻ x in Sa, F x) ≤ ENNReal.ofReal (A / ((N : ℝ) - β)) := by
      have hSa : MeasurableSet Sa :=
        (measurableSet_preimage (measurable_norm.comp (measurable_id.sub measurable_const))
          measurableSet_Ici).inter (measurableSet_preimage measurable_norm measurableSet_Iic)
      have hae : ∀ᵐ x : X N ∂(volume.restrict Sa), x ≠ 0 := by
        have h0 : ∀ᵐ x : X N ∂volume, x ≠ 0 := by simp [ae_iff]
        exact ae_restrict_of_ae h0
      have hpt : ∀ᵐ x ∂(volume.restrict Sa), F x ≤
          ENNReal.ofReal ((r / 2) ^ (β / 2 - (N : ℝ))) *
            ENNReal.ofReal (‖x‖ ^ (((N : ℝ) - β) - (N : ℝ))) := by
        filter_upwards [hae, ae_restrict_mem hSa] with x hx0 hx
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hxy : r / 2 ≤ ‖x - y‖ := by
          have htri : r ≤ ‖y - x‖ + ‖x‖ := norm_le_norm_sub_add y x
          rw [norm_sub_rev] at htri
          linarith [hx.2]
        have h1 : ‖x - y‖ ^ (β / 2 - (N : ℝ)) ≤ (r / 2) ^ (β / 2 - (N : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hr_half_pos hxy (by linarith)
        have h2 : (1 + ‖x‖) ^ (-β) ≤ ‖x‖ ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx0) (by linarith) (by linarith)
        rw [show ((N : ℝ) - β) - (N : ℝ) = -β by ring]
        exact mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) (by positivity)
      calc
        (∫⁻ x in Sa, F x)
          ≤ ∫⁻ x in Sa, ENNReal.ofReal ((r / 2) ^ (β / 2 - (N : ℝ))) *
              ENNReal.ofReal (‖x‖ ^ (((N : ℝ) - β) - (N : ℝ))) := lintegral_mono_ae hpt
        _ ≤ ∫⁻ x in {x : X N | ‖x‖ ≤ r / 2},
              ENNReal.ofReal ((r / 2) ^ (β / 2 - (N : ℝ))) *
                ENNReal.ofReal (‖x‖ ^ (((N : ℝ) - β) - (N : ℝ))) :=
          lintegral_mono_set fun _ hx => hx.2
        _ = ENNReal.ofReal ((r / 2) ^ (β / 2 - (N : ℝ))) *
              ∫⁻ x in {x : X N | ‖x‖ ≤ r / 2},
                ENNReal.ofReal (‖x‖ ^ (((N : ℝ) - β) - (N : ℝ))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((r / 2) ^ (β / 2 - (N : ℝ))) *
              ENNReal.ofReal (A * (r / 2) ^ ((N : ℝ) - β) / ((N : ℝ) - β)) := by
          rw [lintegral_norm_rpow_Iic hN hNβ hr_half_pos]
        _ ≤ ENNReal.ofReal (A / ((N : ℝ) - β)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hcomb : (r / 2) ^ (β / 2 - (N : ℝ)) * (r / 2) ^ ((N : ℝ) - β) =
              (r / 2) ^ (-(β / 2)) := by
            rw [← Real.rpow_add hr_half_pos]; congr 1; ring
          have hle1 : (r / 2) ^ (-(β / 2)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hr_half.le (by linarith)
          calc
            (r / 2) ^ (β / 2 - (N : ℝ)) * (A * (r / 2) ^ ((N : ℝ) - β) / ((N : ℝ) - β))
              = A / ((N : ℝ) - β) * ((r / 2) ^ (β / 2 - (N : ℝ)) * (r / 2) ^ ((N : ℝ) - β)) := by
                ring
            _ = A / ((N : ℝ) - β) * (r / 2) ^ (-(β / 2)) := by rw [hcomb]
            _ ≤ A / ((N : ℝ) - β) := mul_le_of_le_one_right (by positivity) hle1
    -- Piece (b): r / 2 < ‖x‖ ∧ ‖x - y‖ ≤ r
    have hPb : (∫⁻ x in Sb, F x) ≤ ENNReal.ofReal ((2 : ℝ) ^ β * A / (β / 2)) := by
      have hSb : MeasurableSet Sb :=
        (measurableSet_preimage (measurable_norm.comp (measurable_id.sub measurable_const))
          measurableSet_Ici).inter
          ((measurableSet_preimage measurable_norm measurableSet_Ioi).inter
            (measurableSet_preimage (measurable_norm.comp (measurable_id.sub measurable_const))
              measurableSet_Iic))
      have hpt : ∀ x ∈ Sb, F x ≤
          ENNReal.ofReal ((2 : ℝ) ^ β * r ^ (-β)) *
            ENNReal.ofReal (‖x - y‖ ^ (β / 2 - (N : ℝ))) := by
        intro x hx
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hpow : (1 + ‖x‖) ^ (-β) ≤ (2 : ℝ) ^ β * r ^ (-β) := by
          calc
            (1 + ‖x‖) ^ (-β) ≤ (r / 2) ^ (-β) :=
              Real.rpow_le_rpow_of_nonpos hr_half_pos (by linarith [hx.2.1]) (by linarith)
            _ = (2 : ℝ) ^ β * r ^ (-β) := div_rpow_neg hr two_pos
        calc
          ‖x - y‖ ^ (β / 2 - (N : ℝ)) * (1 + ‖x‖) ^ (-β)
            ≤ ‖x - y‖ ^ (β / 2 - (N : ℝ)) * ((2 : ℝ) ^ β * r ^ (-β)) :=
              mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (norm_nonneg _) _)
          _ = (2 : ℝ) ^ β * r ^ (-β) * ‖x - y‖ ^ (β / 2 - (N : ℝ)) := by ring
      calc
        (∫⁻ x in Sb, F x)
          ≤ ∫⁻ x in Sb, ENNReal.ofReal ((2 : ℝ) ^ β * r ^ (-β)) *
              ENNReal.ofReal (‖x - y‖ ^ (β / 2 - (N : ℝ))) := setLIntegral_mono' hSb hpt
        _ ≤ ∫⁻ x in {x : X N | ‖x - y‖ ≤ r},
              ENNReal.ofReal ((2 : ℝ) ^ β * r ^ (-β)) *
                ENNReal.ofReal (‖x - y‖ ^ (β / 2 - (N : ℝ))) :=
          lintegral_mono_set fun _ hx => hx.2.2
        _ = ENNReal.ofReal ((2 : ℝ) ^ β * r ^ (-β)) *
              ∫⁻ x in {x : X N | ‖x - y‖ ≤ r},
                ENNReal.ofReal (‖x - y‖ ^ (β / 2 - (N : ℝ))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((2 : ℝ) ^ β * r ^ (-β)) *
              ENNReal.ofReal (A * r ^ (β / 2) / (β / 2)) := by
          rw [lintegral_sub_norm_rpow_Iic hN hβ2 hr y]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ β * A / (β / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hcomb : r ^ (-β) * r ^ (β / 2) = r ^ (-(β / 2)) := by
            rw [← Real.rpow_add hr]; congr 1; ring
          have hle1 : r ^ (-(β / 2)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          calc
            (2 : ℝ) ^ β * r ^ (-β) * (A * r ^ (β / 2) / (β / 2))
              = (2 : ℝ) ^ β * A / (β / 2) * (r ^ (-β) * r ^ (β / 2)) := by ring
            _ = (2 : ℝ) ^ β * A / (β / 2) * r ^ (-(β / 2)) := by rw [hcomb]
            _ ≤ (2 : ℝ) ^ β * A / (β / 2) := mul_le_of_le_one_right (by positivity) hle1
    -- Piece (c): r / 2 < ‖x‖ ∧ r < ‖x - y‖
    have hPc : (∫⁻ x in Sc, F x) ≤ ENNReal.ofReal ((4 : ℝ) ^ β * A / (β / 2)) := by
      have hSc : MeasurableSet Sc :=
        (measurableSet_preimage (measurable_norm.comp (measurable_id.sub measurable_const))
          measurableSet_Ici).inter
          ((measurableSet_preimage measurable_norm measurableSet_Ioi).inter
            (measurableSet_preimage (measurable_norm.comp (measurable_id.sub measurable_const))
              measurableSet_Ioi))
      have hpt : ∀ x ∈ Sc, F x ≤
          ENNReal.ofReal ((4 : ℝ) ^ β) *
            ENNReal.ofReal (‖x - y‖ ^ (-(β / 2) - (N : ℝ))) := by
        intro x hx
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le zero_lt_one hx.1
        have h4 : ‖x - y‖ / 4 ≤ 1 + ‖x‖ := by
          by_cases hle : ‖x - y‖ ≤ 2 * r
          · linarith [hx.2.1]
          · have htri : ‖x - y‖ ≤ ‖x‖ + r := norm_sub_le x y
            linarith
        have hpow : (1 + ‖x‖) ^ (-β) ≤ (4 : ℝ) ^ β * ‖x - y‖ ^ (-β) := by
          calc
            (1 + ‖x‖) ^ (-β) ≤ (‖x - y‖ / 4) ^ (-β) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by linarith)
            _ = (4 : ℝ) ^ β * ‖x - y‖ ^ (-β) := div_rpow_neg hxy_pos (by norm_num)
        have hcomb : ‖x - y‖ ^ (β / 2 - (N : ℝ)) * ‖x - y‖ ^ (-β) =
            ‖x - y‖ ^ (-(β / 2) - (N : ℝ)) := by
          rw [← Real.rpow_add hxy_pos]; congr 1; ring
        calc
          ‖x - y‖ ^ (β / 2 - (N : ℝ)) * (1 + ‖x‖) ^ (-β)
            ≤ ‖x - y‖ ^ (β / 2 - (N : ℝ)) * ((4 : ℝ) ^ β * ‖x - y‖ ^ (-β)) :=
              mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (norm_nonneg _) _)
          _ = (4 : ℝ) ^ β * (‖x - y‖ ^ (β / 2 - (N : ℝ)) * ‖x - y‖ ^ (-β)) := by ring
          _ = (4 : ℝ) ^ β * ‖x - y‖ ^ (-(β / 2) - (N : ℝ)) := by rw [hcomb]
      calc
        (∫⁻ x in Sc, F x)
          ≤ ∫⁻ x in Sc, ENNReal.ofReal ((4 : ℝ) ^ β) *
              ENNReal.ofReal (‖x - y‖ ^ (-(β / 2) - (N : ℝ))) := setLIntegral_mono' hSc hpt
        _ ≤ ∫⁻ x in {x : X N | 1 ≤ ‖x - y‖},
              ENNReal.ofReal ((4 : ℝ) ^ β) *
                ENNReal.ofReal (‖x - y‖ ^ (-(β / 2) - (N : ℝ))) :=
          lintegral_mono_set fun _ hx => hx.1
        _ = ENNReal.ofReal ((4 : ℝ) ^ β) *
              ∫⁻ x in {x : X N | 1 ≤ ‖x - y‖},
                ENNReal.ofReal (‖x - y‖ ^ (-(β / 2) - (N : ℝ))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((4 : ℝ) ^ β) *
              ENNReal.ofReal (A * (1 : ℝ) ^ (-(β / 2)) / (β / 2)) := by
          rw [lintegral_sub_norm_rpow_Ici hN hβ2 zero_lt_one y]
        _ = ENNReal.ofReal ((4 : ℝ) ^ β * A / (β / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), Real.one_rpow, mul_one, mul_div_assoc]
    calc
      (∫⁻ x in {x : X N | 1 ≤ ‖x - y‖}, F x)
        ≤ (∫⁻ x in Sa, F x) + (∫⁻ x in Sb, F x) + ∫⁻ x in Sc, F x := hsplit
      _ ≤ ENNReal.ofReal (A / ((N : ℝ) - β)) +
            ENNReal.ofReal ((2 : ℝ) ^ β * A / (β / 2)) +
            ENNReal.ofReal ((4 : ℝ) ^ β * A / (β / 2)) :=
          by exact add_le_add (add_le_add hPa hPb) hPc
      _ = ENNReal.ofReal I₀ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]

private lemma far_column_bound {N : ℕ} {β Kw M₀ I₀ α : ℝ}
    (hN : 2 ≤ N) (hβN : β < (N : ℝ)) (hK : 0 < Kw)
    (hM₀ : 0 < M₀)
    (hα : 0 < α) (hαβ : α ≤ β / 2)
    (hmass : TF046M.mass N α ≤ M₀)
    (hfarI : ∀ y : X N,
      (∫⁻ x in {x : X N | 1 ≤ ‖x - y‖},
        ENNReal.ofReal (‖x - y‖ ^ (β / 2 - (N : ℝ)) * (1 + ‖x‖) ^ (-β))) ≤
      ENNReal.ofReal I₀)
    {w : X N → ℝ} (hw_nn : ∀ x, 0 ≤ w x) (hw_dec : ∀ x, w x ≤ Kw * (1 + ‖x‖) ^ (-β))
    (y : X N) :
    (∫⁻ x in {x : X N | 1 ≤ ‖x - y‖}, ENNReal.ofReal (K N α (x - y) * w x)) ≤
      ENNReal.ofReal (Kw * (M₀ / TF046M.area N) * I₀ * α) := by
  have hαN : α < (N : ℝ) := by linarith
  have hA : 0 < TF046M.area N := TF046M.area_pos hN
  have hcoeff_le : TF046M.coeff N α ≤ M₀ / TF046M.area N * α := by
    have hac := TF046M.area_coeff hN hα
    rw [div_mul_eq_mul_div, le_div_iff₀ hA, hac]
    nlinarith
  have hS : MeasurableSet {x : X N | 1 ≤ ‖x - y‖} :=
    measurableSet_preimage (measurable_norm.comp (measurable_id.sub measurable_const))
      measurableSet_Ici
  have hpt : ∀ x ∈ {x : X N | 1 ≤ ‖x - y‖},
      ENNReal.ofReal (K N α (x - y) * w x) ≤
        ENNReal.ofReal (Kw * (M₀ / TF046M.area N) * α) *
          ENNReal.ofReal (‖x - y‖ ^ (β / 2 - (N : ℝ)) * (1 + ‖x‖) ^ (-β)) := by
    intro x hx
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hpow : ‖x - y‖ ^ (α - (N : ℝ)) ≤ ‖x - y‖ ^ (β / 2 - (N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    rw [K_eq_coeff_mul hαN]
    have h1 : TF046M.coeff N α * ‖x - y‖ ^ (α - (N : ℝ)) ≤
        (M₀ / TF046M.area N * α) * ‖x - y‖ ^ (β / 2 - (N : ℝ)) :=
      mul_le_mul hcoeff_le hpow (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
    calc
      TF046M.coeff N α * ‖x - y‖ ^ (α - (N : ℝ)) * w x
        ≤ (M₀ / TF046M.area N * α * ‖x - y‖ ^ (β / 2 - (N : ℝ))) * (Kw * (1 + ‖x‖) ^ (-β)) :=
          mul_le_mul h1 (hw_dec x) (hw_nn x) (by positivity)
      _ = Kw * (M₀ / TF046M.area N) * α * (‖x - y‖ ^ (β / 2 - (N : ℝ)) * (1 + ‖x‖) ^ (-β)) := by
          ring
  calc
    (∫⁻ x in {x : X N | 1 ≤ ‖x - y‖}, ENNReal.ofReal (K N α (x - y) * w x))
      ≤ ∫⁻ x in {x : X N | 1 ≤ ‖x - y‖},
          ENNReal.ofReal (Kw * (M₀ / TF046M.area N) * α) *
            ENNReal.ofReal (‖x - y‖ ^ (β / 2 - (N : ℝ)) * (1 + ‖x‖) ^ (-β)) :=
        setLIntegral_mono' hS hpt
    _ = ENNReal.ofReal (Kw * (M₀ / TF046M.area N) * α) *
          ∫⁻ x in {x : X N | 1 ≤ ‖x - y‖},
            ENNReal.ofReal (‖x - y‖ ^ (β / 2 - (N : ℝ)) * (1 + ‖x‖) ^ (-β)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Kw * (M₀ / TF046M.area N) * α) * ENNReal.ofReal I₀ := by
      gcongr
      exact hfarI y
    _ = ENNReal.ofReal (Kw * (M₀ / TF046M.area N) * I₀ * α) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-! ### Theorem 2: Uniform weighted L1 column bound -/

theorem column_bound {N : ℕ} {β Kw : ℝ} (hN : 2 ≤ N) (hβ0 : 0 < β) (hβN : β < (N : ℝ))
    (hK : 0 < Kw) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ α : ℝ, 0 < α → α ≤ β / 2 →
      ∀ (w : X N → ℝ) (Mw : ℝ), 0 ≤ Mw → Measurable w → (∀ x, 0 ≤ w x) →
        (∀ x, w x ≤ Mw) → (∀ x, w x ≤ Kw * (1 + ‖x‖) ^ (-β)) →
        ∀ y : X N, (∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x)) ≤
          ENNReal.ofReal (TF046M.mass N α * Mw + K₁ * α) := by
  obtain ⟨M₀, hM₀, hmass⟩ := mass_uniform_bound hN hβ0 hβN
  obtain ⟨I₀, hI₀, hfarI⟩ := far_conv_bound hN hβ0 hβN
  have hA : 0 < TF046M.area N := TF046M.area_pos hN
  let K₁ : ℝ := Kw * (M₀ / TF046M.area N) * I₀
  refine ⟨K₁, by unfold K₁; positivity, fun α hα hαβ w Mw hMw _hwm hw_nn hw_le hw_dec y => ?_⟩
  have hαN : α < (N : ℝ) := by linarith
  have hc_pos : 0 < TF046M.coeff N α := coeff_pos hα hαN
  have hmass_nn : 0 ≤ TF046M.mass N α := by
    have hac := TF046M.area_coeff hN hα
    have : 0 < α * TF046M.mass N α := by rw [← hac]; exact mul_pos hc_pos hA
    exact (pos_of_mul_pos_right this hα.le).le
  have hcov : (univ : Set (X N)) ⊆ {x : X N | ‖x - y‖ < 1} ∪ {x : X N | 1 ≤ ‖x - y‖} := by
    intro x _
    exact lt_or_ge ‖x - y‖ 1
  have hnear : (∫⁻ x in {x : X N | ‖x - y‖ < 1}, ENNReal.ofReal (K N α (x - y) * w x)) ≤
      ENNReal.ofReal (TF046M.mass N α * Mw) := by
    have hS : MeasurableSet {x : X N | ‖x - y‖ < 1} :=
      measurableSet_preimage (measurable_norm.comp (measurable_id.sub measurable_const))
        measurableSet_Iio
    have hpt : ∀ x ∈ {x : X N | ‖x - y‖ < 1},
        ENNReal.ofReal (K N α (x - y) * w x) ≤
          ENNReal.ofReal (TF046M.coeff N α * Mw) *
            ENNReal.ofReal (‖x - y‖ ^ (α - (N : ℝ))) := by
      intro x _
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [K_eq_coeff_mul hαN]
      calc
        TF046M.coeff N α * ‖x - y‖ ^ (α - (N : ℝ)) * w x
          ≤ TF046M.coeff N α * ‖x - y‖ ^ (α - (N : ℝ)) * Mw :=
            mul_le_mul_of_nonneg_left (hw_le x) (by positivity)
        _ = TF046M.coeff N α * Mw * ‖x - y‖ ^ (α - (N : ℝ)) := by ring
    calc
      (∫⁻ x in {x : X N | ‖x - y‖ < 1}, ENNReal.ofReal (K N α (x - y) * w x))
        ≤ ∫⁻ x in {x : X N | ‖x - y‖ < 1},
            ENNReal.ofReal (TF046M.coeff N α * Mw) *
              ENNReal.ofReal (‖x - y‖ ^ (α - (N : ℝ))) := setLIntegral_mono' hS hpt
      _ = ENNReal.ofReal (TF046M.coeff N α * Mw) *
            ∫⁻ x in {x : X N | ‖x - y‖ < 1},
              ENNReal.ofReal (‖x - y‖ ^ (α - (N : ℝ))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (TF046M.coeff N α * Mw) *
            ENNReal.ofReal (TF046M.area N * (1 : ℝ) ^ α / α) := by
        gcongr
        exact lintegral_sub_norm_rpow_Iio hN hα zero_lt_one y
      _ = ENNReal.ofReal (TF046M.mass N α * Mw) := by
        rw [← ENNReal.ofReal_mul (by positivity), Real.one_rpow, mul_one]
        congr 1
        have hac := TF046M.area_coeff hN hα
        calc
          TF046M.coeff N α * Mw * (TF046M.area N / α)
            = (TF046M.coeff N α * TF046M.area N) / α * Mw := by ring
          _ = (α * TF046M.mass N α) / α * Mw := by rw [hac]
          _ = TF046M.mass N α * Mw := by rw [mul_div_cancel_left₀ _ hα.ne']
  have hfar : (∫⁻ x in {x : X N | 1 ≤ ‖x - y‖}, ENNReal.ofReal (K N α (x - y) * w x)) ≤
      ENNReal.ofReal (K₁ * α) :=
    far_column_bound hN hβN hK hM₀ hα hαβ (hmass α hα hαβ) hfarI hw_nn hw_dec y
  calc
    (∫⁻ x : X N, ENNReal.ofReal (K N α (x - y) * w x))
      = ∫⁻ x in univ, ENNReal.ofReal (K N α (x - y) * w x) := (setLIntegral_univ _).symm
    _ ≤ ∫⁻ x in {x : X N | ‖x - y‖ < 1} ∪ {x : X N | 1 ≤ ‖x - y‖},
          ENNReal.ofReal (K N α (x - y) * w x) := lintegral_mono_set hcov
    _ ≤ (∫⁻ x in {x : X N | ‖x - y‖ < 1}, ENNReal.ofReal (K N α (x - y) * w x)) +
          ∫⁻ x in {x : X N | 1 ≤ ‖x - y‖}, ENNReal.ofReal (K N α (x - y) * w x) :=
      lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (TF046M.mass N α * Mw) + ENNReal.ofReal (K₁ * α) :=
      by exact add_le_add hnear hfar
    _ = ENNReal.ofReal (TF046M.mass N α * Mw + K₁ * α) :=
      (ENNReal.ofReal_add (mul_nonneg hmass_nn hMw) (by unfold K₁; positivity)).symm

/-! ### Theorem 3: Uniform commutator L1 column bound -/

theorem comm_column_bound {N : ℕ} {β Kw : ℝ} (hN : 2 ≤ N) (hβ0 : 0 < β) (hβN : β < (N : ℝ))
    (hK : 0 < Kw) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ α : ℝ, 0 < α → α ≤ β / 2 →
      ∀ δ : ℝ, 0 < δ → ∀ (w : X N → ℝ), Measurable w → (∀ x, 0 ≤ w x) →
        (∀ x, w x ≤ Kw * (1 + ‖x‖) ^ (-β)) →
        ∀ y : X N, (∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x *
          |TF046M.cut (TF046Ann.R N) δ x - TF046M.cut (TF046Ann.R N) δ y|)) ≤
          ENNReal.ofReal (K₂ * (1 / δ + 1) * α) := by
  obtain ⟨M₀, hM₀, hmass⟩ := mass_uniform_bound hN hβ0 hβN
  obtain ⟨I₀, hI₀, hfarI⟩ := far_conv_bound hN hβ0 hβN
  have hA : 0 < TF046M.area N := TF046M.area_pos hN
  let K₁ : ℝ := Kw * (M₀ / TF046M.area N) * I₀
  let K₂ : ℝ := max (2 * Kw * M₀) K₁
  have hK₁ : 0 < K₁ := by unfold K₁; positivity
  have hK₂ : 0 < K₂ := lt_of_lt_of_le hK₁ (le_max_right _ _)
  refine ⟨K₂, hK₂, fun α hα hαβ δ hδ w _hwm hw_nn hw_dec y => ?_⟩
  have hαN : α < (N : ℝ) := by linarith
  have hc_pos : 0 < TF046M.coeff N α := coeff_pos hα hαN
  have hw_le_Kw : ∀ x : X N, w x ≤ Kw := fun x => by
    have hpow : (1 + ‖x‖) ^ (-β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith)
    exact (hw_dec x).trans (mul_le_of_le_one_right hK.le hpow)
  have hcov : (univ : Set (X N)) ⊆ {x : X N | ‖x - y‖ < 1} ∪ {x : X N | 1 ≤ ‖x - y‖} := by
    intro x _
    exact lt_or_ge ‖x - y‖ 1
  let F : X N → ℝ≥0∞ := fun x => ENNReal.ofReal (K N α (x - y) * w x *
    |TF046M.cut (TF046Ann.R N) δ x - TF046M.cut (TF046Ann.R N) δ y|)
  -- Near piece: ‖x - y‖ < 1
  have hnear : (∫⁻ x in {x : X N | ‖x - y‖ < 1}, F x) ≤ ENNReal.ofReal (K₂ * (1 / δ) * α) := by
    have hS : MeasurableSet {x : X N | ‖x - y‖ < 1} :=
      measurableSet_preimage (measurable_norm.comp (measurable_id.sub measurable_const))
        measurableSet_Iio
    have hpt : ∀ x ∈ {x : X N | ‖x - y‖ < 1}, F x ≤
        ENNReal.ofReal (TF046M.coeff N α * Kw * (2 / δ)) *
          ENNReal.ofReal (‖x - y‖ ^ ((α + 1) - (N : ℝ))) := by
      intro x _
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      by_cases hxy : x = y
      · subst hxy
        have hk0 : K N α (x - x) = 0 := by
          rw [sub_self]
          change TF046.riesz N α 0 = 0
          simp [TF046.riesz]
        rw [hk0, zero_mul, zero_mul]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
      · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hlip := TF046M.cut_lip (TF046Ann.R N) hδ x y
        have hcomb : ‖x - y‖ ^ (α - (N : ℝ)) * ‖x - y‖ = ‖x - y‖ ^ ((α + 1) - (N : ℝ)) := by
          calc
            ‖x - y‖ ^ (α - (N : ℝ)) * ‖x - y‖
              = ‖x - y‖ ^ (α - (N : ℝ)) * ‖x - y‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = ‖x - y‖ ^ ((α - (N : ℝ)) + 1) := (Real.rpow_add hpos _ _).symm
            _ = ‖x - y‖ ^ ((α + 1) - (N : ℝ)) := by congr 1; ring
        rw [K_eq_coeff_mul hαN]
        calc
          TF046M.coeff N α * ‖x - y‖ ^ (α - (N : ℝ)) * w x *
              |TF046M.cut (TF046Ann.R N) δ x - TF046M.cut (TF046Ann.R N) δ y|
            ≤ TF046M.coeff N α * ‖x - y‖ ^ (α - (N : ℝ)) * Kw * (2 / δ * ‖x - y‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hw_le_Kw x) (by positivity)) hlip
                (abs_nonneg _) (by positivity)
          _ = TF046M.coeff N α * Kw * (2 / δ) * (‖x - y‖ ^ (α - (N : ℝ)) * ‖x - y‖) := by ring
          _ = TF046M.coeff N α * Kw * (2 / δ) * ‖x - y‖ ^ ((α + 1) - (N : ℝ)) := by rw [hcomb]
    calc
      (∫⁻ x in {x : X N | ‖x - y‖ < 1}, F x)
        ≤ ∫⁻ x in {x : X N | ‖x - y‖ < 1},
            ENNReal.ofReal (TF046M.coeff N α * Kw * (2 / δ)) *
              ENNReal.ofReal (‖x - y‖ ^ ((α + 1) - (N : ℝ))) := setLIntegral_mono' hS hpt
      _ = ENNReal.ofReal (TF046M.coeff N α * Kw * (2 / δ)) *
            ∫⁻ x in {x : X N | ‖x - y‖ < 1},
              ENNReal.ofReal (‖x - y‖ ^ ((α + 1) - (N : ℝ))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (TF046M.coeff N α * Kw * (2 / δ)) *
            ENNReal.ofReal (TF046M.area N * (1 : ℝ) ^ (α + 1) / (α + 1)) := by
        gcongr
        exact lintegral_sub_norm_rpow_Iio hN (by linarith) zero_lt_one y
      _ ≤ ENNReal.ofReal (K₂ * (1 / δ) * α) := by
        rw [← ENNReal.ofReal_mul (by positivity), Real.one_rpow, mul_one]
        apply ENNReal.ofReal_le_ofReal
        have hac := TF046M.area_coeff hN hα
        have hmle : TF046M.mass N α ≤ M₀ := hmass α hα hαβ
        have hmass_nn : 0 ≤ TF046M.mass N α := by
          have : 0 < α * TF046M.mass N α := by rw [← hac]; exact mul_pos hc_pos hA
          exact (pos_of_mul_pos_right this hα.le).le
        have hdiv : TF046M.mass N α / (α + 1) ≤ M₀ := by
          calc
            TF046M.mass N α / (α + 1) ≤ TF046M.mass N α :=
              div_le_self hmass_nn (by linarith)
            _ ≤ M₀ := hmle
        calc
          TF046M.coeff N α * Kw * (2 / δ) * (TF046M.area N / (α + 1))
            = (TF046M.coeff N α * TF046M.area N) / (α + 1) * (2 * Kw * (1 / δ)) := by ring
          _ = (α * TF046M.mass N α) / (α + 1) * (2 * Kw * (1 / δ)) := by rw [hac]
          _ = (2 * Kw * (TF046M.mass N α / (α + 1))) * (1 / δ) * α := by ring
          _ ≤ (2 * Kw * M₀) * (1 / δ) * α := by
            have h1 : 2 * Kw * (TF046M.mass N α / (α + 1)) ≤ 2 * Kw * M₀ :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hα.le
          _ ≤ K₂ * (1 / δ) * α :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hα.le
  -- Far piece: 1 ≤ ‖x - y‖
  have hfar : (∫⁻ x in {x : X N | 1 ≤ ‖x - y‖}, F x) ≤ ENNReal.ofReal (K₂ * α) := by
    have hS : MeasurableSet {x : X N | 1 ≤ ‖x - y‖} :=
      measurableSet_preimage (measurable_norm.comp (measurable_id.sub measurable_const))
        measurableSet_Ici
    have hpt : ∀ x ∈ {x : X N | 1 ≤ ‖x - y‖}, F x ≤ ENNReal.ofReal (K N α (x - y) * w x) := by
      intro x _
      apply ENNReal.ofReal_le_ofReal
      have hcut : |TF046M.cut (TF046Ann.R N) δ x - TF046M.cut (TF046Ann.R N) δ y| ≤ 1 := by
        obtain ⟨h1, h2⟩ := TF046M.cut_01 (TF046Ann.R N) δ x
        obtain ⟨h3, h4⟩ := TF046M.cut_01 (TF046Ann.R N) δ y
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_of_le_one_right (mul_nonneg (K_nonneg hα hαN _) (hw_nn x)) hcut
    calc
      (∫⁻ x in {x : X N | 1 ≤ ‖x - y‖}, F x)
        ≤ ∫⁻ x in {x : X N | 1 ≤ ‖x - y‖}, ENNReal.ofReal (K N α (x - y) * w x) :=
          setLIntegral_mono' hS hpt
      _ ≤ ENNReal.ofReal (K₁ * α) :=
        far_column_bound hN hβN hK hM₀ hα hαβ (hmass α hα hαβ) hfarI hw_nn hw_dec y
      _ ≤ ENNReal.ofReal (K₂ * α) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hα.le)
  calc
    (∫⁻ x : X N, F x)
      = ∫⁻ x in univ, F x := (setLIntegral_univ F).symm
    _ ≤ ∫⁻ x in {x : X N | ‖x - y‖ < 1} ∪ {x : X N | 1 ≤ ‖x - y‖}, F x :=
      lintegral_mono_set hcov
    _ ≤ (∫⁻ x in {x : X N | ‖x - y‖ < 1}, F x) + ∫⁻ x in {x : X N | 1 ≤ ‖x - y‖}, F x :=
      lintegral_union_le F _ _
    _ ≤ ENNReal.ofReal (K₂ * (1 / δ) * α) + ENNReal.ofReal (K₂ * α) :=
      by exact add_le_add hnear hfar
    _ = ENNReal.ofReal (K₂ * (1 / δ + 1) * α) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end TF049
end
