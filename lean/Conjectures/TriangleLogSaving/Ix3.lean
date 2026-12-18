import Conjectures.TriangleLogSaving.Ix3.Helpers
import Conjectures.TriangleLogSaving.Ix3.Step1
import Conjectures.TriangleLogSaving.Ix3.Step2
import Conjectures.TriangleLogSaving.Ix3.Step3


private lemma ix3_setIntegral_mono_add3 {s : Set ℝ} (hs : MeasurableSet s) {f g₁ g₂ g₃ : ℝ → ℝ}
    (hf : MeasureTheory.IntegrableOn f s) (hg₁ : MeasureTheory.IntegrableOn g₁ s)
    (hg₂ : MeasureTheory.IntegrableOn g₂ s) (hg₃ : MeasureTheory.IntegrableOn g₃ s)
    (hle : ∀ x ∈ s, f x ≤ g₁ x + g₂ x + g₃ x) :
    (∫ x in s, f x) ≤ (∫ x in s, g₁ x) + (∫ x in s, g₂ x) + (∫ x in s, g₃ x) := by
  have h1 := ix3_setIntegral_mono_add hs hf (hg₁.add hg₂) hg₃ (fun x hx => by
    have := hle x hx; simpa [Pi.add_apply] using this)
  have h2 : (∫ x in s, (g₁ + g₂) x) = (∫ x in s, g₁ x) + (∫ x in s, g₂ x) :=
    MeasureTheory.integral_add hg₁ hg₂
  linarith

set_option maxHeartbeats 1200000 in
theorem Conjectures.TriangleLogSaving.Ix3 : (let e := fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))
let L := Real.log (5/4:ℝ)
∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
∀ S : Set ℝ, MeasurableSet S → S ⊆ Set.Icc (1/100:ℝ) (1/50) →
 η ≤ (MeasureTheory.volume S).toReal →
∀ B E : ℝ, 1 ≤ B → 0 ≤ E → ∀ F : ℝ → ℂ,
 (∀ x ∈ Set.Icc 0 L, ‖F x‖ = 1) →
 (∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖F x-F y‖ ≤ B*|x-y|) →
 (∀ h ∈ S, ∃ z : ℂ, ‖z‖ = 1 ∧
  (∫ t in Set.Icc 0 (L-h), ‖F (t+h)-z*F t‖^2) ≤ E) →
 ∃ σ b : ℝ, |σ| ≤ C*B ∧
  (∫ t in Set.Icc 0 L, ‖F t-e (b+σ*t)‖^2) ≤ C*E) := by
  dsimp only
  intro η hη
  obtain ⟨N, hN1, hIx2⟩ := ix3_ix2 η hη
  let C : ℝ := max 1000 ((10 ^ 21 : ℝ) * (N : ℝ) ^ 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro S hSm hSsub hSvol B E hB1 hE0 F hFnorm hFlip hFtrans
  set L : ℝ := Real.log (5 / 4 : ℝ)
  have hL_ge : (1 / 5 : ℝ) ≤ L := by
    have h1 : Real.log (4 / 5 : ℝ) ≤ (4 / 5 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log (5 / 4 : ℝ) = -Real.log (4 / 5 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  have hL_le : L ≤ 1 / 4 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    linarith
  have hFcont : ContinuousOn F (Set.Icc 0 L) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε' hε'
    refine ⟨ε' / B, div_pos hε' (by linarith), ?_⟩
    intro y hy hxy
    rw [Real.dist_eq] at hxy
    rw [dist_eq_norm]
    have h1 := hFlip y hy x hx
    have h2 : B * |y - x| < ε' := (lt_div_iff₀' (by linarith)).mp hxy
    linarith
  set E₁ : ℝ := 4 * (N : ℝ) ^ 2 * E
  have hE₁0 : 0 ≤ E₁ := by positivity
  by_cases hE_big : (1 / (10 ^ 8 : ℝ)) ≤ E₁
  · refine ⟨0, 0, by simp; positivity, ?_⟩
    have hle : (∫ t in Set.Icc 0 L, ‖F t - Complex.exp (Complex.I * ((0 + 0 * t : ℝ) : ℂ))‖ ^ 2) ≤
        ∫ _t in Set.Icc 0 L, (4 : ℝ) := by
      apply MeasureTheory.setIntegral_mono_on
      · have hcont : ContinuousOn (fun t : ℝ => ‖F t - Complex.exp (Complex.I * ((0 + 0 * t : ℝ) : ℂ))‖ ^ 2)
            (Set.Icc 0 L) := by
          have h1 : ContinuousOn (fun t : ℝ => F t - (1 : ℂ)) (Set.Icc 0 L) := hFcont.sub continuousOn_const
          have h2 : ContinuousOn (fun t : ℝ => ‖F t - (1 : ℂ)‖ * ‖F t - (1 : ℂ)‖) (Set.Icc 0 L) :=
            (h1.norm).mul (h1.norm)
          simpa only [sq, zero_mul, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using h2
        exact hcont.integrableOn_Icc
      · exact MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; simp)
      · exact measurableSet_Icc
      · intro t ht
        have h1 : ‖F t - (1 : ℂ)‖ ≤ 2 := by
          have := norm_sub_le (F t) (1 : ℂ)
          rw [hFnorm t ht, norm_one] at this
          linarith
        have h2 : ‖F t - (1 : ℂ)‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (F t - 1)]
        simpa using h2
    rw [ix3_setIntegral_Icc_const 0 L 4 (by linarith)] at hle
    have h4L : (L - 0) * 4 ≤ 1 := by linarith
    have hC_ge : (10 ^ 21 : ℝ) * (N : ℝ) ^ 2 ≤ C := le_max_right _ _
    have h1_le : 1 ≤ C * E := by
      have hCE : (10 ^ 21 : ℝ) * (N : ℝ) ^ 2 * E ≤ C * E := mul_le_mul_of_nonneg_right hC_ge hE0
      have hN2 : 1 ≤ (10 ^ 8 : ℝ) * E₁ := by linarith
      dsimp [E₁] at hN2
      nlinarith
    linarith
  push Not at hE_big
  set J : Set ℝ := Set.Icc (1 / 25 : ℝ) (L - 1 / 25)
  have hJ_len_ge : (1 / 10 : ℝ) ≤ (L - 1 / 25) - (1 / 25) := by linarith
  have hJ_lt : (1 / 25 : ℝ) < L - 1 / 25 := by linarith
  obtain ⟨Z, hZ_norm, hZ_int⟩ :=
    ix3_build_Z S hSsub N hN1 (fun h hh => hIx2 S hSm hSsub hSvol h hh) E hE0 F hFcont hFtrans
  set ε : ℝ := 10 * Real.sqrt E₁
  have hε0 : 0 ≤ ε := by positivity
  have hε_small : ε ≤ 1 / 1000 := by
    have h1 : Real.sqrt E₁ ≤ 1 / 10000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    linarith
  have hZ_hom : ∀ h₁ h₂ : ℝ, 0 ≤ h₁ → 0 ≤ h₂ → h₁ + h₂ ≤ 1 / 100 →
      ‖Z (h₁ + h₂) - Z h₁ * Z h₂‖ ≤ ε := by
    intro h₁ h₂ hh1 hh2 hh12
    set J' : Set ℝ := Set.Icc (1 / 25 : ℝ) (L - 1 / 20)
    have hJ'_len : (1 / 10 : ℝ) ≤ (L - 1 / 20) - (1 / 25) := by linarith
    have hpw : ∀ t ∈ J', ‖Z (h₁ + h₂) - Z h₁ * Z h₂‖ ^ 2 ≤
        3 * ‖F (t + (h₁ + h₂)) - Z (h₁ + h₂) * F t‖ ^ 2 +
        3 * ‖F (t + h₂ + h₁) - Z h₁ * F (t + h₂)‖ ^ 2 +
        3 * ‖F (t + h₂) - Z h₂ * F t‖ ^ 2 := by
      intro t ht
      have htI : t ∈ Set.Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hnorm_eq : ‖Z (h₁ + h₂) - Z h₁ * Z h₂‖ =
          ‖(Z (h₁ + h₂) - Z h₁ * Z h₂) * F t‖ := by
        rw [norm_mul, hFnorm t htI, mul_one]
      rw [hnorm_eq]
      have hdecomp : (Z (h₁ + h₂) - Z h₁ * Z h₂) * F t =
          -(F (t + (h₁ + h₂)) - Z (h₁ + h₂) * F t) +
          (F (t + h₂ + h₁) - Z h₁ * F (t + h₂)) +
          Z h₁ * (F (t + h₂) - Z h₂ * F t) := by
        have hadd : t + (h₁ + h₂) = t + h₂ + h₁ := by ring
        rw [hadd]; ring
      rw [hdecomp]
      set a := ‖F (t + (h₁ + h₂)) - Z (h₁ + h₂) * F t‖
      set b := ‖F (t + h₂ + h₁) - Z h₁ * F (t + h₂)‖
      set c := ‖F (t + h₂) - Z h₂ * F t‖
      have htri : ‖-(F (t + (h₁ + h₂)) - Z (h₁ + h₂) * F t) +
          (F (t + h₂ + h₁) - Z h₁ * F (t + h₂)) +
          Z h₁ * (F (t + h₂) - Z h₂ * F t)‖ ≤ a + b + c := by
        have h1 := norm_add_le (-(F (t + (h₁ + h₂)) - Z (h₁ + h₂) * F t) +
          (F (t + h₂ + h₁) - Z h₁ * F (t + h₂))) (Z h₁ * (F (t + h₂) - Z h₂ * F t))
        have h2 := norm_add_le (-(F (t + (h₁ + h₂)) - Z (h₁ + h₂) * F t))
          (F (t + h₂ + h₁) - Z h₁ * F (t + h₂))
        rw [norm_neg] at h2
        rw [norm_mul, hZ_norm h₁, one_mul] at h1
        linarith
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a),
        norm_nonneg (-(F (t + (h₁ + h₂)) - Z (h₁ + h₂) * F t) +
          (F (t + h₂ + h₁) - Z h₁ * F (t + h₂)) +
          Z h₁ * (F (t + h₂) - Z h₂ * F t))]
    have hcont1 : ContinuousOn (fun t : ℝ => ‖F (t + (h₁ + h₂)) - Z (h₁ + h₂) * F t‖ ^ 2) J := by
      have h1 : ContinuousOn (fun t : ℝ => F (t + (h₁ + h₂))) J :=
        hFcont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have h2 : ContinuousOn (fun t : ℝ => Z (h₁ + h₂) * F t) J :=
        continuousOn_const.mul (hFcont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      exact ((h1.sub h2).norm).pow 2
    have hcont2 : ContinuousOn (fun t : ℝ => ‖F (t + h₁) - Z h₁ * F t‖ ^ 2) J := by
      have h1 : ContinuousOn (fun t : ℝ => F (t + h₁)) J :=
        hFcont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have h2 : ContinuousOn (fun t : ℝ => Z h₁ * F t) J :=
        continuousOn_const.mul (hFcont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      exact ((h1.sub h2).norm).pow 2
    have hcont3 : ContinuousOn (fun t : ℝ => ‖F (t + h₂) - Z h₂ * F t‖ ^ 2) J := by
      have h1 : ContinuousOn (fun t : ℝ => F (t + h₂)) J :=
        hFcont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have h2 : ContinuousOn (fun t : ℝ => Z h₂ * F t) J :=
        continuousOn_const.mul (hFcont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      exact ((h1.sub h2).norm).pow 2
    have hJ'_sub_J : J' ⊆ J := Set.Icc_subset_Icc_right (by linarith)
    have hint1 : (∫ t in J', ‖F (t + (h₁ + h₂)) - Z (h₁ + h₂) * F t‖ ^ 2) ≤ E₁ :=
      le_trans (MeasureTheory.setIntegral_mono_set hcont1.integrableOn_Icc
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hJ'_sub_J))
        (hZ_int (h₁ + h₂) ⟨by linarith, hh12⟩)
    have hint2 : (∫ t in J', ‖F (t + h₂ + h₁) - Z h₁ * F (t + h₂)‖ ^ 2) ≤ E₁ := by
      rw [ix3_setIntegral_comp_add_right (1 / 25 : ℝ) (L - 1 / 20) h₂ (by linarith)
        (fun y => ‖F (y + h₁) - Z h₁ * F y‖ ^ 2)]
      have hsub : Set.Icc (1 / 25 + h₂) (L - 1 / 20 + h₂) ⊆ J := fun y hy =>
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact le_trans (MeasureTheory.setIntegral_mono_set hcont2.integrableOn_Icc
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsub))
        (hZ_int h₁ ⟨hh1, by linarith⟩)
    have hint3 : (∫ t in J', ‖F (t + h₂) - Z h₂ * F t‖ ^ 2) ≤ E₁ :=
      le_trans (MeasureTheory.setIntegral_mono_set hcont3.integrableOn_Icc
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hJ'_sub_J))
        (hZ_int h₂ ⟨hh2, by linarith⟩)
    have hcont2' : ContinuousOn (fun t : ℝ => ‖F (t + h₂ + h₁) - Z h₁ * F (t + h₂)‖ ^ 2) J' :=
      hcont2.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hint_lhs : MeasureTheory.IntegrableOn (fun _ : ℝ => ‖Z (h₁ + h₂) - Z h₁ * Z h₂‖ ^ 2) J' :=
      MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; simp)
    have hmono := ix3_setIntegral_mono_add3 measurableSet_Icc hint_lhs
      ((hcont1.mono hJ'_sub_J).integrableOn_Icc.const_mul 3)
      (hcont2'.integrableOn_Icc.const_mul 3)
      ((hcont3.mono hJ'_sub_J).integrableOn_Icc.const_mul 3) hpw
    rw [ix3_setIntegral_Icc_const (1 / 25 : ℝ) (L - 1 / 20) _ (by linarith),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
    have hsq : ‖Z (h₁ + h₂) - Z h₁ * Z h₂‖ ^ 2 ≤ 100 * E₁ := by
      nlinarith [sq_nonneg ‖Z (h₁ + h₂) - Z h₁ * Z h₂‖]
    have hε_sq : ε ^ 2 = 100 * E₁ := by
      dsimp [ε]
      rw [mul_pow, Real.sq_sqrt hE₁0]
      norm_num
    nlinarith [norm_nonneg (Z (h₁ + h₂) - Z h₁ * Z h₂)]
  have hZ_small : ∀ h ∈ Set.Icc (0 : ℝ) (1 / (1000 * B)), ‖Z h - 1‖ ≤ 1 / 50 := by
    intro h hh
    have hh100 : h ∈ Set.Icc (0 : ℝ) (1 / 100) := by
      refine ⟨hh.1, le_trans hh.2 ?_⟩
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hcont : ContinuousOn (fun t : ℝ => ‖F (t + h) - Z h * F t‖ ^ 2) J := by
      have h1 : ContinuousOn (fun t : ℝ => F (t + h)) J :=
        hFcont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hh100.1], by linarith [ht.2, hh100.2]⟩)
      have h2 : ContinuousOn (fun t : ℝ => Z h * F t) J :=
        continuousOn_const.mul (hFcont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      exact ((h1.sub h2).norm).pow 2
    obtain ⟨t₀, ht₀, ht₀_le⟩ := ix3_exists_le_avg (1 / 25 : ℝ) (L - 1 / 25) E₁ hJ_lt hcont (hZ_int h hh100)
    have h1 : ‖F (t₀ + h) - Z h * F t₀‖ ≤ 1 / 100 := by
      have hsq : ‖F (t₀ + h) - Z h * F t₀‖ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
        have : E₁ / ((L - 1 / 25) - 1 / 25) ≤ 10 * E₁ := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        linarith
      nlinarith [norm_nonneg (F (t₀ + h) - Z h * F t₀)]
    have h2 : ‖F (t₀ + h) - F t₀‖ ≤ 1 / 1000 := by
      have hlip := hFlip (t₀ + h) ⟨by linarith [ht₀.1, hh100.1], by linarith [ht₀.2, hh100.2]⟩
        t₀ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
      have hsub : |(t₀ + h) - t₀| = h := by rw [add_sub_cancel_left, abs_of_nonneg hh.1]
      rw [hsub] at hlip
      have hBh : B * h ≤ 1 / 1000 := by
        have := (le_div_iff₀ (show (0 : ℝ) < 1000 * B by positivity)).mp hh.2
        linarith
      linarith
    have hnorm_eq : ‖Z h - 1‖ = ‖(Z h - 1) * F t₀‖ := by
      rw [norm_mul, hFnorm t₀ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩, mul_one]
    rw [hnorm_eq]
    have hrew : (Z h - 1) * F t₀ = -(F (t₀ + h) - Z h * F t₀) + (F (t₀ + h) - F t₀) := by ring
    rw [hrew]
    have htri := norm_add_le (-(F (t₀ + h) - Z h * F t₀)) (F (t₀ + h) - F t₀)
    rw [norm_neg] at htri
    linarith
  let K : ℕ := Nat.log 2 (Nat.ceil (10 * B)) + 1
  have h2K_ge : 10 * B ≤ (2 : ℝ) ^ K := by
    have h1 : Nat.ceil (10 * B) < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) (Nat.ceil (10 * B))
    have h2 : 10 * B ≤ (Nat.ceil (10 * B) : ℝ) := Nat.le_ceil (10 * B)
    have h3 : (Nat.ceil (10 * B) : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast le_of_lt h1
    linarith
  have h2K_le : (2 : ℝ) ^ K ≤ 24 * B := by
    have h1 : 2 ^ (Nat.log 2 (Nat.ceil (10 * B))) ≤ Nat.ceil (10 * B) :=
      Nat.pow_log_le_self 2 (by
        have hpos : (0 : ℝ) < 10 * B := by linarith
        exact ne_of_gt (Nat.ceil_pos.mpr hpos))
    have h2 : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (Nat.log 2 (Nat.ceil (10 * B))) := by
      dsimp [K]; rw [pow_succ]; ring
    have h3 : (Nat.ceil (10 * B) : ℝ) < 10 * B + 1 := Nat.ceil_lt_add_one (by linarith)
    have h4 : (2 : ℝ) ^ (Nat.log 2 (Nat.ceil (10 * B))) ≤ (Nat.ceil (10 * B) : ℝ) := by exact_mod_cast h1
    linarith
  let δ : ℝ := (1 / 100 : ℝ) / (2 : ℝ) ^ K
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / (1000 * B) := by
    dsimp [δ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h2Kδ : (2 : ℝ) ^ K * δ = 1 / 100 := by
    dsimp [δ]; field_simp [show (2 : ℝ) ^ K ≠ 0 by positivity]
  let recθ : ℕ → ℝ := Nat.rec (Complex.arg (Z δ)) (fun k prev =>
    2 * prev + Complex.arg (Z ((2 : ℝ) ^ (k + 1) * δ) * Complex.exp (Complex.I * ((-(2 * prev) : ℝ) : ℂ))))
  have hrec_props : ∀ k ≤ K,
      Complex.exp (Complex.I * Complex.ofReal (recθ k)) = Z ((2 : ℝ) ^ k * δ) ∧
      |recθ k| ≤ (2 : ℝ) ^ k * (1 / 25 + 2 * ε) - 2 * ε ∧
      (k < K → |recθ (k + 1) - 2 * recθ k| ≤ 2 * ε) := by
    intro k hk
    induction k with
    | zero =>
      have hZδ : ‖Z δ - 1‖ ≤ 1 / 50 := hZ_small δ ⟨le_of_lt hδ_pos, hδ_le⟩
      have hexp0 : Complex.exp (Complex.I * Complex.ofReal (recθ 0)) = Z ((2 : ℝ) ^ 0 * δ) := by
        simpa [recθ] using ix3_exp_arg_of_norm_one (Z δ) (hZ_norm δ)
      have habs0 : |recθ 0| ≤ (2 : ℝ) ^ 0 * (1 / 25 + 2 * ε) - 2 * ε := by
        have h := ix3_abs_arg_le_two_norm_sub_one (Z δ) (hZ_norm δ) (by linarith)
        simpa [recθ] using (by linarith : |Complex.arg (Z δ)| ≤ (1 : ℝ) * (1 / 25 + 2 * ε) - 2 * ε)
      refine ⟨hexp0, habs0, ?_⟩
      intro hkK
      have h2δ_le : (2 : ℝ) ^ 0 * δ + (2 : ℝ) ^ 0 * δ ≤ 1 / 100 := by
        have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ K := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
        have : (2 : ℝ) ^ 0 * δ + (2 : ℝ) ^ 0 * δ = (2 : ℝ) ^ 1 * δ := by ring
        rw [this, ← h2Kδ]
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt hδ_pos)
      have hhom := hZ_hom ((2 : ℝ) ^ 0 * δ) ((2 : ℝ) ^ 0 * δ) (by positivity) (by positivity) h2δ_le
      have hsum_eq : (2 : ℝ) ^ 0 * δ + (2 : ℝ) ^ 0 * δ = (2 : ℝ) ^ 1 * δ := by ring
      rw [hsum_eq] at hhom
      set q : ℂ := Z ((2 : ℝ) ^ 1 * δ) * Complex.exp (Complex.I * ((-(2 * recθ 0) : ℝ) : ℂ))
      have hq_norm : ‖q‖ = 1 := by
        dsimp [q]; rw [norm_mul, hZ_norm, ix3_norm_exp_I, mul_one]
      have hq_sub : ‖q - 1‖ = ‖Z ((2 : ℝ) ^ 1 * δ) - Z ((2 : ℝ) ^ 0 * δ) * Z ((2 : ℝ) ^ 0 * δ)‖ := by
        have he2 : Complex.exp (Complex.I * ((-(2 * recθ 0) : ℝ) : ℂ)) *
            (Z ((2 : ℝ) ^ 0 * δ) * Z ((2 : ℝ) ^ 0 * δ)) = 1 := by
          rw [← hexp0, ← Complex.exp_add, ← Complex.exp_add]
          have h0 : Complex.I * ((-(2 * recθ 0) : ℝ) : ℂ) +
              (Complex.I * Complex.ofReal (recθ 0) + Complex.I * Complex.ofReal (recθ 0)) = 0 := by push_cast; ring
          rw [h0, Complex.exp_zero]
        have hfac : q - 1 = (Z ((2 : ℝ) ^ 1 * δ) - Z ((2 : ℝ) ^ 0 * δ) * Z ((2 : ℝ) ^ 0 * δ)) *
            Complex.exp (Complex.I * ((-(2 * recθ 0) : ℝ) : ℂ)) := by
          dsimp [q]; rw [sub_mul, mul_comm (Z ((2 : ℝ) ^ 0 * δ) * Z ((2 : ℝ) ^ 0 * δ)), he2]
        rw [hfac, norm_mul, ix3_norm_exp_I, mul_one]
      have hstep_eq : recθ (0 + 1) - 2 * recθ 0 = Complex.arg q := by
        dsimp [recθ, q]; ring
      rw [hstep_eq]
      have h := ix3_abs_arg_le_two_norm_sub_one q hq_norm (by rw [hq_sub]; exact le_trans hhom (by linarith only [hε_small]))
      rw [hq_sub] at h
      linarith only [h, hhom]
    | succ k ih =>
      obtain ⟨hexp_k, habs_k, hstep_k⟩ := ih (by omega)
      have hstep := hstep_k (by omega)
      set q : ℂ := Z ((2 : ℝ) ^ (k + 1) * δ) * Complex.exp (Complex.I * ((-(2 * recθ k) : ℝ) : ℂ))
      have hq_norm : ‖q‖ = 1 := by
        dsimp [q]; rw [norm_mul, hZ_norm, ix3_norm_exp_I, mul_one]
      have hexp_succ : Complex.exp (Complex.I * Complex.ofReal (recθ (k + 1))) = Z ((2 : ℝ) ^ (k + 1) * δ) := by
        have hdef : recθ (k + 1) = 2 * recθ k + Complex.arg q := rfl
        rw [hdef]
        have hsplit : Complex.exp (Complex.I * ((2 * recθ k + Complex.arg q : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((2 * recθ k : ℝ) : ℂ)) * Complex.exp (Complex.I * (Complex.arg q : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hsplit, ix3_exp_arg_of_norm_one q hq_norm]
        dsimp [q]
        rw [← mul_assoc, mul_comm (Complex.exp (Complex.I * ((2 * recθ k : ℝ) : ℂ))), mul_assoc, ← Complex.exp_add]
        have h0 : Complex.I * ((2 * recθ k : ℝ) : ℂ) + Complex.I * ((-(2 * recθ k) : ℝ) : ℂ) = 0 := by push_cast; ring
        rw [h0, Complex.exp_zero, mul_one]
      have habs_succ : |recθ (k + 1)| ≤ (2 : ℝ) ^ (k + 1) * (1 / 25 + 2 * ε) - 2 * ε := by
        have h1 : |recθ (k + 1)| ≤ 2 * |recθ k| + |recθ (k + 1) - 2 * recθ k| := by
          have := abs_add_le (2 * recθ k) (recθ (k + 1) - 2 * recθ k)
          rw [add_sub_cancel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
          exact this
        rw [pow_succ]
        linarith
      refine ⟨hexp_succ, habs_succ, ?_⟩
      intro hk1K
      have h2k_le : (2 : ℝ) ^ (k + 1) * δ + (2 : ℝ) ^ (k + 1) * δ ≤ 1 / 100 := by
        have h1 : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ K := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
        have : (2 : ℝ) ^ (k + 1) * δ + (2 : ℝ) ^ (k + 1) * δ = (2 : ℝ) ^ (k + 2) * δ := by
          rw [pow_succ]; ring
        rw [this, ← h2Kδ]
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt hδ_pos)
      have hhom := hZ_hom ((2 : ℝ) ^ (k + 1) * δ) ((2 : ℝ) ^ (k + 1) * δ) (by positivity) (by positivity) h2k_le
      have hsum_eq : (2 : ℝ) ^ (k + 1) * δ + (2 : ℝ) ^ (k + 1) * δ = (2 : ℝ) ^ (k + 2) * δ := by
        rw [pow_succ]; ring
      rw [hsum_eq] at hhom
      set q' : ℂ := Z ((2 : ℝ) ^ (k + 2) * δ) * Complex.exp (Complex.I * ((-(2 * recθ (k + 1)) : ℝ) : ℂ))
      have hq'_norm : ‖q'‖ = 1 := by
        dsimp [q']; rw [norm_mul, hZ_norm, ix3_norm_exp_I, mul_one]
      have hq'_sub : ‖q' - 1‖ = ‖Z ((2 : ℝ) ^ (k + 2) * δ) - Z ((2 : ℝ) ^ (k + 1) * δ) * Z ((2 : ℝ) ^ (k + 1) * δ)‖ := by
        have he2 : Complex.exp (Complex.I * ((-(2 * recθ (k + 1)) : ℝ) : ℂ)) *
            (Z ((2 : ℝ) ^ (k + 1) * δ) * Z ((2 : ℝ) ^ (k + 1) * δ)) = 1 := by
          rw [← hexp_succ, ← Complex.exp_add, ← Complex.exp_add]
          have h0 : Complex.I * ((-(2 * recθ (k + 1)) : ℝ) : ℂ) +
              (Complex.I * Complex.ofReal (recθ (k + 1)) + Complex.I * Complex.ofReal (recθ (k + 1))) = 0 := by push_cast; ring
          rw [h0, Complex.exp_zero]
        have hfac : q' - 1 = (Z ((2 : ℝ) ^ (k + 2) * δ) - Z ((2 : ℝ) ^ (k + 1) * δ) * Z ((2 : ℝ) ^ (k + 1) * δ)) *
            Complex.exp (Complex.I * ((-(2 * recθ (k + 1)) : ℝ) : ℂ)) := by
          dsimp [q']; rw [sub_mul, mul_comm (Z ((2 : ℝ) ^ (k + 1) * δ) * Z ((2 : ℝ) ^ (k + 1) * δ)), he2]
        rw [hfac, norm_mul, ix3_norm_exp_I, mul_one]
      have hstep_eq : recθ (k + 2) - 2 * recθ (k + 1) = Complex.arg q' := by
        change (2 * recθ (k + 1) + Complex.arg q') - 2 * recθ (k + 1) = Complex.arg q'
        ring
      rw [hstep_eq]
      have h := ix3_abs_arg_le_two_norm_sub_one q' hq'_norm (by rw [hq'_sub]; linarith)
      rw [hq'_sub] at h
      linarith
  let σ : ℝ := 100 * recθ K
  have hσ_bound : |σ| ≤ 600 * B := by
    have hK_abs : |recθ K| ≤ (2 : ℝ) ^ K * (1 / 25 + 2 * ε) := by
      have h0 := (hrec_props K (le_refl K)).2.1
      linarith only [h0, hε0]
    dsimp [σ]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    nlinarith only [hK_abs, h2K_le, hε_small, hε0, hB1]
  have hdyadic_err : ∀ m ≤ K, |recθ m - σ * ((2 : ℝ) ^ m * δ)| ≤ 2 * ε := by
    have haux : ∀ d ≤ K, |recθ (K - d) - recθ K / (2 : ℝ) ^ d| ≤ 2 * ε := by
      intro d hd
      induction d with
      | zero => simp; linarith
      | succ d ih =>
        have hprev := ih (by omega)
        have hstep := (hrec_props (K - (d + 1)) (by omega)).2.2 (by omega)
        have hk_eq : K - (d + 1) + 1 = K - d := by omega
        rw [hk_eq] at hstep
        have hrew : recθ (K - (d + 1)) - recθ K / (2 : ℝ) ^ (d + 1) =
            -(recθ (K - d) - 2 * recθ (K - (d + 1))) / 2 + (recθ (K - d) - recθ K / (2 : ℝ) ^ d) / 2 := by
          rw [pow_succ]; ring
        rw [hrew]
        have htri := abs_add_le (-(recθ (K - d) - 2 * recθ (K - (d + 1))) / 2)
          ((recθ (K - d) - recθ K / (2 : ℝ) ^ d) / 2)
        rw [abs_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        linarith
    intro m hm
    have h1 := haux (K - m) (by omega)
    have hkm : K - (K - m) = m := by omega
    rw [hkm] at h1
    have hσ_eq : σ * ((2 : ℝ) ^ m * δ) = recθ K / (2 : ℝ) ^ (K - m) := by
      dsimp [σ, δ]
      have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ m * (2 : ℝ) ^ (K - m) := by
        rw [← pow_add, Nat.add_sub_of_le hm]
      rw [hpow]
      field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity, show (2 : ℝ) ^ (K - m) ≠ 0 by positivity]
    rw [hσ_eq]
    exact h1
  let G : ℝ → ℂ := fun t => F t * Complex.exp (Complex.I * ((-(σ * t) : ℝ) : ℂ))
  have hG_norm : ∀ x ∈ Set.Icc 0 L, ‖G x‖ = 1 := by
    intro x hx
    dsimp [G]
    rw [norm_mul, hFnorm x hx, ix3_norm_exp_I, mul_one]
  have hG_lip : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ‖G x - G y‖ ≤ 601 * B * |x - y| := by
    intro x hx y hy
    dsimp [G]
    have hdecomp : F x * Complex.exp (Complex.I * ((-(σ * x) : ℝ) : ℂ)) -
        F y * Complex.exp (Complex.I * ((-(σ * y) : ℝ) : ℂ)) =
        (F x - F y) * Complex.exp (Complex.I * ((-(σ * x) : ℝ) : ℂ)) +
        F y * (Complex.exp (Complex.I * ((-(σ * x) : ℝ) : ℂ)) - Complex.exp (Complex.I * ((-(σ * y) : ℝ) : ℂ))) := by
      ring
    rw [hdecomp]
    have htri := norm_add_le ((F x - F y) * Complex.exp (Complex.I * ((-(σ * x) : ℝ) : ℂ)))
      (F y * (Complex.exp (Complex.I * ((-(σ * x) : ℝ) : ℂ)) - Complex.exp (Complex.I * ((-(σ * y) : ℝ) : ℂ))))
    rw [norm_mul, ix3_norm_exp_I, mul_one, norm_mul, hFnorm y hy, one_mul] at htri
    have hexp_diff : ‖Complex.exp (Complex.I * ((-(σ * x) : ℝ) : ℂ)) - Complex.exp (Complex.I * ((-(σ * y) : ℝ) : ℂ))‖ ≤
        |σ| * |x - y| := by
      have hfac : Complex.exp (Complex.I * ((-(σ * x) : ℝ) : ℂ)) - Complex.exp (Complex.I * ((-(σ * y) : ℝ) : ℂ)) =
          (Complex.exp (Complex.I * ((-(σ * (x - y)) : ℝ) : ℂ)) - 1) * Complex.exp (Complex.I * ((-(σ * y) : ℝ) : ℂ)) := by
        rw [sub_mul, one_mul, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hfac, norm_mul, ix3_norm_exp_I, mul_one]
      have h1 := ix3_norm_exp_sub_one_le (-(σ * (x - y)))
      rw [abs_neg, abs_mul] at h1
      exact h1
    have hFxy := hFlip x hx y hy
    nlinarith only [hFxy, htri, hexp_diff, hσ_bound, abs_nonneg (x - y)]
  have hG_cont : ContinuousOn G (Set.Icc 0 L) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε' hε'
    refine ⟨ε' / (601 * B), div_pos hε' (by positivity), ?_⟩
    intro y hy hxy
    rw [Real.dist_eq] at hxy
    rw [dist_eq_norm]
    have h1 := hG_lip y hy x hx
    have h2 : 601 * B * |y - x| < ε' := (lt_div_iff₀' (by positivity)).mp hxy
    linarith
  let W : ℝ → ℂ := fun h => Z h * Complex.exp (Complex.I * ((-(σ * h) : ℝ) : ℂ))
  have hW_norm : ∀ h, ‖W h‖ = 1 := by
    intro h; dsimp [W]; rw [norm_mul, hZ_norm, ix3_norm_exp_I, mul_one]
  have hG_int : ∀ h ∈ Set.Icc (0 : ℝ) (1 / 100), (∫ t in J, ‖G (t + h) - W h * G t‖ ^ 2) ≤ E₁ := by
    intro h hh
    have heq : ∀ t : ℝ, ‖G (t + h) - W h * G t‖ = ‖F (t + h) - Z h * F t‖ := by
      intro t
      dsimp [G, W]
      have hfac : F (t + h) * Complex.exp (Complex.I * ((-(σ * (t + h)) : ℝ) : ℂ)) -
          Z h * Complex.exp (Complex.I * ((-(σ * h) : ℝ) : ℂ)) * (F t * Complex.exp (Complex.I * ((-(σ * t) : ℝ) : ℂ))) =
          (F (t + h) - Z h * F t) * Complex.exp (Complex.I * ((-(σ * (t + h)) : ℝ) : ℂ)) := by
        have hadd : Complex.exp (Complex.I * ((-(σ * h) : ℝ) : ℂ)) * Complex.exp (Complex.I * ((-(σ * t) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((-(σ * (t + h)) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc F (t + h) * Complex.exp (Complex.I * ((-(σ * (t + h)) : ℝ) : ℂ)) -
            Z h * Complex.exp (Complex.I * ((-(σ * h) : ℝ) : ℂ)) * (F t * Complex.exp (Complex.I * ((-(σ * t) : ℝ) : ℂ)))
            = F (t + h) * Complex.exp (Complex.I * ((-(σ * (t + h)) : ℝ) : ℂ)) -
              Z h * F t * (Complex.exp (Complex.I * ((-(σ * h) : ℝ) : ℂ)) * Complex.exp (Complex.I * ((-(σ * t) : ℝ) : ℂ))) := by ring
          _ = F (t + h) * Complex.exp (Complex.I * ((-(σ * (t + h)) : ℝ) : ℂ)) -
              Z h * F t * Complex.exp (Complex.I * ((-(σ * (t + h)) : ℝ) : ℂ)) := by rw [hadd]
          _ = (F (t + h) - Z h * F t) * Complex.exp (Complex.I * ((-(σ * (t + h)) : ℝ) : ℂ)) := by ring
      rw [hfac, norm_mul, ix3_norm_exp_I, mul_one]
    simp_rw [heq]
    exact hZ_int h hh
  have hW_dyadic : ∀ m ≤ K, ‖W ((2 : ℝ) ^ m * δ) - 1‖ ≤ 2 * ε := by
    intro m hm
    dsimp [W]
    rw [← (hrec_props m hm).1, ← Complex.exp_add]
    have hrew : Complex.I * Complex.ofReal (recθ m) + Complex.I * Complex.ofReal (-(σ * ((2 : ℝ) ^ m * δ))) =
        Complex.I * Complex.ofReal (recθ m - σ * ((2 : ℝ) ^ m * δ)) := by push_cast; ring
    rw [hrew]
    exact le_trans (ix3_norm_exp_sub_one_le _) (hdyadic_err m hm)
  have hW_hom : ∀ h₁ h₂ : ℝ, 0 ≤ h₁ → 0 ≤ h₂ → h₁ + h₂ ≤ 1 / 100 →
      ‖W (h₁ + h₂) - W h₁ * W h₂‖ ≤ ε := by
    intro h₁ h₂ hh1 hh2 hh12
    dsimp [W]
    have hfac : Z (h₁ + h₂) * Complex.exp (Complex.I * ((-(σ * (h₁ + h₂)) : ℝ) : ℂ)) -
        Z h₁ * Complex.exp (Complex.I * ((-(σ * h₁) : ℝ) : ℂ)) * (Z h₂ * Complex.exp (Complex.I * ((-(σ * h₂) : ℝ) : ℂ))) =
        (Z (h₁ + h₂) - Z h₁ * Z h₂) * Complex.exp (Complex.I * ((-(σ * (h₁ + h₂)) : ℝ) : ℂ)) := by
      have hadd : Complex.exp (Complex.I * ((-(σ * h₁) : ℝ) : ℂ)) * Complex.exp (Complex.I * ((-(σ * h₂) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((-(σ * (h₁ + h₂)) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc Z (h₁ + h₂) * Complex.exp (Complex.I * ((-(σ * (h₁ + h₂)) : ℝ) : ℂ)) -
          Z h₁ * Complex.exp (Complex.I * ((-(σ * h₁) : ℝ) : ℂ)) * (Z h₂ * Complex.exp (Complex.I * ((-(σ * h₂) : ℝ) : ℂ)))
          = Z (h₁ + h₂) * Complex.exp (Complex.I * ((-(σ * (h₁ + h₂)) : ℝ) : ℂ)) -
            Z h₁ * Z h₂ * (Complex.exp (Complex.I * ((-(σ * h₁) : ℝ) : ℂ)) * Complex.exp (Complex.I * ((-(σ * h₂) : ℝ) : ℂ))) := by ring
        _ = Z (h₁ + h₂) * Complex.exp (Complex.I * ((-(σ * (h₁ + h₂)) : ℝ) : ℂ)) -
            Z h₁ * Z h₂ * Complex.exp (Complex.I * ((-(σ * (h₁ + h₂)) : ℝ) : ℂ)) := by rw [hadd]
        _ = (Z (h₁ + h₂) - Z h₁ * Z h₂) * Complex.exp (Complex.I * ((-(σ * (h₁ + h₂)) : ℝ) : ℂ)) := by ring
    rw [hfac, norm_mul, ix3_norm_exp_I, mul_one]
    exact hZ_hom h₁ h₂ hh1 hh2 hh12
  have hW_small_δ : ∀ h ∈ Set.Icc (0 : ℝ) δ, ‖W h - 1‖ ≤ 1 / 50 + 1 / 20 := by
    intro h hh
    have hZh : ‖Z h - 1‖ ≤ 1 / 50 := hZ_small h ⟨hh.1, le_trans hh.2 hδ_le⟩
    have hσδ : |σ| * δ ≤ 1 / 20 := by
      have hK_abs : |recθ K| ≤ (2 : ℝ) ^ K * (1 / 25 + 2 * ε) := by
        have h0 := (hrec_props K (le_refl K)).2.1
        linarith only [h0, hε0]
      dsimp [σ]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
      have h1 : 100 * |recθ K| * δ ≤ 100 * ((2 : ℝ) ^ K * (1 / 25 + 2 * ε)) * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_abs (by norm_num)) (le_of_lt hδ_pos)
      have h2 : 100 * ((2 : ℝ) ^ K * (1 / 25 + 2 * ε)) * δ = 1 / 25 + 2 * ε := by
        calc 100 * ((2 : ℝ) ^ K * (1 / 25 + 2 * ε)) * δ
            = 100 * ((2 : ℝ) ^ K * δ) * (1 / 25 + 2 * ε) := by ring
          _ = 100 * (1 / 100) * (1 / 25 + 2 * ε) := by rw [h2Kδ]
          _ = 1 / 25 + 2 * ε := by ring
      linarith only [h1, h2, hε_small]
    have hσh : |σ * h| ≤ 1 / 20 := by
      rw [abs_mul, abs_of_nonneg hh.1]
      exact le_trans (mul_le_mul_of_nonneg_left hh.2 (abs_nonneg σ)) hσδ
    have hrew : W h - 1 = (Z h - 1) * Complex.exp (Complex.I * ((-(σ * h) : ℝ) : ℂ)) +
        (Complex.exp (Complex.I * ((-(σ * h) : ℝ) : ℂ)) - 1) := by dsimp [W]; ring
    rw [hrew]
    have htri := norm_add_le ((Z h - 1) * Complex.exp (Complex.I * ((-(σ * h) : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((-(σ * h) : ℝ) : ℂ)) - 1)
    rw [norm_mul, ix3_norm_exp_I, mul_one] at htri
    have hexp := ix3_norm_exp_sub_one_le (-(σ * h))
    rw [abs_neg] at hexp
    linarith
  have hG_shift := ix3_A_stability B E₁ hB1 hE₁0 hE_big K (by dsimp [K]; omega) δ hδ_pos h2Kδ
    G W hG_norm hG_lip hG_cont hW_norm hG_int hW_dyadic hW_hom hW_small_δ
  have hz₀_exists := ix3_pick_z0 B E₁ hB1 hE₁0 G hG_norm hG_lip hG_cont hG_shift
  obtain ⟨z₀, hz₀_norm, hz₀_int0⟩ := hz₀_exists
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero] at hSvol
    linarith
  obtain ⟨hS, hhS_mem⟩ := hS_ne
  have hhS_Icc : hS ∈ Set.Icc (1 / 100 : ℝ) (1 / 50) := hSsub hhS_mem
  obtain ⟨zS, hzS_norm, hzS_int⟩ := hFtrans hS hhS_mem
  let WS : ℂ := zS * Complex.exp (Complex.I * ((-(σ * hS) : ℝ) : ℂ))
  have hWS_norm : ‖WS‖ = 1 := by
    dsimp [WS]; rw [norm_mul, hzS_norm, ix3_norm_exp_I, mul_one]
  have hG_hS_W : (∫ t in Set.Icc 0 (L - hS), ‖G (t + hS) - WS * G t‖ ^ 2) ≤ E := by
    have heq : ∀ t : ℝ, ‖G (t + hS) - WS * G t‖ = ‖F (t + hS) - zS * F t‖ := by
      intro t; dsimp [G, WS]
      have hadd : Complex.exp (Complex.I * ((-(σ * hS) : ℝ) : ℂ)) * Complex.exp (Complex.I * ((-(σ * t) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((-(σ * (t + hS)) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hfac : F (t + hS) * Complex.exp (Complex.I * ((-(σ * (t + hS)) : ℝ) : ℂ)) -
          zS * Complex.exp (Complex.I * ((-(σ * hS) : ℝ) : ℂ)) * (F t * Complex.exp (Complex.I * ((-(σ * t) : ℝ) : ℂ))) =
          (F (t + hS) - zS * F t) * Complex.exp (Complex.I * ((-(σ * (t + hS)) : ℝ) : ℂ)) := by
        calc F (t + hS) * Complex.exp (Complex.I * ((-(σ * (t + hS)) : ℝ) : ℂ)) -
            zS * Complex.exp (Complex.I * ((-(σ * hS) : ℝ) : ℂ)) * (F t * Complex.exp (Complex.I * ((-(σ * t) : ℝ) : ℂ)))
            = F (t + hS) * Complex.exp (Complex.I * ((-(σ * (t + hS)) : ℝ) : ℂ)) -
              zS * F t * (Complex.exp (Complex.I * ((-(σ * hS) : ℝ) : ℂ)) * Complex.exp (Complex.I * ((-(σ * t) : ℝ) : ℂ))) := by ring
          _ = F (t + hS) * Complex.exp (Complex.I * ((-(σ * (t + hS)) : ℝ) : ℂ)) -
              zS * F t * Complex.exp (Complex.I * ((-(σ * (t + hS)) : ℝ) : ℂ)) := by rw [hadd]
          _ = (F (t + hS) - zS * F t) * Complex.exp (Complex.I * ((-(σ * (t + hS)) : ℝ) : ℂ)) := by ring
      rw [hfac, norm_mul, ix3_norm_exp_I, mul_one]
    simp_rw [heq]
    exact hzS_int
  have hfull_G : (∫ t in Set.Icc 0 L, ‖G t - z₀‖ ^ 2) ≤ ((4 : ℝ) ^ 19 + (4 : ℝ) ^ 4) * (60000000 * E₁) :=
    ix3_extend_by_hS N hN1 E E₁ hE0 rfl G z₀ hS WS hG_norm hG_cont hG_shift hz₀_int0 hhS_Icc hG_hS_W
  let b : ℝ := Complex.arg z₀
  refine ⟨σ, b, ?_, ?_⟩
  · have hC1000 : 1000 ≤ C := le_max_left _ _
    nlinarith only [hC1000, hσ_bound, hB1]
  · have heq_int : ∀ t : ℝ, ‖F t - Complex.exp (Complex.I * ((b + σ * t : ℝ) : ℂ))‖ = ‖G t - z₀‖ := by
      intro t
      dsimp [G]
      have hz₀_exp : Complex.exp (Complex.I * (b : ℂ)) = z₀ := ix3_exp_arg_of_norm_one z₀ hz₀_norm
      have hfac : F t * Complex.exp (Complex.I * ((-(σ * t) : ℝ) : ℂ)) - z₀ =
          (F t - Complex.exp (Complex.I * ((b + σ * t : ℝ) : ℂ))) * Complex.exp (Complex.I * ((-(σ * t) : ℝ) : ℂ)) := by
        rw [sub_mul, ← Complex.exp_add]
        have hrew : Complex.I * ((b + σ * t : ℝ) : ℂ) + Complex.I * ((-(σ * t) : ℝ) : ℂ) = Complex.I * (b : ℂ) := by
          push_cast; ring
        rw [hrew, hz₀_exp]
      rw [hfac, norm_mul, ix3_norm_exp_I, mul_one]
    simp_rw [heq_int]
    have hC_ge : (10 ^ 21 : ℝ) * (N : ℝ) ^ 2 ≤ C := le_max_right _ _
    have hnum : ((4 : ℝ) ^ 19 + (4 : ℝ) ^ 4) * (60000000 * 4) ≤ (10 ^ 21 : ℝ) := by norm_num
    have hbound : ((4 : ℝ) ^ 19 + (4 : ℝ) ^ 4) * (60000000 * E₁) ≤ C * E := by
      dsimp [E₁]
      have h1 : ((4 : ℝ) ^ 19 + (4 : ℝ) ^ 4) * (60000000 * (4 * (N : ℝ) ^ 2 * E)) =
          (((4 : ℝ) ^ 19 + (4 : ℝ) ^ 4) * (60000000 * 4)) * ((N : ℝ) ^ 2 * E) := by ring
      rw [h1]
      have h2 : (((4 : ℝ) ^ 19 + (4 : ℝ) ^ 4) * (60000000 * 4)) * ((N : ℝ) ^ 2 * E) ≤
          (10 ^ 21 : ℝ) * ((N : ℝ) ^ 2 * E) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      have h3 : (10 ^ 21 : ℝ) * ((N : ℝ) ^ 2 * E) ≤ C * E := by
        have := mul_le_mul_of_nonneg_right hC_ge hE0
        linarith
      exact le_trans h2 h3
    exact le_trans hfull_G hbound
