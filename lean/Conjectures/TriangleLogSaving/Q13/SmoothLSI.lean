import Mathlib

namespace TriangleLogSavingQ13

open MeasureTheory Filter
open scoped Topology

noncomputable section

def cube (n : ℕ) : Set (Fin n → ℝ) := Set.Icc (0 : Fin n → ℝ) 1

def μUnit : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

def μCube (n : ℕ) : Measure (Fin n → ℝ) := volume.restrict (cube n)

lemma cube_eq_pi (n : ℕ) :
    cube n = Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
  ext x
  simp [cube, Pi.le_def]

lemma μCube_eq_pi (n : ℕ) :
    μCube n = Measure.pi (fun _ : Fin n => μUnit) := by
  rw [μCube, cube_eq_pi, μUnit, ← Measure.restrict_pi_pi, ← MeasureTheory.volume_pi]

lemma μUnit_univ : μUnit Set.univ = 1 := by
  rw [μUnit, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

instance instIsProbabilityMeasureμUnit : IsProbabilityMeasure μUnit :=
  ⟨μUnit_univ⟩

lemma μCube_univ (n : ℕ) : μCube n Set.univ = 1 := by
  rw [μCube_eq_pi, Measure.pi_univ]
  simp

instance instIsProbabilityMeasureμCube (n : ℕ) : IsProbabilityMeasure (μCube n) :=
  ⟨μCube_univ n⟩

lemma μUnit_eq_Ioc : μUnit = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  rw [μUnit]
  exact (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm

lemma integral_μUnit_eq_interval (g : ℝ → ℝ) :
    ∫ x : ℝ, g x ∂μUnit = ∫ x in (0 : ℝ)..1, g x := by
  rw [μUnit_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

lemma measurePreserving_cube_succ {n : ℕ} (p : Fin (n + 1)) :
    MeasurePreserving (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) p))
      (μCube (n + 1)) (μUnit.prod (μCube n)) := by
  rw [μCube_eq_pi (n + 1), μCube_eq_pi n]
  exact MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μUnit) p

lemma integrable_comp_insertNth {n : ℕ} (p : Fin (n + 1)) {F : (Fin (n + 1) → ℝ) → ℝ}
    (hF : Integrable F (μCube (n + 1))) :
    Integrable (fun q : ℝ × (Fin n → ℝ) => F (p.insertNth (α := fun _ => ℝ) q.1 q.2))
      (μUnit.prod (μCube n)) := by
  let e : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) p).symm
  have hmp : MeasurePreserving (⇑e) (μUnit.prod (μCube n)) (μCube (n + 1)) :=
    (measurePreserving_cube_succ p).symm
  change Integrable (fun q => F (e q)) (μUnit.prod (μCube n))
  exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hF

lemma integral_cube_succ_eq {n : ℕ} (p : Fin (n + 1)) {F : (Fin (n + 1) → ℝ) → ℝ}
    (hF : Integrable F (μCube (n + 1))) :
    ∫ x, F x ∂μCube (n + 1) =
      ∫ t, (∫ y, F (p.insertNth (α := fun _ => ℝ) t y) ∂μCube n) ∂μUnit := by
  let e : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) p).symm
  have hmp : MeasurePreserving (⇑e) (μUnit.prod (μCube n)) (μCube (n + 1)) :=
    (measurePreserving_cube_succ p).symm
  have hF_comp : Integrable (fun q : ℝ × (Fin n → ℝ) => F (e q)) (μUnit.prod (μCube n)) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hF
  rw [← hmp.integral_comp' F, integral_prod _ hF_comp]
  rfl

lemma memLp_cube_of_continuousOn {n : ℕ} {g : (Fin n → ℝ) → ℝ} (p : ENNReal)
    (hg : ContinuousOn g (cube n)) : MemLp g p (μCube n) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC x hx

lemma memLp_μUnit_of_continuousOn {g : ℝ → ℝ} (p : ENNReal)
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) : MemLp g p μUnit := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC x hx

lemma integrable_μUnit_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) : Integrable g μUnit :=
  (memLp_μUnit_of_continuousOn 1 hg).integrable le_rfl

lemma integrable_cube_of_continuousOn {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContinuousOn g (cube n)) : Integrable g (μCube n) :=
  (memLp_cube_of_continuousOn 1 hg).integrable le_rfl

lemma t_log_inv_le_one {t : ℝ} (ht0 : 0 < t) (_ht1 : t ≤ 1) :
    t * Real.log (1 / t) ≤ 1 := by
  have hlog : Real.log (1 / t) ≤ 1 / t - 1 :=
    Real.log_le_sub_one_of_pos (div_pos one_pos ht0)
  calc t * Real.log (1 / t) ≤ t * (1 / t - 1) := mul_le_mul_of_nonneg_left hlog ht0.le
    _ = 1 - t := by field_simp [ht0.ne']
    _ ≤ 1 := by linarith

lemma phi_bound (u : ℝ) :
    (1 + u) ^ 2 * Real.log ((1 + u) ^ 2) - (1 + u) ^ 2 + 1 ≤
      u ^ 2 * max 0 (Real.log (u ^ 2)) + 120 * u ^ 2 := by
  have hmax_nn : 0 ≤ u ^ 2 * max 0 (Real.log (u ^ 2)) :=
    mul_nonneg (sq_nonneg u) (le_max_left _ _)
  by_cases h1 : |u| ≤ 1 / 2
  · obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp h1
    have h1u : 0 < 1 + u := by linarith
    have hlog : Real.log ((1 + u) ^ 2) ≤ 2 * u := by
      rw [Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos h1u]
    have hmul : (1 + u) ^ 2 * Real.log ((1 + u) ^ 2) ≤ (1 + u) ^ 2 * (2 * u) :=
      mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
    have hpoly : (1 + u) ^ 2 * (2 * u) - (1 + u) ^ 2 + 1 ≤ 4 * u ^ 2 := by
      have : 2 * u ^ 3 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
      linarith
    linarith [hmax_nn, sq_nonneg u]
  · push Not at h1
    by_cases h2 : |u| ≤ 2
    · obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp h2
      have hsq_u : 1 / 4 < u ^ 2 := by
        cases abs_cases u with
        | inl h => nlinarith [h.1]
        | inr h => nlinarith [h.1]
      have hmain : (1 + u) ^ 2 * Real.log ((1 + u) ^ 2) - (1 + u) ^ 2 + 1 ≤ 28 := by
        by_cases hz : 1 + u = 0
        · rw [hz]; norm_num
        · have hlog : Real.log ((1 + u) ^ 2) ≤ 4 := by
            rw [Real.log_pow, Nat.cast_ofNat, ← Real.log_abs]
            have hle1 : Real.log |1 + u| ≤ |1 + u| - 1 :=
              Real.log_le_sub_one_of_pos (abs_pos.mpr hz)
            have hab : |1 + u| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
            linarith
          have hsq1u : (1 + u) ^ 2 ≤ 9 := by nlinarith
          calc (1 + u) ^ 2 * Real.log ((1 + u) ^ 2) - (1 + u) ^ 2 + 1
              ≤ (1 + u) ^ 2 * 4 - (1 + u) ^ 2 + 1 := by
                linarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg (1 + u))]
            _ = 3 * (1 + u) ^ 2 + 1 := by ring
            _ ≤ 3 * 9 + 1 := by linarith
            _ = 28 := by norm_num
      nlinarith
    · push Not at h2
      have hu2_gt4 : 4 < u ^ 2 := by
        cases abs_cases u with
        | inl h => nlinarith [h.1]
        | inr h => nlinarith [h.1]
      have h1u_ne : 1 + u ≠ 0 := by
        intro hz
        have : u = -1 := by linarith
        rw [this, abs_neg, abs_one] at h2
        norm_num at h2
      have hlog_u2_pos : 0 < Real.log (u ^ 2) :=
        Real.log_pos (by linarith)
      have hmax_eq : max 0 (Real.log (u ^ 2)) = Real.log (u ^ 2) :=
        max_eq_right hlog_u2_pos.le
      have hsq_1u : (1 + u) ^ 2 ≤ (9 / 4 : ℝ) * u ^ 2 := by
        have h_abs : |1 + u| ≤ (3 / 2 : ℝ) * |u| := by
          calc |1 + u| ≤ |1| + |u| := abs_add_le 1 u
            _ = 1 + |u| := by rw [abs_one]
            _ ≤ (1 / 2) * |u| + |u| := by linarith
            _ = (3 / 2 : ℝ) * |u| := by ring
        calc (1 + u) ^ 2 = |1 + u| ^ 2 := (sq_abs _).symm
          _ ≤ ((3 / 2 : ℝ) * |u|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h_abs 2
          _ = (9 / 4 : ℝ) * u ^ 2 := by rw [mul_pow, sq_abs]; ring
      have hlog_1u : Real.log ((1 + u) ^ 2) ≤ 2 + Real.log (u ^ 2) := by
        have hle : Real.log ((1 + u) ^ 2) ≤ Real.log ((9 / 4 : ℝ) * u ^ 2) :=
          Real.log_le_log (sq_pos_of_ne_zero h1u_ne) hsq_1u
        rw [Real.log_mul (by norm_num) (by positivity)] at hle
        have h94 : Real.log (9 / 4 : ℝ) ≤ 2 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 4)]
        linarith
      have hlog_u2_ub : Real.log (u ^ 2) ≤ 2 * |u| := by
        rw [Real.log_pow, Nat.cast_ofNat, ← Real.log_abs]
        have := Real.log_le_sub_one_of_pos (by linarith [abs_nonneg u] : 0 < |u|)
        linarith
      have h2u1_bd : (2 * u + 1) * Real.log (u ^ 2) ≤ 6 * u ^ 2 := by
        have ha : 2 * u + 1 ≤ 3 * |u| := by
          have : u ≤ |u| := le_abs_self u
          linarith
        calc (2 * u + 1) * Real.log (u ^ 2)
            ≤ (3 * |u|) * Real.log (u ^ 2) := mul_le_mul_of_nonneg_right ha hlog_u2_pos.le
          _ ≤ (3 * |u|) * (2 * |u|) := mul_le_mul_of_nonneg_left hlog_u2_ub (by positivity)
          _ = 6 * |u| ^ 2 := by ring
          _ = 6 * u ^ 2 := by rw [sq_abs]
      have hmul : (1 + u) ^ 2 * Real.log ((1 + u) ^ 2) ≤ (1 + u) ^ 2 * (2 + Real.log (u ^ 2)) :=
        mul_le_mul_of_nonneg_left hlog_1u (sq_nonneg _)
      rw [hmax_eq]
      have hsplit : (1 + u) ^ 2 * (2 + Real.log (u ^ 2)) =
          2 * (1 + u) ^ 2 + u ^ 2 * Real.log (u ^ 2) + (2 * u + 1) * Real.log (u ^ 2) := by ring
      nlinarith

lemma ent_le_of_pos {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {g : Ω → ℝ} (hg_int : Integrable g ν) (hg_ent : Integrable (fun x => g x * Real.log (g x)) ν)
    (_hg_nn : ∀ x, 0 ≤ g x) (hZ_pos : 0 < ∫ x, g x ∂ν) {a : ℝ} (ha : 0 < a) :
    (∫ x, g x * Real.log (g x) ∂ν) - (∫ x, g x ∂ν) * Real.log (∫ x, g x ∂ν) ≤
      ∫ x, (g x * Real.log (g x / a) - g x + a) ∂ν := by
  let Z := ∫ x, g x ∂ν
  have hpoint : ∀ x, g x * Real.log (g x / a) - g x + a =
      g x * Real.log (g x) - Real.log a * g x - g x + a := fun x => by
    by_cases hx : g x = 0
    · simp [hx]
    · rw [Real.log_div hx ha.ne']; ring
  have h1 : Integrable (fun x => g x * Real.log (g x) - Real.log a * g x) ν :=
    hg_ent.sub (hg_int.const_mul _)
  have h2 : Integrable (fun x => g x * Real.log (g x) - Real.log a * g x - g x) ν :=
    h1.sub hg_int
  have hrhs_eq : (∫ x, (g x * Real.log (g x / a) - g x + a) ∂ν) =
      (∫ x, g x * Real.log (g x) ∂ν) - Real.log a * Z - Z + a := by
    simp_rw [hpoint]
    rw [integral_add h2 (integrable_const a), integral_sub h1 hg_int, integral_sub hg_ent (hg_int.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [hrhs_eq]
  have hlog : Real.log (a / Z) ≤ a / Z - 1 := Real.log_le_sub_one_of_pos (div_pos ha hZ_pos)
  rw [Real.log_div ha.ne' hZ_pos.ne'] at hlog
  have hmul : Z * (Real.log a - Real.log Z) ≤ Z * (a / Z - 1) :=
    mul_le_mul_of_nonneg_left hlog hZ_pos.le
  have hZmul : Z * (a / Z - 1) = a - Z := by
    rw [mul_sub, mul_div_cancel₀ _ hZ_pos.ne', mul_one]
  linarith

lemma cauchy_schwarz_sq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {a b : Ω → ℝ} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    (∫ x, a x * b x ∂ν) ^ 2 ≤ (∫ x, (a x) ^ 2 ∂ν) * (∫ x, (b x) ^ 2 ∂ν) := by
  have ha2 : Integrable (fun x => (a x) ^ 2) ν := by simpa only [sq, Pi.mul_def] using ha.integrable_mul ha
  have hb2 : Integrable (fun x => (b x) ^ 2) ν := by simpa only [sq, Pi.mul_def] using hb.integrable_mul hb
  have hab : Integrable (fun x => a x * b x) ν := ha.integrable_mul hb
  let A := ∫ x, (a x) ^ 2 ∂ν
  let B := ∫ x, (b x) ^ 2 ∂ν
  let C := ∫ x, a x * b x ∂ν
  have hB_nn : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  by_cases hB0 : B = 0
  · have hb_ae : (fun x => (b x) ^ 2) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg (b x)) hb2).mp hB0
    have hab_ae : (fun x => a x * b x) =ᵐ[ν] 0 := by
      filter_upwards [hb_ae] with x hx
      have hbx : b x = 0 := sq_eq_zero_iff.mp hx
      simp [hbx]
    have hC0 : C = 0 := integral_eq_zero_of_ae hab_ae
    change C ^ 2 ≤ A * B
    rw [hC0, zero_pow two_ne_zero]
    exact mul_nonneg (integral_nonneg fun _ => sq_nonneg _) hB_nn
  · have hBp : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
    let t := C / B
    have hq_nn : 0 ≤ ∫ x, (a x - t * b x) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    have hexp : ∀ x, (a x - t * b x) ^ 2 = (a x) ^ 2 - 2 * t * (a x * b x) + t ^ 2 * (b x) ^ 2 :=
      fun x => by ring
    simp_rw [hexp] at hq_nn
    have h1 : Integrable (fun x => (a x) ^ 2 - 2 * t * (a x * b x)) ν :=
      ha2.sub (hab.const_mul _)
    rw [integral_add h1 (hb2.const_mul _), integral_sub ha2 (hab.const_mul _),
      integral_const_mul, integral_const_mul] at hq_nn
    have halg : A - 2 * t * C + t ^ 2 * B = A - C ^ 2 / B := by
      dsimp only [t]; field_simp [hBp.ne']; ring
    rw [halg] at hq_nn
    have hdiv : C ^ 2 / B ≤ A := by linarith
    exact (div_le_iff₀ hBp).mp hdiv

lemma g_sup_sq_le {g g' : ℝ → ℝ}
    (hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc (0 : ℝ) 1))
    (hg_mean : ∫ x in Set.Icc (0 : ℝ) 1, g x = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, (g x) ^ 2 ≤ ∫ t in Set.Icc (0 : ℝ) 1, (g' t) ^ 2 := by
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
  have hex0 : ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, g x₀ = 0 := by
    have h_le : ∃ x₁ ∈ Set.Icc (0 : ℝ) 1, g x₁ ≤ 0 := by
      by_contra h
      push Not at h
      obtain ⟨x₁, hx₁, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩ hg_cont
      have hpos : 0 < g x₁ := h x₁ hx₁
      have hint_ge : g x₁ ≤ ∫ x in Set.Icc (0 : ℝ) 1, g x := by
        change g x₁ ≤ ∫ x, g x ∂μUnit
        have hi : Integrable g μUnit := integrable_μUnit_of_continuousOn hg_cont
        have hle := integral_mono_ae (integrable_const (g x₁)) hi
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hmin hx)
        simpa [integral_const, probReal_univ] using hle
      linarith
    have h_ge : ∃ x₂ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x₂ := by
      by_contra h
      push Not at h
      obtain ⟨x₂, hx₂, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩ hg_cont
      have hneg : g x₂ < 0 := h x₂ hx₂
      have hint_le : ∫ x in Set.Icc (0 : ℝ) 1, g x ≤ g x₂ := by
        change ∫ x, g x ∂μUnit ≤ g x₂
        have hi : Integrable g μUnit := integrable_μUnit_of_continuousOn hg_cont
        have hle := integral_mono_ae hi (integrable_const (g x₂))
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hmax hx)
        simpa [integral_const, probReal_univ] using hle
      linarith
    obtain ⟨x₁, hx₁, hx₁_le⟩ := h_le
    obtain ⟨x₂, hx₂, hx₂_ge⟩ := h_ge
    have hmem : (0 : ℝ) ∈ g '' Set.uIcc x₁ x₂ :=
      intermediate_value_uIcc (hg_cont.mono (Set.uIcc_subset_Icc hx₁ hx₂))
        ⟨min_le_of_left_le hx₁_le, le_max_of_le_right hx₂_ge⟩
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := hmem
    exact ⟨x₀, Set.uIcc_subset_Icc hx₁ hx₂ hx₀, hx₀_eq⟩
  obtain ⟨x₀, hx₀, hg₀⟩ := hex0
  intro x hx
  have hsub : Set.uIcc x₀ x ⊆ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc hx₀ hx
  have hint_g : ∫ t in x₀..x, g' t = g x - g x₀ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
    · intro t ht; exact hg_deriv t (hsub ht)
    · exact (hg'_cont.mono hsub).intervalIntegrable
  rw [hg₀, sub_zero] at hint_g
  have habs_sub : |g x| ≤ ∫ t in (0 : ℝ)..1, |g' t| := by
    have h01_sub : Set.uIcc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hi0 : IntervalIntegrable (fun t => |g' t|) volume 0 1 :=
      (hg'_cont.abs.mono h01_sub).intervalIntegrable
    have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rcases le_total x₀ x with hle | hle
    · have h1 : |∫ t in x₀..x, g' t| ≤ ∫ t in x₀..x, |g' t| :=
        intervalIntegral.abs_integral_le_integral_abs hle
      have ha1 : 0 ≤ ∫ t in (0 : ℝ)..x₀, |g' t| :=
        intervalIntegral.integral_nonneg hx₀.1 fun _ _ => abs_nonneg _
      have ha2 : 0 ≤ ∫ t in x..1, |g' t| :=
        intervalIntegral.integral_nonneg hx.2 fun _ _ => abs_nonneg _
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (hi0.mono_set (Set.uIcc_subset_Icc h0m hx₀))
        (hi0.mono_set (Set.uIcc_subset_Icc hx₀ hx))
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (hi0.mono_set (Set.uIcc_subset_Icc h0m hx))
        (hi0.mono_set (Set.uIcc_subset_Icc hx h1m))
      rw [hint_g] at h1; linarith
    · have h1 : |∫ t in x..x₀, g' t| ≤ ∫ t in x..x₀, |g' t| :=
        intervalIntegral.abs_integral_le_integral_abs hle
      have hsym : ∫ t in x..x₀, g' t = -∫ t in x₀..x, g' t := intervalIntegral.integral_symm _ _
      rw [hsym, abs_neg, hint_g] at h1
      have ha1 : 0 ≤ ∫ t in (0 : ℝ)..x, |g' t| :=
        intervalIntegral.integral_nonneg hx.1 fun _ _ => abs_nonneg _
      have ha2 : 0 ≤ ∫ t in x₀..1, |g' t| :=
        intervalIntegral.integral_nonneg hx₀.2 fun _ _ => abs_nonneg _
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (hi0.mono_set (Set.uIcc_subset_Icc h0m hx))
        (hi0.mono_set (Set.uIcc_subset_Icc hx hx₀))
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (hi0.mono_set (Set.uIcc_subset_Icc h0m hx₀))
        (hi0.mono_set (Set.uIcc_subset_Icc hx₀ h1m))
      linarith
  have hcs := cauchy_schwarz_sq (ν := μUnit)
    (memLp_μUnit_of_continuousOn 2 hg'_cont.abs)
    (memLp_μUnit_of_continuousOn 2 (continuousOn_const (c := (1 : ℝ))))
  simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul, sq_abs] at hcs
  have hL : (∫ t in (0 : ℝ)..1, |g' t|) = ∫ t, |g' t| ∂μUnit :=
    (integral_μUnit_eq_interval _).symm
  have hR : (∫ t in Set.Icc (0 : ℝ) 1, (g' t) ^ 2) = ∫ t, (g' t) ^ 2 ∂μUnit := rfl
  rw [hL] at habs_sub
  rw [hR]
  have hsq : (g x) ^ 2 ≤ (∫ t, |g' t| ∂μUnit) ^ 2 := by
    calc (g x) ^ 2 = |g x| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ t, |g' t| ∂μUnit) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_sub 2
  exact hsq.trans hcs

lemma lsi_one {h h' : ℝ → ℝ}
    (hh_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' x) x)
    (hh'_cont : ContinuousOn h' (Set.Icc (0 : ℝ) 1))
    (hh_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < h x) :
    (∫ x in Set.Icc (0 : ℝ) 1, (h x) ^ 2 * Real.log ((h x) ^ 2)) -
      (∫ x in Set.Icc (0 : ℝ) 1, (h x) ^ 2) *
        Real.log (∫ x in Set.Icc (0 : ℝ) 1, (h x) ^ 2) ≤
      121 * ∫ x in Set.Icc (0 : ℝ) 1, (h' x) ^ 2 := by
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1) :=
    fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt
  let m : ℝ := ∫ x, h x ∂μUnit
  let g : ℝ → ℝ := fun x => h x - m
  have hh_int : Integrable h μUnit := integrable_μUnit_of_continuousOn hh_cont
  have hh2_cont : ContinuousOn (fun x => (h x) ^ 2) (Set.Icc (0 : ℝ) 1) := hh_cont.pow 2
  have hh2_int : Integrable (fun x => (h x) ^ 2) μUnit := integrable_μUnit_of_continuousOn hh2_cont
  have hh2_ent_cont : ContinuousOn (fun x => (h x) ^ 2 * Real.log ((h x) ^ 2)) (Set.Icc (0 : ℝ) 1) :=
    hh2_cont.mul (hh2_cont.log fun x hx => (sq_pos_of_pos (hh_pos x hx)).ne')
  have hh2_ent_int : Integrable (fun x => (h x) ^ 2 * Real.log ((h x) ^ 2)) μUnit :=
    integrable_μUnit_of_continuousOn hh2_ent_cont
  have hg_int : Integrable g μUnit := hh_int.sub (integrable_const m)
  have hg_mean : ∫ x in Set.Icc (0 : ℝ) 1, g x = 0 := by
    change ∫ x, (h x - m) ∂μUnit = 0
    rw [integral_sub hh_int (integrable_const m), integral_const, probReal_univ, one_smul]
    dsimp only [m]; ring
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (h' x) x :=
    fun x hx => (hh_deriv x hx).sub_const m
  have hg_sup := g_sup_sq_le hg_deriv hh'_cont hg_mean
  let E : ℝ := ∫ t, (h' t) ^ 2 ∂μUnit
  have hg2_cont : ContinuousOn (fun x => (g x) ^ 2) (Set.Icc (0 : ℝ) 1) :=
    (hh_cont.sub continuousOn_const).pow 2
  have hg2_int : Integrable (fun x => (g x) ^ 2) μUnit :=
    integrable_μUnit_of_continuousOn hg2_cont
  have hE_nn : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hG2_le_E : ∫ x, (g x) ^ 2 ∂μUnit ≤ E := by
    have hle := integral_mono_ae hg2_int (integrable_const E)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hg_sup x hx)
    simpa [integral_const, probReal_univ] using hle
  have hm_pos : 0 < m := by
    obtain ⟨x₁, hx₁, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩ hh_cont
    have h1 := integral_mono_ae (integrable_const (h x₁)) hh_int
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hmin hx)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    exact lt_of_lt_of_le (hh_pos x₁ hx₁) h1
  have hZ_eq : ∫ x, (h x) ^ 2 ∂μUnit = m ^ 2 + ∫ x, (g x) ^ 2 ∂μUnit := by
    have hexp : ∀ x, (h x) ^ 2 = m ^ 2 + 2 * m * g x + (g x) ^ 2 := fun x => by
      dsimp only [g]; ring
    simp_rw [hexp]
    have h2m_int : Integrable (fun x => m ^ 2 + 2 * m * g x) μUnit :=
      (integrable_const _).add (hg_int.const_mul _)
    rw [integral_add h2m_int hg2_int, integral_add (integrable_const _) (hg_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      show ∫ x, g x ∂μUnit = 0 from hg_mean, mul_zero, add_zero]
  have hZ_pos : 0 < ∫ x, (h x) ^ 2 ∂μUnit := by
    have hnn : 0 ≤ ∫ x, (g x) ^ 2 ∂μUnit := integral_nonneg fun _ => sq_nonneg _
    linarith [sq_pos_of_pos hm_pos]
  let Z := ∫ x, (h x) ^ 2 ∂μUnit
  by_cases hE0 : E = 0
  · have hg2_0 : ∫ x, (g x) ^ 2 ∂μUnit = 0 :=
      le_antisymm (hG2_le_E.trans hE0.le) (integral_nonneg fun _ => sq_nonneg _)
    have hg_ae : (fun x => (g x) ^ 2) =ᵐ[μUnit] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) hg2_int).mp hg2_0
    have hh_ae : (fun x => (h x) ^ 2 * Real.log ((h x) ^ 2)) =ᵐ[μUnit]
        fun _ => m ^ 2 * Real.log (m ^ 2) := by
      filter_upwards [hg_ae] with x hx
      have hgx : g x = 0 := sq_eq_zero_iff.mp hx
      have hhx : h x = m := sub_eq_zero.mp hgx
      rw [hhx]
    have hZ_m2 : Z = m ^ 2 := by dsimp only [Z]; rw [hZ_eq, hg2_0, add_zero]
    change (∫ x, (h x) ^ 2 * Real.log ((h x) ^ 2) ∂μUnit) - Z * Real.log Z ≤ 121 * E
    rw [integral_congr_ae hh_ae, integral_const, probReal_univ, one_smul, hZ_m2, hE0]
    norm_num
  · have hEp : 0 < E := lt_of_le_of_ne hE_nn (Ne.symm hE0)
    by_cases hcase : m ^ 2 ≤ ∫ x, (g x) ^ 2 ∂μUnit
    · have hm_le : m ≤ Real.sqrt E :=
        Real.le_sqrt_of_sq_le (hcase.trans hG2_le_E)
      have hh_ub : ∀ x ∈ Set.Icc (0 : ℝ) 1, (h x) ^ 2 ≤ 4 * E := fun x hx => by
        have hgx : |g x| ≤ Real.sqrt E := Real.abs_le_sqrt (hg_sup x hx)
        have hhx : |h x| ≤ 2 * Real.sqrt E := by
          calc |h x| = |m + g x| := by dsimp only [g]; ring_nf
            _ ≤ |m| + |g x| := abs_add_le m (g x)
            _ = m + |g x| := by rw [abs_of_pos hm_pos]
            _ ≤ Real.sqrt E + Real.sqrt E := by linarith
            _ = 2 * Real.sqrt E := by ring
        calc (h x) ^ 2 = |h x| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * Real.sqrt E) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hhx 2
          _ = 4 * (Real.sqrt E) ^ 2 := by ring
          _ = 4 * E := by rw [Real.sq_sqrt hE_nn]
      have hZ_ub : Z ≤ 4 * E := by
        dsimp only [Z]
        have hle := integral_mono_ae hh2_int (integrable_const (4 * E))
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hh_ub x hx)
        simpa [integral_const, probReal_univ] using hle
      have hent_ub : ∫ x, (h x) ^ 2 * Real.log ((h x) ^ 2) ∂μUnit ≤ Z * Real.log (4 * E) := by
        have hle : ∫ x, (h x) ^ 2 * Real.log ((h x) ^ 2) ∂μUnit ≤
            ∫ x, (h x) ^ 2 * Real.log (4 * E) ∂μUnit := by
          refine integral_mono_ae hh2_ent_int (hh2_int.mul_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (sq_pos_of_pos (hh_pos x hx)) (hh_ub x hx)) (sq_nonneg _)
        rw [integral_mul_const] at hle
        exact hle
      have ht := t_log_inv_le_one (div_pos hZ_pos (by linarith)) ((div_le_one (by linarith)).mpr hZ_ub)
      have hkey : Z * Real.log (4 * E) - Z * Real.log Z ≤ 4 * E := by
        have h1 : Z * Real.log (4 * E) - Z * Real.log Z = (4 * E) * ((Z / (4 * E)) * Real.log (1 / (Z / (4 * E)))) := by
          rw [one_div, inv_div, Real.log_div (by linarith) hZ_pos.ne']
          field_simp [hEp.ne']
          ring
        rw [h1]
        nlinarith
      change (∫ x, (h x) ^ 2 * Real.log ((h x) ^ 2) ∂μUnit) - Z * Real.log Z ≤ 121 * E
      linarith
    · push Not at hcase
      have hEnt_m2 := ent_le_of_pos hh2_int hh2_ent_int (fun x => sq_nonneg (h x)) hZ_pos (sq_pos_of_pos hm_pos)
      let u : ℝ → ℝ := fun x => g x / m
      have hpoint_phi : ∀ x, (h x) ^ 2 * Real.log ((h x) ^ 2 / m ^ 2) - (h x) ^ 2 + m ^ 2 =
          m ^ 2 * ((1 + u x) ^ 2 * Real.log ((1 + u x) ^ 2) - (1 + u x) ^ 2 + 1) := fun x => by
        have h1u : 1 + u x = h x / m := by dsimp only [u, g]; field_simp [hm_pos.ne']; ring
        rw [h1u, div_pow]
        field_simp [hm_pos.ne']
      let M2 : ℝ := E / m ^ 2
      have hM2_nn : 0 ≤ M2 := div_nonneg hE_nn (sq_nonneg _)
      have hu2_cont : ContinuousOn (fun x => (u x) ^ 2) (Set.Icc (0 : ℝ) 1) :=
        ((hh_cont.sub continuousOn_const).div_const m).pow 2
      have hu2_int : Integrable (fun x => (u x) ^ 2) μUnit :=
        integrable_μUnit_of_continuousOn hu2_cont
      have hu_sup : ∀ x ∈ Set.Icc (0 : ℝ) 1, (u x) ^ 2 ≤ M2 := fun x hx => by
        dsimp only [u, M2]
        rw [div_pow]
        exact div_le_div_of_nonneg_right (hg_sup x hx) (sq_nonneg m)
      have hpoint_ub : ∀ x ∈ Set.Icc (0 : ℝ) 1,
          (h x) ^ 2 * Real.log ((h x) ^ 2 / m ^ 2) - (h x) ^ 2 + m ^ 2 ≤
            m ^ 2 * (max 0 (Real.log M2) * (u x) ^ 2 + 120 * (u x) ^ 2) := fun x hx => by
        rw [hpoint_phi x]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg m)
        have hphi := phi_bound (u x)
        have hmax_le : (u x) ^ 2 * max 0 (Real.log ((u x) ^ 2)) ≤ max 0 (Real.log M2) * (u x) ^ 2 := by
          rw [mul_comm (max 0 (Real.log M2))]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          by_cases hux0 : u x = 0
          · simp [hux0]
          · exact max_le_max le_rfl (Real.log_le_log (sq_pos_of_ne_zero hux0) (hu_sup x hx))
        linarith
      have hrhs_int : Integrable (fun x => m ^ 2 * (max 0 (Real.log M2) * (u x) ^ 2 + 120 * (u x) ^ 2)) μUnit :=
        ((hu2_int.const_mul _).add (hu2_int.const_mul _)).const_mul _
      have hlhs_int : Integrable (fun x => (h x) ^ 2 * Real.log ((h x) ^ 2 / m ^ 2) - (h x) ^ 2 + m ^ 2) μUnit := by
        have hpt : ∀ x, (h x) ^ 2 * Real.log ((h x) ^ 2 / m ^ 2) - (h x) ^ 2 + m ^ 2 =
            (h x) ^ 2 * Real.log ((h x) ^ 2) - Real.log (m ^ 2) * (h x) ^ 2 - (h x) ^ 2 + m ^ 2 := fun x => by
          by_cases hx : h x = 0
          · simp [hx]
          · rw [Real.log_div (sq_pos_of_ne_zero hx).ne' (sq_pos_of_pos hm_pos).ne']; ring
        simp_rw [hpt]
        exact (((hh2_ent_int.sub (hh2_int.const_mul _)).sub hh2_int).add (integrable_const _))
      have hint_ub : ∫ x, ((h x) ^ 2 * Real.log ((h x) ^ 2 / m ^ 2) - (h x) ^ 2 + m ^ 2) ∂μUnit ≤
          m ^ 2 * ((max 0 (Real.log M2) + 120) * ∫ x, (u x) ^ 2 ∂μUnit) := by
        have hmono := integral_mono_ae hlhs_int hrhs_int
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hpoint_ub x hx)
        have hmul_eq : ∫ x, m ^ 2 * (max 0 (Real.log M2) * (u x) ^ 2 + 120 * (u x) ^ 2) ∂μUnit =
            m ^ 2 * ((max 0 (Real.log M2) + 120) * ∫ x, (u x) ^ 2 ∂μUnit) := by
          rw [integral_const_mul, integral_add (hu2_int.const_mul _) (hu2_int.const_mul _),
            integral_const_mul, integral_const_mul]
          ring
        exact hmono.trans_eq hmul_eq
      have hu2_sum_eq : m ^ 2 * ∫ x, (u x) ^ 2 ∂μUnit = ∫ x, (g x) ^ 2 ∂μUnit := by
        dsimp only [u]
        have hpt : ∀ x, (g x / m) ^ 2 = (g x) ^ 2 / m ^ 2 := fun x => div_pow _ _ _
        simp_rw [hpt, integral_div]
        field_simp [hm_pos.ne']
      have hu2_lt1 : ∫ x, (u x) ^ 2 ∂μUnit < 1 := by
        have h1 : m ^ 2 * ∫ x, (u x) ^ 2 ∂μUnit < m ^ 2 * 1 := by linarith
        exact lt_of_mul_lt_mul_left h1 (sq_nonneg m)
      have hu2_nn : 0 ≤ ∫ x, (u x) ^ 2 ∂μUnit := integral_nonneg fun _ => sq_nonneg _
      have hterm1_bd : m ^ 2 * (max 0 (Real.log M2) * ∫ x, (u x) ^ 2 ∂μUnit) ≤ E := by
        by_cases hM2_le : M2 ≤ 1
        · have hlog_le : Real.log M2 ≤ 0 := Real.log_nonpos hM2_nn hM2_le
          rw [max_eq_left hlog_le, zero_mul, mul_zero]
          exact hE_nn
        · push Not at hM2_le
          have hlog_pos : 0 < Real.log M2 := Real.log_pos hM2_le
          rw [max_eq_right hlog_pos.le]
          by_cases hu0 : ∫ x, (u x) ^ 2 ∂μUnit = 0
          · rw [hu0, mul_zero, mul_zero]; exact hE_nn
          · have hu_pos : 0 < ∫ x, (u x) ^ 2 ∂μUnit := lt_of_le_of_ne hu2_nn (Ne.symm hu0)
            let q := ∫ x, (u x) ^ 2 ∂μUnit
            have hqM_lt1 : q / M2 < 1 := (div_lt_one (by linarith)).mpr (hu2_lt1.trans hM2_le)
            have ht := t_log_inv_le_one (div_pos hu_pos (by linarith)) hqM_lt1.le
            have hq_le : q * Real.log M2 ≤ M2 := by
              have hdiv_le : Real.log M2 ≤ Real.log (M2 / q) := by
                refine Real.log_le_log (by linarith) ?_
                exact (le_div_iff₀ hu_pos).mpr (mul_le_of_le_one_right (by linarith) hu2_lt1.le)
              calc q * Real.log M2 ≤ q * Real.log (M2 / q) := mul_le_mul_of_nonneg_left hdiv_le hu_pos.le
                _ = M2 * ((q / M2) * Real.log (1 / (q / M2))) := by
                    rw [one_div, inv_div]; field_simp [(by linarith : (0 : ℝ) < M2).ne']
                _ ≤ M2 * 1 := mul_le_mul_of_nonneg_left ht hM2_nn
                _ = M2 := mul_one _
            calc m ^ 2 * (Real.log M2 * q) = m ^ 2 * (q * Real.log M2) := by ring
              _ ≤ m ^ 2 * M2 := mul_le_mul_of_nonneg_left hq_le (sq_nonneg m)
              _ = E := by dsimp only [M2]; field_simp [hm_pos.ne']
      change (∫ x, (h x) ^ 2 * Real.log ((h x) ^ 2) ∂μUnit) - Z * Real.log Z ≤ 121 * E
      calc (∫ x, (h x) ^ 2 * Real.log ((h x) ^ 2) ∂μUnit) - Z * Real.log Z
          ≤ ∫ x, ((h x) ^ 2 * Real.log ((h x) ^ 2 / m ^ 2) - (h x) ^ 2 + m ^ 2) ∂μUnit := hEnt_m2
        _ ≤ m ^ 2 * ((max 0 (Real.log M2) + 120) * ∫ x, (u x) ^ 2 ∂μUnit) := hint_ub
        _ = m ^ 2 * (max 0 (Real.log M2) * ∫ x, (u x) ^ 2 ∂μUnit) +
              120 * (m ^ 2 * ∫ x, (u x) ^ 2 ∂μUnit) := by ring
        _ ≤ E + 120 * E := by linarith [hterm1_bd, hu2_sum_eq, hG2_le_E]
        _ = 121 * E := by ring

private def finCons {n : ℕ} (a : ℝ) (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) a y

private lemma continuousOn_cube_comp_cons {n : ℕ} {F : (Fin (n + 1) → ℝ) → ℝ}
    (hF : Continuous F) (x₀ : ℝ) :
    ContinuousOn (fun y : Fin n → ℝ => F (finCons x₀ y)) (cube n) :=
  (hF.comp (continuous_pi fun i => by
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ j => exact continuous_apply j)).continuousOn

private lemma hasDerivAt_fin_cons {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    HasDerivAt (fun a : ℝ => finCons a y) (Pi.single 0 1) t := by
  rw [hasDerivAt_pi]
  intro i
  cases i using Fin.cases with
  | zero => simpa [finCons] using hasDerivAt_id' t
  | succ j => simpa [finCons] using hasDerivAt_const t (y j)

private lemma hasDerivAt_cons_comp {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (t : ℝ) (y : Fin n → ℝ) :
    HasDerivAt (fun a : ℝ => f (finCons a y)) (fderiv ℝ f (finCons t y) (Pi.single 0 1)) t :=
  (hf.differentiable one_ne_zero (finCons t y)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_fin_cons t y)

private lemma continuous_cons_and_fderiv {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : ℝ × (Fin n → ℝ) => fderiv ℝ f (finCons p.1 p.2) (Pi.single 0 1)) := by
  have hcons : Continuous (fun p : ℝ × (Fin n → ℝ) => finCons p.1 p.2) :=
    continuous_pi fun i => by
      cases i using Fin.cases with
      | zero => exact continuous_fst
      | succ j => exact (continuous_apply j).comp continuous_snd
  have hf_fderiv : Continuous (fun p : ℝ × (Fin n → ℝ) => fderiv ℝ f (finCons p.1 p.2)) :=
    (hf.continuous_fderiv one_ne_zero).comp hcons
  exact hf_fderiv.clm_apply continuous_const

private lemma continuousOn_parametric_integral_cube {n : ℕ}
    {H : ℝ → (Fin n → ℝ) → ℝ} (hH : Continuous (fun p : ℝ × (Fin n → ℝ) => H p.1 p.2)) :
    ContinuousOn (fun t : ℝ => ∫ y, H t y ∂(μCube n)) (Set.Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun t_seq t_lim ht_tend => ?_
  have hbox : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ cube n) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hbox.exists_bound_of_continuousOn hH.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_ (integrable_const M) ?_ ?_
  · intro k
    have hc : Continuous (fun y => H (t_seq k).1 y) :=
      hH.comp (continuous_const.prodMk continuous_id)
    exact hc.aestronglyMeasurable
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact hM ⟨(t_seq k).1, y⟩ ⟨(t_seq k).2, hy⟩
  · filter_upwards with y
    have hc : Continuous (fun t : Set.Icc (0 : ℝ) 1 => H t.1 y) :=
      hH.comp (continuous_subtype_val.prodMk continuous_const)
    exact (hc.tendsto t_lim).comp ht_tend

private lemma coordDeriv_continuous {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (p : Fin n) :
    Continuous (fun x => deriv (fun a : ℝ => f (Function.update x p a)) (x p)) := by
  have hEq : (fun x => deriv (fun a : ℝ => f (Function.update x p a)) (x p)) =
      fun x => fderiv ℝ f x (Pi.single p 1) := by
    ext x
    have hupd : HasDerivAt (fun a : ℝ => Function.update x p a) (Pi.single p 1) (x p) := by
      rw [hasDerivAt_pi]
      intro q
      by_cases hqp : q = p
      · subst hqp; simpa using hasDerivAt_id' (x q)
      · simpa [Function.update_of_ne hqp, Pi.single_eq_of_ne hqp] using hasDerivAt_const (x p) (x q)
    have hf_at : HasFDerivAt f (fderiv ℝ f x) (Function.update x p (x p)) := by
      simpa [Function.update_eq_self] using (hf.differentiable one_ne_zero x).hasFDerivAt
    exact (hf_at.comp_hasDerivAt (x p) hupd).deriv
  rw [hEq]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma contDiff_finCons {n : ℕ} (t : ℝ) :
    ContDiff ℝ 1 (fun y : Fin n → ℝ => finCons t y) := by
  have haff : (fun y : Fin n → ℝ => finCons t y) =
      (fun y => finCons (0 : ℝ) y + finCons t 0) := by
    ext y i; cases i using Fin.cases <;> simp [finCons]
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := finCons 0
      map_add' := fun a b => by ext i; cases i using Fin.cases <;> simp [finCons]
      map_smul' := fun c a => by ext i; cases i using Fin.cases <;> simp [finCons] }
  rw [haff]
  exact (L.toContinuousLinearMap.contDiff).add contDiff_const

private lemma finCons_mem_cube {n : ℕ} {t : ℝ} {y : Fin n → ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ cube n) :
    finCons t y ∈ cube (n + 1) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · cases i using Fin.cases with
    | zero => simpa [finCons] using ht.1
    | succ j => simpa [finCons] using hy.1 j
  · cases i using Fin.cases with
    | zero => simpa [finCons] using ht.2
    | succ j => simpa [finCons] using hy.2 j

private lemma finCons_continuous {n : ℕ} :
    Continuous (fun p : ℝ × (Fin n → ℝ) => finCons p.1 p.2) :=
  continuous_pi fun i => by
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ j => exact (continuous_apply j).comp continuous_snd

private def cubeMarginal {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ y, (f (finCons t y)) ^ 2 ∂(μCube n)

private def cubeMarginalSqrt {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (cubeMarginal f t)

private def cubeMarginalNum {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ y, f (finCons t y) * fderiv ℝ f (finCons t y) (Pi.single 0 1) ∂(μCube n)

private lemma cubeMarginal_pos {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_pos : ∀ x ∈ cube (n + 1), 0 < f x) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < cubeMarginal f t := fun t ht => by
  have hcont_y : ContinuousOn (fun y => (f (finCons t y)) ^ 2) (cube n) :=
    (continuousOn_cube_comp_cons hf.continuous t).pow 2
  have h0c : (0 : Fin n → ℝ) ∈ cube n := ⟨fun _ => le_rfl, fun _ => zero_le_one⟩
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_Icc : IsCompact (cube n)).exists_isMinOn ⟨0, h0c⟩ hcont_y
  have hpos₀ : 0 < (f (finCons t y₀)) ^ 2 := sq_pos_of_pos (hf_pos _ (finCons_mem_cube ht hy₀))
  have hle := integral_mono_ae (integrable_const ((f (finCons t y₀)) ^ 2))
    (integrable_cube_of_continuousOn hcont_y)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy; exact hmin hy)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  exact lt_of_lt_of_le hpos₀ hle

private lemma cubeMarginal_hasDerivAt {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (cubeMarginal f) (2 * cubeMarginalNum f t) t := by
  let F : ℝ → (Fin n → ℝ) → ℝ := fun a y => (f (finCons a y)) ^ 2
  let F' : ℝ → (Fin n → ℝ) → ℝ :=
    fun a y => 2 * f (finCons a y) * fderiv ℝ f (finCons a y) (Pi.single 0 1)
  have hF_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) :=
    (hf.continuous.comp finCons_continuous).pow 2
  have hF'_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => F' p.1 p.2) :=
    (continuous_const.mul (hf.continuous.comp finCons_continuous)).mul (continuous_cons_and_fderiv hf)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 2 ×ˢ cube n)).exists_bound_of_continuousOn hF'_cont.continuousOn
  have hF_meas : ∀ᶠ a in 𝓝 t, AEStronglyMeasurable (F a) (μCube n) :=
    Eventually.of_forall fun a =>
      (hF_cont.comp (continuous_const.prodMk continuous_id : Continuous fun y => (a, y))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' t) (μCube n) :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id : Continuous fun y => (t, y))).aestronglyMeasurable
  have hF_int : Integrable (F t) (μCube n) :=
    integrable_cube_of_continuousOn ((continuousOn_cube_comp_cons hf.continuous t).pow 2)
  have h_bd : ∀ᵐ y ∂(μCube n), ∀ a ∈ Set.Ioo (-1 : ℝ) 2, ‖F' a y‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy a ha
    exact hM ⟨a, y⟩ ⟨⟨ha.1.le, ha.2.le⟩, hy⟩
  have h_diff : ∀ᵐ y ∂(μCube n), ∀ a ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt (fun a => F a y) (F' a y) a :=
    Eventually.of_forall fun y a _ => by
      have hd := (hasDerivAt_cons_comp hf a y).pow 2
      refine hd.congr_deriv ?_
      dsimp only [F']; ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
    hF_meas hF_int hF'_meas h_bd (integrable_const M) h_diff
  change HasDerivAt (fun a => ∫ y, F a y ∂(μCube n)) (2 * cubeMarginalNum f t) t
  refine hres.2.congr_deriv ?_
  have hF'_eq : (fun y => F' t y) = fun y => 2 * (f (finCons t y) * fderiv ℝ f (finCons t y) (Pi.single 0 1)) := by
    ext y; dsimp only [F']; ring
  rw [hF'_eq, integral_const_mul]
  rfl

private lemma cubeMarginalSqrt_hasDerivAt {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_pos : ∀ x ∈ cube (n + 1), 0 < f x) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (cubeMarginalSqrt f) (cubeMarginalNum f t / cubeMarginalSqrt f t) t := fun t ht => by
  have hg_pos := cubeMarginal_pos hf hf_pos t ht
  have hsqrt := (cubeMarginal_hasDerivAt hf ht).sqrt hg_pos.ne'
  refine hsqrt.congr_deriv ?_
  dsimp only [cubeMarginalSqrt]
  field_simp [(Real.sqrt_pos.mpr hg_pos).ne']

private lemma cubeMarginal_continuousOn {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    ContinuousOn (cubeMarginal f) (Set.Icc (0 : ℝ) 1) :=
  continuousOn_parametric_integral_cube ((hf.continuous.comp finCons_continuous).pow 2)

private lemma cubeMarginalNum_continuousOn {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    ContinuousOn (cubeMarginalNum f) (Set.Icc (0 : ℝ) 1) :=
  continuousOn_parametric_integral_cube
    ((hf.continuous.comp finCons_continuous).mul (continuous_cons_and_fderiv hf))

private lemma cubeMarginalDeriv_sq_le {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_pos : ∀ x ∈ cube (n + 1), 0 < f x) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (cubeMarginalNum f t / cubeMarginalSqrt f t) ^ 2 ≤
        ∫ y, (deriv (fun a : ℝ => f (Function.update (finCons t y) 0 a)) (finCons t y 0)) ^ 2 ∂(μCube n) := fun t ht => by
  have hcont_df0 : ContinuousOn (fun y : Fin n → ℝ => fderiv ℝ f (finCons t y) (Pi.single 0 1)) (cube n) :=
    ((continuous_cons_and_fderiv hf).comp (continuous_const.prodMk continuous_id : Continuous fun y : Fin n → ℝ => (t, y))).continuousOn
  have hcs := cauchy_schwarz_sq (ν := μCube n)
    (memLp_cube_of_continuousOn 2 (continuousOn_cube_comp_cons hf.continuous t))
    (memLp_cube_of_continuousOn 2 hcont_df0)
  have hg_p := cubeMarginal_pos hf hf_pos t ht
  have hdiv_le : (cubeMarginalNum f t) ^ 2 / cubeMarginal f t ≤
      ∫ y, (fderiv ℝ f (finCons t y) (Pi.single 0 1)) ^ 2 ∂(μCube n) :=
    (div_le_iff₀ hg_p).mpr (by simpa [cubeMarginalNum, cubeMarginal, mul_comm] using hcs)
  have hD0_eq : ∀ y, deriv (fun a : ℝ => f (Function.update (finCons t y) 0 a)) (finCons t y 0) =
      fderiv ℝ f (finCons t y) (Pi.single 0 1) := fun y => by
    have hfn : (fun a : ℝ => f (Function.update (finCons t y) 0 a)) = fun a => f (finCons a y) := by
      ext a; congr 1; ext i; cases i using Fin.cases with
      | zero => simp [finCons]
      | succ j => simp [finCons]
    rw [hfn, show (finCons t y) 0 = t from Fin.cons_zero _ _]
    exact (hasDerivAt_cons_comp hf t y).deriv
  simp_rw [hD0_eq]
  calc (cubeMarginalNum f t / cubeMarginalSqrt f t) ^ 2
      = (cubeMarginalNum f t) ^ 2 / (cubeMarginalSqrt f t) ^ 2 := div_pow _ _ 2
    _ = (cubeMarginalNum f t) ^ 2 / cubeMarginal f t := by
        dsimp only [cubeMarginalSqrt]; rw [Real.sq_sqrt hg_p.le]
    _ ≤ ∫ y, (fderiv ℝ f (finCons t y) (Pi.single 0 1)) ^ 2 ∂(μCube n) := hdiv_le

private def coordDeriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (p : Fin n) : ℝ :=
  deriv (fun a : ℝ => f (Function.update x p a)) (x p)

private lemma lsi_cube_slice_ineq {n : ℕ}
    (ih : ∀ (g : (Fin n → ℝ) → ℝ), ContDiff ℝ 1 g → (∀ y ∈ cube n, 0 < g y) →
      (∫ y in cube n, (g y) ^ 2 * Real.log ((g y) ^ 2)) -
        (∫ y in cube n, (g y) ^ 2) * Real.log (∫ y in cube n, (g y) ^ 2) ≤
        121 * ∑ j : Fin n, ∫ y in cube n, (coordDeriv g y j) ^ 2)
    (f : (Fin (n + 1) → ℝ) → ℝ) (hf : ContDiff ℝ 1 f) (hf_pos : ∀ x ∈ cube (n + 1), 0 < f x)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ y, (f (finCons t y)) ^ 2 * Real.log ((f (finCons t y)) ^ 2) ∂(μCube n)) -
      cubeMarginal f t * Real.log (cubeMarginal f t) ≤
      121 * ∑ j : Fin n, ∫ y, (coordDeriv f (finCons t y) j.succ) ^ 2 ∂(μCube n) := by
  have hsub_ih := ih (fun y => f (finCons t y)) (hf.comp (contDiff_finCons t))
    (fun y hy => hf_pos _ (finCons_mem_cube ht hy))
  have hD_succ : ∀ j : Fin n, ∀ y, coordDeriv (fun y => f (finCons t y)) y j =
      coordDeriv f (finCons t y) j.succ := fun j y => by
    dsimp only [coordDeriv]
    have hfn : (fun a : ℝ => f (finCons t (Function.update y j a))) =
        fun a => f (Function.update (finCons t y) j.succ a) := by
      ext a; congr 1; ext i; cases i using Fin.cases with
      | zero => simp [finCons, Function.update_of_ne (Fin.succ_ne_zero j).symm]
      | succ k => by_cases hkj : k = j <;> simp [finCons, hkj]
    rw [hfn, show (finCons t y) j.succ = y j from Fin.cons_succ _ _ _]
  change (∫ y, (f (finCons t y)) ^ 2 * Real.log ((f (finCons t y)) ^ 2) ∂μCube n) -
      cubeMarginal f t * Real.log (cubeMarginal f t) ≤
      121 * ∑ j : Fin n, ∫ y, (coordDeriv f (finCons t y) j.succ) ^ 2 ∂μCube n
  simp_rw [← hD_succ]
  exact hsub_ih

private lemma insertNth_zero_eq_finCons {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    (0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) t y = finCons t y :=
  Fin.insertNth_zero _ _

private lemma integral_cube_succ_coordDeriv_sq {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (p : Fin (n + 1)) :
    Integrable (fun t => ∫ y, (coordDeriv f (finCons t y) p) ^ 2 ∂(μCube n)) μUnit ∧
    ∫ x, (coordDeriv f x p) ^ 2 ∂(μCube (n + 1)) =
      ∫ t, (∫ y, (coordDeriv f (finCons t y) p) ^ 2 ∂(μCube n)) ∂μUnit := by
  have hD_cont : Continuous (fun x => coordDeriv f x p) := coordDeriv_continuous hf p
  have hD_slice_int : Integrable (fun t => ∫ y, (coordDeriv f (finCons t y) p) ^ 2 ∂(μCube n)) μUnit :=
    integrable_μUnit_of_continuousOn
      (continuousOn_parametric_integral_cube ((hD_cont.comp finCons_continuous).pow 2))
  refine ⟨hD_slice_int, ?_⟩
  have hD2_cont : Continuous (fun x => (coordDeriv f x p) ^ 2) := hD_cont.pow 2
  rw [integral_cube_succ_eq (F := fun x => (coordDeriv f x p) ^ 2) 0
    (integrable_cube_of_continuousOn hD2_cont.continuousOn)]
  simp_rw [insertNth_zero_eq_finCons]

private lemma lsi_cube_step_slices {n : ℕ}
    (ih : ∀ (g : (Fin n → ℝ) → ℝ), ContDiff ℝ 1 g → (∀ y ∈ cube n, 0 < g y) →
      (∫ y in cube n, (g y) ^ 2 * Real.log ((g y) ^ 2)) -
        (∫ y in cube n, (g y) ^ 2) * Real.log (∫ y in cube n, (g y) ^ 2) ≤
        121 * ∑ j : Fin n, ∫ y in cube n, (coordDeriv g y j) ^ 2)
    (f : (Fin (n + 1) → ℝ) → ℝ) (hf : ContDiff ℝ 1 f) (hf_pos : ∀ x ∈ cube (n + 1), 0 < f x) :
    (∫ t, (∫ y, (f (finCons t y)) ^ 2 * Real.log ((f (finCons t y)) ^ 2) ∂(μCube n)) ∂μUnit) -
      (∫ t, cubeMarginal f t * Real.log (cubeMarginal f t) ∂μUnit) ≤
      121 * ∑ j : Fin n, ∫ x, (coordDeriv f x j.succ) ^ 2 ∂(μCube (n + 1)) := by
  have hg_pos := cubeMarginal_pos hf hf_pos
  have hg_cont := cubeMarginal_continuousOn hf
  have hf2_ent_cont : ContinuousOn (fun x => (f x) ^ 2 * Real.log ((f x) ^ 2)) (cube (n + 1)) :=
    (hf.continuous.continuousOn.pow 2).mul
      ((hf.continuous.continuousOn.pow 2).log fun x hx => (sq_pos_of_pos (hf_pos x hx)).ne')
  have hf2_ent_int : Integrable (fun x => (f x) ^ 2 * Real.log ((f x) ^ 2)) (μCube (n + 1)) :=
    integrable_cube_of_continuousOn hf2_ent_cont
  have hinner_int : Integrable (fun t => ∫ y, (f (finCons t y)) ^ 2 * Real.log ((f (finCons t y)) ^ 2) ∂(μCube n)) μUnit := by
    have hcomp := (integrable_comp_insertNth 0 hf2_ent_int).integral_prod_left
    simpa only [insertNth_zero_eq_finCons] using hcomp
  have hg_log_int : Integrable (fun t => cubeMarginal f t * Real.log (cubeMarginal f t)) μUnit :=
    integrable_μUnit_of_continuousOn (hg_cont.mul (hg_cont.log fun t ht => (hg_pos t ht).ne'))
  have hD_slice_int : ∀ j : Fin n,
      Integrable (fun t => ∫ y, (coordDeriv f (finCons t y) j.succ) ^ 2 ∂(μCube n)) μUnit := fun j =>
    (integral_cube_succ_coordDeriv_sq hf j.succ).1
  have hD_full_eq : ∀ j : Fin n,
      ∫ x, (coordDeriv f x j.succ) ^ 2 ∂(μCube (n + 1)) =
        ∫ t, (∫ y, (coordDeriv f (finCons t y) j.succ) ^ 2 ∂(μCube n)) ∂μUnit := fun j =>
    (integral_cube_succ_coordDeriv_sq hf j.succ).2
  have h_rhs_int : Integrable (fun t => 121 * ∑ j : Fin n, ∫ y, (coordDeriv f (finCons t y) j.succ) ^ 2 ∂(μCube n)) μUnit :=
    (integrable_finsetSum Finset.univ fun j _ => hD_slice_int j).const_mul 121
  have h_rhs_eq : ∫ t, (121 * ∑ j : Fin n, ∫ y, (coordDeriv f (finCons t y) j.succ) ^ 2 ∂(μCube n)) ∂μUnit =
      121 * ∑ j : Fin n, ∫ x, (coordDeriv f x j.succ) ^ 2 ∂(μCube (n + 1)) := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ => hD_slice_int j]
    congr 1
    refine Finset.sum_congr rfl fun j _ => (hD_full_eq j).symm
  have h_ae : ∀ᵐ t ∂μUnit,
      ((∫ y, (f (finCons t y)) ^ 2 * Real.log ((f (finCons t y)) ^ 2) ∂(μCube n)) -
        cubeMarginal f t * Real.log (cubeMarginal f t)) ≤
      (121 * ∑ j : Fin n, ∫ y, (coordDeriv f (finCons t y) j.succ) ^ 2 ∂(μCube n)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact lsi_cube_slice_ineq ih f hf hf_pos ht
  have hmono := integral_mono_ae (hinner_int.sub hg_log_int) h_rhs_int h_ae
  rw [← integral_sub hinner_int hg_log_int]
  exact hmono.trans_eq h_rhs_eq

private lemma lsi_cube_step_marginal {n : ℕ}
    (f : (Fin (n + 1) → ℝ) → ℝ) (hf : ContDiff ℝ 1 f) (hf_pos : ∀ x ∈ cube (n + 1), 0 < f x) :
    (∫ t, cubeMarginal f t * Real.log (cubeMarginal f t) ∂μUnit) -
      (∫ x, (f x) ^ 2 ∂(μCube (n + 1))) * Real.log (∫ x, (f x) ^ 2 ∂(μCube (n + 1))) ≤
      121 * ∫ x, (coordDeriv f x 0) ^ 2 ∂(μCube (n + 1)) := by
  have hD_cont := coordDeriv_continuous hf 0
  have hg_pos := cubeMarginal_pos hf hf_pos
  have hg_cont := cubeMarginal_continuousOn hf
  have hh_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < cubeMarginalSqrt f t :=
    fun t ht => Real.sqrt_pos.mpr (hg_pos t ht)
  have hh'_cont : ContinuousOn (fun t => cubeMarginalNum f t / cubeMarginalSqrt f t) (Set.Icc (0 : ℝ) 1) :=
    (cubeMarginalNum_continuousOn hf).div hg_cont.sqrt fun t ht => (hh_pos t ht).ne'
  have h_lsi_h := lsi_one (cubeMarginalSqrt_hasDerivAt hf hf_pos) hh'_cont hh_pos
  have hh2_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (cubeMarginalSqrt f t) ^ 2 = cubeMarginal f t :=
    fun t ht => Real.sq_sqrt (hg_pos t ht).le
  have hcons_zero : ∀ t y, (0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) t y = finCons t y :=
    fun _ _ => Fin.insertNth_zero _ _
  have hZ_eq : ∫ x, (f x) ^ 2 ∂(μCube (n + 1)) = ∫ t, (cubeMarginalSqrt f t) ^ 2 ∂μUnit := by
    have hf2_cont : Continuous (fun x => (f x) ^ 2) := hf.continuous.pow 2
    rw [integral_cube_succ_eq (F := fun x => (f x) ^ 2) 0 (integrable_cube_of_continuousOn hf2_cont.continuousOn)]
    simp_rw [hcons_zero]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hh2_eq t ht).symm
  have hh2_log_eq : ∀ᵐ t ∂μUnit, (cubeMarginalSqrt f t) ^ 2 * Real.log ((cubeMarginalSqrt f t) ^ 2) =
      cubeMarginal f t * Real.log (cubeMarginal f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; rw [hh2_eq t ht]
  have hD_slice0 : Integrable (fun t => ∫ y, (coordDeriv f (finCons t y) 0) ^ 2 ∂(μCube n)) μUnit :=
    integrable_μUnit_of_continuousOn
      (continuousOn_parametric_integral_cube ((hD_cont.comp finCons_continuous).pow 2))
  have hD_full0 : ∫ x, (coordDeriv f x 0) ^ 2 ∂(μCube (n + 1)) =
      ∫ t, (∫ y, (coordDeriv f (finCons t y) 0) ^ 2 ∂(μCube n)) ∂μUnit := by
    have hD2_cont : Continuous (fun x => (coordDeriv f x 0) ^ 2) := hD_cont.pow 2
    rw [integral_cube_succ_eq (F := fun x => (coordDeriv f x 0) ^ 2) 0
      (integrable_cube_of_continuousOn hD2_cont.continuousOn)]
    simp_rw [hcons_zero]
  have h2 : ∫ t, (cubeMarginalNum f t / cubeMarginalSqrt f t) ^ 2 ∂μUnit ≤
      ∫ x, (coordDeriv f x 0) ^ 2 ∂(μCube (n + 1)) := by
    have hle := integral_mono_ae (integrable_μUnit_of_continuousOn (hh'_cont.pow 2)) hD_slice0
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact cubeMarginalDeriv_sq_le hf hf_pos t ht)
    exact hle.trans_eq hD_full0.symm
  rw [hZ_eq, ← integral_congr_ae hh2_log_eq]
  exact h_lsi_h.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))

private lemma lsi_cube_step {n : ℕ}
    (ih : ∀ (g : (Fin n → ℝ) → ℝ), ContDiff ℝ 1 g → (∀ y ∈ cube n, 0 < g y) →
      (∫ y in cube n, (g y) ^ 2 * Real.log ((g y) ^ 2)) -
        (∫ y in cube n, (g y) ^ 2) * Real.log (∫ y in cube n, (g y) ^ 2) ≤
        121 * ∑ j : Fin n, ∫ y in cube n, (coordDeriv g y j) ^ 2)
    (f : (Fin (n + 1) → ℝ) → ℝ) (hf : ContDiff ℝ 1 f) (hf_pos : ∀ x ∈ cube (n + 1), 0 < f x) :
    (∫ x in cube (n + 1), (f x) ^ 2 * Real.log ((f x) ^ 2)) -
      (∫ x in cube (n + 1), (f x) ^ 2) * Real.log (∫ x in cube (n + 1), (f x) ^ 2) ≤
      121 * ∑ p : Fin (n + 1), ∫ x in cube (n + 1), (coordDeriv f x p) ^ 2 := by
  have hf2_ent_cont : ContinuousOn (fun x => (f x) ^ 2 * Real.log ((f x) ^ 2)) (cube (n + 1)) :=
    (hf.continuous.continuousOn.pow 2).mul
      ((hf.continuous.continuousOn.pow 2).log fun x hx => (sq_pos_of_pos (hf_pos x hx)).ne')
  have hcons_zero : ∀ t y, (0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) t y = finCons t y :=
    fun _ _ => Fin.insertNth_zero _ _
  have hEnt_full : ∫ x, (f x) ^ 2 * Real.log ((f x) ^ 2) ∂(μCube (n + 1)) =
      ∫ t, (∫ y, (f (finCons t y)) ^ 2 * Real.log ((f (finCons t y)) ^ 2) ∂(μCube n)) ∂μUnit := by
    rw [integral_cube_succ_eq 0 (integrable_cube_of_continuousOn hf2_ent_cont)]
    simp_rw [hcons_zero]
  have h1 := lsi_cube_step_slices ih f hf hf_pos
  have h2 := lsi_cube_step_marginal f hf hf_pos
  change (∫ x, (f x) ^ 2 * Real.log ((f x) ^ 2) ∂(μCube (n + 1))) -
      (∫ x, (f x) ^ 2 ∂(μCube (n + 1))) * Real.log (∫ x, (f x) ^ 2 ∂(μCube (n + 1))) ≤
    121 * ∑ p : Fin (n + 1), ∫ x, (coordDeriv f x p) ^ 2 ∂(μCube (n + 1))
  rw [hEnt_full, Fin.sum_univ_succ, add_comm (∫ x, (coordDeriv f x 0) ^ 2 ∂μCube (n + 1)), mul_add]
  have hsum := add_le_add h1 h2
  linarith

lemma lsi_cube : ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ),
    ContDiff ℝ 1 f → (∀ x ∈ cube n, 0 < f x) →
    (∫ x in cube n, (f x) ^ 2 * Real.log ((f x) ^ 2)) -
      (∫ x in cube n, (f x) ^ 2) * Real.log (∫ x in cube n, (f x) ^ 2) ≤
      121 * ∑ p : Fin n, ∫ x in cube n, (deriv (fun a : ℝ => f (Function.update x p a)) (x p)) ^ 2
  | 0, f, _, _ => by
      have huniq : ∀ x : Fin 0 → ℝ, x = 0 := fun x => Subsingleton.elim x 0
      change (∫ x, (f x) ^ 2 * Real.log ((f x) ^ 2) ∂μCube 0) -
          (∫ x, (f x) ^ 2 ∂μCube 0) * Real.log (∫ x, (f x) ^ 2 ∂μCube 0) ≤
        121 * ∑ p : Fin 0, ∫ x in cube 0, (deriv (fun a : ℝ => f (Function.update x p a)) (x p)) ^ 2
      have h1 : (∫ x, (f x) ^ 2 * Real.log ((f x) ^ 2) ∂μCube 0) = (f 0) ^ 2 * Real.log ((f 0) ^ 2) := by
        simp_rw [fun x => congrArg (fun z => (f z) ^ 2 * Real.log ((f z) ^ 2)) (huniq x)]
        simp [integral_const, probReal_univ]
      have h2 : (∫ x, (f x) ^ 2 ∂μCube 0) = (f 0) ^ 2 := by
        simp_rw [fun x => congrArg (fun z => (f z) ^ 2) (huniq x)]
        simp [integral_const, probReal_univ]
      rw [h1, h2, sub_self, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
  | n + 1, f, hf, hf_pos => lsi_cube_step (fun g hg hg_pos => lsi_cube n g hg hg_pos) f hf hf_pos

end

end TriangleLogSavingQ13
