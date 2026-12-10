import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.SoftDefs
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Gap2DCusp

/-!
# Hyperbolic measure: geometry and coordinates (blueprint 3.2)

* Re-declared instances for `effectiveModularGroup` and `effectiveGamma0 q`
  (countability, measurable action, invariant measure); `Countable CosetIdx`.
* `fdo` is a fundamental domain for `effectiveGamma0 1`; `fd` and `fdo` agree up to a null set;
  `μF` is a finite measure of positive total mass.
* Change of variables: integrals over a measurable `A ⊆ ℍ` against Mathlib's invariant measure
  equal Euclidean integrals over `upperHalfPlaneXY '' A` with weight `1 / y ^ 2`.
* The forms landing exactly on the closed Euclidean domain `gapF` of `Gap2DCusp`.
-/

namespace DISoft.SR

open MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups ENNReal
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

/-! ## Instances -/

instance instCountableSL2Z : Countable SL(2, ℤ) := by
  let _ : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

instance instCountableEffectiveModularGroup : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

instance instMeasurableConstSMulEffective : MeasurableConstSMul effectiveModularGroup ℍ where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

instance instSMulInvariantMeasureEffective :
    SMulInvariantMeasure effectiveModularGroup ℍ (volume : Measure ℍ) where
  measure_preimage_smul g _ h :=
    (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

instance instMeasurableConstSMulGamma0 (q : ℕ) : MeasurableConstSMul (effectiveGamma0 q) ℍ where
  measurable_const_smul g :=
    (measurePreserving_effective_modular_matrix (g : effectiveModularGroup)).measurable

instance instSMulInvariantMeasureGamma0 (q : ℕ) :
    SMulInvariantMeasure (effectiveGamma0 q) ℍ (volume : Measure ℍ) where
  measure_preimage_smul g _ h :=
    (measurePreserving_effective_modular_matrix (g : effectiveModularGroup)).measure_preimage
      h.nullMeasurableSet

instance instCountableCosetIdx : Countable CosetIdx :=
  (QuotientGroup.mk_surjective (s := unitTranslationSubgroup 1)).countable

/-! ## Level one -/

theorem effectiveGamma0_one_eq_top : effectiveGamma0 1 = ⊤ := by
  have h0 : CongruenceSubgroup.Gamma0 1 = ⊤ := by
    ext A
    simp only [Subgroup.mem_top, iff_true]
    rw [CongruenceSubgroup.Gamma0_mem]
    exact Subsingleton.elim _ _
  unfold effectiveGamma0
  rw [h0, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
  exact to_effective_modular_matrix_surjective

theorem fdo_fundamental_gamma0_one :
    IsFundamentalDomain (effectiveGamma0 1) ModularGroup.fdo (volume : Measure ℍ) := by
  have hmem : ∀ g : effectiveModularGroup, g ∈ effectiveGamma0 1 := by
    intro g
    rw [effectiveGamma0_one_eq_top]
    trivial
  let e : effectiveModularGroup → effectiveGamma0 1 := fun g => ⟨g, hmem g⟩
  have he : Function.Bijective e :=
    ⟨fun a b h => congrArg Subtype.val h, fun b => ⟨b.1, rfl⟩⟩
  have h := effective_modular_fundamental_domain.preimage_of_equiv (f := id)
    (MeasurePreserving.id (volume : Measure ℍ)).quasiMeasurePreserving he (fun _ _ => rfl)
  rwa [Set.preimage_id] at h

/-! ## The closed and the open fundamental domain -/

theorem measurableSet_fd : MeasurableSet (ModularGroup.fd : Set ℍ) :=
  ModularGroup.isClosed_fd.measurableSet

theorem measurableSet_fdo : MeasurableSet (ModularGroup.fdo : Set ℍ) :=
  ModularGroup.isOpen_fdo.measurableSet

theorem fd_ae_eq_fdo :
    (ModularGroup.fd : Set ℍ) =ᵐ[(volume : Measure ℍ)] (ModularGroup.fdo : Set ℍ) := by
  rw [ae_eq_set]
  refine ⟨volume_modular_domain_boundary_zero, ?_⟩
  rw [Set.sdiff_eq_empty.mpr ModularGroup.fdo_subset_fd, measure_empty]

theorem volume_fdo_eq_fd :
    (volume : Measure ℍ) ModularGroup.fdo = (volume : Measure ℍ) ModularGroup.fd :=
  (measure_congr fd_ae_eq_fdo).symm

theorem volume_fd_lt_top : (volume : Measure ℍ) ModularGroup.fd < ⊤ :=
  lt_of_le_of_lt volume_modular_fundamental_domain_le_two (by norm_num)

theorem volume_fdo_lt_top : (volume : Measure ℍ) ModularGroup.fdo < ⊤ := by
  rw [volume_fdo_eq_fd]
  exact volume_fd_lt_top

theorem μF_univ_le_two : μF Set.univ ≤ 2 := by
  rw [Measure.restrict_apply_univ]
  exact (measure_mono ModularGroup.fdo_subset_fd).trans volume_modular_fundamental_domain_le_two

instance instIsFiniteMeasureμF : IsFiniteMeasure μF :=
  ⟨lt_of_le_of_lt μF_univ_le_two (by norm_num)⟩

theorem im_ge_of_mem_fd {z : ℍ} (hz : z ∈ ModularGroup.fd) : Real.sqrt 3 / 2 ≤ z.im := by
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
  have h3 : (3 : ℝ) ≤ (2 * z.im) ^ 2 := by nlinarith
  have h4 := Real.sqrt_le_sqrt h3
  rw [Real.sqrt_sq (by linarith [z.im_pos])] at h4
  linarith

/-! ## Coordinates -/

theorem measurableSet_image_xy {A : Set ℍ} (hA : MeasurableSet A) :
    MeasurableSet (upperHalfPlaneXY '' A) :=
  measurableEmbedding_upperHalfPlaneXY.measurableSet_image.mpr hA

theorem upperHalfPlaneAt_re (p : ℝ × ℝ) : (upperHalfPlaneAt p).re = p.1 := rfl

theorem upperHalfPlaneAt_im {p : ℝ × ℝ} (hp : 0 < p.2) : (upperHalfPlaneAt p).im = p.2 :=
  if_pos hp

theorem upperHalfPlaneAt_coe {x y : ℝ} (hy : 0 < y) :
    ((upperHalfPlaneAt (x, y) : ℍ) : ℂ) = x + y * I := by
  apply Complex.ext
  · change (upperHalfPlaneAt (x, y)).re = (x + y * I).re
    rw [upperHalfPlaneAt_re]
    simp
  · change (upperHalfPlaneAt (x, y)).im = (x + y * I).im
    rw [upperHalfPlaneAt_im (p := (x, y)) hy]
    simp

theorem xy_upperHalfPlaneAt {p : ℝ × ℝ} (hp : 0 < p.2) :
    upperHalfPlaneXY (upperHalfPlaneAt p) = p :=
  Prod.ext rfl (upperHalfPlaneAt_im hp)

theorem mem_image_xy_iff {A : Set ℍ} {p : ℝ × ℝ} :
    p ∈ upperHalfPlaneXY '' A ↔ 0 < p.2 ∧ upperHalfPlaneAt p ∈ A := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.im_pos, ?_⟩
    rw [upper_half_plane_at_coordinates]
    exact hz
  · rintro ⟨hp, hA⟩
    exact ⟨upperHalfPlaneAt p, hA, xy_upperHalfPlaneAt hp⟩

theorem normSq_upperHalfPlaneAt {p : ℝ × ℝ} (hp : 0 < p.2) :
    Complex.normSq (upperHalfPlaneAt p : ℂ) = p.1 ^ 2 + p.2 ^ 2 := by
  rw [Complex.normSq_apply]
  change p.1 * p.1 + (upperHalfPlaneAt p).im * (upperHalfPlaneAt p).im = _
  rw [upperHalfPlaneAt_im hp]
  ring

theorem mem_fd_iff_xy {p : ℝ × ℝ} (hp : 0 < p.2) :
    upperHalfPlaneAt p ∈ ModularGroup.fd ↔ 1 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ |p.1| ≤ 1 / 2 := by
  change 1 ≤ Complex.normSq (upperHalfPlaneAt p : ℂ) ∧ |p.1| ≤ 1 / 2 ↔ _
  rw [normSq_upperHalfPlaneAt hp]

theorem mem_fdo_iff_xy {p : ℝ × ℝ} (hp : 0 < p.2) :
    upperHalfPlaneAt p ∈ ModularGroup.fdo ↔ 1 < p.1 ^ 2 + p.2 ^ 2 ∧ |p.1| < 1 / 2 := by
  change 1 < Complex.normSq (upperHalfPlaneAt p : ℂ) ∧ |p.1| < 1 / 2 ↔ _
  rw [normSq_upperHalfPlaneAt hp]

/-- The open fundamental domain in Euclidean coordinates. -/
def FEo : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ 1 < p.1 ^ 2 + p.2 ^ 2 ∧ |p.1| < 1 / 2}

theorem isOpen_FEo : IsOpen FEo :=
  (isOpen_lt continuous_const continuous_snd).and
    ((isOpen_lt continuous_const (by fun_prop)).and (isOpen_lt (by fun_prop) continuous_const))

theorem measurableSet_FEo : MeasurableSet FEo := isOpen_FEo.measurableSet

theorem image_fdo : upperHalfPlaneXY '' ModularGroup.fdo = FEo := by
  ext p
  rw [mem_image_xy_iff]
  constructor
  · rintro ⟨hp, h⟩
    rw [mem_fdo_iff_xy hp] at h
    exact ⟨hp, h.1, h.2⟩
  · rintro ⟨hp, h1, h2⟩
    exact ⟨hp, (mem_fdo_iff_xy hp).2 ⟨h1, h2⟩⟩

theorem image_fd : upperHalfPlaneXY '' ModularGroup.fd = gapF := by
  ext p
  rw [mem_image_xy_iff]
  constructor
  · rintro ⟨hp, h⟩
    rw [mem_fd_iff_xy hp] at h
    exact ⟨h.2, h.1, hp⟩
  · rintro ⟨h2, h1, hp⟩
    exact ⟨hp, (mem_fd_iff_xy hp).2 ⟨h1, h2⟩⟩

theorem image_strip :
    upperHalfPlaneXY '' unitHorocycleStrip = Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioi 0 := by
  ext p
  rw [mem_image_xy_iff]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨h, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨hp, h⟩

/-! ## The pushed-forward measure -/

/-- The density `1 / y ^ 2` on `ℝ × ℝ`. -/
noncomputable def xyDensity (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal ((p.2 ^ 2)⁻¹)

theorem measurable_xyDensity : Measurable xyDensity :=
  ((measurable_snd.pow_const 2).inv).ennreal_ofReal

theorem xyDensity_toReal (p : ℝ × ℝ) : (xyDensity p).toReal = (p.2 ^ 2)⁻¹ :=
  ENNReal.toReal_ofReal (inv_nonneg.2 (sq_nonneg _))

/-- The open upper half-plane in `ℝ × ℝ`. -/
def posY : Set (ℝ × ℝ) := {p | 0 < p.2}

theorem measurableSet_posY : MeasurableSet posY := measurableSet_lt measurable_const measurable_snd

theorem map_volume_xy :
    (volume : Measure ℍ).map upperHalfPlaneXY =
      ((volume : Measure (ℝ × ℝ)).restrict posY).withDensity xyDensity := by
  ext1 S hS
  rw [Measure.map_apply measurableEmbedding_upperHalfPlaneXY.measurable hS,
    UpperHalfPlane.volume_eq_lintegral, withDensity_apply _ hS, Measure.restrict_restrict hS]
  have hImage : UpperHalfPlane.coe '' (upperHalfPlaneXY ⁻¹' S) =
      Complex.measurableEquivRealProd ⁻¹' (S ∩ posY) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w.im_pos⟩
    · intro hz
      exact ⟨⟨z, hz.2⟩, hz.1, rfl⟩
  rw [hImage]
  have hPull : (∫⁻ z : ℂ in Complex.measurableEquivRealProd ⁻¹' (S ∩ posY),
      upperHalfPlaneDensity z.im) =
      ∫⁻ p : ℝ × ℝ in S ∩ posY, upperHalfPlaneDensity p.2 :=
    Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding (fun p => upperHalfPlaneDensity p.2) _
  change (∫⁻ z : ℂ in Complex.measurableEquivRealProd ⁻¹' (S ∩ posY),
      upperHalfPlaneDensity z.im) = _
  rw [hPull]
  apply setLIntegral_congr_fun (hS.inter measurableSet_posY)
  intro p hp
  have hp₀ : 0 < p.2 := hp.2
  show upperHalfPlaneDensity p.2 = xyDensity p
  rw [upper_half_plane_density_of_pos hp₀, xyDensity, show (-2 : ℝ) = -(2 : ℝ) by norm_num,
    Real.rpow_neg hp₀.le, Real.rpow_two]

theorem map_restrict_xy {A : Set ℍ} (hA : MeasurableSet A) :
    ((volume : Measure ℍ).restrict A).map upperHalfPlaneXY =
      ((volume : Measure (ℝ × ℝ)).restrict (upperHalfPlaneXY '' A)).withDensity xyDensity := by
  have he := measurableEmbedding_upperHalfPlaneXY
  have hS : MeasurableSet (upperHalfPlaneXY '' A) := measurableSet_image_xy hA
  have hpre : upperHalfPlaneXY ⁻¹' (upperHalfPlaneXY '' A) = A := he.injective.preimage_image A
  have hsub : upperHalfPlaneXY '' A ⊆ posY := by
    rintro _ ⟨z, -, rfl⟩
    exact z.im_pos
  conv_lhs => rw [← hpre]
  rw [← he.restrict_map, map_volume_xy, restrict_withDensity hS, Measure.restrict_restrict hS,
    Set.inter_eq_self_of_subset_left hsub]

theorem volume_fdo_eq_FEo :
    (volume : Measure ℍ) ModularGroup.fdo =
      (((volume : Measure (ℝ × ℝ)).restrict posY).withDensity xyDensity) FEo := by
  rw [← map_volume_xy, measurableEmbedding_upperHalfPlaneXY.map_apply, ← image_fdo,
    measurableEmbedding_upperHalfPlaneXY.injective.preimage_image]

theorem μF_univ_pos : 0 < μF Set.univ := by
  rw [Measure.restrict_apply_univ, volume_fdo_eq_FEo, pos_iff_ne_zero, Ne,
    withDensity_apply_eq_zero measurable_xyDensity, Measure.restrict_apply' measurableSet_posY]
  intro h0
  have hsub : FEo ⊆ {p | xyDensity p ≠ 0} ∩ FEo ∩ posY := by
    intro p hp
    have hp2 : 0 < p.2 := hp.1
    refine ⟨⟨?_, hp⟩, hp2⟩
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hmem : ((0 : ℝ), (2 : ℝ)) ∈ FEo := by
    show (0 : ℝ) < 2 ∧ 1 < (0 : ℝ) ^ 2 + 2 ^ 2 ∧ |(0 : ℝ)| < 1 / 2
    norm_num
  have hpos : 0 < (volume : Measure (ℝ × ℝ)) FEo := isOpen_FEo.measure_pos volume ⟨_, hmem⟩
  exact hpos.ne' (measure_mono_null hsub h0)

/-! ## Change of variables -/

theorem setLIntegral_eq_euclid {A : Set ℍ} (hA : MeasurableSet A) (f : ℍ → ℝ≥0∞) :
    ∫⁻ z in A, f z =
      ∫⁻ p in upperHalfPlaneXY '' A, ENNReal.ofReal ((p.2 ^ 2)⁻¹) * f (upperHalfPlaneAt p) := by
  have he := measurableEmbedding_upperHalfPlaneXY
  calc ∫⁻ z in A, f z = ∫⁻ z in A, f (upperHalfPlaneAt (upperHalfPlaneXY z)) := by
        simp only [upper_half_plane_at_coordinates]
    _ = ∫⁻ p, f (upperHalfPlaneAt p) ∂(((volume : Measure ℍ).restrict A).map upperHalfPlaneXY) :=
        (he.lintegral_map (μ := (volume : Measure ℍ).restrict A)
          (fun p => f (upperHalfPlaneAt p))).symm
    _ = _ := by
        rw [map_restrict_xy hA, lintegral_withDensity_eq_lintegral_mul_non_measurable _
          measurable_xyDensity (.of_forall fun _ => ENNReal.ofReal_lt_top)]
        rfl

theorem setIntegral_eq_euclid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set ℍ} (hA : MeasurableSet A) (f : ℍ → E) :
    ∫ z in A, f z = ∫ p in upperHalfPlaneXY '' A, ((p.2 ^ 2)⁻¹ : ℝ) • f (upperHalfPlaneAt p) := by
  have he := measurableEmbedding_upperHalfPlaneXY
  calc ∫ z in A, f z = ∫ z in A, f (upperHalfPlaneAt (upperHalfPlaneXY z)) := by
        simp only [upper_half_plane_at_coordinates]
    _ = ∫ p, f (upperHalfPlaneAt p) ∂(((volume : Measure ℍ).restrict A).map upperHalfPlaneXY) :=
        (he.integral_map (μ := (volume : Measure ℍ).restrict A)
          (fun p => f (upperHalfPlaneAt p))).symm
    _ = _ := by
        rw [map_restrict_xy hA, integral_withDensity_eq_integral_toReal_smul measurable_xyDensity
          (.of_forall fun _ => ENNReal.ofReal_lt_top)]
        simp only [xyDensity_toReal]

theorem integrableOn_iff_euclid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set ℍ} (hA : MeasurableSet A) (f : ℍ → E) :
    IntegrableOn f A ↔
      IntegrableOn (fun p : ℝ × ℝ => ((p.2 ^ 2)⁻¹ : ℝ) • f (upperHalfPlaneAt p))
        (upperHalfPlaneXY '' A) := by
  have he := measurableEmbedding_upperHalfPlaneXY
  have h1 : IntegrableOn f A ↔ Integrable (fun p => f (upperHalfPlaneAt p))
      (((volume : Measure ℍ).restrict A).map upperHalfPlaneXY) := by
    rw [he.integrable_map_iff]
    have hc : ((fun p => f (upperHalfPlaneAt p)) ∘ upperHalfPlaneXY) = f := by
      funext z
      exact congrArg f (upper_half_plane_at_coordinates z)
    rw [hc]
    rfl
  rw [h1, map_restrict_xy hA, integrable_withDensity_iff_integrable_smul' measurable_xyDensity
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [xyDensity_toReal]
  rfl

/-! ## The forms on the closed Euclidean domain `gapF` -/

theorem setIntegral_fdo_eq_fd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℍ → E) : ∫ z in ModularGroup.fdo, f z = ∫ z in ModularGroup.fd, f z :=
  (setIntegral_congr_set fd_ae_eq_fdo).symm

theorem integrableOn_fdo_iff_fd {E : Type*} [NormedAddCommGroup E] (f : ℍ → E) :
    IntegrableOn f ModularGroup.fdo ↔ IntegrableOn f ModularGroup.fd := by
  have hR : (volume : Measure ℍ).restrict ModularGroup.fdo = volume.restrict ModularGroup.fd :=
    (Measure.restrict_congr_set fd_ae_eq_fdo).symm
  change Integrable f ((volume : Measure ℍ).restrict ModularGroup.fdo) ↔
    Integrable f ((volume : Measure ℍ).restrict ModularGroup.fd)
  rw [hR]

theorem setIntegral_fdo_eq_gapF_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ → E) :
    ∫ z in ModularGroup.fdo, g z.re z.im = ∫ p in gapF, ((p.2 ^ 2)⁻¹ : ℝ) • g p.1 p.2 := by
  rw [setIntegral_fdo_eq_fd, setIntegral_eq_euclid measurableSet_fd, image_fd]
  refine setIntegral_congr_fun measurableSet_gapF (fun p hp => ?_)
  have hp2 : 0 < p.2 := hp.2.2
  simp only [upperHalfPlaneAt_re, upperHalfPlaneAt_im hp2]

theorem integrableOn_fdo_iff_gapF_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ → E) :
    IntegrableOn (fun z : ℍ => g z.re z.im) ModularGroup.fdo ↔
      IntegrableOn (fun p : ℝ × ℝ => ((p.2 ^ 2)⁻¹ : ℝ) • g p.1 p.2) gapF := by
  rw [integrableOn_fdo_iff_fd, integrableOn_iff_euclid measurableSet_fd, image_fd]
  refine integrableOn_congr_fun (fun p hp => ?_) measurableSet_gapF
  have hp2 : 0 < p.2 := hp.2.2
  simp only [upperHalfPlaneAt_re, upperHalfPlaneAt_im hp2]

theorem cplx_div_sq_eq_smul (c : ℂ) (y : ℝ) : c / (y : ℂ) ^ 2 = ((y ^ 2)⁻¹ : ℝ) • c := by
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, div_eq_inv_mul]

theorem real_div_sq_eq_smul (c : ℝ) (y : ℝ) : c / y ^ 2 = ((y ^ 2)⁻¹ : ℝ) • c := by
  rw [smul_eq_mul, div_eq_inv_mul]

/-- The form used by `Gap2D` for complex integrands: `∫ p in gapF, f p.1 p.2 / (p.2 : ℂ) ^ 2`. -/
theorem setIntegral_fdo_eq_gapF (g : ℝ → ℝ → ℂ) :
    ∫ z in ModularGroup.fdo, g z.re z.im = ∫ p in gapF, g p.1 p.2 / (p.2 : ℂ) ^ 2 := by
  rw [setIntegral_fdo_eq_gapF_smul]
  simp only [cplx_div_sq_eq_smul]

/-- The form used by `Gap2D` for real integrands: `∫ p in gapF, h p.1 p.2 / p.2 ^ 2`. -/
theorem setIntegral_fdo_eq_gapF_real (g : ℝ → ℝ → ℝ) :
    ∫ z in ModularGroup.fdo, g z.re z.im = ∫ p in gapF, g p.1 p.2 / p.2 ^ 2 := by
  rw [setIntegral_fdo_eq_gapF_smul]
  simp only [real_div_sq_eq_smul]

theorem integrableOn_fdo_iff_gapF (g : ℝ → ℝ → ℂ) :
    IntegrableOn (fun z : ℍ => g z.re z.im) ModularGroup.fdo ↔
      IntegrableOn (fun p : ℝ × ℝ => g p.1 p.2 / (p.2 : ℂ) ^ 2) gapF := by
  rw [integrableOn_fdo_iff_gapF_smul]
  simp only [cplx_div_sq_eq_smul]

theorem integrableOn_fdo_iff_gapF_real (g : ℝ → ℝ → ℝ) :
    IntegrableOn (fun z : ℍ => g z.re z.im) ModularGroup.fdo ↔
      IntegrableOn (fun p : ℝ × ℝ => g p.1 p.2 / p.2 ^ 2) gapF := by
  rw [integrableOn_fdo_iff_gapF_smul]
  simp only [real_div_sq_eq_smul]

/-- Energy form: the factor `y ^ 2` cancels the density. -/
theorem setIntegral_fdo_sq_mul_eq_gapF (g : ℝ → ℝ → ℂ) :
    ∫ z in ModularGroup.fdo, (z.im : ℂ) ^ 2 * g z.re z.im = ∫ p in gapF, g p.1 p.2 := by
  have h := setIntegral_fdo_eq_gapF_smul (fun x y => (y : ℂ) ^ 2 * g x y)
  rw [h]
  refine setIntegral_congr_fun measurableSet_gapF (fun p hp => ?_)
  have hp2 : (p.2 : ℂ) ≠ 0 := by exact_mod_cast hp.2.2.ne'
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hp2), one_mul]

theorem setIntegral_fdo_sq_mul_eq_gapF_real (g : ℝ → ℝ → ℝ) :
    ∫ z in ModularGroup.fdo, z.im ^ 2 * g z.re z.im = ∫ p in gapF, g p.1 p.2 := by
  have h := setIntegral_fdo_eq_gapF_smul (fun x y => y ^ 2 * g x y)
  rw [h]
  refine setIntegral_congr_fun measurableSet_gapF (fun p hp => ?_)
  have hp2 : p.2 ≠ 0 := hp.2.2.ne'
  rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hp2), one_mul]

theorem integrableOn_fdo_sq_mul_iff_gapF (g : ℝ → ℝ → ℂ) :
    IntegrableOn (fun z : ℍ => (z.im : ℂ) ^ 2 * g z.re z.im) ModularGroup.fdo ↔
      IntegrableOn (fun p : ℝ × ℝ => g p.1 p.2) gapF := by
  have h := integrableOn_fdo_iff_gapF_smul (fun x y => (y : ℂ) ^ 2 * g x y)
  rw [h]
  refine integrableOn_congr_fun (fun p hp => ?_) measurableSet_gapF
  have hp2 : (p.2 : ℂ) ≠ 0 := by exact_mod_cast hp.2.2.ne'
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hp2), one_mul]

theorem setLIntegral_fdo_eq_gapF (g : ℝ → ℝ → ℝ≥0∞) :
    ∫⁻ z in ModularGroup.fdo, g z.re z.im =
      ∫⁻ p in gapF, ENNReal.ofReal ((p.2 ^ 2)⁻¹) * g p.1 p.2 := by
  rw [setLIntegral_congr fd_ae_eq_fdo.symm, setLIntegral_eq_euclid measurableSet_fd, image_fd]
  refine setLIntegral_congr_fun measurableSet_gapF (fun p hp => ?_)
  have hp2 : 0 < p.2 := hp.2.2
  simp only [upperHalfPlaneAt_re, upperHalfPlaneAt_im hp2]

end DISoft.SR
