import Mathlib
import Conjectures.QuadraticPrimes.LpfBaseline.LpfAutomorphicKernel

-- Adapted from the verified Goldbach SpectralLargeSieveAndDeshouillersIwaniec
-- modules SoftDefs, Gap2DCusp, HypMeasure and Unfolding.
namespace DRMeasure
open MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups ENNReal
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
def IsModInv (f : ℍ → ℂ) : Prop := ∀ (g : SL(2, ℤ)) (z : ℍ), f (g • z) = f z
abbrev CosetIdx : Type := (effectiveGamma0 1) ⧸ unitTranslationSubgroup 1
noncomputable def gapF : Set (ℝ × ℝ) := {p | |p.1| ≤ 1 / 2 ∧ 1 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ 0 < p.2}
theorem measurableSet_gapF : MeasurableSet gapF := by
  have m1 : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ 1 / 2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have m2 : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.1 ^ 2 + p.2 ^ 2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have m3 : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have : gapF = {p : ℝ × ℝ | |p.1| ≤ 1 / 2} ∩ ({p : ℝ × ℝ | 1 ≤ p.1 ^ 2 + p.2 ^ 2} ∩
      {p : ℝ × ℝ | 0 < p.2}) := by
    ext p; rfl
  rw [this]
  exact m1.inter (m2.inter m3)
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

theorem setIntegral_fdo_sq_mul_eq_gapF (g : ℝ → ℝ → ℂ) :
    ∫ z in ModularGroup.fdo, (z.im : ℂ) ^ 2 * g z.re z.im = ∫ p in gapF, g p.1 p.2 := by
  have h := setIntegral_fdo_eq_gapF_smul (fun x y => (y : ℂ) ^ 2 * g x y)
  rw [h]
  refine setIntegral_congr_fun measurableSet_gapF (fun p hp => ?_)
  have hp2 : (p.2 : ℂ) ≠ 0 := by exact_mod_cast hp.2.2.ne'
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hp2), one_mul]

theorem integrableOn_fdo_sq_mul_iff_gapF (g : ℝ → ℝ → ℂ) :
    IntegrableOn (fun z : ℍ => (z.im : ℂ) ^ 2 * g z.re z.im) ModularGroup.fdo ↔
      IntegrableOn (fun p : ℝ × ℝ => g p.1 p.2) gapF := by
  have h := integrableOn_fdo_iff_gapF_smul (fun x y => (y : ℂ) ^ 2 * g x y)
  rw [h]
  refine integrableOn_congr_fun (fun p hp => ?_) measurableSet_gapF
  have hp2 : (p.2 : ℂ) ≠ 0 := by exact_mod_cast hp.2.2.ne'
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hp2), one_mul]

theorem int_vadd_inv_of_periodic {α : Type*} {W : ℍ → α}
    (hW : ∀ z : ℍ, W ((1 : ℝ) +ᵥ z) = W z) (k : ℤ) (z : ℍ) : W ((k : ℝ) +ᵥ z) = W z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h : (((k + 1 : ℤ) : ℝ) +ᵥ z) = (1 : ℝ) +ᵥ ((k : ℝ) +ᵥ z) := by
      rw [vadd_vadd]
      push_cast
      rw [add_comm]
    rw [h, hW]
    simpa using ih
  | pred k ih =>
    have h : ((-(k : ℤ) : ℤ) : ℝ) +ᵥ z = (1 : ℝ) +ᵥ (((-(k : ℤ) - 1 : ℤ) : ℝ) +ᵥ z) := by
      rw [vadd_vadd]
      push_cast
      ring_nf
    rw [← ih, h, hW]

theorem unitTranslation_inv_of_periodic_gen {α : Type*} {W : ℍ → α}
    (hW : ∀ z : ℍ, W ((1 : ℝ) +ᵥ z) = W z) :
    ∀ u : unitTranslationSubgroup 1, ∀ z, W (u • z) = W z := by
  intro u z
  obtain ⟨k, rfl⟩ := (unitTranslationEquiv 1).surjective u
  have hAct : unitTranslationEquiv 1 k • z = (k : ℝ) +ᵥ z :=
    effective_unit_translation_pow_smul 1 k z
  rw [hAct]
  exact int_vadd_inv_of_periodic hW k z

theorem unitTranslation_inv_of_periodic {W : ℍ → ℂ} (hW : ∀ z : ℍ, W ((1 : ℝ) +ᵥ z) = W z) :
    ∀ u : unitTranslationSubgroup 1, ∀ z, W (u • z) = W z :=
  unitTranslation_inv_of_periodic_gen hW

theorem periodic_of_isModInv {u : ℍ → ℂ} (hu : IsModInv u) (z : ℍ) : u ((1 : ℝ) +ᵥ z) = u z := by
  rw [← UpperHalfPlane.modular_T_smul]
  exact hu _ z

theorem isModInv_gamma0 {u : ℍ → ℂ} (hu : IsModInv u) (g : effectiveGamma0 1) (z : ℍ) :
    u (g • z) = u z := by
  obtain ⟨A, hA⟩ := to_effective_modular_matrix_surjective (g : effectiveModularGroup)
  have h : g • z = A • z := by
    change ((g : effectiveModularGroup) • z) = _
    rw [← hA]
    rfl
  rw [h, hu]

theorem measurableSet_strip : MeasurableSet unitHorocycleStrip :=
  UpperHalfPlane.continuous_re.measurable measurableSet_Ico

/-! ## Lemma 1.3 -/

/-- Lemma 1.3. -/
theorem unfold_cosets {W : ℍ → ℂ} (hWm : MeasureTheory.StronglyMeasurable W)
    (hW : ∀ z : ℍ, W ((1 : ℝ) +ᵥ z) = W z)
    (hfin : ∫⁻ z in ModularGroup.fdo, ∑' r : CosetIdx, ‖W (r.out⁻¹ • z)‖ₑ < ⊤) :
    MeasureTheory.IntegrableOn W unitHorocycleStrip ∧
      ∫ z in ModularGroup.fdo, ∑' r : CosetIdx, W (r.out⁻¹ • z) =
        ∫ z in unitHorocycleStrip, W z :=
  gamma0_horocycle_unfold_of_finite_coset_norm 1 fdo_fundamental_gamma0_one hWm
    (unitTranslation_inv_of_periodic hW) hfin

theorem lintegral_unfold_cosets {W : ℍ → ℝ≥0∞} (hWm : Measurable W)
    (hW : ∀ z : ℍ, W ((1 : ℝ) +ᵥ z) = W z) :
    ∫⁻ z in ModularGroup.fdo, ∑' r : CosetIdx, W (r.out⁻¹ • z) =
      ∫⁻ z in unitHorocycleStrip, W z := by
  have hW' := unitTranslation_inv_of_periodic_gen hW
  let F := unitHorocycleStrip.indicator W
  have hFm : Measurable F := hWm.indicator measurableSet_strip
  have hper : ∀ z : ℍ, ∑' u : unitTranslationSubgroup 1, F (u • z) = W z := by
    intro z
    rw [← (unitTranslationEquiv 1).tsum_eq]
    rw [tsum_eq_single (-⌊z.re⌋)]
    · change unitHorocycleStrip.indicator W _ = W z
      rw [Set.indicator_of_mem ((unit_translation_equiv_mem_strip 1 _ z).mpr rfl), hW']
    · intro k hk
      exact Set.indicator_of_notMem
        (fun h => hk ((unit_translation_equiv_mem_strip 1 k z).mp h)) _
  have hcos : ∀ z : ℍ, ∑' g : effectiveGamma0 1, F (g • z) =
      ∑' r : CosetIdx, W (r.out⁻¹ • z) := by
    intro z
    let H := unitTranslationSubgroup 1
    let e := leftCosetPeriodizationEquiv H
    calc
      _ = ∑' p : CosetIdx × H, F (e p • z) := (e.tsum_eq (fun g => F (g • z))).symm
      _ = ∑' r : CosetIdx, ∑' u : H, F (e (r, u) • z) := tsum_prod'
      _ = _ := by
        apply tsum_congr
        intro r
        simp only [e, left_coset_periodization_equiv_apply, mul_smul]
        have h := (Equiv.inv H).tsum_eq (fun u : H => F (u • (r.out⁻¹ • z)))
        refine h.trans ?_
        exact hper (r.out⁻¹ • z)
  calc
    ∫⁻ z in ModularGroup.fdo, ∑' r : CosetIdx, W (r.out⁻¹ • z)
        = ∫⁻ z in ModularGroup.fdo, ∑' g : effectiveGamma0 1, F (g • z) :=
          lintegral_congr fun z => (hcos z).symm
    _ = ∑' g : effectiveGamma0 1, ∫⁻ z in ModularGroup.fdo, F (g • z) :=
          lintegral_tsum fun g => (hFm.comp (measurable_const_smul g)).aemeasurable
    _ = ∫⁻ z, F z := (fdo_fundamental_gamma0_one.lintegral_eq_tsum'' F).symm
    _ = ∫⁻ z in unitHorocycleStrip, W z := lintegral_indicator measurableSet_strip _

/-! ## The strip in coordinates -/

theorem integral_strip_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : ℍ → E} (hG : MeasureTheory.IntegrableOn G unitHorocycleStrip) :
    ∫ z in unitHorocycleStrip, G z
      = ∫ y in Set.Ioi (0 : ℝ), ((y ^ 2)⁻¹ : ℝ) • ∫ x in (0 : ℝ)..1, G (upperHalfPlaneAt (x, y)) := by
  have hI := (integrableOn_iff_euclid measurableSet_strip G).1 hG
  rw [setIntegral_eq_euclid measurableSet_strip, image_strip]
  rw [image_strip] at hI
  let Φ : ℝ × ℝ → E := fun p => ((p.2 ^ 2)⁻¹ : ℝ) • G (upperHalfPlaneAt p)
  have hR : (volume : Measure (ℝ × ℝ)).restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioi 0) =
      ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hI' : Integrable Φ (((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)).prod
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))) := by
    rw [← hR]
    exact hI
  change ∫ p, Φ p ∂((volume : Measure (ℝ × ℝ)).restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioi 0)) = _
  rw [hR, integral_prod_symm Φ hI']
  refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
  simp only [Φ]
  rw [integral_smul, intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc]

end DRMeasure
