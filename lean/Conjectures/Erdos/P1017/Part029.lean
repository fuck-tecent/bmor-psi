import Conjectures.Erdos.P1017.Part028

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- FullForwardDiffuseRerouting
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.MissingFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem receipt_redirect_decomposition (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (C J : Set Ω) (hJ : MeasurableSet J) :
    ∀ᵐ x ∂μ, receipt μ (redirect μ q C J) x =
      μ.real J * C.indicator (fun _ => 1 / μ.real C) x + ∫ y in Jᶜ, q (x, y) ∂μ := by
  filter_upwards [hq.prod_right_ae] with x hx
  have heq : (fun y => redirect μ q C J (x, y)) =
      J.indicator (fun _ => C.indicator (fun _ => 1 / μ.real C) x) +
        Jᶜ.indicator (fun y => q (x, y)) := by
    funext y
    by_cases hy : y ∈ J <;> simp [redirect, hy]
  change (∫ y, redirect μ q C J (x, y) ∂μ) = _
  rw [heq]
  change (∫ y, J.indicator (fun _ => C.indicator (fun _ => 1 / μ.real C) x) y +
    Jᶜ.indicator (fun y => q (x, y)) y ∂μ) = _
  rw [integral_add ((integrable_const _).indicator hJ) (hx.indicator hJ.compl),
    integral_indicator hJ, integral_indicator hJ.compl, setIntegral_const, smul_eq_mul]
theorem integral_receipt_redirect_ge (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (C J : Set Ω) (hC : MeasurableSet C) (hJ : MeasurableSet J)
    (hpos : 0 < μ.real C) :
    μ.real J ≤ ∫ x in C, receipt μ (redirect μ q C J) x ∂μ := by
  have hreceipt := receipt_redirect_decomposition q hq C J hJ
  have hle : ∀ᵐ x ∂μ.restrict C, μ.real J / μ.real C ≤ receipt μ (redirect μ q C J) x := by
    filter_upwards [ae_restrict_mem hC, ae_restrict_of_ae hreceipt,
      ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hq0)] with x hx he hn
    rw [he, indicator_of_mem hx]
    have hnonneg : 0 ≤ ∫ y in Jᶜ, q (x, y) ∂μ :=
      integral_nonneg_of_ae (ae_restrict_of_ae hn)
    simp only [div_eq_mul_inv, one_mul]
    exact le_add_of_nonneg_right hnonneg
  have hbound := integral_mono_ae (integrable_const (μ.real J / μ.real C))
    ((integrable_marginals (integrable_redirect q hq C J hC hJ)).1.restrict) hle
  rw [setIntegral_const, smul_eq_mul, mul_div_cancel₀ _ hpos.ne'] at hbound
  exact hbound
end Erdos1017.MissingFlow
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
theorem diffuse_disjoint_fiber (S : SelectedHighLowStructure W m) (i : S.I) :
    Disjoint S.D {x | S.ρ x = i} := by
  apply Set.disjoint_left.mpr
  intro x hx hxi
  rw [S.hDeq] at hx
  exact hx (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨i.property, hxi⟩⟩)
namespace IsFullForwardFlow
variable {S : SelectedHighLowStructure W m} {q r : Ω × Ω → ℝ}
theorem endpoint_real_set_affine (hq : S.IsFullForwardFlow q) (hr : S.IsFullForwardFlow r)
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) (C : Set Ω) (hC : MeasurableSet C) :
    (missingFlowEndpointLaw μ (fun p => (1 - θ) * q p + θ * r p)).real C =
      (1 - θ) * (missingFlowEndpointLaw μ q).real C +
        θ * (missingFlowEndpointLaw μ r).real C := by
  have hmass (u : Ω × Ω → ℝ) (hu : S.IsFullForwardFlow u) :
      (missingFlowEndpointLaw μ u).real C = μ.real C + ∫ x in C, MissingFlow.direction μ u x ∂μ := by
    simpa only [missingFlowEndpointLaw, one_mul] using integrableTilt_real_set
      (MissingFlow.direction μ u) (MissingFlow.integrable_direction hu.integrable)
      (MissingFlow.direction_ge_neg_one hu.nonnegative hu.supply_le_one)
      1 ⟨by norm_num, le_rfl⟩ C hC
  rw [hmass _ (hq.convex hr θ hθ), hmass q hq, hmass r hr,
    integral_congr_ae (Measure.absolutelyContinuous_restrict.ae_le (hq.direction_affine hr θ)),
    integral_add ((MissingFlow.integrable_direction hq.integrable).restrict.const_mul _)
      ((MissingFlow.integrable_direction hr.integrable).restrict.const_mul _),
    integral_const_mul, integral_const_mul]
  ring
theorem endpoint_high_set_mass (hq : S.IsFullForwardFlow q)
    (C : Set Ω) (hC : MeasurableSet C) (hCH : C ⊆ S.H) :
    (missingFlowEndpointLaw μ q).real C =
      μ.real C + ∫ x in C, MissingFlow.receipt μ q x ∂μ := by
  apply MissingFlow.endpoint_real_set_eq_add_receipt q hq.integrable hq.nonnegative
    hq.supply_le_one C hC
  filter_upwards [hq.supply] with x hx hCx
  rw [hx, indicator_of_notMem]
  exact fun hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 (hCH hCx) hL
theorem redirect_diffuse (hq : S.IsFullForwardFlow q)
    (C J : Set Ω) (hC : MeasurableSet C) (hJ : MeasurableSet J)
    (hpos : 0 < μ.real C) (hCD : C ⊆ S.D) (hCH : C ⊆ S.H)
    (hJL : ∀ᵐ y ∂μ, y ∈ J → y ∈ S.L)
    (hJI : ∀ᵐ y ∂μ, y ∈ J → S.ρ y ∈ S.I)
    (hzero : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ J → shiftedKernel W m p.1 p.2 = 0) :
    S.IsFullForwardFlow (MissingFlow.redirect μ q C J) := by
  refine ⟨MissingFlow.integrable_redirect q hq.integrable C J hC hJ,
    MissingFlow.redirect_nonnegative q hq.nonnegative C J,
    MissingFlow.full_supply_redirect q C J S.L hC hpos hq.supply hJL, ?_⟩
  apply MissingFlow.support_redirect q C J
    {p | p ∈ actualZeroRelation W m S.ρ ∧ p.1 ∈ S.H ∧ p.2 ∈ S.L} hq.support
  filter_upwards [hzero, Measure.quasiMeasurePreserving_snd.ae hJL,
    Measure.quasiMeasurePreserving_snd.ae hJI] with p hz hL hI hx hy
  refine ⟨⟨hz hx hy, ?_⟩, hCH hx, hL hy⟩
  intro heq
  exact Set.disjoint_left.mp (S.diffuse_disjoint_fiber ⟨S.ρ p.2, hI hy⟩) (hCD hx) heq
theorem redirect_diffuse_avoids (_hq : S.IsFullForwardFlow q)
    (C J : Set Ω) (hCD : C ⊆ S.D) (i : S.I)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i) :
    ∀ᵐ p ∂μ.prod μ, MissingFlow.redirect μ q C J p ≠ 0 → S.ρ p.1 ≠ i := by
  exact MissingFlow.avoids_redirect q C J {x | S.ρ x = i}
    ((S.diffuse_disjoint_fiber i).mono_left hCD) havoid
theorem redirect_diffuse_endpoint_mass_ge (hq : S.IsFullForwardFlow q)
    (C J : Set Ω) (hC : MeasurableSet C) (hJ : MeasurableSet J)
    (hpos : 0 < μ.real C) (hCD : C ⊆ S.D) (hCH : C ⊆ S.H)
    (hJL : ∀ᵐ y ∂μ, y ∈ J → y ∈ S.L)
    (hJI : ∀ᵐ y ∂μ, y ∈ J → S.ρ y ∈ S.I)
    (hzero : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ J → shiftedKernel W m p.1 p.2 = 0) :
    μ.real J ≤ (missingFlowEndpointLaw μ (MissingFlow.redirect μ q C J)).real C := by
  rw [(hq.redirect_diffuse C J hC hJ hpos hCD hCH hJL hJI hzero).endpoint_high_set_mass C hC hCH]
  have hle := MissingFlow.integral_receipt_redirect_ge q hq.integrable hq.nonnegative C J hC hJ hpos
  linarith [measureReal_nonneg (μ := μ) (s := C)]
theorem exists_diffuse_redirect_interpolation (hq : S.IsFullForwardFlow q)
    (C J : Set Ω) (hC : MeasurableSet C) (hJ : MeasurableSet J)
    (hpos : 0 < μ.real C) (hCD : C ⊆ S.D) (hCH : C ⊆ S.H)
    (hJL : ∀ᵐ y ∂μ, y ∈ J → y ∈ S.L)
    (hJI : ∀ᵐ y ∂μ, y ∈ J → S.ρ y ∈ S.I)
    (hzero : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ J → shiftedKernel W m p.1 p.2 = 0)
    (b : ℝ) (hstart : μ.real C + (∫ x in C, MissingFlow.receipt μ q x ∂μ) < b)
    (hfinish : b < μ.real J) :
    ∃ θ ∈ Ioo (0 : ℝ) 1,
      S.IsFullForwardFlow (fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p) ∧
      (missingFlowEndpointLaw μ
        (fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p)).real C = b ∧
      ∀ i : S.I, (∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i) →
        ∀ᵐ p ∂μ.prod μ,
          (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p ≠ 0 → S.ρ p.1 ≠ i := by
  let r := MissingFlow.redirect μ q C J
  have hr := hq.redirect_diffuse C J hC hJ hpos hCD hCH hJL hJI hzero
  let a := (missingFlowEndpointLaw μ q).real C
  let z := (missingFlowEndpointLaw μ r).real C
  have hab : a < b := by
    dsimp only [a]
    rw [hq.endpoint_high_set_mass C hC hCH]
    exact hstart
  have hbz : b < z := hfinish.trans_le
    (hq.redirect_diffuse_endpoint_mass_ge C J hC hJ hpos hCD hCH hJL hJI hzero)
  have hza : 0 < z - a := by linarith
  let θ := (b - a) / (z - a)
  have hθ : θ ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hab) hza, (div_lt_one hza).mpr (by linarith)⟩
  refine ⟨θ, hθ, hq.convex hr θ ⟨hθ.1.le, hθ.2.le⟩, ?_, ?_⟩
  · rw [hq.endpoint_real_set_affine hr θ ⟨hθ.1.le, hθ.2.le⟩ C hC]
    change (1 - θ) * a + θ * z = b
    dsimp only [θ]
    field_simp
    ring
  · intro i havoid
    have havoidR := hq.redirect_diffuse_avoids C J hCD i havoid
    filter_upwards [havoid, havoidR] with p hp hpr hne hpi
    have hqzero : q p = 0 := by
      by_contra hqne
      exact hp hqne hpi
    have hrzero : MissingFlow.redirect μ q C J p = 0 := by
      by_contra hrne
      exact hpr hrne hpi
    apply hne
    rw [hqzero, hrzero]
    ring
variable [StandardBorelSpace Ω] [NullSingletonClass μ]
theorem exists_small_diffuse_redirect_interpolation (hq : S.IsFullForwardFlow q)
    (C₀ J : Set Ω) (hC₀ : MeasurableSet C₀) (hJ : MeasurableSet J)
    (hpos : 0 < μ C₀) (hCD : C₀ ⊆ S.D) (hCH : C₀ ⊆ S.H)
    (hJL : ∀ᵐ y ∂μ, y ∈ J → y ∈ S.L)
    (hJI : ∀ᵐ y ∂μ, y ∈ J → S.ρ y ∈ S.I)
    (hzero : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C₀ → p.2 ∈ J → shiftedKernel W m p.1 p.2 = 0)
    (b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) (hfinish : b < μ.real J) :
    ∃ C ⊆ C₀, MeasurableSet C ∧ 0 < μ.real C ∧
      μ.real C + (∫ x in C, MissingFlow.receipt μ q x ∂μ) < ε ∧
      ∃ θ ∈ Ioo (0 : ℝ) 1,
        S.IsFullForwardFlow (fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p) ∧
        (missingFlowEndpointLaw μ
          (fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p)).real C = b ∧
        ∀ i : S.I, (∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i) →
          ∀ᵐ p ∂μ.prod μ,
            (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p ≠ 0 → S.ρ p.1 ≠ i := by
  obtain ⟨C, hCC, hC, hCp, hsmall⟩ := exists_positive_small_flow_recipient q hq.integrable
    C₀ hC₀ hpos (min ε b) (lt_min hε hb)
  have hzeroC : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ J → shiftedKernel W m p.1 p.2 = 0 :=
    hzero.mono (fun _ hp hx hy => hp (hCC hx) hy)
  exact ⟨C, hCC, hC, hCp, hsmall.trans_le (min_le_left _ _),
    hq.exists_diffuse_redirect_interpolation C J hC hJ hCp (hCD.trans' hCC) (hCH.trans' hCC)
      hJL hJI hzeroC b (hsmall.trans_le (min_le_right _ _)) hfinish⟩
end IsFullForwardFlow
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- DiffuseFlowEnergyCredit
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem kernelEnergy_congr_ae (K : Ω → Ω → ℝ) {f g : Ω → ℝ} (hfg : f =ᵐ[μ] g) :
    kernelEnergy (μ := μ) K f = kernelEnergy (μ := μ) K g := by
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfg,
    Measure.quasiMeasurePreserving_snd.ae hfg] with p hx hy
  rw [hx, hy]
omit [IsProbabilityMeasure μ] in
theorem kernelEnergy_const_mul (K : Ω → Ω → ℝ) (f : Ω → ℝ) (a : ℝ) :
    kernelEnergy (μ := μ) K (fun x => a * f x) = a ^ 2 * kernelEnergy (μ := μ) K f := by
  unfold kernelEnergy
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun _ => by ring)
theorem kernelEnergy_nonnegative_of_nonnegative (K : Ω → Ω → ℝ)
    (hK0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2) (f : Ω → ℝ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) : 0 ≤ kernelEnergy (μ := μ) K f := by
  apply integral_nonneg_of_ae
  filter_upwards [hK0, Measure.quasiMeasurePreserving_fst.ae hf0,
    Measure.quasiMeasurePreserving_snd.ae hf0] with p hp hx hy
  exact mul_nonneg (mul_nonneg hp hy) hx
end Erdos1017.KernelOperator
namespace Erdos1017.MissingFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def uniformSubflow (μ : Measure Ω) (C J : Set Ω) (θ : ℝ) (p : Ω × Ω) : ℝ :=
  θ * C.indicator (fun _ => 1 / μ.real C) p.1 * J.indicator (fun _ => 1) p.2
set_option maxHeartbeats 1100000 in
theorem integrable_uniformSubflow (C J : Set Ω) (hC : MeasurableSet C)
    (hJ : MeasurableSet J) (θ : ℝ) : Integrable (uniformSubflow μ C J θ) (μ.prod μ) :=
  (((integrable_const (μ := μ) (1 / μ.real C)).indicator hC).const_mul θ).mul_prod ((integrable_const (μ := μ) (1 : ℝ)).indicator hJ)
omit [IsProbabilityMeasure μ] in
theorem uniformSubflow_nonnegative (C J : Set Ω) (θ : ℝ) (hθ : 0 ≤ θ) (p : Ω × Ω) :
    0 ≤ uniformSubflow μ C J θ p :=
  mul_nonneg (mul_nonneg hθ (indicator_nonneg (fun _ _ => by positivity) _))
    (indicator_nonneg (fun _ _ => zero_le_one) _)
omit [IsProbabilityMeasure μ] in
theorem direction_uniformSubflow (C J : Set Ω) (hC : MeasurableSet C)
    (hJ : MeasurableSet J) (hpos : 0 < μ.real C) (θ : ℝ) :
    direction μ (uniformSubflow μ C J θ) = fun x =>
      (θ * μ.real J) * C.indicator (fun _ => 1 / μ.real C) x -
        θ * J.indicator (fun _ => 1) x := by
  funext x
  unfold direction receipt supply uniformSubflow
  change (∫ y, (θ * C.indicator (fun _ => 1 / μ.real C) x) *
    J.indicator (fun _ => (1 : ℝ)) y ∂μ) -
    (∫ y, (θ * C.indicator (fun _ => 1 / μ.real C) y) *
      J.indicator (fun _ => (1 : ℝ)) x ∂μ) = _
  rw [integral_const_mul, integral_mul_const, integral_const_mul,
    integral_indicator hJ, integral_indicator hC, setIntegral_const, setIntegral_const]
  simp only [smul_eq_mul, mul_one]
  rw [mul_one_div, div_self hpos.ne']
  ring
omit [IsProbabilityMeasure μ] in
theorem uniformSubflow_le_interpolation (q : Ω × Ω → ℝ)
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (C J : Set Ω)
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ p ∂μ.prod μ, uniformSubflow μ C J θ p ≤
      (1 - θ) * q p + θ * redirect μ q C J p := by
  filter_upwards [hq0] with p hp
  by_cases hJ : p.2 ∈ J
  · simp only [uniformSubflow, redirect, ite_eq_left hJ, indicator_of_mem hJ, mul_one]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hθ.2) hp)
  · simp only [uniformSubflow, redirect, ite_eq_right hJ, indicator_of_notMem hJ, mul_zero]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) hp) (mul_nonneg hθ.1 hp)
theorem uniformSubflow_energy_ge (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (hK0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2)
    (C J : Set Ω) (hC : MeasurableSet C) (hJ : MeasurableSet J)
    (hpos : 0 < μ.real C)
    (hzero : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ J → K p.1 p.2 = 0) (θ : ℝ) :
    (θ * μ.real J) ^ 2 * KernelOperator.kernelEnergy (μ := μ) K
        (C.indicator (fun _ => 1 / μ.real C)) ≤
      KernelOperator.kernelEnergy (μ := μ) K (direction μ (uniformSubflow μ C J θ)) := by
  let ρ := C.indicator (fun _ => 1 / μ.real C)
  let s := J.indicator (fun _ => (1 : ℝ))
  have hρ : Integrable ρ μ := (integrable_const _).indicator hC
  have hs : Integrable s μ := (integrable_const _).indicator hJ
  have hcross : KernelOperator.kernelPairing (μ := μ) K (fun x => (θ * μ.real J) * ρ x) s = 0 := by
    rw [KernelOperator.kernelPairing_symm K hsym]
    apply integral_eq_zero_of_ae
    filter_upwards [hzero] with p hp
    change K p.1 p.2 * s p.2 * ((θ * μ.real J) * ρ p.1) = 0
    by_cases hx : p.1 ∈ C
    · by_cases hy : p.2 ∈ J
      · simp only [hp hx hy, zero_mul]
      · simp only [s, indicator_of_notMem hy, mul_zero, zero_mul]
    · simp only [ρ, indicator_of_notMem hx, mul_zero]
  have hself := KernelOperator.kernelEnergy_nonnegative_of_nonnegative K hK0 s
    (Eventually.of_forall (fun x => indicator_nonneg (fun _ _ => zero_le_one) x))
  rw [direction_uniformSubflow C J hC hJ hpos θ,
    KernelOperator.kernelEnergy_sub_mul K hK hB hsym _ s (hρ.const_mul _) hs θ,
    hcross, KernelOperator.kernelEnergy_const_mul]
  nlinarith [mul_nonneg (sq_nonneg θ) hself]
end Erdos1017.MissingFlow
namespace Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem diffuse_interpolation_energy_credit (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (C J : Set Ω) (hC : MeasurableSet C) (hJ : MeasurableSet J)
    (hpos : 0 < μ.real C) (hCD : C ⊆ S.D) (hCH : C ⊆ S.H)
    (hJL : ∀ᵐ y ∂μ, y ∈ J → y ∈ S.L)
    (hJI : ∀ᵐ y ∂μ, y ∈ J → S.ρ y ∈ S.I)
    (hzero : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ J → shiftedKernel W m p.1 p.2 = 0)
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (θ * μ.real J) ^ 2 * KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (C.indicator (fun _ => 1 / μ.real C)) ≤
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ (fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p)) := by
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 :=
    (shiftedMoment_symm W m).mono (fun _ hp => hp.symm)
  have hcredit := MissingFlow.uniformSubflow_energy_ge (shiftedKernel W m)
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m) hsym
    (hW.moment_mem.mono (fun _ hp => hp.1)) C J hC hJ hpos hzero θ
  have hr := hq.redirect_diffuse C J hC hJ hpos hCD hCH hJL hJI hzero
  have ht := hq.convex hr θ hθ
  exact hcredit.trans (hW.missing_flow_energy_mono hd hgap
    (MissingFlow.uniformSubflow μ C J θ) _
    (MissingFlow.integrable_uniformSubflow C J hC hJ θ) ht.integrable
    (Eventually.of_forall (MissingFlow.uniformSubflow_nonnegative C J θ hθ.1))
    (MissingFlow.uniformSubflow_le_interpolation q hq.nonnegative C J θ hθ) ht.oriented_support)
end Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
end
end
-- FiniteMissingFlowEnergy
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.MissingFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem finite_sum_nonnegative (n : ℕ) (q : Fin n → Ω × Ω → ℝ)
    (hq : ∀ i, ∀ᵐ p ∂μ.prod μ, 0 ≤ q i p) :
    ∀ᵐ p ∂μ.prod μ, 0 ≤ ∑ i, q i p := by
  filter_upwards [ae_all_iff.mpr hq] with p hp
  exact Finset.sum_nonneg (fun i _ => hp i)
theorem finite_sum_support (n : ℕ) (q : Fin n → Ω × Ω → ℝ)
    (P : Ω × Ω → Prop) (hq : ∀ i, ∀ᵐ p ∂μ.prod μ, q i p ≠ 0 → P p) :
    ∀ᵐ p ∂μ.prod μ, (∑ i, q i p) ≠ 0 → P p := by
  filter_upwards [ae_all_iff.mpr hq] with p hp hsum
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  exact hp i hi
end Erdos1017.MissingFlow
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {d c m : ℝ} {W : Model Ω μ}
theorem FullStationaryClass.missing_flow_energy_add_ge
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (q r : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ)) (hr : Integrable r (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (hr0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ r p)
    (hqs : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      0 < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 -
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2)
    (hrs : ∀ᵐ p ∂μ.prod μ, r p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      0 < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 -
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2) :
    KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) +
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ r) ≤
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ (q + r)) := by
  have hcross := hW.missing_flow_pairing_nonnegative hd hgap q r hq hr hq0 hr0 hqs hrs
  have hsym : ∀ᵐ p ∂μ.prod μ,
      shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have he := KernelOperator.kernelEnergy_sub_mul (shiftedKernel W m)
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m) hsym
    (MissingFlow.direction μ q) (MissingFlow.direction μ r)
    (MissingFlow.integrable_direction hq) (MissingFlow.integrable_direction hr) (-1)
  have hdir : MissingFlow.direction μ (q + r) =ᵐ[μ]
      (fun x => MissingFlow.direction μ q x - -1 * MissingFlow.direction μ r x) := by
    filter_upwards [MissingFlow.direction_add hq hr] with x hx
    simpa only [Pi.add_apply, neg_mul, one_mul, sub_neg_eq_add] using hx
  rw [KernelOperator.kernelEnergy_congr_ae _ hdir, he]
  nlinarith
theorem FullStationaryClass.missing_flow_energy_sum_ge
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (n : ℕ) (q : Fin n → Ω × Ω → ℝ)
    (hq : ∀ i, Integrable (q i) (μ.prod μ))
    (hq0 : ∀ i, ∀ᵐ p ∂μ.prod μ, 0 ≤ q i p)
    (hqs : ∀ i, ∀ᵐ p ∂μ.prod μ, q i p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      0 < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 -
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2) :
    (∑ i, KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ (q i))) ≤
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ (fun p => ∑ i, q i p)) := by
  induction n with
  | zero => simp [MissingFlow.direction, MissingFlow.receipt, MissingFlow.supply,
      KernelOperator.kernelEnergy]
  | succ n ih =>
    let r : Ω × Ω → ℝ := fun p => ∑ j : Fin n, q j.succ p
    have hr : Integrable r (μ.prod μ) := integrable_finsetSum _ (fun j _ => hq j.succ)
    have hr0 := MissingFlow.finite_sum_nonnegative n (fun j => q j.succ) (fun j => hq0 j.succ)
    have hrs := MissingFlow.finite_sum_support n (fun j => q j.succ) _ (fun j => hqs j.succ)
    have htail := ih (fun j => q j.succ) (fun j => hq j.succ)
      (fun j => hq0 j.succ) (fun j => hqs j.succ)
    have hsum := hW.missing_flow_energy_add_ge hd hgap (q 0) r (hq 0) hr (hq0 0) hr0 (hqs 0) hrs
    have heq : (fun p => ∑ i, q i p) = q 0 + r := by
      funext p
      exact Fin.sum_univ_succ (fun i => q i p)
    rw [heq, Fin.sum_univ_succ]
    linarith
theorem FullStationaryClass.sum_subflow_energy_le
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (n : ℕ) (q : Fin n → Ω × Ω → ℝ) (r : Ω × Ω → ℝ)
    (hq : ∀ i, Integrable (q i) (μ.prod μ)) (hr : Integrable r (μ.prod μ))
    (hq0 : ∀ i, ∀ᵐ p ∂μ.prod μ, 0 ≤ q i p)
    (hqr : ∀ᵐ p ∂μ.prod μ, (∑ i, q i p) ≤ r p)
    (hrs : ∀ᵐ p ∂μ.prod μ, r p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      0 < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 -
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2) :
    (∑ i, KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ (q i))) ≤
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ r) := by
  have hqs : ∀ i, ∀ᵐ p ∂μ.prod μ, q i p ≠ 0 → shiftedKernel W m p.1 p.2 = 0 ∧
      0 < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 -
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2 := by
    intro i
    filter_upwards [ae_all_iff.mpr hq0, hqr, hrs] with p hp hle hs hne
    apply hs
    have hsingle : q i p ≤ ∑ j, q j p :=
      Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    exact ((lt_of_le_of_ne (hp i) (Ne.symm hne)).trans_le (hsingle.trans hle)).ne'
  exact (hW.missing_flow_energy_sum_ge hd hgap n q hq hq0 hqs).trans
    (hW.missing_flow_energy_mono hd hgap (fun p => ∑ i, q i p) r
      (integrable_finsetSum _ (fun i _ => hq i)) hr
      (MissingFlow.finite_sum_nonnegative n q hq0) hqr hrs)
end Erdos1017.CappedModel
end
end
-- FiniteFlowRedirection
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical Function
namespace Erdos1017.MissingFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def retainedFiniteSources {n : ℕ} (q : Ω × Ω → ℝ) (P : Fin n → Set Ω)
    (θ : Fin n → ℝ) (p : Ω × Ω) : ℝ :=
  q p - ∑ i, θ i * (Prod.snd ⁻¹' P i).indicator q p
def finiteRedirect {n : ℕ} (μ : Measure Ω) (q : Ω × Ω → ℝ)
    (C P : Fin n → Set Ω) (θ : Fin n → ℝ) (p : Ω × Ω) : ℝ :=
  retainedFiniteSources q P θ p + ∑ i, uniformSubflow μ (C i) (P i) (θ i) p
omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
theorem retainedFiniteSources_of_mem {n : ℕ} (q : Ω × Ω → ℝ)
    (P : Fin n → Set Ω) (θ : Fin n → ℝ) (hdis : Pairwise (Disjoint on P))
    (p : Ω × Ω) (i : Fin n) (hi : p.2 ∈ P i) :
    retainedFiniteSources q P θ p = (1 - θ i) * q p := by
  have hsum : (∑ j, θ j * (Prod.snd ⁻¹' P j).indicator q p) = θ i * q p := by
    rw [Finset.sum_eq_single i]
    · rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' P i from hi)]
    · intro j _ hji
      have hj : p.2 ∉ P j := fun hj => Set.disjoint_left.mp (hdis hji) hj hi
      simp only [indicator_of_notMem (show p ∉ Prod.snd ⁻¹' P j from hj), mul_zero]
    · simp
  rw [retainedFiniteSources, hsum]
  ring
omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
theorem retainedFiniteSources_of_notMem {n : ℕ} (q : Ω × Ω → ℝ)
    (P : Fin n → Set Ω) (θ : Fin n → ℝ)
    (p : Ω × Ω) (hp : ∀ i, p.2 ∉ P i) : retainedFiniteSources q P θ p = q p := by
  have hout (i : Fin n) : p ∉ Prod.snd ⁻¹' P i := hp i
  simp only [retainedFiniteSources, indicator_of_notMem (hout _), mul_zero,
    Finset.sum_const_zero, sub_zero]
omit [IsProbabilityMeasure μ] in
theorem retainedFiniteSources_bounds {n : ℕ} (q : Ω × Ω → ℝ)
    (hq : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (P : Fin n → Set Ω) (θ : Fin n → ℝ)
    (hdis : Pairwise (Disjoint on P)) (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ p ∂μ.prod μ, retainedFiniteSources q P θ p ∈ Icc (0 : ℝ) (q p) := by
  filter_upwards [hq] with p hp
  by_cases hmem : ∃ i, p.2 ∈ P i
  · obtain ⟨i, hi⟩ := hmem
    rw [retainedFiniteSources_of_mem q P θ hdis p i hi]
    constructor
    · exact mul_nonneg (sub_nonneg.mpr (hθ i).2) hp
    · nlinarith [(hθ i).1]
  · rw [retainedFiniteSources_of_notMem q P θ p (not_exists.mp hmem)]
    exact ⟨hp, le_rfl⟩
omit [IsProbabilityMeasure μ] in
theorem integrable_retainedFiniteSources {n : ℕ} (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (P : Fin n → Set Ω)
    (hP : ∀ i, MeasurableSet (P i)) (θ : Fin n → ℝ) :
    Integrable (retainedFiniteSources q P θ) (μ.prod μ) :=
  hq.sub (integrable_finsetSum _ (fun i _ =>
    (hq.indicator ((hP i).preimage measurable_snd)).const_mul (θ i)))
theorem integrable_finiteRedirect {n : ℕ} (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (C P : Fin n → Set Ω)
    (hC : ∀ i, MeasurableSet (C i)) (hP : ∀ i, MeasurableSet (P i)) (θ : Fin n → ℝ) :
    Integrable (finiteRedirect μ q C P θ) (μ.prod μ) :=
  (integrable_retainedFiniteSources q hq P hP θ).add
    (integrable_finsetSum _ (fun i _ => integrable_uniformSubflow _ _ (hC i) (hP i) (θ i)))
omit [IsProbabilityMeasure μ] in
theorem finiteRedirect_nonnegative {n : ℕ} (q : Ω × Ω → ℝ)
    (hq : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (C P : Fin n → Set Ω) (θ : Fin n → ℝ)
    (hdis : Pairwise (Disjoint on P)) (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ p ∂μ.prod μ, 0 ≤ finiteRedirect μ q C P θ p := by
  filter_upwards [retainedFiniteSources_bounds q hq P θ hdis hθ] with p hp
  exact add_nonneg hp.1 (Finset.sum_nonneg (fun i _ => uniformSubflow_nonnegative _ _ _ (hθ i).1 p))
omit [IsProbabilityMeasure μ] in
theorem sum_uniformSubflow_le_finiteRedirect {n : ℕ} (q : Ω × Ω → ℝ)
    (hq : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (C P : Fin n → Set Ω) (θ : Fin n → ℝ)
    (hdis : Pairwise (Disjoint on P)) (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ p ∂μ.prod μ, (∑ i, uniformSubflow μ (C i) (P i) (θ i) p) ≤
      finiteRedirect μ q C P θ p := by
  filter_upwards [retainedFiniteSources_bounds q hq P θ hdis hθ] with p hp
  exact le_add_of_nonneg_left hp.1
theorem receipt_retainedFiniteSources_le {n : ℕ} (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (P : Fin n → Set Ω) (hP : ∀ i, MeasurableSet (P i)) (θ : Fin n → ℝ)
    (hdis : Pairwise (Disjoint on P)) (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂μ, receipt μ (retainedFiniteSources q P θ) x ≤ receipt μ q x := by
  filter_upwards [hq.prod_right_ae,
    (integrable_retainedFiniteSources q hq P hP θ).prod_right_ae,
    Measure.ae_ae_of_ae_prod (retainedFiniteSources_bounds q hq0 P θ hdis hθ)] with x hx hr hb
  exact integral_mono_ae hr hx (hb.mono (fun _ hp => hp.2))
omit [IsProbabilityMeasure μ] in
theorem receipt_uniformSubflow (C P : Set Ω) (hP : MeasurableSet P) (θ : ℝ) (x : Ω) :
    receipt μ (uniformSubflow μ C P θ) x =
      (θ * μ.real P) * C.indicator (fun _ => 1 / μ.real C) x := by
  unfold receipt uniformSubflow
  change (∫ y, (θ * C.indicator (fun _ => 1 / μ.real C) x) *
    P.indicator (fun _ => (1 : ℝ)) y ∂μ) = _
  rw [integral_const_mul, integral_indicator hP, setIntegral_const]
  simp only [smul_eq_mul, mul_one]
  ring
omit [IsProbabilityMeasure μ] in
theorem supply_uniformSubflow (C P : Set Ω) (hC : MeasurableSet C)
    (hpos : 0 < μ.real C) (θ : ℝ) (y : Ω) :
    supply μ (uniformSubflow μ C P θ) y = θ * P.indicator (fun _ => 1) y := by
  unfold supply uniformSubflow
  change (∫ x, (θ * C.indicator (fun _ => 1 / μ.real C) x) *
    P.indicator (fun _ => (1 : ℝ)) y ∂μ) = _
  rw [integral_mul_const, integral_const_mul, integral_indicator hC, setIntegral_const]
  simp only [smul_eq_mul]
  rw [mul_one_div, div_self hpos.ne', mul_one]
theorem receipt_finiteRedirect {n : ℕ} (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (C P : Fin n → Set Ω)
    (hC : ∀ i, MeasurableSet (C i)) (hP : ∀ i, MeasurableSet (P i)) (θ : Fin n → ℝ) :
    ∀ᵐ x ∂μ, receipt μ (finiteRedirect μ q C P θ) x =
      receipt μ (retainedFiniteSources q P θ) x +
        ∑ i, (θ i * μ.real (P i)) * (C i).indicator (fun _ => 1 / μ.real (C i)) x := by
  have hu : ∀ᵐ x ∂μ, ∀ i, Integrable (fun y => uniformSubflow μ (C i) (P i) (θ i) (x, y)) μ :=
    ae_all_iff.mpr (fun i => (integrable_uniformSubflow _ _ (hC i) (hP i) (θ i)).prod_right_ae)
  filter_upwards [(integrable_retainedFiniteSources q hq P hP θ).prod_right_ae, hu] with x hr hu
  unfold receipt finiteRedirect
  rw [integral_add hr (integrable_finsetSum _ (fun i _ => hu i)),
    integral_finsetSum _ (fun i _ => hu i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact receipt_uniformSubflow (C i) (P i) (hP i) (θ i) x
theorem supply_finiteRedirect {n : ℕ} (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (C P : Fin n → Set Ω)
    (hC : ∀ i, MeasurableSet (C i)) (hP : ∀ i, MeasurableSet (P i))
    (hpos : ∀ i, 0 < μ.real (C i)) (θ : Fin n → ℝ) :
    ∀ᵐ y ∂μ, supply μ (finiteRedirect μ q C P θ) y =
      supply μ (retainedFiniteSources q P θ) y +
        ∑ i, θ i * (P i).indicator (fun _ => 1) y := by
  have hu : ∀ᵐ y ∂μ, ∀ i, Integrable (fun x => uniformSubflow μ (C i) (P i) (θ i) (x, y)) μ :=
    ae_all_iff.mpr (fun i => (integrable_uniformSubflow _ _ (hC i) (hP i) (θ i)).prod_left_ae)
  filter_upwards [(integrable_retainedFiniteSources q hq P hP θ).prod_left_ae, hu] with y hr hu
  unfold supply finiteRedirect
  rw [integral_add hr (integrable_finsetSum _ (fun i _ => hu i)),
    integral_finsetSum _ (fun i _ => hu i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact supply_uniformSubflow (C i) (P i) (hC i) (hpos i) (θ i) y
omit [IsProbabilityMeasure μ] in
theorem supply_retainedFiniteSources_of_mem {n : ℕ} (q : Ω × Ω → ℝ)
    (P : Fin n → Set Ω) (θ : Fin n → ℝ) (hdis : Pairwise (Disjoint on P))
    (y : Ω) (i : Fin n) (hi : y ∈ P i) :
    supply μ (retainedFiniteSources q P θ) y = (1 - θ i) * supply μ q y := by
  unfold supply
  calc
    _ = ∫ x, (1 - θ i) * q (x, y) ∂μ := integral_congr_ae
      (Filter.Eventually.of_forall (fun x => retainedFiniteSources_of_mem q P θ hdis (x, y) i hi))
    _ = _ := integral_const_mul _ _
omit [IsProbabilityMeasure μ] in
theorem supply_retainedFiniteSources_of_notMem {n : ℕ} (q : Ω × Ω → ℝ)
    (P : Fin n → Set Ω) (θ : Fin n → ℝ) (y : Ω) (hy : ∀ i, y ∉ P i) :
    supply μ (retainedFiniteSources q P θ) y = supply μ q y := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => retainedFiniteSources_of_notMem q P θ (x, y) hy)
theorem supply_finiteRedirect_eq_indicator {n : ℕ} (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (C P : Fin n → Set Ω)
    (hC : ∀ i, MeasurableSet (C i)) (hP : ∀ i, MeasurableSet (P i))
    (hpos : ∀ i, 0 < μ.real (C i)) (θ : Fin n → ℝ)
    (hdis : Pairwise (Disjoint on P)) (L : Set Ω)
    (hPL : ∀ i, ∀ᵐ y ∂μ, y ∈ P i → y ∈ L)
    (hsupply : ∀ᵐ y ∂μ, supply μ q y = L.indicator (fun _ => 1) y) :
    ∀ᵐ y ∂μ, supply μ (finiteRedirect μ q C P θ) y = L.indicator (fun _ => 1) y := by
  filter_upwards [supply_finiteRedirect q hq C P hC hP hpos θ,
    hsupply, ae_all_iff.mpr hPL] with y hy hq hPL
  rw [hy]
  by_cases hmem : ∃ i, y ∈ P i
  · obtain ⟨i, hi⟩ := hmem
    have hsum : (∑ j, θ j * (P j).indicator (fun _ => (1 : ℝ)) y) = θ i := by
      rw [Finset.sum_eq_single i]
      · simp only [indicator_of_mem hi, mul_one]
      · intro j _ hji
        have hj : y ∉ P j := fun hj => Set.disjoint_left.mp (hdis hji) hj hi
        simp only [indicator_of_notMem hj, mul_zero]
      · simp
    rw [supply_retainedFiniteSources_of_mem q P θ hdis y i hi, hq,
      indicator_of_mem (hPL i hi), hsum]
    ring
  · have hout : ∀ i, y ∉ P i := not_exists.mp hmem
    rw [supply_retainedFiniteSources_of_notMem q P θ y hout, hq]
    simp only [indicator_of_notMem (hout _), mul_zero, Finset.sum_const_zero, add_zero]
omit [IsProbabilityMeasure μ] in
theorem support_finiteRedirect {n : ℕ} (q : Ω × Ω → ℝ)
    (C P : Fin n → Set Ω) (θ : Fin n → ℝ) (R : Set (Ω × Ω))
    (hq : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → p ∈ R)
    (hCP : ∀ i, ∀ᵐ p ∂μ.prod μ, p.1 ∈ C i → p.2 ∈ P i → p ∈ R) :
    ∀ᵐ p ∂μ.prod μ, finiteRedirect μ q C P θ p ≠ 0 → p ∈ R := by
  filter_upwards [hq, ae_all_iff.mpr hCP] with p hp hCP hne
  by_contra hout
  have hqzero : q p = 0 := not_ne_iff.mp (fun hq => hout (hp hq))
  have hret : retainedFiniteSources q P θ p = 0 := by
    have hz (i : Fin n) : (Prod.snd ⁻¹' P i).indicator q p = 0 := by
      by_cases hi : p ∈ Prod.snd ⁻¹' P i
      · simp only [indicator_of_mem hi, hqzero]
      · exact indicator_of_notMem hi q
    simp only [retainedFiniteSources, hqzero, hz, mul_zero, Finset.sum_const_zero, sub_zero]
  have hu (i : Fin n) : uniformSubflow μ (C i) (P i) (θ i) p = 0 := by
    by_cases hx : p.1 ∈ C i
    · have hy : p.2 ∉ P i := fun hy => hout (hCP i hx hy)
      simp only [uniformSubflow, indicator_of_notMem hy, mul_zero]
    · simp only [uniformSubflow, indicator_of_notMem hx, mul_zero, zero_mul]
  exact hne (by simp only [finiteRedirect, hret, hu, Finset.sum_const_zero, add_zero])
end Erdos1017.MissingFlow
end
end
-- DiffuseFlowEndpointRemainder
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.MissingFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def retainedSourceFlow (q : Ω × Ω → ℝ) (J : Set Ω) : Ω × Ω → ℝ :=
  (Prod.snd ⁻¹' Jᶜ).indicator q
omit [IsProbabilityMeasure μ] in
theorem integrable_retainedSourceFlow (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (J : Set Ω) (hJ : MeasurableSet J) :
    Integrable (retainedSourceFlow q J) (μ.prod μ) :=
  hq.indicator (hJ.compl.preimage measurable_snd)
omit [IsProbabilityMeasure μ] in
theorem retainedSourceFlow_nonnegative (q : Ω × Ω → ℝ)
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (J : Set Ω) :
    ∀ᵐ p ∂μ.prod μ, 0 ≤ retainedSourceFlow q J p := by
  filter_upwards [hq0] with p hp
  by_cases h : p.2 ∈ J <;> simp [retainedSourceFlow, h, hp]
omit [IsProbabilityMeasure μ] in
theorem receipt_retainedSourceFlow (q : Ω × Ω → ℝ) (J : Set Ω)
    (hJ : MeasurableSet J) (x : Ω) :
    receipt μ (retainedSourceFlow q J) x = ∫ y in Jᶜ, q (x, y) ∂μ := by
  change (∫ y, Jᶜ.indicator (fun y => q (x, y)) y ∂μ) = _
  rw [integral_indicator hJ.compl]
theorem receipt_retainedSourceFlow_le (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (J : Set Ω) (hJ : MeasurableSet J) :
    ∀ᵐ x ∂μ, receipt μ (retainedSourceFlow q J) x ≤ receipt μ q x := by
  filter_upwards [hq.prod_right_ae,
    (integrable_retainedSourceFlow q hq J hJ).prod_right_ae,
    Measure.ae_ae_of_ae_prod hq0] with x hx hr hn
  apply integral_mono_ae hr hx
  filter_upwards [hn] with y hy
  by_cases h : y ∈ J <;> simp [retainedSourceFlow, h, hy]
def diffuseEndpointRemainder (μ : Measure Ω) (q : Ω × Ω → ℝ)
    (C J : Set Ω) (θ : ℝ) : Ω → ℝ :=
  C.indicator (fun x => 1 + (1 - θ) * receipt μ q x + θ * receipt μ (retainedSourceFlow q J) x)
theorem integrable_diffuseEndpointRemainder (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (C J : Set Ω)
    (hC : MeasurableSet C) (hJ : MeasurableSet J) (θ : ℝ) :
    Integrable (diffuseEndpointRemainder μ q C J θ) μ :=
  (((integrable_const 1).add ((integrable_marginals hq).1.const_mul (1 - θ))).add
    ((integrable_marginals (integrable_retainedSourceFlow q hq J hJ)).1.const_mul θ)).indicator hC
theorem diffuseEndpointRemainder_nonnegative (q : Ω × Ω → ℝ)
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (C J : Set Ω)
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂μ, 0 ≤ diffuseEndpointRemainder μ q C J θ x := by
  filter_upwards [(nonnegative_marginals hq0).1,
    (nonnegative_marginals (retainedSourceFlow_nonnegative q hq0 J)).1] with x hx hr
  by_cases hC : x ∈ C
  · rw [diffuseEndpointRemainder, indicator_of_mem hC]
    exact add_nonneg (add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hθ.2) hx))
      (mul_nonneg hθ.1 hr)
  · rw [diffuseEndpointRemainder, indicator_of_notMem hC]
theorem integral_diffuseEndpointRemainder_le (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (C J : Set Ω) (hC : MeasurableSet C) (hJ : MeasurableSet J)
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (∫ x, diffuseEndpointRemainder μ q C J θ x ∂μ) ≤
      μ.real C + ∫ x in C, receipt μ q x ∂μ := by
  have hle : ∀ᵐ x ∂μ, diffuseEndpointRemainder μ q C J θ x ≤
      C.indicator (fun x => 1 + receipt μ q x) x := by
    filter_upwards [receipt_retainedSourceFlow_le q hq hq0 J hJ] with x hx
    by_cases hCx : x ∈ C
    · simp only [diffuseEndpointRemainder, indicator_of_mem hCx]
      nlinarith [mul_nonneg hθ.1 (sub_nonneg.mpr hx)]
    · simp only [diffuseEndpointRemainder, indicator_of_notMem hCx, le_refl]
  have hbound := integral_mono_ae (integrable_diffuseEndpointRemainder q hq C J hC hJ θ)
    (((integrable_const 1).add (integrable_marginals hq).1).indicator hC) hle
  rw [integral_indicator hC] at hbound
  change (∫ x, diffuseEndpointRemainder μ q C J θ x ∂μ) ≤
    (∫ x in C, 1 + receipt μ q x ∂μ) at hbound
  rw [integral_add (integrable_const 1)
    (integrable_marginals hq).1.restrict, setIntegral_const, smul_eq_mul, mul_one] at hbound
  exact hbound
end Erdos1017.MissingFlow
namespace Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem diffuse_endpoint_density_decomposition (hq : S.IsFullForwardFlow q)
    (C J : Set Ω) (hC : MeasurableSet C) (hJ : MeasurableSet J)
    (hpos : 0 < μ.real C) (hCD : C ⊆ S.D) (hCH : C ⊆ S.H)
    (hJL : ∀ᵐ y ∂μ, y ∈ J → y ∈ S.L)
    (hJI : ∀ᵐ y ∂μ, y ∈ J → S.ρ y ∈ S.I)
    (hzero : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ J → shiftedKernel W m p.1 p.2 = 0)
    (θ : ℝ) :
    C.indicator (integrableTiltWeight (MissingFlow.direction μ
      (fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p)) 1) =ᵐ[μ]
      fun x => (θ * μ.real J) * C.indicator (fun _ => 1 / μ.real C) x +
        MissingFlow.diffuseEndpointRemainder μ q C J θ x := by
  have hr := hq.redirect_diffuse C J hC hJ hpos hCD hCH hJL hJI hzero
  filter_upwards [hq.direction_affine hr θ, hq.supply, hr.supply,
    MissingFlow.receipt_redirect_decomposition q hq.integrable C J hJ] with x hd hs hsr hrec
  by_cases hx : x ∈ C
  · have hnL : x ∉ S.L := fun hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 (hCH hx) hL
    change MissingFlow.direction μ
      (fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p) x =
      (1 - θ) * (MissingFlow.receipt μ q x - MissingFlow.supply μ q x) +
        θ * (MissingFlow.receipt μ (MissingFlow.redirect μ q C J) x -
          MissingFlow.supply μ (MissingFlow.redirect μ q C J) x) at hd
    simp only [hs, hsr, indicator_of_notMem hnL, sub_zero] at hd
    simp only [indicator_of_mem hx, integrableTiltWeight, one_mul,
      MissingFlow.diffuseEndpointRemainder]
    rw [hd, hrec, indicator_of_mem hx,
      MissingFlow.receipt_retainedSourceFlow q J hJ x]
    ring
  · simp only [MissingFlow.diffuseEndpointRemainder, indicator_of_notMem hx, mul_zero, add_zero]
set_option maxHeartbeats 1100000 in
theorem diffuse_endpoint_mass_split (hq : S.IsFullForwardFlow q)
    (C J : Set Ω) (hC : MeasurableSet C) (hJ : MeasurableSet J)
    (hpos : 0 < μ.real C) (hCD : C ⊆ S.D) (hCH : C ⊆ S.H)
    (hJL : ∀ᵐ y ∂μ, y ∈ J → y ∈ S.L)
    (hJI : ∀ᵐ y ∂μ, y ∈ J → S.ρ y ∈ S.I)
    (hzero : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ J → shiftedKernel W m p.1 p.2 = 0)
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (missingFlowEndpointLaw μ
      (fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p)).real C =
      θ * μ.real J + ∫ x, MissingFlow.diffuseEndpointRemainder μ q C J θ x ∂μ := by
  have hr := hq.redirect_diffuse C J hC hJ hpos hCD hCH hJL hJI hzero
  have ht := hq.convex hr θ hθ
  let v := MissingFlow.direction μ (fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p)
  have hv := MissingFlow.integrable_direction ht.integrable
  change (weightedMeasure (μ := μ) (integrableTiltWeight v 1)).real C = _
  rw [weightedMeasure_real_set _ (integrableTiltWeight_integrable v hv 1)
    (integrableTiltWeight_nonnegative v
      (MissingFlow.direction_ge_neg_one ht.nonnegative ht.supply_le_one) 1 ⟨by norm_num, le_rfl⟩) C hC,
    ← integral_indicator hC,
    integral_congr_ae (hq.diffuse_endpoint_density_decomposition C J hC hJ hpos hCD hCH hJL hJI hzero θ),
    integral_add (((integrable_const _).indicator hC).const_mul _)
      (MissingFlow.integrable_diffuseEndpointRemainder q hq.integrable C J hC hJ θ),
    integral_const_mul, integral_indicator hC, setIntegral_const, smul_eq_mul,
    mul_one_div, div_self hpos.ne', mul_one]
end Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem kernelPairing_le_bound_mul_integrals (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) :
    kernelPairing (μ := μ) K f g ≤ B * (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  have hle : kernelPairing (μ := μ) K f g ≤
      ∫ p : Ω × Ω, B * (g p.1 * f p.2) ∂μ.prod μ := by
    apply integral_mono_ae (integrable_kernel_bilinear hK hB hf hg)
      ((hg.mul_prod hf).const_mul B)
    filter_upwards [hB, Measure.quasiMeasurePreserving_fst.ae hg0,
      Measure.quasiMeasurePreserving_snd.ae hf0] with p hp hgx hfy
    have hk : K p.1 p.2 ≤ B := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hp)
    calc
      K p.1 p.2 * f p.2 * g p.1 ≤ B * f p.2 * g p.1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hfy) hgx
      _ = B * (g p.1 * f p.2) := by ring
  rw [integral_const_mul, integral_prod_mul] at hle
  nlinarith [hle]
theorem kernelEnergy_add_remainder_le (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (ρ w : Ω → ℝ) (hρ : Integrable ρ μ) (hw : Integrable w μ)
    (hρ0 : ∀ᵐ x ∂μ, 0 ≤ ρ x) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hmean : (∫ x, ρ x ∂μ) = 1) (a : ℝ) (ha : 0 ≤ a) :
    kernelEnergy (μ := μ) K (fun x => a * ρ x + w x) ≤
      a ^ 2 * kernelEnergy (μ := μ) K ρ +
        2 * B * (a + ∫ x, w x ∂μ) * (∫ x, w x ∂μ) := by
  have hcross := kernelPairing_le_bound_mul_integrals K hK hB (fun x => a * ρ x) w
    (hρ.const_mul a) hw (hρ0.mono (fun _ hx => mul_nonneg ha hx)) hw0
  rw [integral_const_mul, hmean, mul_one] at hcross
  have hself := kernelPairing_le_bound_mul_integrals K hK hB w w hw hw hw0 hw0
  change kernelEnergy (μ := μ) K w ≤ B * (∫ x, w x ∂μ) * (∫ x, w x ∂μ) at hself
  have heq : (fun x => a * ρ x + w x) = (fun x => a * ρ x - -1 * w x) :=
    funext (fun _ => by ring)
  rw [heq, kernelEnergy_sub_mul K hK hB hsym _ w (hρ.const_mul a) hw (-1), kernelEnergy_const_mul]
  nlinarith [mul_nonneg hB0 (sq_nonneg (∫ x, w x ∂μ))]
end Erdos1017.KernelOperator
namespace Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem endpoint_internal_kernel_integral (hq : S.IsFullForwardFlow q)
    (K : Ω → Ω → ℝ) (C : Set Ω) (hC : MeasurableSet C) :
    (∫ p : Ω × Ω in C ×ˢ C, K p.1 p.2 ∂(missingFlowEndpointLaw μ q).prod
      (missingFlowEndpointLaw μ q)) =
      KernelOperator.kernelEnergy (μ := μ) K
        (C.indicator (integrableTiltWeight (MissingFlow.direction μ q) 1)) := by
  let w := integrableTiltWeight (MissingFlow.direction μ q) 1
  have hw := integrableTiltWeight_integrable _ (MissingFlow.integrable_direction hq.integrable) 1
  have hw0 := integrableTiltWeight_nonnegative _
    (MissingFlow.direction_ge_neg_one hq.nonnegative hq.supply_le_one) 1 ⟨by norm_num, le_rfl⟩
  rw [← integral_indicator (hC.prod hC)]
  change (∫ p : Ω × Ω, (C ×ˢ C).indicator (fun p => K p.1 p.2) p
    ∂(weightedMeasure (μ := μ) w).prod (weightedMeasure (μ := μ) w)) = _
  rw [integral_weightedMeasure_prod w hw.aestronglyMeasurable.aemeasurable hw0
    (fun x y => (C ×ˢ C).indicator (fun p => K p.1 p.2) (x, y))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  by_cases hx : p.1 ∈ C <;> by_cases hy : p.2 ∈ C <;>
    simp [Set.mem_prod, hx, hy, w]
theorem diffuse_endpoint_energy_remainder_bound (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (C J : Set Ω) (hC : MeasurableSet C) (hJ : MeasurableSet J)
    (hpos : 0 < μ.real C) (hCD : C ⊆ S.D) (hCH : C ⊆ S.H)
    (hJL : ∀ᵐ y ∂μ, y ∈ J → y ∈ S.L)
    (hJI : ∀ᵐ y ∂μ, y ∈ J → S.ρ y ∈ S.I)
    (hzero : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ J → shiftedKernel W m p.1 p.2 = 0)
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) (b : ℝ)
    (hmass : (missingFlowEndpointLaw μ
      (fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p)).real C = b) :
    KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (C.indicator (integrableTiltWeight (MissingFlow.direction μ
          (fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p)) 1)) ≤
      (θ * μ.real J) ^ 2 * KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (C.indicator (fun _ => 1 / μ.real C)) +
      8 * b * (μ.real C + ∫ x in C, MissingFlow.receipt μ q x ∂μ) := by
  let ρ := C.indicator (fun _ => 1 / μ.real C)
  let w := MissingFlow.diffuseEndpointRemainder μ q C J θ
  have hρ : Integrable ρ μ := (integrable_const _).indicator hC
  have hρ0 : ∀ᵐ x ∂μ, 0 ≤ ρ x := Eventually.of_forall
    (fun x => indicator_nonneg (fun _ _ => by positivity) x)
  have hmean : (∫ x, ρ x ∂μ) = 1 := by
    rw [integral_indicator hC, setIntegral_const, smul_eq_mul, mul_one_div, div_self hpos.ne']
  have hw := MissingFlow.integrable_diffuseEndpointRemainder q hq.integrable C J hC hJ θ
  have hw0 := MissingFlow.diffuseEndpointRemainder_nonnegative q hq.nonnegative C J θ hθ
  have hB : ∀ᵐ p ∂μ.prod μ, ‖shiftedKernel W m p.1 p.2‖ ≤ 4 := by
    filter_upwards [hW.moment_mem] with p hp
    change ‖shiftedMoment W m p‖ ≤ 4
    rw [Real.norm_of_nonneg hp.1]
    exact hp.2
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 :=
    (shiftedMoment_symm W m).mono (fun _ hp => hp.symm)
  have hbound := KernelOperator.kernelEnergy_add_remainder_le (shiftedKernel W m)
    (by norm_num : (0 : ℝ) ≤ 4) (shiftedKernel_measurable W m) hB hsym ρ w hρ hw hρ0 hw0
    hmean (θ * μ.real J) (mul_nonneg hθ.1 measureReal_nonneg)
  have hsplit : θ * μ.real J + (∫ x, w x ∂μ) = b :=
    (hq.diffuse_endpoint_mass_split C J hC hJ hpos hCD hCH hJL hJI hzero θ hθ).symm.trans hmass
  rw [hsplit] at hbound
  have hsmall := MissingFlow.integral_diffuseEndpointRemainder_le q hq.integrable hq.nonnegative
    C J hC hJ θ hθ
  have hb : 0 ≤ b := hmass ▸ measureReal_nonneg
  have herror : 2 * 4 * b * (∫ x, w x ∂μ) ≤
      8 * b * (μ.real C + ∫ x in C, MissingFlow.receipt μ q x ∂μ) := by
    nlinarith [mul_nonneg (show 0 ≤ 8 * b by positivity) (sub_nonneg.mpr hsmall)]
  rw [KernelOperator.kernelEnergy_congr_ae (shiftedKernel W m)
    (hq.diffuse_endpoint_density_decomposition C J hC hJ hpos hCD hCH hJL hJI hzero θ)]
  linarith
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem diffuse_endpoint_energy_le_flow_energy_add_error (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (C J : Set Ω) (hC : MeasurableSet C) (hJ : MeasurableSet J)
    (hpos : 0 < μ.real C) (hCD : C ⊆ S.D) (hCH : C ⊆ S.H)
    (hJL : ∀ᵐ y ∂μ, y ∈ J → y ∈ S.L)
    (hJI : ∀ᵐ y ∂μ, y ∈ J → S.ρ y ∈ S.I)
    (hzero : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ J → shiftedKernel W m p.1 p.2 = 0)
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) (b : ℝ)
    (hmass : (missingFlowEndpointLaw μ
      (fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p)).real C = b) :
    KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (C.indicator (integrableTiltWeight (MissingFlow.direction μ
          (fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p)) 1)) ≤
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ
          (fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p)) +
      8 * b * (μ.real C + ∫ x in C, MissingFlow.receipt μ q x ∂μ) := by
  have herror := hq.diffuse_endpoint_energy_remainder_bound hW C J hC hJ hpos hCD hCH
    hJL hJI hzero θ hθ b hmass
  have hcredit := hq.diffuse_interpolation_energy_credit hW hd hgap C J hC hJ hpos hCD hCH
    hJL hJI hzero θ hθ
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
end
end
-- FullForwardFiniteRerouting
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical Function
namespace Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem finiteRedirect (hq : S.IsFullForwardFlow q) {n : ℕ}
    (C P : Fin n → Set Ω) (hC : ∀ i, MeasurableSet (C i))
    (hP : ∀ i, MeasurableSet (P i)) (hpos : ∀ i, 0 < μ.real (C i))
    (hdis : Pairwise (Disjoint on P)) (θ : Fin n → ℝ)
    (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1)
    (hPL : ∀ i, ∀ᵐ y ∂μ, y ∈ P i → y ∈ S.L)
    (hrect : ∀ i, ∀ᵐ p ∂μ.prod μ, p.1 ∈ C i → p.2 ∈ P i →
      p ∈ actualZeroRelation W m S.ρ ∧ p.1 ∈ S.H ∧ p.2 ∈ S.L) :
    S.IsFullForwardFlow (MissingFlow.finiteRedirect μ q C P θ) :=
  ⟨MissingFlow.integrable_finiteRedirect q hq.integrable C P hC hP θ,
    MissingFlow.finiteRedirect_nonnegative q hq.nonnegative C P θ hdis hθ,
    MissingFlow.supply_finiteRedirect_eq_indicator q hq.integrable C P hC hP hpos θ
      hdis S.L hPL hq.supply,
    MissingFlow.support_finiteRedirect (μ := μ) q C P θ {p | p ∈ actualZeroRelation W m S.ρ ∧ p.1 ∈ S.H ∧ p.2 ∈ S.L} hq.support hrect⟩
theorem finiteRedirect_avoids (_hq : S.IsFullForwardFlow q) {n : ℕ}
    (C P : Fin n → Set Ω) (θ : Fin n → ℝ) (i : S.I)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i)
    (hC : ∀ j, Disjoint (C j) {x | S.ρ x = i}) :
    ∀ᵐ p ∂μ.prod μ, MissingFlow.finiteRedirect μ q C P θ p ≠ 0 → S.ρ p.1 ≠ i := by
  apply MissingFlow.support_finiteRedirect q C P θ {p | S.ρ p.1 ≠ i} havoid
  intro j
  exact Eventually.of_forall (fun p hx _ heq => Set.disjoint_left.mp (hC j) hx heq)
end Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
end
end
-- FiniteReceiverSquareReserve
section
noncomputable section
open scoped BigOperators Classical
namespace Erdos1017.FiniteReceiverReserve
theorem square_ge_base_add_source_squares {n : ℕ} (a b : ℝ) (s : Fin n → ℝ)
    (ha : 0 ≤ a) (hs : ∀ i, 0 ≤ s i) (hb : a + ∑ i, s i ≤ b) :
    a ^ 2 + ∑ i, (s i) ^ 2 ≤ b ^ 2 := by
  have hsum : 0 ≤ ∑ i, s i := Finset.sum_nonneg (fun i _ => hs i)
  have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun i _ => hs i)
  nlinarith [mul_nonneg ha hsum]
theorem hasSum_grouped_source_squares {ι : Type*} {n : ℕ} (κ : Fin n → ι) (s : Fin n → ℝ) :
    HasSum (fun k => ∑ i, if k = κ i then (s i) ^ 2 else 0) (∑ i, (s i) ^ 2) := by
  exact hasSum_sum (fun i _ => hasSum_ite_eq (κ i) ((s i) ^ 2))
theorem tsum_square_ge_base_add_sources {ι : Type*} {n : ℕ}
    (a b : ι → ℝ) (κ : Fin n → ι) (s : Fin n → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hs : ∀ i, 0 ≤ s i)
    (haSum : Summable (fun k => (a k) ^ 2)) (hbSum : Summable (fun k => (b k) ^ 2))
    (hb : ∀ k, a k + (∑ i, if k = κ i then s i else 0) ≤ b k) :
    (∑' k, (a k) ^ 2) + (∑ i, (s i) ^ 2) ≤ ∑' k, (b k) ^ 2 := by
  have hgroup := hasSum_grouped_source_squares κ s
  have hle (k : ι) : (a k) ^ 2 + (∑ i, if k = κ i then (s i) ^ 2 else 0) ≤ (b k) ^ 2 := by
    have h := square_ge_base_add_source_squares (a k) (b k)
      (fun i => if k = κ i then s i else 0) (ha k)
      (fun i => by split_ifs; exact hs i; exact le_rfl) (hb k)
    simpa only [ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h
  exact hasSum_le hle (haSum.hasSum.add hgroup) hbSum.hasSum
theorem hasSum_grouped_optional_source_squares {ι : Type*} {n : ℕ}
    (κ : Fin n → Option ι) (s : Fin n → ℝ) :
    HasSum (fun k => ∑ i, if κ i = some k then (s i) ^ 2 else 0)
      (∑ i, if κ i = none then 0 else (s i) ^ 2) := by
  apply hasSum_sum
  intro i _
  cases hi : κ i with
  | none => simp only [reduceCtorEq, ↓reduceIte]; exact hasSum_zero
  | some k =>
      simpa only [Option.some.injEq, reduceCtorEq, ↓reduceIte, eq_comm] using
        (hasSum_ite_eq k ((s i) ^ 2))
theorem tsum_square_ge_base_add_optional_sources {ι : Type*} {n : ℕ}
    (a b : ι → ℝ) (κ : Fin n → Option ι) (s : Fin n → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hs : ∀ i, 0 ≤ s i)
    (haSum : Summable (fun k => (a k) ^ 2)) (hbSum : Summable (fun k => (b k) ^ 2))
    (hb : ∀ k, a k + (∑ i, if κ i = some k then s i else 0) ≤ b k) :
    (∑' k, (a k) ^ 2) + (∑ i, if κ i = none then 0 else (s i) ^ 2) ≤
      ∑' k, (b k) ^ 2 := by
  have hgroup := hasSum_grouped_optional_source_squares κ s
  have hle (k : ι) : (a k) ^ 2 + (∑ i, if κ i = some k then (s i) ^ 2 else 0) ≤
      (b k) ^ 2 := by
    have h := square_ge_base_add_source_squares (a k) (b k)
      (fun i => if κ i = some k then s i else 0) (ha k)
      (fun i => by split_ifs; exact hs i; exact le_rfl) (hb k)
    simpa only [ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h
  exact hasSum_le hle (haSum.hasSum.add hgroup) hbSum.hasSum
end Erdos1017.FiniteReceiverReserve
end
end
-- FiniteNeighborPatterns
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.FiniteNeighborPatterns
variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] {μ : Measure Ω}
theorem exists_positive_finite_pattern (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hsum : Summable a) (P : ι → Set Ω) (hP : ∀ i, MeasurableSet (P i))
    (E : Set Ω) (hE : MeasurableSet E) (hEpos : 0 < μ E) (b : ℝ)
    (hbad : ∀ᵐ x ∂μ, x ∈ E → b < ∑' i, if x ∈ P i then a i else 0) :
    ∃ (J : Finset ι) (C : Set Ω), MeasurableSet C ∧ 0 < μ C ∧ C ⊆ E ∧
      (∀ i ∈ J, C ⊆ P i) ∧ b < ∑ i ∈ J, a i := by
  let C (J : Finset ι) : Set Ω :=
    if b < ∑ i ∈ J, a i then E ∩ ⋂ i ∈ J, P i else ∅
  have hC (J : Finset ι) : MeasurableSet (C J) := by
    unfold C
    split_ifs
    · exact hE.inter (MeasurableSet.biInter J.finite_toSet.countable (fun i _ => hP i))
    · exact MeasurableSet.empty
  have hcover : ∀ᵐ x ∂μ, x ∈ E → x ∈ ⋃ J : Finset ι, C J := by
    filter_upwards [hbad] with x hx hxE
    have hs : Summable (fun i => if x ∈ P i then a i else 0) :=
      Summable.of_nonneg_of_le (fun i => by split_ifs; exact ha i; exact le_rfl)
        (fun i => by split_ifs <;> simp_all) hsum
    obtain ⟨F, hF⟩ : ∃ F : Finset ι, b < ∑ i ∈ F, if x ∈ P i then a i else 0 := by
      by_contra hn
      push Not at hn
      exact (not_le_of_gt (hx hxE)) (hasSum_le_of_sum_le hs.hasSum hn)
    let J := F.filter (fun i => x ∈ P i)
    have hsumJ : (∑ i ∈ J, a i) = ∑ i ∈ F, if x ∈ P i then a i else 0 := by
      exact Finset.sum_filter _ _
    have hb : b < ∑ i ∈ J, a i := by rw [hsumJ]; exact hF
    apply mem_iUnion.mpr
    refine ⟨J, ?_⟩
    simp only [C, hb, ↓reduceIte]
    exact ⟨hxE, mem_iInter.mpr (fun i => mem_iInter.mpr
      (fun hi => (Finset.mem_filter.mp hi).2))⟩
  have hmass : μ E = μ (⋃ J : Finset ι, C J) := by
    apply measure_congr
    filter_upwards [hcover] with x hx

    refine ⟨hx, ?_⟩
    intro hxC
    obtain ⟨J, hJ⟩ := mem_iUnion.mp hxC
    unfold C at hJ
    split_ifs at hJ
    · exact hJ.1
    · exact False.elim (notMem_empty x hJ)
  obtain ⟨J, hJ⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (show μ (⋃ J : Finset ι, C J) ≠ 0 by rw [← hmass]; exact hEpos.ne')
  have hb : b < ∑ i ∈ J, a i := by
    by_contra hn
    have hz : C J = ∅ := ite_eq_right hn
    rw [hz, measure_empty] at hJ
    exact (lt_irrefl _ hJ).elim
  refine ⟨J, C J, hC J, hJ, ?_, ?_, hb⟩
  · simp only [C, hb, ↓reduceIte]
    exact inter_subset_left
  · intro i hi x hx
    simp only [C, hb, ↓reduceIte] at hx
    exact mem_iInter.mp (mem_iInter.mp hx.2 i) hi
end Erdos1017.FiniteNeighborPatterns
end
end
-- SelectedDiffuseIncidence
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical Function
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
def originalAtomMass (S : SelectedHighLowStructure W m) (r : S.I) : ℝ :=
  μ.real {x | S.ρ x = r.val}
def atomMissingIncidence (S : SelectedHighLowStructure W m) (r : S.I) : Set Ω :=
  {x | r.val x ≤ 0}
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem originalAtomMass_summable (S : SelectedHighLowStructure W m) :
    (∀ r, 0 ≤ S.originalAtomMass r) ∧ Summable S.originalAtomMass := by
  let : Countable S.I := S.hI.to_subtype
  refine ⟨fun _ => ENNReal.toReal_nonneg, ?_⟩
  change Summable (fun r : S.I => (μ {x | S.ρ x = r.val}).toReal)
  apply ENNReal.summable_toReal
  rw [← measure_iUnion (f := fun r : S.I => {x | S.ρ x = r.val}) (fun r u hne => Set.disjoint_left.mpr (fun x hx hy =>
    hne (Subtype.ext (hx.symm.trans hy)))) (fun r => (S.hfibers r.val r.property).1)]
  exact measure_ne_top _ _
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem row_ne_atom_of_mem_diffuse (S : SelectedHighLowStructure W m)
    (x : Ω) (hx : x ∈ S.D) (r : S.I) : S.ρ x ≠ r.val := by
  rw [S.hDeq] at hx
  intro he
  exact hx (mem_iUnion.mpr ⟨r.val, mem_iUnion.mpr ⟨r.property, he⟩⟩)
theorem ae_diffuse_atom_section (S : SelectedHighLowStructure W m)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p) :
    ∀ᵐ x ∂μ, x ∈ S.D → ∀ r : S.I, ∀ᵐ y ∂μ,
      S.ρ y = r.val → ((y, x) ∈ actualZeroRelation W m S.ρ ↔
        x ∈ S.atomMissingIncidence r) := by
  let : Countable S.I := S.hI.to_subtype
  have hall : ∀ᵐ p ∂μ.prod μ, ∀ r : S.I,
      S.ρ p.1 = r.val → shiftedKernel W m p.1 p.2 = r.val p.2 := by
    rw [ae_all_iff]
    intro r
    exact S.ae_kernel_eq_fiber_row r.val r.property
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (hall.and hnonneg)
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with x hx hxD r
  filter_upwards [hx] with y hy hyr
  have he : shiftedKernel W m y x = r.val x := hy.1 r hyr
  have hn : 0 ≤ shiftedKernel W m y x := hy.2
  constructor
  · intro hz
    change r.val x ≤ 0
    rw [← he, hz.1]
  · intro hinc
    refine ⟨le_antisymm (he.trans_le hinc) hn, ?_⟩
    exact fun heq => S.row_ne_atom_of_mem_diffuse x hxD r (heq.symm.trans hyr)
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem ae_diffuse_missing_covered_by_atoms (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, x ∈ S.D → ∀ᵐ y ∂μ,
      (y, x) ∈ actualZeroRelation W m S.ρ → ∃ r : S.I, S.ρ y = r.val := by
  have hno : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.D → p.2 ∈ S.D →
      p ∉ actualZeroRelation W m S.ρ := by
    filter_upwards [S.hDcomplete, (hW.strict_gap_structure hd hgap).strict_support]
      with p hc hs hx hy hz
    have hA := hc hx hy
    have hz' : shiftedMoment W m p = 0 := hz.1
    rw [hz'] at hs
    simp only [lt_self_iff_false, ↓reduceIte] at hs
    linarith
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hno
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with x hx hxD
  filter_upwards [hx] with y hy hZ
  have hyD : y ∉ S.D := fun hyD => hy hyD hxD hZ
  have hyU : y ∈ ⋃ r ∈ S.I, {x | S.ρ x = r} := by
    simpa only [S.hDeq, mem_compl_iff, not_not] using hyD
  obtain ⟨r, hr⟩ := mem_iUnion.mp hyU
  obtain ⟨hrI, hyr⟩ := mem_iUnion.mp hr
  exact ⟨⟨r, hrI⟩, hyr⟩
theorem ae_diffuse_outsideSectionMass_hasSum (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, x ∈ S.D → HasSum
      (fun r : S.I => if x ∈ S.atomMissingIncidence r then S.originalAtomMass r else 0)
      (S.outsideSectionMass x) := by
  let : Countable S.I := S.hI.to_subtype
  let A (r : S.I) := {y | S.ρ y = r.val}
  let U := ⋃ r : S.I, A r
  have hA (r : S.I) : MeasurableSet (A r) := (S.hfibers r.val r.property).1
  have hdis : Pairwise (Disjoint on A) := by
    intro r u hne
    exact Set.disjoint_left.mpr (fun y hy hz => hne (Subtype.ext (hy.symm.trans hz)))
  have hU : MeasurableSet U := MeasurableSet.iUnion hA
  have hZ := measurableSet_actualZeroRelation W m S.ρ S.hρ
  filter_upwards [S.ae_diffuse_atom_section (hW.moment_mem.mono (fun _ hp => hp.1)),
    S.ae_diffuse_missing_covered_by_atoms hW hd hgap] with x hx hcover hxD
  let V := {y | (y, x) ∈ actualZeroRelation W m S.ρ}
  have hV : MeasurableSet V := measurable_prodMk_right hZ
  let f := V.indicator (fun _ => (1 : ℝ))
  have hf : Integrable f μ := (integrable_const _).indicator hV
  have hsum := hasSum_integral_iUnion hA hdis hf.restrict
  have hterm (r : S.I) : (∫ y in A r, f y ∂μ) =
      if x ∈ S.atomMissingIncidence r then S.originalAtomMass r else 0 := by
    have heq : f =ᵐ[μ.restrict (A r)]
        fun _ => if x ∈ S.atomMissingIncidence r then 1 else 0 := by
      apply (ae_restrict_iff' (hA r)).mpr
      filter_upwards [hx hxD r] with y hy hyr
      have hiff := hy hyr
      by_cases hi : x ∈ S.atomMissingIncidence r
      · have hyV : y ∈ V := hiff.mpr hi
        simp only [f, indicator_of_mem hyV, hi, ↓reduceIte]
      · have hyV : y ∉ V := fun h => hi (hiff.mp h)
        simp only [f, indicator_of_notMem hyV, hi, ↓reduceIte]
    rw [integral_congr_ae heq]
    by_cases hi : x ∈ S.atomMissingIncidence r
    · simp only [hi, ↓reduceIte, setIntegral_const, smul_eq_mul, mul_one, originalAtomMass, A]
    · simp only [hi, ↓reduceIte, integral_zero]
  have htotal : (∫ y in U, f y ∂μ) = S.outsideSectionMass x := by
    have heq : U.indicator f =ᵐ[μ] f := by
      filter_upwards [hcover hxD] with y hy
      by_cases hz : y ∈ V
      · have hu : y ∈ U := mem_iUnion.mpr (hy hz)
        exact indicator_of_mem hu _
      · simp only [f, indicator_of_notMem hz, indicator_apply, ite_self]
    rw [← integral_indicator hU, integral_congr_ae heq]
    rw [show f = V.indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator hV, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [htotal] at hsum
  exact hsum.congr_fun (fun r => (hterm r).symm)
theorem ae_diffuse_outsideSectionMass_eq_tsum (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, x ∈ S.D → S.outsideSectionMass x =
      ∑' r : S.I, if x ∈ S.atomMissingIncidence r then S.originalAtomMass r else 0 := by
  filter_upwards [S.ae_diffuse_outsideSectionMass_hasSum hW hd hgap] with x hx hxD
  exact (hx hxD).tsum_eq.symm
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem ae_diffuse_high_incident_atoms_low (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    ∀ᵐ x ∂μ, x ∈ S.D → x ∈ S.H → ∀ r : S.I,
      x ∈ S.atomMissingIncidence r →
        ∀ᵐ y ∂μ.restrict {y | S.ρ y = r.val}, y ∈ S.L := by
  have hrel := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    S.hrelation
  filter_upwards [S.ae_diffuse_atom_section (hW.moment_mem.mono (fun _ hp => hp.1)),
    Measure.ae_ae_of_ae_prod hrel] with x hx hcross hxD hxH r hinc
  apply (ae_restrict_iff' (S.hfibers r.val r.property).1).mpr
  filter_upwards [hx hxD r, hcross] with y hy hc hyr
  have hZ : (y, x) ∈ actualZeroRelation W m S.ρ := (hy hyr).mpr hinc
  rcases hc hZ with h | h
  · exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hxH h.2.1)
  · exact h.2.1
theorem exists_finite_low_atoms_common_diffuse_high_set
    (S : SelectedHighLowStructure W m) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (b : ℝ)
    (hpositive : 0 < μ (S.D ∩ S.H ∩ {x | b < S.outsideSectionMass x})) :
    ∃ (J : Finset S.I) (C₀ : Set Ω), MeasurableSet C₀ ∧ 0 < μ C₀ ∧
      C₀ ⊆ S.D ∩ S.H ∩ {x | b < S.outsideSectionMass x} ∧
      b < ∑ r ∈ J, S.originalAtomMass r ∧
      (∀ r ∈ J, ∀ᵐ y ∂μ.restrict {y | S.ρ y = r.val}, y ∈ S.L) ∧
      ∀ r ∈ J, ∀ᵐ p ∂(μ.restrict {y | S.ρ y = r.val}).prod (μ.restrict C₀),
        shiftedKernel W m p.1 p.2 = 0 ∧ adjacencyKernel W p.1 p.2 = 0 := by
  let : Countable S.I := S.hI.to_subtype
  let E := S.D ∩ S.H ∩ {x | b < S.outsideSectionMass x}
  have hE : MeasurableSet E := (S.hD.inter S.hpartition.1).inter
    (measurableSet_lt measurable_const S.measurable_outsideSectionMass)
  have hP (r : S.I) : MeasurableSet (S.atomMissingIncidence r) :=
    measurableSet_le (Lp.stronglyMeasurable r.val).measurable measurable_const
  have hbad : ∀ᵐ x ∂μ, x ∈ E →
      b < ∑' r : S.I, if x ∈ S.atomMissingIncidence r then S.originalAtomMass r else 0 := by
    filter_upwards [S.ae_diffuse_outsideSectionMass_hasSum hW hd hgap] with x hx hxE
    rw [(hx hxE.1.1).tsum_eq]
    exact hxE.2
  obtain ⟨J, C₀, hC₀, hC₀pos, hCE, hCP, hmass⟩ :=
    FiniteNeighborPatterns.exists_positive_finite_pattern S.originalAtomMass
      S.originalAtomMass_summable.1 S.originalAtomMass_summable.2
      S.atomMissingIncidence hP E hE hpositive b hbad
  have hlow : ∀ r ∈ J, ∀ᵐ y ∂μ.restrict {y | S.ρ y = r.val}, y ∈ S.L := by
    obtain ⟨x, hxC, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hC₀pos.ne'
      (ae_restrict_of_ae (S.ae_diffuse_high_incident_atoms_low hW))
    intro r hr
    exact hx (hCE hxC).1.1 (hCE hxC).1.2 r (hCP r hr hxC)
  refine ⟨J, C₀, hC₀, hC₀pos, hCE, hmass, hlow, ?_⟩
  intro r hr
  have hBr := (S.hfibers r.val r.property).1
  have hle : (μ.restrict {y | S.ρ y = r.val}).prod (μ.restrict C₀) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  filter_upwards [ae_mono hle (S.ae_kernel_eq_fiber_row r.val r.property),
    ae_mono hle hW.moment_mem,
    ae_mono hle (hW.strict_gap_structure hd hgap).strict_support,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hBr),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hC₀)] with p he hn hs hx hy
  have hz : shiftedKernel W m p.1 p.2 = 0 :=
    le_antisymm ((he hx).trans_le (hCP r hr hy)) hn.1
  refine ⟨hz, ?_⟩
  have hz' : shiftedMoment W m p = 0 := hz
  change W.moment CappedColor.adjacency p = 0
  simpa only [hz', lt_self_iff_false, ↓reduceIte] using hs
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedDiffuseRerouting
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem exists_measurable_diffuse_incidence_regions (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (b : ℝ)
    (hpositive : 0 < μ (S.D ∩ S.H ∩ {x | b < S.outsideSectionMass x})) :
    ∃ (C₀ J : Set Ω), MeasurableSet C₀ ∧ 0 < μ C₀ ∧ C₀ ⊆ S.D ∧ C₀ ⊆ S.H ∧
      MeasurableSet J ∧ b < μ.real J ∧
      (∀ᵐ y ∂μ, y ∈ J → y ∈ S.L) ∧
      (∀ᵐ y ∂μ, y ∈ J → S.ρ y ∈ S.I) ∧
      (∀ᵐ p ∂μ.prod μ, p.1 ∈ C₀ → p.2 ∈ J → shiftedKernel W m p.1 p.2 = 0) := by
  let : Countable S.I := S.hI.to_subtype
  obtain ⟨F, C₀, hC₀, hpos, hsubset, hmass, hlow, hrect⟩ :=
    S.exists_finite_low_atoms_common_diffuse_high_set hW hd hgap b hpositive
  let J := ⋃ r ∈ F, {x | S.ρ x = r.val}
  have hJ : MeasurableSet J := MeasurableSet.iUnion (fun r =>
    MeasurableSet.iUnion (fun _ => (S.hfibers r r.property).1))
  have hJmass : μ.real J = ∑ r ∈ F, S.originalAtomMass r := by
    apply measureReal_biUnion_finset
    · intro r _ u _ hne
      exact Set.disjoint_left.mpr (fun x hx hy => hne (Subtype.ext (hx.symm.trans hy)))
    · intro r _
      exact (S.hfibers r r.property).1
    · intro r _
      exact measure_ne_top _ _
  have hlowAll : ∀ᵐ y ∂μ, ∀ r : S.I, r ∈ F → S.ρ y = r → y ∈ S.L := by
    apply ae_all_iff.mpr
    intro r
    by_cases hr : r ∈ F
    · exact ((ae_restrict_iff' (S.hfibers r r.property).1).mp (hlow r hr)).mono
        (fun _ hy _ => hy)
    · exact Eventually.of_forall (fun _ h => False.elim (hr h))
  have hrectangle : ∀ᵐ p ∂μ.prod μ, ∀ r : S.I, r ∈ F →
      S.ρ p.1 = r → p.2 ∈ C₀ → shiftedKernel W m p.1 p.2 = 0 := by
    apply ae_all_iff.mpr
    intro r
    by_cases hr : r ∈ F
    · have hh := (hrect r hr).mono (fun _ hp => hp.1)
      rw [Measure.prod_restrict] at hh
      have hg := (ae_restrict_iff' ((S.hfibers r r.property).1.prod hC₀)).mp hh
      exact hg.mono (fun _ hp _ hx hy => hp ⟨hx, hy⟩)
    · exact Eventually.of_forall (fun _ h => False.elim (hr h))
  refine ⟨C₀, J, hC₀, hpos, (fun _ hx => (hsubset hx).1.1),
    (fun _ hx => (hsubset hx).1.2), hJ, ?_, ?_, ?_, ?_⟩
  · rw [hJmass]
    exact hmass
  · filter_upwards [hlowAll] with y hy hJy
    obtain ⟨r, hrow⟩ := mem_iUnion.mp hJy
    obtain ⟨hr, hrow⟩ := mem_iUnion.mp hrow
    exact hy r hr hrow
  · apply Eventually.of_forall
    intro y hJy
    obtain ⟨r, hrow⟩ := mem_iUnion.mp hJy
    obtain ⟨hr, hrow⟩ := mem_iUnion.mp hrow
    exact hrow ▸ r.property
  · have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hrectangle
    filter_upwards [hswap, shiftedMoment_symm W m] with p hp hs hx hy
    obtain ⟨r, hrow⟩ := mem_iUnion.mp hy
    obtain ⟨hr, hrow⟩ := mem_iUnion.mp hrow
    exact hs.symm.trans (hp r hr hrow hx)
theorem IsFullForwardFlow.exists_selected_small_diffuse_rerouting
    {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ} (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (b ε : ℝ) (hb : 0 < b) (hε : 0 < ε)
    (hpositive : 0 < μ (S.D ∩ S.H ∩ {x | b < S.outsideSectionMass x})) :
    ∃ (C J : Set Ω) (θ : ℝ), MeasurableSet C ∧ MeasurableSet J ∧ 0 < μ.real C ∧
      C ⊆ S.D ∧ C ⊆ S.H ∧
      (∀ᵐ y ∂μ, y ∈ J → y ∈ S.L) ∧
      (∀ᵐ y ∂μ, y ∈ J → S.ρ y ∈ S.I) ∧
      (∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ J → shiftedKernel W m p.1 p.2 = 0) ∧
      μ.real C + (∫ x in C, MissingFlow.receipt μ q x ∂μ) < ε ∧
      θ ∈ Ioo (0 : ℝ) 1 ∧
      S.IsFullForwardFlow (fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p) ∧
      (missingFlowEndpointLaw μ
        (fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p)).real C = b ∧
      ∀ i : S.I, (∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i) →
        ∀ᵐ p ∂μ.prod μ,
          (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p ≠ 0 → S.ρ p.1 ≠ i := by
  obtain ⟨C₀, J, hC₀, hpos, hCD, hCH, hJ, hJmass, hJL, hJI, hzero⟩ :=
    S.exists_measurable_diffuse_incidence_regions hW hd hgap b hpositive
  obtain ⟨C, hCC, hC, hCp, hsmall, θ, hθ, ht, hmass, havoid⟩ :=
    hq.exists_small_diffuse_redirect_interpolation C₀ J hC₀ hJ hpos hCD hCH hJL hJI hzero
      b ε hb hε hJmass
  exact ⟨C, J, θ, hC, hJ, hCp, hCC.trans hCD, hCC.trans hCH, hJL, hJI,
    hzero.mono (fun _ hp hx hy => hp (hCC hx) hy), hsmall, hθ, ht, hmass, havoid⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CappedBinaryRepresentative
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.BinaryRepresentative
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
omit [IsProbabilityMeasure ν] in
theorem averaged_binary_data (W : Model Ω ν) (G : Ω × Ω → Bool)
    (hA : ∀ᵐ p ∂ν.prod ν, W.moment CappedColor.adjacency p = if G p = true then 1 else 0) :
    (∀ᵐ p ∂ν.prod ν, (averaged W).moment CappedColor.adjacency p =
      if 0 < shiftedMoment (averaged W) (-4) p then 1 else 0) ∧
    (∀ᵐ p ∂ν.prod ν, ∀ᵐ c ∂(averaged W).kernel p,
      shiftedColor (-4) c = shiftedMoment (averaged W) (-4) p) := by
  have hbinary : ∀ᵐ p ∂ν.prod ν,
      (averaged W).moment CappedColor.adjacency p =
        (if 0 < shiftedMoment (averaged W) (-4) p then 1 else 0) ∧
      (1 - (averaged W).moment CappedColor.adjacency p) *
        shiftedMoment (averaged W) (-4) p = 0 := by
    filter_upwards [hA] with p hp
    have ha := (adjacency_moment_averaged W p).trans hp
    have hlo := neg_three_adjacency_moment_le_charge (averaged W) p
    have hhi := charge_moment_le_adjacency (averaged W) p
    by_cases hg : G p = true
    · rw [ite_eq_left hg] at ha
      have hpos : 0 < shiftedMoment (averaged W) (-4) p := by
        rw [shiftedMoment_eq, ha]
        rw [ha] at hlo
        linarith
      simp only [ha, hpos, ↓reduceIte, sub_self, zero_mul, and_self]
    · rw [ite_eq_right hg] at ha
      have hy : (averaged W).moment CappedColor.charge p = 0 := by
        rw [ha] at hlo hhi
        linarith
      have hz : shiftedMoment (averaged W) (-4) p = 0 := by
        rw [shiftedMoment_eq, ha, hy]
        ring
      simp only [ha, hz, lt_self_iff_false, ↓reduceIte, mul_zero, and_self]
  refine ⟨hbinary.mono (fun _ hp => hp.1), ?_⟩
  apply shiftedColor_deterministic_of_complementary (averaged W) (-4)
    (hbinary.mono (fun _ hp => hp.2))
  intro p
  rw [conditionalCharge_averaged]
  exact averaged_deterministic W p
def charge (W : Model Ω ν) (G : Ω × Ω → Bool) (p : Ω × Ω) : ℝ :=
  if G p = true then PhysicalRepresentative.charge (averaged W) (-4) p.1 p.2 else 0
omit [IsProbabilityMeasure ν] in
theorem measurable_charge (W : Model Ω ν) (G : Ω × Ω → Bool) (hG : Measurable G) :
    Measurable (charge W G) :=
  Measurable.ite (hG (measurableSet_singleton true))
    (PhysicalRepresentative.measurable_charge (averaged W) (-4)) measurable_const
omit [IsProbabilityMeasure ν] in
theorem charge_symm (W : Model Ω ν) (G : Ω × Ω → Bool)
    (hsym : ∀ x y, G (x, y) = G (y, x)) (x y : Ω) : charge W G (x, y) = charge W G (y, x) := by
  simp only [charge, hsym x y, PhysicalRepresentative.charge_symm (averaged W) (-4) x y]
omit [IsProbabilityMeasure ν] in
theorem charge_mem_Icc (W : Model Ω ν) (G : Ω × Ω → Bool) (p : Ω × Ω) :
    charge W G p ∈ Icc (-3 : ℝ) 1 := by
  unfold charge
  split_ifs
  · exact PhysicalRepresentative.charge_mem_Icc (averaged W) (-4) p.1 p.2
  · constructor <;> norm_num
omit [IsProbabilityMeasure ν] in
theorem charge_zero (W : Model Ω ν) (G : Ω × Ω → Bool) (p : Ω × Ω) (hp : G p = false) :
    charge W G p = 0 := by simp only [charge, hp, Bool.false_eq_true, ↓reduceIte]
omit [IsProbabilityMeasure ν] in
theorem charge_ae_eq (W : Model Ω ν) (G : Ω × Ω → Bool)
    (hA : ∀ᵐ p ∂ν.prod ν, W.moment CappedColor.adjacency p = if G p = true then 1 else 0) :
    ∀ᵐ p ∂ν.prod ν, charge W G p = chargeKernel W p.1 p.2 := by
  have hstrict := (averaged_binary_data W G hA).1
  filter_upwards [hA, PhysicalRepresentative.charge_ae_eq (averaged W) (-4) hstrict] with p hp hy
  have heq : chargeKernel (averaged W) p.1 p.2 = W.moment CappedColor.charge p :=
    charge_moment_averaged W p
  rw [heq] at hy
  by_cases hg : G p = true
  · exact (ite_eq_left hg).trans hy
  · rw [ite_eq_right hg] at hp
    have hlo := neg_three_adjacency_moment_le_charge W p
    have hhi := charge_moment_le_adjacency W p
    have hz : chargeKernel W p.1 p.2 = 0 := by
      change W.moment CappedColor.charge p = 0
      rw [hp] at hlo hhi
      linarith
    rw [charge, ite_eq_right hg, hz]
theorem full_feasible (W : Model Ω ν) (hW : FullFeasible W)
    (G : Ω × Ω → Bool)
    (hA : ∀ᵐ p ∂ν.prod ν, W.moment CappedColor.adjacency p = if G p = true then 1 else 0) :
    ∀ n, FiniteArity.FeasibleOrder ν (fun x y => G (x, y))
      (fun x y => charge W G (x, y)) n := by
  have hdata := averaged_binary_data W G hA
  have hV : FullFeasible (averaged W) := fun r => feasible_averaged W (hW r)
  have hpair : ∀ᵐ p ∂ν.prod ν,
      PhysicalRepresentative.adjacency (averaged W) (-4) p.1 p.2 = G p ∧
      charge W G p = PhysicalRepresentative.charge (averaged W) (-4) p.1 p.2 := by
    filter_upwards [hA, PhysicalRepresentative.adjacency_moment_ae_eq (averaged W) (-4) hdata.1]
      with p hp hrep
    rw [adjacency_moment_averaged W p, hp] at hrep
    have hg : PhysicalRepresentative.adjacency (averaged W) (-4) p.1 p.2 = G p := by
      cases h₁ : G p <;>
        cases h₂ : PhysicalRepresentative.adjacency (averaged W) (-4) p.1 p.2 <;>
        simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at hrep ⊢ <;> norm_num at hrep
    refine ⟨hg, ?_⟩
    by_cases h : G p = true
    · exact ite_eq_left h
    · have hf : G p = false := Bool.eq_false_iff.mpr h
      rw [charge, ite_eq_right h,
        PhysicalRepresentative.charge_zero_of_nonedge (averaged W) (-4) p.1 p.2 (hg.trans hf)]
  intro n
  have hpairs := FiniteArity.ae_all_pairs ν n _ hpair
  filter_upwards [PhysicalRepresentative.full_feasible (averaged W) hV (-4) hdata.1 hdata.2 n,
    hpairs] with v hv hp hc
  have hc' : FiniteArity.TupleClique (PhysicalRepresentative.adjacency (averaged W) (-4)) v := by
    intro i j hij
    rw [(hp i j hij).1]
    exact hc i j hij
  have heq : FiniteArity.tupleCharge (fun x y => charge W G (x, y)) v =
      FiniteArity.tupleCharge (PhysicalRepresentative.charge (averaged W) (-4)) v := by
    unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
    · simp only [hij, ↓reduceIte, (hp i j hij).2]
  rw [heq]
  exact hv hc'
theorem exists_scalar_representative (W : Model Ω ν) (hW : FullFeasible W)
    (G : Ω × Ω → Bool) (hG : Measurable G) (hsym : ∀ x y, G (x, y) = G (y, x))
    (hA : ∀ᵐ p ∂ν.prod ν, W.moment CappedColor.adjacency p = if G p = true then 1 else 0) :
    ∃ Y : Ω × Ω → ℝ, Measurable Y ∧ (∀ x y, Y (x, y) = Y (y, x)) ∧
      (∀ p, Y p ∈ Icc (-3 : ℝ) 1) ∧ (∀ p, G p = false → Y p = 0) ∧
      (∀ᵐ p ∂ν.prod ν, Y p = chargeKernel W p.1 p.2) ∧
      ∀ n, FiniteArity.FeasibleOrder ν (fun x y => G (x, y)) (fun x y => Y (x, y)) n :=
  ⟨charge W G, measurable_charge W G hG, charge_symm W G hsym,
    charge_mem_Icc W G, charge_zero W G, charge_ae_eq W G hA, full_feasible W hW G hA⟩
end Erdos1017.CappedModel.BinaryRepresentative
end
end
-- IndependentCoordinateResampling
section
noncomputable section
open MeasureTheory Filter
namespace Erdos1017.IndependentCoordinateResampling
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
theorem ae_update_pi (σ : Measure Ω) [IsProbabilityMeasure σ] (hσ : σ ≪ ν)
    {n : ℕ} (i : Fin (n + 1)) (P : (Fin (n + 1) → Ω) → Prop)
    (hP : ∀ᵐ v ∂Measure.pi (fun _ : Fin (n + 1) => ν), P v) :
    ∀ᵐ v ∂Measure.pi (fun _ : Fin (n + 1) => ν),
      ∀ᵐ z ∂σ, P (Function.update v i z) := by
  let ρ := Measure.pi (fun _ : Fin (n + 1) => ν)
  let τ := Measure.pi (fun _ : Fin n => ν)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) i
  have he : MeasurePreserving e ρ (ν.prod τ) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) i
  have hback : MeasurePreserving e.symm (ν.prod τ) ρ := MeasurePreserving.symm e he
  have hgood : ∀ᵐ p ∂σ.prod τ, P (e.symm p) :=
    (hσ.prod Measure.AbsolutelyContinuous.rfl).ae_le (hback.quasiMeasurePreserving.ae hP)
  have htail : MeasurePreserving (Fin.removeNth i) ρ τ :=
    (measurePreserving_snd (μ := ν) (ν := τ)).comp he
  have hid : MeasurePreserving (id : Ω → Ω) σ σ := ⟨measurable_id, Measure.map_id⟩
  have hjoint := (hid.prod htail).quasiMeasurePreserving.ae hgood
  have hupdate (z : Ω) (v : Fin (n + 1) → Ω) :
      e.symm (z, Fin.removeNth i v) = Function.update v i z := by
    change Fin.insertNth i z (Fin.removeNth i v) = _
    exact Fin.insertNth_removeNth i z v
  have hroot : ∀ᵐ p ∂σ.prod ρ, P (Function.update p.2 i p.1) :=
    hjoint.mono (fun p hp => by
      change P (e.symm (p.1, Fin.removeNth i p.2)) at hp
      rwa [hupdate] at hp)
  have hswap := (Measure.measurePreserving_swap (μ := ρ) (ν := σ)).quasiMeasurePreserving.ae hroot
  exact Measure.ae_ae_of_ae_prod hswap
end Erdos1017.IndependentCoordinateResampling
end
end
-- MultipartiteDustAtomization
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.MultipartiteDustAtomization
variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
local instance atomizationOptionMeasurable : MeasurableSpace (Option ι) := ⊤
local instance atomizationNewOptionMeasurable : MeasurableSpace (Option (ι ⊕ Unit)) := ⊤
local instance atomizationDecidableEq : DecidableEq ι := Classical.decEq ι
def adjacency (labels : Ω → Option ι) (x y : Ω) : Bool :=
  if labels x ≠ labels y ∨ labels x = none then true else false
omit [Countable ι] [MeasurableSpace Ω] in
theorem adjacency_eq_true_iff (labels : Ω → Option ι) (x y : Ω) :
    adjacency labels x y = true ↔ labels x ≠ labels y ∨ labels x = none := by
  classical
  unfold adjacency
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun he => False.elim he, fun hp => False.elim (h hp)⟩
omit [Countable ι] [MeasurableSpace Ω] in
theorem adjacency_symm (labels : Ω → Option ι) (x y : Ω) :
    adjacency labels x y = adjacency labels y x := by
  classical
  cases h₁ : labels x <;> cases h₂ : labels y <;>
    simp [adjacency, h₁, h₂, ne_comm]
theorem measurable_adjacency (labels : Ω → Option ι) (hlabels : Measurable labels) :
    Measurable (Function.uncurry (adjacency labels)) :=
  Measurable.ite
    ((measurableSet_eq_fun (hlabels.comp measurable_fst) (hlabels.comp measurable_snd)).compl.union
      ((hlabels.comp measurable_fst) (measurableSet_singleton none)))
    measurable_const measurable_const
def atomizedLabels (labels : Ω → Option ι) (C : Set Ω) (x : Ω) : Option (ι ⊕ Unit) := by
  classical
  exact if x ∈ C then some (.inr ()) else (labels x).map Sum.inl
theorem measurable_atomizedLabels (labels : Ω → Option ι) (hlabels : Measurable labels)
    (C : Set Ω) (hC : MeasurableSet C) : Measurable (atomizedLabels labels C) :=
  Measurable.ite hC measurable_const ((measurable_of_countable (Option.map Sum.inl)).comp hlabels)
omit [Countable ι] [MeasurableSpace Ω] in
theorem atomized_old_fiber (labels : Ω → Option ι) (C : Set Ω)
    (hCdust : C ⊆ labels ⁻¹' {none}) (i : ι) :
    atomizedLabels labels C ⁻¹' {some (.inl i)} = labels ⁻¹' {some i} := by
  classical
  ext x
  by_cases hx : x ∈ C
  · have hlabel : labels x = none := hCdust hx
    simp [atomizedLabels, hx, hlabel]
  · cases hl : labels x <;> simp [atomizedLabels, hx, hl]
omit [Countable ι] [MeasurableSpace Ω] in
theorem atomized_new_fiber (labels : Ω → Option ι) (C : Set Ω) :
    atomizedLabels labels C ⁻¹' {some (.inr ())} = C := by
  classical
  ext x
  by_cases hx : x ∈ C <;> cases hl : labels x <;> simp [atomizedLabels, hx, hl]
omit [Countable ι] [MeasurableSpace Ω] in
theorem atomized_dust_fiber (labels : Ω → Option ι) (C : Set Ω) :
    atomizedLabels labels C ⁻¹' {none} = labels ⁻¹' {none} \ C := by
  classical
  ext x
  by_cases hx : x ∈ C <;> cases hl : labels x <;> simp [atomizedLabels, hx, hl]
omit [Countable ι] [MeasurableSpace Ω] in
theorem adjacency_outside (labels : Ω → Option ι) (C : Set Ω) {x y : Ω}
    (hx : x ∉ C) (hy : y ∉ C) :
    adjacency (atomizedLabels labels C) x y = adjacency labels x y := by
  classical
  cases h₁ : labels x <;> cases h₂ : labels y <;>
    simp [adjacency, atomizedLabels, hx, hy, h₁, h₂]
omit [Countable ι] [MeasurableSpace Ω] in
theorem clique_at_most_one {n : ℕ} (labels : Ω → Option ι) (C : Set Ω)
    (v : Fin n → Ω) (hv : FiniteArity.TupleClique (adjacency (atomizedLabels labels C)) v)
    (i j : Fin n) (hij : i ≠ j) (hi : v i ∈ C) : v j ∉ C := by
  classical
  intro hj
  have h := hv i j hij
  simp only [adjacency, atomizedLabels, hi, hj, ↓reduceIte, ne_eq,
    not_true_eq_false, Option.some_ne_none, or_self, Bool.false_eq_true] at h
omit [Countable ι] [MeasurableSpace Ω] in
theorem clique_outside_old {n : ℕ} (labels : Ω → Option ι) (C : Set Ω)
    (v : Fin n → Ω) (hv : FiniteArity.TupleClique (adjacency (atomizedLabels labels C)) v)
    (hout : ∀ i, v i ∉ C) : FiniteArity.TupleClique (adjacency labels) v := by
  intro i j hij
  rw [← adjacency_outside labels C (hout i) (hout j)]
  exact hv i j hij
omit [Countable ι] [MeasurableSpace Ω] in
theorem clique_update_old {n : ℕ} (labels : Ω → Option ι) (C : Set Ω)
    (hCdust : C ⊆ labels ⁻¹' {none}) (v : Fin n → Ω)
    (hv : FiniteArity.TupleClique (adjacency (atomizedLabels labels C)) v)
    (i : Fin n) (hi : v i ∈ C) (z : Ω) (hz : z ∈ C) :
    FiniteArity.TupleClique (adjacency labels) (Function.update v i z) := by
  classical
  have hlabel : labels z = none := hCdust hz
  intro a b hab
  by_cases ha : a = i
  · subst a
    have hb : b ≠ i := Ne.symm hab
    rw [Function.update_self, Function.update_of_ne hb]
    apply (adjacency_eq_true_iff labels z (v b)).mpr
    exact Or.inr hlabel
  · by_cases hb : b = i
    · subst b
      rw [Function.update_of_ne ha, Function.update_self]
      by_cases hl : labels (v a) = none <;> simp [adjacency, hlabel, hl]
    · rw [Function.update_of_ne ha, Function.update_of_ne hb,
        ← adjacency_outside labels C (clique_at_most_one labels C v hv i a (Ne.symm ha) hi)
          (clique_at_most_one labels C v hv i b (Ne.symm hb) hi)]
      exact hv a b hab
omit [Countable ι] [MeasurableSpace Ω] in
theorem adjacency_atomized (labels : Ω → Option ι) (C : Set Ω)
    (hCdust : C ⊆ labels ⁻¹' {none}) (x y : Ω) :
    adjacency (atomizedLabels labels C) x y =
      if x ∈ C ∧ y ∈ C then false else adjacency labels x y := by
  classical
  by_cases hx : x ∈ C
  · by_cases hy : y ∈ C
    · simp [adjacency, atomizedLabels, hx, hy]
    · have hl : labels x = none := hCdust hx
      cases hr : labels y <;> simp [adjacency, atomizedLabels, hx, hy, hl, hr]
  · by_cases hy : y ∈ C
    · have hr : labels y = none := hCdust hy
      cases hl : labels x <;> simp [adjacency, atomizedLabels, hx, hy, hl, hr]
    · simp only [hx, false_and, ↓reduceIte]
      exact adjacency_outside labels C hx hy
omit [Countable ι] [MeasurableSpace Ω] in
theorem adjacency_atomized_cross (labels : Ω → Option ι) (C : Set Ω) {x y : Ω}
    (hx : x ∈ C) (hy : y ∉ C) : adjacency (atomizedLabels labels C) x y = true := by
  classical
  cases hl : labels y <;> simp [adjacency, atomizedLabels, hx, hy, hl]
variable {ν : Measure Ω} [IsProbabilityMeasure ν]
def averagedRow (C : Set Ω) (Y : Ω × Ω → ℝ) (y : Ω) : ℝ :=
  ∫ x, Y (x, y) ∂ProbabilityTheory.cond ν C
def atomizedCharge (C : Set Ω) (Y : Ω × Ω → ℝ) (p : Ω × Ω) : ℝ := by
  classical
  exact if p.1 ∈ C then (if p.2 ∈ C then 0 else averagedRow (ν := ν) C Y p.2)
    else if p.2 ∈ C then averagedRow (ν := ν) C Y p.1 else Y p
theorem measurable_averagedRow (C : Set Ω) (hCpos : 0 < ν C)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) : Measurable (averagedRow (ν := ν) C Y) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond ν C) := cond_isProbabilityMeasure hCpos.ne'
  exact hY.stronglyMeasurable.integral_prod_left'.measurable
theorem averagedRow_mem_Icc (C : Set Ω) (hCpos : 0 < ν C)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) (hbound : ∀ p, Y p ∈ Icc (-3 : ℝ) 1) (y : Ω) :
    averagedRow (ν := ν) C Y y ∈ Icc (-3 : ℝ) 1 := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond ν C) := cond_isProbabilityMeasure hCpos.ne'
  have hi : Integrable (fun x => Y (x, y)) (ProbabilityTheory.cond ν C) :=
    Integrable.of_bound (hY.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 3
      (Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨(hbound (x, y)).1, (hbound (x, y)).2.trans (by norm_num)⟩))
  constructor
  · simpa [averagedRow] using integral_mono_ae (integrable_const (-3 : ℝ)) hi
      (Eventually.of_forall (fun x => (hbound (x, y)).1))
  · simpa [averagedRow] using integral_mono_ae hi (integrable_const (1 : ℝ))
      (Eventually.of_forall (fun x => (hbound (x, y)).2))
theorem measurable_atomizedCharge (C : Set Ω) (hC : MeasurableSet C) (hCpos : 0 < ν C)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) : Measurable (atomizedCharge (ν := ν) C Y) := by
  have hr := measurable_averagedRow C hCpos Y hY
  exact Measurable.ite (hC.preimage measurable_fst)
    (Measurable.ite (hC.preimage measurable_snd) measurable_const (hr.comp measurable_snd))
    (Measurable.ite (hC.preimage measurable_snd) (hr.comp measurable_fst) hY)
omit [IsProbabilityMeasure ν] in
theorem atomizedCharge_symm (C : Set Ω) (Y : Ω × Ω → ℝ)
    (hsym : ∀ x y, Y (x, y) = Y (y, x)) (x y : Ω) :
    atomizedCharge (ν := ν) C Y (x, y) = atomizedCharge (ν := ν) C Y (y, x) := by
  classical
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;>
    simp only [atomizedCharge, hx, hy, ↓reduceIte, hsym x y]
theorem atomizedCharge_mem_Icc (C : Set Ω) (hCpos : 0 < ν C)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) (hbound : ∀ p, Y p ∈ Icc (-3 : ℝ) 1)
    (p : Ω × Ω) : atomizedCharge (ν := ν) C Y p ∈ Icc (-3 : ℝ) 1 := by
  classical
  unfold atomizedCharge
  split_ifs
  · constructor <;> norm_num
  · exact averagedRow_mem_Icc C hCpos Y hY hbound p.2
  · exact averagedRow_mem_Icc C hCpos Y hY hbound p.1
  · exact hbound p
omit [IsProbabilityMeasure ν] in
theorem atomizedCharge_outside (C : Set Ω) (Y : Ω × Ω → ℝ) {x y : Ω}
    (hx : x ∉ C) (hy : y ∉ C) : atomizedCharge (ν := ν) C Y (x, y) = Y (x, y) := by
  classical
  simp only [atomizedCharge, hx, hy, ↓reduceIte]
omit [IsProbabilityMeasure ν] in
theorem atomizedCharge_internal (C : Set Ω) (Y : Ω × Ω → ℝ) {x y : Ω}
    (hx : x ∈ C) (hy : y ∈ C) : atomizedCharge (ν := ν) C Y (x, y) = 0 := by
  classical
  simp only [atomizedCharge, hx, hy, ↓reduceIte]
omit [IsProbabilityMeasure ν] in
theorem atomizedCharge_cross (C : Set Ω) (Y : Ω × Ω → ℝ) {x y : Ω}
    (hx : x ∈ C) (hy : y ∉ C) :
    atomizedCharge (ν := ν) C Y (x, y) = averagedRow (ν := ν) C Y y := by
  classical
  simp only [atomizedCharge, hx, hy, ↓reduceIte]
theorem mass_mul_averagedRow (C : Set Ω) (hCpos : 0 < ν C)
    (Y : Ω × Ω → ℝ) (y : Ω) :
    ν.real C * averagedRow (ν := ν) C Y y = ∫ x in C, Y (x, y) ∂ν := by
  have hb : ν.real C ≠ 0 := (ENNReal.toReal_pos hCpos.ne' (measure_ne_top ν C)).ne'
  rw [averagedRow, ProbabilityTheory.cond, integral_smul_measure]
  simp only [ENNReal.toReal_inv, smul_eq_mul]
  change ν.real C * ((ν.real C)⁻¹ * ∫ x in C, Y (x, y) ∂ν) = _
  rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]
omit [Countable ι] in
theorem tupleCharge_average {n : ℕ} (labels : Ω → Option ι) (C : Set Ω)
    (hCpos : 0 < ν C) (Y : Ω × Ω → ℝ) (hY : Measurable Y)
    (hbound : ∀ p, Y p ∈ Icc (-3 : ℝ) 1)
    (hsym : ∀ x y, Y (x, y) = Y (y, x)) (v : Fin n → Ω)
    (hv : FiniteArity.TupleClique (adjacency (atomizedLabels labels C)) v)
    (i : Fin n) (hi : v i ∈ C) :
    Integrable (fun z => FiniteArity.tupleCharge (fun x y => Y (x, y))
      (Function.update v i z)) (ProbabilityTheory.cond ν C) ∧
    (∫ z, FiniteArity.tupleCharge (fun x y => Y (x, y)) (Function.update v i z)
      ∂ProbabilityTheory.cond ν C) =
        FiniteArity.tupleCharge (fun x y => atomizedCharge (ν := ν) C Y (x, y)) v := by
  classical
  let σ := ProbabilityTheory.cond ν C
  have : IsProbabilityMeasure σ := cond_isProbabilityMeasure hCpos.ne'
  have hout (a : Fin n) (ha : a ≠ i) : v a ∉ C :=
    clique_at_most_one labels C v hv i a (Ne.symm ha) hi
  have hm (a : Fin n) : Measurable (fun z => Function.update v i z a) := by
    by_cases ha : a = i
    · subst a
      simpa only [Function.update_self] using (measurable_id' : Measurable (fun z : Ω => z))
    · have heq : (fun z => Function.update v i z a) = fun _ : Ω => v a :=
        funext (fun _ => Function.update_of_ne ha _ _)
      rw [heq]
      exact measurable_const
  have hpair (a b : Fin n) :
      Integrable (fun z => Y (Function.update v i z a, Function.update v i z b)) σ :=
    Integrable.of_bound (hY.comp ((hm a).prodMk (hm b))).aestronglyMeasurable 3
      (Eventually.of_forall (fun z => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨(hbound _).1, (hbound _).2.trans (by norm_num)⟩))
  have havg (a b : Fin n) (hab : a ≠ b) :
      (∫ z, Y (Function.update v i z a, Function.update v i z b) ∂σ) =
        atomizedCharge (ν := ν) C Y (v a, v b) := by
    by_cases ha : a = i
    · subst a
      have hb : b ≠ i := Ne.symm hab
      simp_rw [Function.update_self, Function.update_of_ne hb]
      rw [atomizedCharge_cross C Y hi (hout b hb)]
      rfl
    · by_cases hb : b = i
      · subst b
        simp_rw [Function.update_of_ne ha, Function.update_self]
        rw [atomizedCharge_symm C Y hsym (v a) (v i),
          atomizedCharge_cross C Y hi (hout a ha)]
        exact integral_congr_ae (Eventually.of_forall (fun z => hsym (v a) z))
      · simp_rw [Function.update_of_ne ha, Function.update_of_ne hb]
        rw [atomizedCharge_outside C Y (hout a ha) (hout b hb)]
        simp
  have hf (a b : Fin n) : Integrable (fun z =>
      if a = b then (0 : ℝ) else Y (Function.update v i z a, Function.update v i z b)) σ := by
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      exact integrable_const 0
    · simpa only [hab, ↓reduceIte] using hpair a b
  have hsum (a : Fin n) := integrable_finsetSum Finset.univ (fun b _ => hf a b)
  unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
  refine ⟨(integrable_finsetSum Finset.univ (fun a _ => hsum a)).div_const 2, ?_⟩
  rw [integral_div, integral_finsetSum Finset.univ (fun a _ => hsum a)]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum Finset.univ (fun b _ => hf a b)]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte, integral_zero]
  · simp only [hab, ↓reduceIte]
    exact havg a b hab
omit [Countable ι] in
set_option maxHeartbeats 1100000 in
theorem feasibleOrder (labels : Ω → Option ι) (C : Set Ω) (hC : MeasurableSet C)
    (hCpos : 0 < ν C) (hCdust : C ⊆ labels ⁻¹' {none})
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) (hbound : ∀ p, Y p ∈ Icc (-3 : ℝ) 1)
    (hsym : ∀ x y, Y (x, y) = Y (y, x)) (n : ℕ)
    (htest : FiniteArity.FeasibleOrder ν (adjacency labels) (fun x y => Y (x, y)) n) :
    FiniteArity.FeasibleOrder ν (adjacency (atomizedLabels labels C))
      (fun x y => atomizedCharge (ν := ν) C Y (x, y)) n := by
  classical
  let σ := ProbabilityTheory.cond ν C
  have : IsProbabilityMeasure σ := cond_isProbabilityMeasure hCpos.ne'
  have hmem : ∀ᵐ z ∂σ, z ∈ C :=
    (show σ ≪ ν.restrict C from Measure.smul_absolutelyContinuous).ae_le (ae_restrict_mem hC)
  cases n with
  | zero =>
    exact Eventually.of_forall (fun v _ => by
      rw [FiniteArity.tupleCharge_small (by omega)]
      norm_num)
  | succ n =>
    have hresample : ∀ᵐ v ∂Measure.pi (fun _ : Fin (n + 1) => ν),
        ∀ i : Fin (n + 1), ∀ᵐ z ∂σ,
          FiniteArity.TupleClique (adjacency labels) (Function.update v i z) →
            FiniteArity.tupleCharge (fun x y => Y (x, y)) (Function.update v i z) ≤ 1 := by
      apply ae_all_iff.mpr
      intro i
      exact IndependentCoordinateResampling.ae_update_pi (ν := ν) (n := n)
        σ (show σ ≪ ν from cond_absolutelyContinuous) i
        (fun w : Fin (n + 1) → Ω => FiniteArity.TupleClique (adjacency labels) w →
          FiniteArity.tupleCharge (fun x y => Y (x, y)) w ≤ 1) htest
    filter_upwards [htest, hresample] with v ht hr hc
    by_cases hhas : ∃ i, v i ∈ C
    · obtain ⟨i, hi⟩ := hhas
      have havg := tupleCharge_average labels C hCpos Y hY hbound hsym v hc i hi
      have hle : ∀ᵐ z ∂σ, FiniteArity.tupleCharge (fun x y => Y (x, y))
          (Function.update v i z) ≤ 1 := by
        filter_upwards [hr i, hmem] with z hz hzin
        exact hz (clique_update_old labels C hCdust v hc i hi z hzin)
      have h := integral_mono_ae havg.1 (integrable_const (1 : ℝ)) hle
      rw [havg.2] at h
      simpa using h
    · have hout : ∀ i, v i ∉ C := fun i hi => hhas ⟨i, hi⟩
      have heq : FiniteArity.tupleCharge
          (fun x y => atomizedCharge (ν := ν) C Y (x, y)) v =
          FiniteArity.tupleCharge (fun x y => Y (x, y)) v := by
        unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        by_cases hab : a = b
        · simp only [hab, ↓reduceIte]
        · simp only [hab, ↓reduceIte, atomizedCharge_outside C Y (hout a) (hout b)]
      rw [heq]
      exact ht (clique_outside_old labels C v hc hout)
omit [Countable ι] [IsProbabilityMeasure ν] in
theorem atomizedCharge_zero_of_nonedge (labels : Ω → Option ι) (C : Set Ω)
    (Y : Ω × Ω → ℝ) (hzero : ∀ x y, adjacency labels x y = false → Y (x, y) = 0)
    (x y : Ω) (hxy : adjacency (atomizedLabels labels C) x y = false) :
    atomizedCharge (ν := ν) C Y (x, y) = 0 := by
  classical
  by_cases hx : x ∈ C
  · by_cases hy : y ∈ C
    · exact atomizedCharge_internal C Y hx hy
    · have h := adjacency_atomized_cross labels C hx hy
      rw [h] at hxy
      cases hxy
  · by_cases hy : y ∈ C
    · have h := (adjacency_symm (atomizedLabels labels C) x y).trans
        (adjacency_atomized_cross labels C hy hx)
      rw [h] at hxy
      cases hxy
    · rw [adjacency_outside labels C hx hy] at hxy
      rw [atomizedCharge_outside C Y hx hy]
      exact hzero x y hxy
theorem atomizedCharge_congr_ae (C : Set Ω) (hCpos : 0 < ν C)
    (Y Y' : Ω × Ω → ℝ) (hYY' : Y =ᵐ[ν.prod ν] Y') :
    atomizedCharge (ν := ν) C Y =ᵐ[ν.prod ν] atomizedCharge (ν := ν) C Y' := by
  let σ := ProbabilityTheory.cond ν C
  have : IsProbabilityMeasure σ := cond_isProbabilityMeasure hCpos.ne'
  have hac : σ.prod ν ≪ ν.prod ν := cond_absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
  have hswap := (Measure.measurePreserving_swap (μ := ν) (ν := σ)).quasiMeasurePreserving.ae
    (hac.ae_le hYY')
  have hrow : averagedRow (ν := ν) C Y =ᵐ[ν] averagedRow (ν := ν) C Y' :=
    (Measure.ae_ae_of_ae_prod hswap).mono (fun _ hy => integral_congr_ae hy)
  filter_upwards [hYY', Measure.quasiMeasurePreserving_fst.ae hrow,
    Measure.quasiMeasurePreserving_snd.ae hrow] with p hp hx hy
  classical
  by_cases h₁ : p.1 ∈ C <;> by_cases h₂ : p.2 ∈ C <;>
    simp only [atomizedCharge, h₁, h₂, ↓reduceIte, hp, hx, hy]
theorem integral_atomizedCharge (C : Set Ω) (hC : MeasurableSet C) (hCpos : 0 < ν C)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) (hbound : ∀ p, Y p ∈ Icc (-3 : ℝ) 1)
    (hsym : ∀ x y, Y (x, y) = Y (y, x)) :
    (∫ p, atomizedCharge (ν := ν) C Y p ∂ν.prod ν) =
      (∫ p, Y p ∂ν.prod ν) - ∫ p in C ×ˢ C, Y p ∂ν.prod ν := by
  let α := ν.restrict C
  let β := ν.restrict Cᶜ
  have : IsFiniteMeasure α := by dsimp [α]; infer_instance
  have : IsFiniteMeasure β := by dsimp [β]; infer_instance
  have hold (ρ : Measure (Ω × Ω)) [IsFiniteMeasure ρ] : Integrable Y ρ :=
    Integrable.of_bound hY.aestronglyMeasurable 3 (Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(hbound p).1, (hbound p).2.trans (by norm_num)⟩))
  have hnew (ρ : Measure (Ω × Ω)) [IsFiniteMeasure ρ] :
      Integrable (atomizedCharge (ν := ν) C Y) ρ :=
    Integrable.of_bound (measurable_atomizedCharge C hC hCpos Y hY).aestronglyMeasurable 3
      (Eventually.of_forall (fun p => by
        rw [Real.norm_eq_abs]
        have hp := atomizedCharge_mem_Icc C hCpos Y hY hbound p
        exact abs_le.mpr ⟨hp.1, hp.2.trans (by norm_num)⟩))
  have hinside : ∀ᵐ x ∂α, x ∈ C := ae_restrict_mem hC
  have houtside : ∀ᵐ x ∂β, x ∉ C := ae_restrict_mem hC.compl
  have hcc : (∫ p, atomizedCharge (ν := ν) C Y p ∂α.prod α) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hinside,
      Measure.quasiMeasurePreserving_snd.ae hinside] with p hx hy
    exact atomizedCharge_internal C Y hx hy
  have hdd : (∫ p, atomizedCharge (ν := ν) C Y p ∂β.prod β) = ∫ p, Y p ∂β.prod β := by
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae houtside,
      Measure.quasiMeasurePreserving_snd.ae houtside] with p hx hy
    exact atomizedCharge_outside C Y hx hy
  have hcross : (∫ p, atomizedCharge (ν := ν) C Y p ∂α.prod β) = ∫ p, Y p ∂α.prod β := by
    have heq : atomizedCharge (ν := ν) C Y =ᵐ[α.prod β]
        (fun p => averagedRow (ν := ν) C Y p.2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hinside,
        Measure.quasiMeasurePreserving_snd.ae houtside] with p hx hy
      exact atomizedCharge_cross C Y hx hy
    rw [integral_congr_ae heq, integral_prod_symm _ ((hnew _).congr heq),
      integral_prod_symm Y (hold _)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by
      change (∫ _ : Ω, averagedRow (ν := ν) C Y y ∂α) = ∫ x, Y (x, y) ∂α
      rw [integral_const, smul_eq_mul]
      simp only [α, measureReal_def, Measure.restrict_apply_univ]
      exact mass_mul_averagedRow C hCpos Y y)
  have hswap (f : Ω × Ω → ℝ) (hf : Measurable f) (hs : ∀ x y, f (x, y) = f (y, x)) :
      (∫ p, f p ∂β.prod α) = ∫ p, f p ∂α.prod β := by
    rw [← Measure.prod_swap (μ := α) (ν := β),
      integral_map measurable_swap.aemeasurable hf.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall (fun p => hs p.2 p.1))
  have hreverse : (∫ p, atomizedCharge (ν := ν) C Y p ∂β.prod α) = ∫ p, Y p ∂β.prod α := by
    rw [hswap _ (measurable_atomizedCharge C hC hCpos Y hY) (atomizedCharge_symm C Y hsym),
      hcross, hswap Y hY hsym]
  have hsum : ν = α + β := (Measure.restrict_add_restrict_compl hC).symm
  have hprod : ν.prod ν = (α.prod α + α.prod β) + (β.prod α + β.prod β) := by
    rw [hsum, Measure.add_prod, Measure.prod_add, Measure.prod_add]
  have hexpand (f : Ω × Ω → ℝ)
      (hf : ∀ ρ : Measure (Ω × Ω), [IsFiniteMeasure ρ] → Integrable f ρ) :
      (∫ p, f p ∂ν.prod ν) = (∫ p, f p ∂α.prod α) + (∫ p, f p ∂α.prod β) +
        (∫ p, f p ∂β.prod α) + ∫ p, f p ∂β.prod β := by
    rw [hprod, integral_add_measure (hf _) (hf _),
      integral_add_measure (hf _) (hf _), integral_add_measure (hf _) (hf _)]
    ring
  have hinternal : (∫ p, Y p ∂α.prod α) = ∫ p in C ×ˢ C, Y p ∂ν.prod ν := by
    dsimp only [α]
    rw [Measure.prod_restrict]
  rw [hexpand _ hnew, hexpand Y hold, hcc, hdd, hcross, hreverse, ← hinternal]
  ring
end Erdos1017.MultipartiteDustAtomization
end
end
-- CappedDustAtomization
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.DustAtomization
open MultipartiteDustAtomization
variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν]
local instance cappedAtomizationOptionMeasurable : MeasurableSpace (Option ι) := ⊤
local instance cappedAtomizationNewOptionMeasurable : MeasurableSpace (Option (ι ⊕ Unit)) := ⊤
def probability (labels : Ω → Option ι) (C : Set Ω) (p : Ω × Ω) : unitInterval :=
  if adjacency (atomizedLabels labels C) p.1 p.2 = true then 1 else 0
theorem measurable_probability (labels : Ω → Option ι) (hlabels : Measurable labels)
    (C : Set Ω) (hC : MeasurableSet C) : Measurable (probability labels C) :=
  Measurable.ite
    ((measurable_adjacency _ (measurable_atomizedLabels labels hlabels C hC))
      (measurableSet_singleton true)) measurable_const measurable_const
omit [Countable ι] [MeasurableSpace Ω] [IsProbabilityMeasure ν] in
theorem probability_symm (labels : Ω → Option ι) (C : Set Ω) (p : Ω × Ω) :
    probability labels C p.swap = probability labels C p := by
  simp only [probability, Prod.swap, adjacency_symm (atomizedLabels labels C) p.2 p.1]
def charge (C : Set Ω) (hCpos : 0 < ν C) (Y : Ω × Ω → ℝ) (hY : Measurable Y)
    (hbound : ∀ p, Y p ∈ Icc (-3 : ℝ) 1) (p : Ω × Ω) : Icc (-3 : ℝ) 1 :=
  ⟨atomizedCharge (ν := ν) C Y p, atomizedCharge_mem_Icc C hCpos Y hY hbound p⟩
theorem measurable_charge (C : Set Ω) (hC : MeasurableSet C) (hCpos : 0 < ν C)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) (hbound : ∀ p, Y p ∈ Icc (-3 : ℝ) 1) :
    Measurable (charge C hCpos Y hY hbound) :=
  (measurable_atomizedCharge C hC hCpos Y hY).subtype_mk
theorem charge_symm (C : Set Ω) (hCpos : 0 < ν C) (Y : Ω × Ω → ℝ)
    (hY : Measurable Y) (hbound : ∀ p, Y p ∈ Icc (-3 : ℝ) 1)
    (hsym : ∀ x y, Y (x, y) = Y (y, x)) (p : Ω × Ω) :
    charge C hCpos Y hY hbound p.swap = charge C hCpos Y hY hbound p :=
  Subtype.ext (atomizedCharge_symm C Y hsym p.2 p.1)
def model (labels : Ω → Option ι) (hlabels : Measurable labels)
    (C : Set Ω) (hC : MeasurableSet C) (hCpos : 0 < ν C)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) (hbound : ∀ p, Y p ∈ Icc (-3 : ℝ) 1)
    (hsym : ∀ x y, Y (x, y) = Y (y, x)) : Model Ω ν :=
  ScalarModel.model (probability labels C) (charge C hCpos Y hY hbound)
    (measurable_probability labels hlabels C hC) (measurable_charge C hC hCpos Y hY hbound)
    (Eventually.of_forall (probability_symm labels C))
    (Eventually.of_forall (charge_symm C hCpos Y hY hbound hsym))
section ScalarConstruction
variable (labels : Ω → Option ι) (hlabels : Measurable labels)
  (C : Set Ω) (hC : MeasurableSet C) (hCpos : 0 < ν C)
  (Y : Ω × Ω → ℝ) (hY : Measurable Y) (hbound : ∀ p, Y p ∈ Icc (-3 : ℝ) 1)
  (hsym : ∀ x y, Y (x, y) = Y (y, x))
theorem adjacency_moment (p : Ω × Ω) :
    (model labels hlabels C hC hCpos Y hY hbound hsym).moment CappedColor.adjacency p =
      if (atomizedLabels labels C) p.1 ≠ (atomizedLabels labels C) p.2 ∨
          (atomizedLabels labels C) p.1 = none then 1 else 0 := by
  rw [model, ScalarModel.adjacency_moment]
  simp only [probability, adjacency_eq_true_iff]
  split_ifs <;> rfl
theorem charge_moment
    (hzero : ∀ x y, adjacency labels x y = false → Y (x, y) = 0) (p : Ω × Ω) :
    (model labels hlabels C hC hCpos Y hY hbound hsym).moment CappedColor.charge p =
      atomizedCharge (ν := ν) C Y p := by
  rw [model, ScalarModel.charge_moment]
  by_cases hp : adjacency (atomizedLabels labels C) p.1 p.2 = true
  · simp [probability, hp, charge]
  · have hf := atomizedCharge_zero_of_nonedge (ν := ν) labels C Y hzero p.1 p.2
      (Bool.eq_false_iff.mpr hp)
    simp only [charge, hf, mul_zero]
theorem fullFeasible_model (hCdust : C ⊆ labels ⁻¹' {none})
    (htests : ∀ n, FiniteArity.FeasibleOrder ν (adjacency labels) (fun x y => Y (x, y)) n) :
    FullFeasible (model labels hlabels C hC hCpos Y hY hbound hsym) := by
  apply ScalarModel.fullFeasible_model
    (probability labels C) (charge C hCpos Y hY hbound)
    (measurable_probability labels hlabels C hC) (measurable_charge C hC hCpos Y hY hbound)
    (Eventually.of_forall (probability_symm labels C))
    (Eventually.of_forall (charge_symm C hCpos Y hY hbound hsym))
    (adjacency (atomizedLabels labels C))
  · exact Eventually.of_forall (fun p hp => by simp [probability, hp])
  · intro n _
    exact feasibleOrder labels C hC hCpos hCdust Y hY hbound hsym n (htests n)
theorem objective_model
    (hzero : ∀ x y, adjacency labels x y = false → Y (x, y) = 0) :
    objective (model labels hlabels C hC hCpos Y hY hbound hsym) =
      (∫ p, Y p ∂ν.prod ν) / 2 - (∫ p in C ×ˢ C, Y p ∂ν.prod ν) / 2 := by
  unfold objective
  simp_rw [charge_moment labels hlabels C hC hCpos Y hY hbound hsym hzero]
  rw [integral_atomizedCharge C hC hCpos Y hY hbound hsym]
  ring
theorem density_model (W : Model Ω ν)
    (hA : ∀ᵐ p ∂ν.prod ν, W.moment CappedColor.adjacency p =
      if labels p.1 ≠ labels p.2 ∨ labels p.1 = none then 1 else 0)
    (hCdust : C ⊆ labels ⁻¹' {none}) :
    density (model labels hlabels C hC hCpos Y hY hbound hsym) =
      density W - (ν.real C) ^ 2 / 2 := by
  have hnewlabels := measurable_atomizedLabels labels hlabels C hC
  have hleft : Summable (fun i : ι =>
      (MultipartiteClassMasses.classMass ν (atomizedLabels labels C) (.inl i)) ^ 2) := by
    simpa only [MultipartiteClassMasses.classMass, atomized_old_fiber labels C hCdust] using
      MultipartiteClassMasses.classMass_sq_summable (μ := ν) labels hlabels
  have hright : Summable (fun u : Unit =>
      (MultipartiteClassMasses.classMass ν (atomizedLabels labels C) (.inr u)) ^ 2) :=
    Summable.of_finite
  have hsplit : (∑' j : ι ⊕ Unit,
      (MultipartiteClassMasses.classMass ν (atomizedLabels labels C) j) ^ 2) =
      (∑' i, (MultipartiteClassMasses.classMass ν labels i) ^ 2) + (ν.real C) ^ 2 := by
    rw [Summable.tsum_sum (f := fun j : ι ⊕ Unit =>
      (MultipartiteClassMasses.classMass ν (atomizedLabels labels C) j) ^ 2) hleft hright]
    congr 1
    · simp only [MultipartiteClassMasses.classMass, atomized_old_fiber labels C hCdust]
    · simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      change (ν.real (atomizedLabels labels C ⁻¹' {some (.inr ())})) ^ 2 = _
      rw [atomized_new_fiber]
  have hold := MultipartiteClassMasses.one_sub_two_density_eq_tsum_classMass_sq W labels hlabels hA
  have hnew := MultipartiteClassMasses.one_sub_two_density_eq_tsum_classMass_sq
    (model labels hlabels C hC hCpos Y hY hbound hsym) (atomizedLabels labels C) hnewlabels
    (by
      filter_upwards [] with p
      have hp := adjacency_moment labels hlabels C hC hCpos Y hY hbound hsym p
      by_cases he : (atomizedLabels labels C) p.1 ≠ (atomizedLabels labels C) p.2 ∨
          (atomizedLabels labels C) p.1 = none <;> simpa only [he, ↓reduceIte] using hp)
  rw [hsplit] at hnew
  linarith
end ScalarConstruction
theorem exists_model (W : Model Ω ν) (hW : FullFeasible W)
    (labels : Ω → Option ι) (hlabels : Measurable labels)
    (hA : ∀ᵐ p ∂ν.prod ν, W.moment CappedColor.adjacency p =
      if labels p.1 ≠ labels p.2 ∨ labels p.1 = none then 1 else 0)
    (C : Set Ω) (hC : MeasurableSet C) (hCpos : 0 < ν C)
    (hCdust : C ⊆ labels ⁻¹' {none}) :
    ∃ V : Model Ω ν, FullFeasible V ∧
      (∀ p, V.moment CappedColor.adjacency p =
        if (atomizedLabels labels C) p.1 ≠ (atomizedLabels labels C) p.2 ∨
          (atomizedLabels labels C) p.1 = none then 1 else 0) ∧
      (∀ᵐ p ∂ν.prod ν, V.moment CappedColor.charge p =
        atomizedCharge (ν := ν) C (fun p => chargeKernel W p.1 p.2) p) ∧
      density V = density W - (ν.real C) ^ 2 / 2 ∧
      objective V = objective W - (∫ p in C ×ˢ C, chargeKernel W p.1 p.2 ∂ν.prod ν) / 2 := by
  let G := Function.uncurry (adjacency labels)
  have hG : Measurable G := measurable_adjacency labels hlabels
  have hGsym : ∀ x y, G (x, y) = G (y, x) := adjacency_symm labels
  have hA' : ∀ᵐ p ∂ν.prod ν, W.moment CappedColor.adjacency p = if G p = true then 1 else 0 := by
    filter_upwards [hA] with p hp
    change _ = if adjacency labels p.1 p.2 = true then 1 else 0
    simpa only [adjacency_eq_true_iff] using hp
  obtain ⟨Y, hY, hsym, hbound, hzero, hcharge, htests⟩ :=
    BinaryRepresentative.exists_scalar_representative W hW G hG hGsym hA'
  let V := model labels hlabels C hC hCpos Y hY hbound hsym
  have hzero' : ∀ x y, adjacency labels x y = false → Y (x, y) = 0 :=
    fun x y => hzero (x, y)
  have hwhole : (∫ p, Y p ∂ν.prod ν) / 2 = objective W := by
    unfold objective
    congr 1
    exact integral_congr_ae hcharge
  have hinternal : (∫ p in C ×ˢ C, Y p ∂ν.prod ν) =
      ∫ p in C ×ˢ C, chargeKernel W p.1 p.2 ∂ν.prod ν :=
    integral_congr_ae (ae_restrict_of_ae hcharge)
  refine ⟨V, fullFeasible_model labels hlabels C hC hCpos Y hY hbound hsym hCdust htests,
    adjacency_moment labels hlabels C hC hCpos Y hY hbound hsym, ?_,
    density_model labels hlabels C hC hCpos Y hY hbound hsym W hA hCdust, ?_⟩
  · filter_upwards [atomizedCharge_congr_ae C hCpos Y
      (fun p => chargeKernel W p.1 p.2) hcharge] with p hp
    rw [charge_moment labels hlabels C hC hCpos Y hY hbound hsym hzero']
    exact hp
  · rw [objective_model labels hlabels C hC hCpos Y hY hbound hsym hzero', hwhole, hinternal]
variable [StandardBorelSpace Ω] [NullSingletonClass ν]
theorem objective_sub_internal_le_sq (W : Model Ω ν) (hW : FullFeasible W)
    (labels : Ω → Option ι) (hlabels : Measurable labels)
    (hA : ∀ᵐ p ∂ν.prod ν, W.moment CappedColor.adjacency p =
      if labels p.1 ≠ labels p.2 ∨ labels p.1 = none then 1 else 0)
    (C : Set Ω) (hC : MeasurableSet C) (hCpos : 0 < ν C)
    (hCdust : C ⊆ labels ⁻¹' {none}) (A : ℝ)
    (hclasses : ∀ i, MultipartiteClassMasses.classMass ν labels i ≤ A)
    (hCA : ν.real C ≤ A) :
    objective W - (∫ p in C ×ˢ C, chargeKernel W p.1 p.2 ∂ν.prod ν) / 2 ≤ A ^ 2 := by
  obtain ⟨V, hV, hAdj, _, _, hObj⟩ := exists_model W hW labels hlabels hA C hC hCpos hCdust
  have hparts : ∀ j : ι ⊕ Unit,
      MultipartiteClassMasses.classMass ν (atomizedLabels labels C) j ≤ A := by
    intro j
    cases j with
    | inl i =>
      simpa only [MultipartiteClassMasses.classMass, atomized_old_fiber labels C hCdust] using hclasses i
    | inr u =>
      cases u
      simpa only [MultipartiteClassMasses.classMass, atomized_new_fiber] using hCA
  have h := MultipartiteClassMasses.objective_le_class_bound_sq V hV
    (atomizedLabels labels C) (measurable_atomizedLabels labels hlabels C hC)
    (by
      filter_upwards [] with p
      have hp := hAdj p
      by_cases he : (atomizedLabels labels C) p.1 ≠ (atomizedLabels labels C) p.2 ∨
          (atomizedLabels labels C) p.1 = none <;> simpa only [he, ↓reduceIte] using hp) A hparts
  rwa [hObj] at h
end Erdos1017.CappedModel.DustAtomization
end
end
