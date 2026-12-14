import Conjectures.Erdos.P1017.Part072

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedCuspThreeDominantCopy
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.IndependentAtomCopy
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem missing_pair_integral_le_dominant (G : Ω → Ω → Bool)
    (hG : Measurable (Function.uncurry G)) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (I D P N : Set Ω)
    (hI : MeasurableSet I) (hD : MeasurableSet D) (hP : MeasurableSet P)
    (hID : Disjoint I D) (hPsub : P ⊆ Iᶜ \ D)
    (hYB : ∀ x y, ‖Y x y‖ ≤ 3) (hY1 : ∀ x y, Y x y ≤ 1)
    (hzero : ∀ x y, G x y = false → Y x y = 0)
    (hsym : ∀ x y, Y x y = Y y x) (x y : Ω) (hx : x ∈ D) (hy : y ∈ D)
    (hcommon : ∀ᵐ z ∂μ, z ∈ I → G x z = true ∧ G y z = true)
    (hProw : ∀ᵐ z ∂μ, z ∈ P →
      (G x z = true ↔ x ∈ N) ∧ (G y z = true ↔ y ∈ N)) :
    (∫ z in missingSection G x, Y y z ∂μ) +
      (∫ z in missingSection G y, Y x z ∂μ) ≤
      KernelOperator.composedKernel (μ := μ) (missingBody G Dᶜ) (positiveBody Y Dᶜ) x y +
      KernelOperator.composedKernel (μ := μ) (missingBody G Dᶜ) (positiveBody Y Dᶜ) y x +
      μ.real P * (if (x ∈ N ∧ y ∉ N) ∨ (y ∈ N ∧ x ∉ N) then 1 else 0) +
      μ.real ((Iᶜ \ D) \ P) := by
  let K := positiveBody Y Dᶜ
  let J := missingBody G Dᶜ
  let mask : ℝ := if (x ∈ N ∧ y ∉ N) ∨ (y ∈ N ∧ x ∉ N) then 1 else 0
  let R := (Iᶜ \ D) \ P
  have hR : MeasurableSet R := (hI.compl.diff hD).diff hP
  have hK := measurable_positiveBody Y hY Dᶜ hD.compl
  have hJ := measurable_missingBody G hG Dᶜ hD.compl
  have hrow (u : Ω) : Integrable (Y u) μ := Integrable.of_bound
    (hY.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 3
    (Eventually.of_forall (hYB u))
  have hprod (u v : Ω) : Integrable (fun z => J u z * K z v) μ :=
    Integrable.of_bound
      ((hJ.comp (measurable_const.prodMk measurable_id)).mul
        (hK.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable 1
      (Eventually.of_forall (fun z => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (missingBody_mem G Dᶜ u z).1,
          abs_of_nonneg (positiveBody_mem Y Dᶜ hY1 z v).1]
        exact (mul_le_mul (missingBody_mem G Dᶜ u z).2
          (positiveBody_mem Y Dᶜ hY1 z v).2
          (positiveBody_mem Y Dᶜ hY1 z v).1 zero_le_one).trans_eq (mul_one 1)))
  have htaxP := (integrable_const mask (μ := μ)).indicator hP
  have htaxR := (integrable_const (1 : ℝ) (μ := μ)).indicator hR
  have hprodAdd : Integrable (fun z => J x z * K z y + J y z * K z x) μ :=
    (hprod x y).add (hprod y x)
  have hbound : (∫ z, (missingSection G x).indicator (Y y) z +
      (missingSection G y).indicator (Y x) z ∂μ) ≤
      ∫ z, J x z * K z y + J y z * K z x +
        P.indicator (fun _ => mask) z + R.indicator (fun _ => (1 : ℝ)) z ∂μ := by
    apply integral_mono_ae ((hrow y).indicator (measurableSet_missingSection G hG x) |>.add
      ((hrow x).indicator (measurableSet_missingSection G hG y)))
      ((hprodAdd.add htaxP).add htaxR)
    filter_upwards [hcommon, hProw] with z hz hp
    by_cases hzi : z ∈ I
    · have hzd : z ∉ D := fun h => disjoint_left.mp hID hzi h
      have hzp : z ∉ P := fun h => (hPsub h).1 hzi
      obtain ⟨hGx, hGy⟩ := hz hzi
      simp [J, K, R, missingSection, missingBody, positiveBody, hzi, hzd, hzp, hGx, hGy]
    · by_cases hzd : z ∈ D
      · have hzp : z ∉ P := fun h => (hPsub h).2 hzd
        cases hGx : G x z <;> cases hGy : G y z <;>
          simp [J, K, R, missingSection, missingBody, positiveBody, hx, hy, hzi, hzd,
            hzp, hGx, hGy, hsym z x, hsym z y]
        exact add_le_add (le_max_left _ _) (le_max_left _ _)
      · by_cases hzp : z ∈ P
        · obtain ⟨hpx, hpy⟩ := hp hzp
          have htax : (missingSection G x).indicator (Y y) z +
              (missingSection G y).indicator (Y x) z ≤ mask := by
            cases hGx : G x z <;> cases hGy : G y z
            · have hxN : x ∉ N := fun hn => Bool.false_ne_true (hGx.symm.trans (hpx.mpr hn))
              have hyN : y ∉ N := fun hn => Bool.false_ne_true (hGy.symm.trans (hpy.mpr hn))
              simp [mask, missingSection, hGx, hGy, hxN, hyN, hzero x z hGx, hzero y z hGy]
            · have hxN : x ∉ N := fun hn => Bool.false_ne_true (hGx.symm.trans (hpx.mpr hn))
              have hyN : y ∈ N := hpy.mp hGy
              simpa [mask, missingSection, hGx, hGy, hxN, hyN] using hY1 y z
            · have hxN : x ∈ N := hpx.mp hGx
              have hyN : y ∉ N := fun hn => Bool.false_ne_true (hGy.symm.trans (hpy.mpr hn))
              simpa [mask, missingSection, hGx, hGy, hxN, hyN] using hY1 x z
            · have hxN : x ∈ N := hpx.mp hGx
              have hyN : y ∈ N := hpy.mp hGy
              simp [mask, missingSection, hGx, hGy, hxN, hyN]
          simpa [J, K, R, missingBody, positiveBody, hzi, hzd, hzp] using htax
        · simpa [J, K, R, missingBody, positiveBody, hzi, hzd, hzp] using
            missing_row_tax_le_one G Y hzero hY1 x y z
  have hleft := integral_add ((hrow y).indicator (measurableSet_missingSection G hG x))
    ((hrow x).indicator (measurableSet_missingSection G hG y))
  have hright₁ := integral_add (hprodAdd.add htaxP) htaxR
  have hright₂ := integral_add hprodAdd htaxP
  simp only [Pi.add_apply] at hleft hright₁ hright₂
  rw [hleft, integral_indicator (measurableSet_missingSection G hG x),
    integral_indicator (measurableSet_missingSection G hG y), hright₁, hright₂,
    integral_add (hprod x y) (hprod y x), integral_indicator hP, integral_indicator hR,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one] at hbound
  exact hbound
end Erdos1017.IndependentAtomCopy
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_cusp_three_dominant_copy_row (S : SelectedHighLowStructure W m) (i j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    let P := S.cuspThreeDominantAtom i j
    let D := S.rootNeighborhood i
    let K := IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m) Dᶜ
    let J := IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m) Dᶜ
    ∀ᵐ p ∂μ.prod μ, S.originalAtomMass i * (K p.1 p.2) ^ 2 +
      (2 * (c - m * d) + m - μ.real (S.cuspThreeMissingRegion i \ P)) * K p.1 p.2 ≤
      K p.1 p.2 * (KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
        KernelOperator.composedKernel (μ := μ) J K p.2 p.1) +
      μ.real P * K p.1 p.2 *
        (if (p.1 ∈ S.rootNeighborhood j ∧ p.2 ∉ S.rootNeighborhood j) ∨
          (p.2 ∈ S.rootNeighborhood j ∧ p.1 ∉ S.rootNeighborhood j) then 1 else 0) := by
  let G := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I := {x | S.ρ x = i.val}
  let D := S.rootNeighborhood i
  let P := S.cuspThreeDominantAtom i j
  let K := IndependentAtomCopy.positiveBody Y Dᶜ
  let J := IndependentAtomCopy.missingBody G Dᶜ
  have hY1 : ∀ x y, Y x y ≤ 1 := fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2
  have hswapI := Measure.measurePreserving_swap.quasiMeasurePreserving.ae (S.ae_root_adjacency i hW hd hgap)
  have hrowsI : ∀ᵐ x ∂μ, x ∈ D → ∀ᵐ z ∂μ, z ∈ I → G x z = true := by
    filter_upwards [Measure.ae_ae_of_ae_prod hswapI] with x hx hxd
    filter_upwards [hx] with z hz hzi
    exact (PhysicalRepresentative.adjacency_symm W m x z).trans ((hz hzi).mpr hxd)
  have hswapP := Measure.measurePreserving_swap.quasiMeasurePreserving.ae (S.ae_root_adjacency j hW hd hgap)
  have hrowsP : ∀ᵐ x ∂μ, ∀ᵐ z ∂μ, z ∈ P → (G x z = true ↔ x ∈ S.rootNeighborhood j) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hswapP] with x hx
    filter_upwards [hx] with z hz hzp
    change PhysicalRepresentative.adjacency W m x z = true ↔ _
    rw [PhysicalRepresentative.adjacency_symm W m]
    exact hz hzp.1
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  filter_upwards [S.ae_common_neighborhood_copy_inequality i hW hd hgap,
    Measure.quasiMeasurePreserving_fst.ae hrowsI, Measure.quasiMeasurePreserving_snd.ae hrowsI,
    Measure.quasiMeasurePreserving_fst.ae hrowsP, Measure.quasiMeasurePreserving_snd.ae hrowsP]
    with p hp hx hy hpx hpy
  change μ.real I * (K p.1 p.2) ^ 2 +
    (2 * (c - m * d) + m - μ.real ((Iᶜ \ D) \ P)) * K p.1 p.2 ≤
      K p.1 p.2 * (KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
        KernelOperator.composedKernel (μ := μ) J K p.2 p.1) + μ.real P * K p.1 p.2 *
        (if (p.1 ∈ S.rootNeighborhood j ∧ p.2 ∉ S.rootNeighborhood j) ∨
          (p.2 ∈ S.rootNeighborhood j ∧ p.1 ∉ S.rootNeighborhood j) then 1 else 0)
  by_cases hpos : 0 < K p.1 p.2
  · have hout : p.1 ∈ D ∧ p.2 ∈ D := by
      by_contra h
      simp [K, IndependentAtomCopy.positiveBody, h] at hpos
    have hKeq : K p.1 p.2 = Y p.1 p.2 := by
      have hmax : 0 < max (Y p.1 p.2) 0 := by
        simpa [K, IndependentAtomCopy.positiveBody, hout] using hpos
      have hypos : 0 < Y p.1 p.2 := by
        simpa only [lt_max_iff, lt_self_iff_false, or_false] using hmax
      simp [K, IndependentAtomCopy.positiveBody, hout, max_eq_left hypos.le]
    have hypos : 0 < Y p.1 p.2 := by rwa [hKeq] at hpos
    have hc := hp hout.1 hout.2 hypos
    have hcommon : ∀ᵐ z ∂μ, z ∈ I → G p.1 z = true ∧ G p.2 z = true := by
      filter_upwards [hx hout.1, hy hout.2] with z hx hy hi
      exact ⟨hx hi, hy hi⟩
    have hProw : ∀ᵐ z ∂μ, z ∈ P →
        (G p.1 z = true ↔ p.1 ∈ S.rootNeighborhood j) ∧
        (G p.2 z = true ↔ p.2 ∈ S.rootNeighborhood j) := by
      filter_upwards [hpx, hpy] with z hx hy hp
      exact ⟨hx hp, hy hp⟩
    have hpair := IndependentAtomCopy.missing_pair_integral_le_dominant G
      (PhysicalRepresentative.measurable_adjacency W m) Y
      (PhysicalRepresentative.measurable_charge W m) I D P (S.rootNeighborhood j)
      (S.hfibers i.val i.property).1 (S.measurableSet_rootNeighborhood i)
      (S.measurableSet_cuspThreeDominantAtom i j) (S.rootNeighborhood_disjoint i)
      (fun _ hp => hp.2) (PhysicalRepresentative.charge_bound W m) hY1
      (PhysicalRepresentative.charge_zero_of_nonedge W m) (PhysicalRepresentative.charge_symm W m)
      p.1 p.2 hout.1 hout.2 hcommon hProw
    have hmass : 0 ≤ μ.real (IndependentAtomCopy.missingSection G p.1 ∩
        IndependentAtomCopy.missingSection G p.2) := measureReal_nonneg
    have hbound : μ.real I * K p.1 p.2 + (2 * (c - m * d) + m - μ.real ((Iᶜ \ D) \ P)) ≤
        KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
          KernelOperator.composedKernel (μ := μ) J K p.2 p.1 +
            μ.real P * (if (p.1 ∈ S.rootNeighborhood j ∧ p.2 ∉ S.rootNeighborhood j) ∨
              (p.2 ∈ S.rootNeighborhood j ∧ p.1 ∉ S.rootNeighborhood j) then 1 else 0) := by
      change μ.real I * Y p.1 p.2 + _ - m * μ.real _ ≤ _ at hc
      rw [hKeq]
      dsimp only [J, K] at *
      nlinarith only [hc, hpair, mul_nonpos_of_nonpos_of_nonneg hm.le hmass]
    have h := mul_le_mul_of_nonneg_right hbound hpos.le
    nlinarith only [h]
  · have hzero : K p.1 p.2 = 0 := le_antisymm (le_of_not_gt hpos)
      (IndependentAtomCopy.positiveBody_mem Y Dᶜ hY1 p.1 p.2).1
    rw [hzero]
    simp
theorem cusp_three_dominant_positive_body_trace (S : SelectedHighLowStructure W m) (i j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpositive : 0 < ∫ p : Ω × Ω,
      (IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
        (S.rootNeighborhood i)ᶜ p.1 p.2) ^ 2 ∂μ.prod μ) :
    let P := S.cuspThreeDominantAtom i j
    let U := S.cuspThreeDominantSource i j
    let D := S.rootNeighborhood i
    let N := D ∩ S.rootNeighborhood j
    let K := IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m) Dᶜ
    let J := IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m) Dᶜ
    (S.originalAtomMass i - Real.sqrt (2 * (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ))) *
        (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) +
      (2 * (c - m * d) + m - μ.real (S.cuspThreeMissingRegion i \ P)) *
        (∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ) ≤
      2 * μ.real P * (∫ p in U ×ˢ N, max (PhysicalRepresentative.charge W m p.1 p.2) 0 ∂μ.prod μ) := by
  let G := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let P := S.cuspThreeDominantAtom i j
  let D := S.rootNeighborhood i
  let U := S.cuspThreeDominantSource i j
  let N := D ∩ S.rootNeighborhood j
  let K := IndependentAtomCopy.positiveBody Y Dᶜ
  let J := IndependentAtomCopy.missingBody G Dᶜ
  let T : Ω × Ω → ℝ := fun p => max (Y p.1 p.2) 0
  let Q : Set (Ω × Ω) := {p | (p.1 ∈ S.rootNeighborhood j ∧ p.2 ∉ S.rootNeighborhood j) ∨
    (p.2 ∈ S.rootNeighborhood j ∧ p.1 ∉ S.rootNeighborhood j)}
  let F : Ω × Ω → ℝ := fun p => μ.real P * Q.indicator (Function.uncurry K) p
  have hD : MeasurableSet D := S.measurableSet_rootNeighborhood i
  have hU : MeasurableSet U := S.measurableSet_cuspThreeDominantSource i j
  have hNj := S.measurableSet_rootNeighborhood j
  have hN : MeasurableSet N := hD.inter hNj
  have hQ : MeasurableSet Q := by
    convert (hNj.prod hNj.compl).union (hNj.compl.prod hNj) using 1
    ext p
    simp only [Q, mem_ofPred_eq, mem_union, mem_prod, mem_compl_iff]
    tauto
  have hY := PhysicalRepresentative.measurable_charge W m
  have hY1 : ∀ x y, Y x y ≤ 1 := fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2
  have hK := IndependentAtomCopy.measurable_positiveBody Y hY Dᶜ hD.compl
  have hJ := IndependentAtomCopy.measurable_missingBody G
    (PhysicalRepresentative.measurable_adjacency W m) Dᶜ hD.compl
  have hKB : ∀ x y, ‖K x y‖ ≤ 1 := fun x y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (IndependentAtomCopy.positiveBody_mem Y Dᶜ hY1 x y).1]
    exact (IndependentAtomCopy.positiveBody_mem Y Dᶜ hY1 x y).2
  have hKi : Integrable (Function.uncurry K) (μ.prod μ) :=
    Integrable.of_bound hK.aestronglyMeasurable 1 (Eventually.of_forall (fun p => hKB _ _))
  have hF : Integrable F (μ.prod μ) := (hKi.indicator hQ).const_mul (μ.real P)
  have hT : Measurable T := hY.max measurable_const
  have hTi : Integrable T (μ.prod μ) := Integrable.of_bound hT.aestronglyMeasurable 1
    (Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (hY1 _ _) (by norm_num)))
  have hFint : (∫ p, F p ∂μ.prod μ) =
      2 * μ.real P * (∫ p in U ×ˢ N, T p ∂μ.prod μ) := by
    have he : Q.indicator (Function.uncurry K) =
        (U ×ˢ N).indicator T + (N ×ˢ U).indicator T := by
      funext p
      change Q.indicator (fun p : Ω × Ω => K p.1 p.2) p =
        ((D \ S.rootNeighborhood j) ×ˢ (D ∩ S.rootNeighborhood j)).indicator T p +
          ((D ∩ S.rootNeighborhood j) ×ˢ (D \ S.rootNeighborhood j)).indicator T p
      by_cases hxD : p.1 ∈ D <;> by_cases hyD : p.2 ∈ D <;>
        by_cases hxN : p.1 ∈ S.rootNeighborhood j <;> by_cases hyN : p.2 ∈ S.rootNeighborhood j <;>
        simp [Q, K, T, IndependentAtomCopy.positiveBody, Set.indicator, hxD, hyD, hxN, hyN]
    have hswap : (∫ p in N ×ˢ U, T p ∂μ.prod μ) = ∫ p in U ×ˢ N, T p ∂μ.prod μ := by
      rw [← integral_indicator (hN.prod hU), ← integral_indicator (hU.prod hN)]
      rw [← integral_prod_swap (fun p : Ω × Ω => (U ×ˢ N).indicator T p)]
      apply integral_congr_ae
      exact Eventually.of_forall (fun p => by
        by_cases hx : p.1 ∈ N <;> by_cases hy : p.2 ∈ U <;>
          simp [Set.indicator, hx, hy, T, Y, PhysicalRepresentative.charge_symm W m])
    change (∫ p, μ.real P * Q.indicator (Function.uncurry K) p ∂μ.prod μ) = _
    rw [integral_const_mul, he]
    simp only [Pi.add_apply]
    rw [integral_add (hTi.indicator (hU.prod hN)) (hTi.indicator (hN.prod hU)),
      integral_indicator (hU.prod hN), integral_indicator (hN.prod hU), hswap]
    ring
  have horth : (∫ p : Ω × Ω, J p.1 p.2 * K p.1 p.2 ∂μ.prod μ) = 0 := by
    calc
      _ = ∫ _p : Ω × Ω, (0 : ℝ) ∂μ.prod μ := integral_congr_ae (Eventually.of_forall (fun p =>
        IndependentAtomCopy.missingBody_positiveBody_mul G Y Dᶜ
          (PhysicalRepresentative.charge_zero_of_nonedge W m) p.1 p.2))
      _ = 0 := integral_zero _ _
  have hrow := S.ae_cusp_three_dominant_copy_row i j hW hd hgap
  have htrace := KernelOperator.signed_copy_row_trace_bound_with_tax K J hK hJ
    (IndependentAtomCopy.positiveBody_mem Y Dᶜ hY1)
    (fun x y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (IndependentAtomCopy.missingBody_mem G Dᶜ x y).1]
      exact (IndependentAtomCopy.missingBody_mem G Dᶜ x y).2)
    (IndependentAtomCopy.positiveBody_symm Y Dᶜ (PhysicalRepresentative.charge_symm W m))
    (S.originalAtomMass i) (2 * (c - m * d) + m - μ.real (S.cuspThreeMissingRegion i \ P))
    F hF hpositive horth (by
      filter_upwards [hrow] with p hp
      change S.originalAtomMass i * (K p.1 p.2) ^ 2 +
        (2 * (c - m * d) + m - μ.real (S.cuspThreeMissingRegion i \ P)) * K p.1 p.2 ≤
        K p.1 p.2 * (KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
          KernelOperator.composedKernel (μ := μ) J K p.2 p.1) + μ.real P * K p.1 p.2 *
          (if (p.1 ∈ S.rootNeighborhood j ∧ p.2 ∉ S.rootNeighborhood j) ∨
            (p.2 ∈ S.rootNeighborhood j ∧ p.1 ∉ S.rootNeighborhood j) then 1 else 0) at hp
      simpa [F, Q, Set.indicator, Function.uncurry, mul_assoc] using hp)
  rw [hFint] at htrace
  exact htrace
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspThreeDominantInventory
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem cusp_three_dominant_missing_body_square_le (S : SelectedHighLowStructure W m) (i j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    (∫ p : Ω × Ω, (IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m)
      (S.rootNeighborhood i)ᶜ p.1 p.2) ^ 2 ∂μ.prod μ) ≤
        1 - 2 * d - (S.originalAtomMass i + μ.real (S.cuspThreeDominantAtom i j)) ^ 2 := by
  let G := PhysicalRepresentative.adjacency W m
  let I := {x | S.ρ x = i.val}
  let P := S.cuspThreeDominantAtom i j
  let B := I ∪ P
  let D := S.rootNeighborhood i
  let J := IndependentAtomCopy.missingBody G Dᶜ
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hP : MeasurableSet P := S.measurableSet_cuspThreeDominantAtom i j
  have hB : MeasurableSet B := hI.union hP
  have hIP : Disjoint I P := disjoint_left.mpr (fun _ hi hp => hp.2.1 hi)
  have hBD : Disjoint B D := disjoint_left.mpr (fun _ hb hd => hb.elim
    (fun hi => disjoint_left.mp (S.rootNeighborhood_disjoint i) hi hd) (fun hp => hp.2.2 hd))
  have hD : MeasurableSet D := S.measurableSet_rootNeighborhood i
  have hcross : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ P → G p.1 p.2 = false := by
    filter_upwards [S.ae_root_adjacency i hW hd hgap] with p hp hi hj
    exact Bool.eq_false_iff.mpr (fun ha => hj.2.2 ((hp hi).mp ha))
  have hindependent : ∀ᵐ p ∂μ.prod μ, p.1 ∈ B → p.2 ∈ B → G p.1 p.2 = false := by
    filter_upwards [S.ae_root_fiber_physical_independent i hW hd hgap,
      S.ae_root_fiber_physical_independent j hW hd hgap, hcross,
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hcross] with p hi hj hc hc' hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hi hx hy
    · exact hc hx hy
    · exact (PhysicalRepresentative.adjacency_symm W m _ _).trans (hc' hy hx)
    · exact hj hx.1 hy.1
  have hJ := IndependentAtomCopy.measurable_missingBody G
    (PhysicalRepresentative.measurable_adjacency W m) Dᶜ hD.compl
  have hJsq : Integrable (fun p : Ω × Ω => (J p.1 p.2) ^ 2) (μ.prod μ) :=
    Integrable.of_bound (hJ.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall (fun p => by
        dsimp [J, IndependentAtomCopy.missingBody]
        split_ifs <;> norm_num))
  have hII := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hB.prod hB)
  have hG : Integrable (fun p : Ω × Ω => if G p.1 p.2 = true then (1 : ℝ) else 0)
      (μ.prod μ) := Integrable.of_bound
    (Measurable.ite ((PhysicalRepresentative.measurable_adjacency W m)
      (measurableSet_singleton true)) measurable_const measurable_const).aestronglyMeasurable 1
    (Eventually.of_forall (fun p => by split_ifs <;> norm_num))
  have hpoint : ∀ᵐ p ∂μ.prod μ, (J p.1 p.2) ^ 2 +
      (B ×ˢ B).indicator (fun _ => (1 : ℝ)) p ≤
      1 - (if G p.1 p.2 = true then (1 : ℝ) else 0) := by
    filter_upwards [hindependent] with p hp
    by_cases hxi : p.1 ∈ B
    · by_cases hyi : p.2 ∈ B
      · have hxd : p.1 ∉ D := fun h => Set.disjoint_left.mp hBD hxi h
        have hzero : G p.1 p.2 = false := hp hxi hyi
        simp [J, IndependentAtomCopy.missingBody, hxi, hyi, hxd, hzero]
      · cases hxy : G p.1 p.2 <;> by_cases hxd : p.1 ∈ D <;>
          by_cases hyd : p.2 ∈ D <;>
          simp [J, IndependentAtomCopy.missingBody, hxi, hyi, hxd, hyd, hxy]
    · cases hxy : G p.1 p.2 <;> by_cases hxd : p.1 ∈ D <;>
        by_cases hyd : p.2 ∈ D <;>
        simp [J, IndependentAtomCopy.missingBody, hxi, hxd, hyd, hxy]
  have hbound := integral_mono_ae (hJsq.add hII) ((integrable_const 1).sub hG) hpoint
  simp only [Pi.add_apply, Pi.sub_apply] at hbound
  rw [integral_add hJsq hII, integral_indicator (hB.prod hB), setIntegral_const,
    smul_eq_mul, mul_one, measureReal_prod_prod,
    integral_sub (integrable_const 1) hG, integral_const, probReal_univ, smul_eq_mul, mul_one]
    at hbound
  have hdensity := PhysicalRepresentative.density_eq W m
    (hW.strict_gap_structure hd hgap).strict_support
  rw [hW.density_eq] at hdensity
  unfold FiniteCappedSamplingCost.physicalDensity at hdensity
  have hmass : μ.real B = S.originalAtomMass i + μ.real P := by
    exact measureReal_union hIP hP
  rw [hmass] at hbound
  dsimp only [G] at hbound
  nlinarith only [hbound, hdensity]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem cusp_three_dominant_body_moments (S : SelectedHighLowStructure W m) (i j : S.I) :
    let D := S.rootNeighborhood i
    let U := S.cuspThreeDominantSource i j
    let N := D ∩ S.rootNeighborhood j
    let K := IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m) Dᶜ
    let X := ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ
    let L := ∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ
    let C := ∫ p in U ×ˢ N, max (PhysicalRepresentative.charge W m p.1 p.2) 0 ∂μ.prod μ
    let R := ∫ p in U ×ˢ D, max (PhysicalRepresentative.charge W m p.1 p.2) 0 ∂μ.prod μ
    0 ≤ X ∧ 0 ≤ L ∧ 0 ≤ C ∧ 0 ≤ R ∧ R + C ≤ L ∧ 2 * C ≤ L ∧
      L ^ 2 ≤ X ∧ 2 * C ^ 2 ≤ μ.real U * μ.real N * X := by
  let Y := PhysicalRepresentative.charge W m
  let D := S.rootNeighborhood i
  let U := D \ S.rootNeighborhood j
  let N := D ∩ S.rootNeighborhood j
  let K := IndependentAtomCopy.positiveBody Y Dᶜ
  let T : Ω × Ω → ℝ := fun p => max (Y p.1 p.2) 0
  let X := ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ
  let L := ∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ
  let C := ∫ p in U ×ˢ N, T p ∂μ.prod μ
  let R := ∫ p in U ×ˢ D, T p ∂μ.prod μ
  have hD : MeasurableSet D := S.measurableSet_rootNeighborhood i
  have hNj := S.measurableSet_rootNeighborhood j
  have hU : MeasurableSet U := hD.diff hNj
  have hN : MeasurableSet N := hD.inter hNj
  have hUN : Disjoint U N := disjoint_left.mpr (fun _ hu hn => hu.2 hn.2)
  have hY := PhysicalRepresentative.measurable_charge W m
  have hY1 : ∀ x y, Y x y ≤ 1 := fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2
  have hKm := IndependentAtomCopy.measurable_positiveBody Y hY Dᶜ hD.compl
  have hK01 := IndependentAtomCopy.positiveBody_mem Y Dᶜ hY1
  have hKB : ∀ x y, ‖K x y‖ ≤ 1 := fun x y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hK01 x y).1]
    exact (hK01 x y).2
  have hKl : MemLp (fun p : Ω × Ω => K p.1 p.2) 2 (μ.prod μ) :=
    MemLp.of_bound hKm.aestronglyMeasurable 1 (Eventually.of_forall (fun p => hKB _ _))
  have hKi := hKl.integrable (by norm_num)
  have hTi : Integrable T (μ.prod μ) := Integrable.of_bound
    (hY.max measurable_const).aestronglyMeasurable 1 (Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (hY1 _ _) (by norm_num)))
  have hswap : (∫ p in N ×ˢ U, T p ∂μ.prod μ) = C := by
    rw [← integral_indicator (hN.prod hU)]
    dsimp only [C]
    rw [← integral_indicator (hU.prod hN), ← integral_prod_swap (fun p : Ω × Ω => (U ×ˢ N).indicator T p)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun p => by
      by_cases hx : p.1 ∈ N <;> by_cases hy : p.2 ∈ U <;>
        simp [Set.indicator, hx, hy, T, Y, PhysicalRepresentative.charge_symm W m])
  have hRC : R + C ≤ L := by
    have hp : ∀ p : Ω × Ω, (U ×ˢ D).indicator T p + (N ×ˢ U).indicator T p ≤ K p.1 p.2 := by
      intro p
      by_cases hxD : p.1 ∈ D <;> by_cases hyD : p.2 ∈ D <;>
        by_cases hxN : p.1 ∈ S.rootNeighborhood j <;> by_cases hyN : p.2 ∈ S.rootNeighborhood j <;>
        simp [U, N, K, T, IndependentAtomCopy.positiveBody, Set.indicator, hxD, hyD, hxN, hyN]
    have hb := integral_mono_ae ((hTi.indicator (hU.prod hD)).add (hTi.indicator (hN.prod hU)))
      hKi (Eventually.of_forall hp)
    simp only [Pi.add_apply] at hb
    rw [integral_add (hTi.indicator (hU.prod hD)) (hTi.indicator (hN.prod hU)),
      integral_indicator (hU.prod hD), integral_indicator (hN.prod hU), hswap] at hb
    exact hb
  have hCR : C ≤ R := by
    have hp : ∀ p : Ω × Ω, (U ×ˢ N).indicator T p ≤ (U ×ˢ D).indicator T p := by
      intro p
      by_cases hxD : p.1 ∈ D <;> by_cases hyD : p.2 ∈ D <;>
        by_cases hxN : p.1 ∈ S.rootNeighborhood j <;> by_cases hyN : p.2 ∈ S.rootNeighborhood j <;>
        simp [U, N, T, Set.indicator, hxD, hyD, hxN, hyN]
    have hb := integral_mono_ae (hTi.indicator (hU.prod hN)) (hTi.indicator (hU.prod hD))
      (Eventually.of_forall hp)
    rwa [integral_indicator (hU.prod hN), integral_indicator (hU.prod hD)] at hb
  have hLsq : L ^ 2 ≤ X := by
    have hone : MemLp (fun _p : Ω × Ω => (1 : ℝ)) 2 (μ.prod μ) :=
      MemLp.of_bound measurable_const.aestronglyMeasurable 1 (Eventually.of_forall (fun _ => by norm_num))
    simpa only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul, one_mul] using
      KernelOperator.integral_mul_sq_le (fun p : Ω × Ω => K p.1 p.2) (fun _ => (1 : ℝ)) hKl hone
  have hCauchy : 2 * C ^ 2 ≤ μ.real U * μ.real N * X := by
    let B := (U ×ˢ N) ∪ (N ×ˢ U)
    let f : Ω × Ω → ℝ := B.indicator (fun _ => 1)
    have hB : MeasurableSet B := (hU.prod hN).union (hN.prod hU)
    have hdis : Disjoint (U ×ˢ N) (N ×ˢ U) :=
      disjoint_left.mpr (fun _ hp hq => disjoint_left.mp hUN hp.1 hq.1)
    have hfl : MemLp f 2 (μ.prod μ) := MemLp.of_bound
      (measurable_const.indicator hB).aestronglyMeasurable 1
      (Eventually.of_forall (fun p => by by_cases hp : p ∈ B <;> simp [f, hp]))
    have hfsq : (∫ p, (f p) ^ 2 ∂μ.prod μ) = 2 * (μ.real U * μ.real N) := by
      have he : (fun p => (f p) ^ 2) = B.indicator (fun _ => (1 : ℝ)) := by
        funext p
        by_cases hp : p ∈ B <;> simp [f, Set.indicator, hp]
      rw [he, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_union hdis (hN.prod hU), measureReal_prod_prod, measureReal_prod_prod]
      ring
    have hpair : (∫ p : Ω × Ω, K p.1 p.2 * f p ∂μ.prod μ) = 2 * C := by
      have he : (fun p : Ω × Ω => K p.1 p.2 * f p) =
          (U ×ˢ N).indicator T + (N ×ˢ U).indicator T := by
        funext p
        by_cases hxD : p.1 ∈ D <;> by_cases hyD : p.2 ∈ D <;>
          by_cases hxN : p.1 ∈ S.rootNeighborhood j <;> by_cases hyN : p.2 ∈ S.rootNeighborhood j <;>
          simp [f, B, U, N, K, T, IndependentAtomCopy.positiveBody, Set.indicator, hxD, hyD, hxN, hyN]
      rw [he]
      change (∫ p, (U ×ˢ N).indicator T p + (N ×ˢ U).indicator T p ∂μ.prod μ) = 2 * C
      rw [integral_add (hTi.indicator (hU.prod hN)) (hTi.indicator (hN.prod hU)),
        integral_indicator (hU.prod hN), integral_indicator (hN.prod hU), hswap]
      dsimp only [C]
      ring
    have hb := KernelOperator.integral_mul_sq_le (fun p : Ω × Ω => K p.1 p.2) f hKl hfl
    rw [hfsq, hpair] at hb
    change (2 * C) ^ 2 ≤ X * (2 * (μ.real U * μ.real N)) at hb
    nlinarith only [hb]
  change 0 ≤ X ∧ 0 ≤ L ∧ 0 ≤ C ∧ 0 ≤ R ∧ R + C ≤ L ∧ 2 * C ≤ L ∧
    L ^ 2 ≤ X ∧ 2 * C ^ 2 ≤ μ.real U * μ.real N * X
  exact ⟨integral_nonneg (fun _ => sq_nonneg _), integral_nonneg (fun p => (hK01 p.1 p.2).1),
    integral_nonneg (fun _ => le_max_right _ _), integral_nonneg (fun _ => le_max_right _ _),
    hRC, by linarith only [hRC, hCR], hLsq, hCauchy⟩
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem cusp_three_dominant_masses (S : SelectedHighLowStructure W m) (i j : S.I) :
    let P := S.cuspThreeDominantAtom i j
    let J := S.cuspThreeMissingRegion i
    let N := S.rootNeighborhood i ∩ S.rootNeighborhood j
    μ.real P + μ.real (J \ P) = μ.real J ∧
      μ.real N ≤ 1 - S.originalAtomMass i - μ.real P := by
  let I := {x | S.ρ x = i.val}
  let P := S.cuspThreeDominantAtom i j
  let J := S.cuspThreeMissingRegion i
  let N := S.rootNeighborhood i ∩ S.rootNeighborhood j
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hP : MeasurableSet P := S.measurableSet_cuspThreeDominantAtom i j
  have hIP : Disjoint I P := disjoint_left.mpr (fun _ hi hp => hp.2.1 hi)
  have hPsub : P ⊆ J := fun _ hp => hp.2
  have hpart := measureReal_inter_add_sdiff (μ := μ) (s := J) hP
  rw [inter_eq_right.mpr hPsub] at hpart
  have hNsub : N ⊆ (I ∪ P)ᶜ := by
    intro x hx hn
    rcases hn with hi | hp
    · exact disjoint_left.mp (S.rootNeighborhood_disjoint i) hi hx.1
    · exact hp.2.2 hx.1
  have hn := measureReal_mono (μ := μ) hNsub
  rw [measureReal_compl (hI.union hP), probReal_univ, measureReal_union hIP hP] at hn
  refine ⟨hpart, ?_⟩
  change μ.real N ≤ 1 - μ.real I - μ.real P
  simpa only [sub_add_eq_sub_sub] using hn
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspThreeZeroExterior
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem no_integer_row_above_two_thirds {j : ℕ} {b e ell : ℝ}
    (hj : 2 ≤ j) (hb : 0 < b) (hell : 2 / 3 < ell)
    (hfirst : ((j : ℝ) - 1) * b ≤ e)
    (hrow : b * (1 - 2 / ((j : ℝ) + 1)) =
      e * (ell - 2 / ((j : ℝ) * ((j : ℝ) + 1)))) : False := by
  have hJ : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hJ0 : (0 : ℝ) < j := by linarith
  have hJ1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hden : (0 : ℝ) < (j : ℝ) * ((j : ℝ) + 1) := mul_pos hJ0 hJ1
  have hrow' : b * (j : ℝ) * (j - 1) =
      e * ((j : ℝ) * (j + 1) * ell - 2) := by
    have h := congrArg (fun x : ℝ => x * ((j : ℝ) * (j + 1))) hrow
    field_simp at h
    nlinarith only [h]
  have hcoef : (j : ℝ) < (j : ℝ) * (j + 1) * ell - 2 := by
    have hstrict := mul_lt_mul_of_pos_left hell hden
    have hpoly := mul_nonneg (sub_nonneg.mpr hJ)
      (show 0 ≤ 2 * (j : ℝ) + 3 by linarith)
    nlinarith only [hstrict, hpoly]
  have hleft : 0 < ((j : ℝ) - 1) * b := mul_pos (by linarith) hb
  have hbound := mul_le_mul_of_nonneg_right hfirst
    (show 0 ≤ (j : ℝ) * (j + 1) * ell - 2 by linarith)
  have hstrict := mul_lt_mul_of_pos_left hcoef hleft
  nlinarith only [hrow', hbound, hstrict]
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_cusp_three_zero_body_zero_exterior
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) (hdk : d = 4 / 9)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hatoms : ∀ u : S.I, u = r ∨ u = a) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by rw [hdk]; norm_num
  obtain ⟨j, hj, hlo, _, V, m', hV, hmom, _⟩ :=
    S.exists_covered_zero_explicit_optimum r a hW hd hgap hpair hzero hR hE hatoms
  let label := S.coveredZeroBoundaryLabel r a
  let A := μ.real (label ⁻¹' {0})
  let B := μ.real (label ⁻¹' {1})
  let E := μ.real (label ⁻¹' {2})
  let I := label ⁻¹' {1}
  have hlabel := S.measurable_coveredZeroBoundaryLabel r a
  have hpos := S.coveredZeroBoundaryLabel_fibers_positive r a hpair.1 hatoms
    (hE.trans_le (measure_mono sdiff_subset))
  obtain ⟨_, hB, hD⟩ := S.coveredZeroBoundaryLabel_fibers r a hpair.1 hatoms
  have hb : 0 < B := ENNReal.toReal_pos (hpos 1).ne' (measure_ne_top _ _)
  have hfirst : ((j : ℝ) - 1) * B ≤ E := by simpa only [B, E, label, hB, hD] using hlo
  have hglobalV : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
      FullFeasible T → objective T - benchmark (density T) ≤
        objective V - benchmark (density V) := by
    intro ν _ T hT
    simpa only [hW.objective_eq, hW.density_eq, hV.objective_eq, hV.density_eq] using
      hglobal ν T hT
  have hI : MeasurableSet I := hlabel (measurableSet_singleton 1)
  have hind : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict I),
      adjacencyKernel V p.1 p.2 = 0 := by
    rw [Measure.prod_restrict]
    apply (ae_restrict_iff' (hI.prod hI)).mpr
    exact Eventually.of_forall (fun p hp => by
      have hi : S.coveredZeroBoundaryLabel r a p.1 = 1 := hp.1
      have hj : S.coveredZeroBoundaryLabel r a p.2 = 1 := hp.2
      change V.moment CappedColor.adjacency p = 0
      simp [(hmom p).1, hi, hj, CoveredZeroExterior.blockAdjacency])
  obtain ⟨_, hell, _, _, _, hmassB, _, _⟩ :=
    hV.cusp_independent_set_contact_guards 3 (by omega) (by norm_num; exact hdk)
      hgap hglobalV I hI hind
  have hbcap : B ≤ 1 / 3 := by simpa only [I, B, Nat.cast_ofNat] using hmassB
  obtain ⟨hAE, hBA⟩ := CoveredZeroExterior.stationary_row_differences hV label hlabel hpos
    (CoveredZeroExterior.explicitDual j) hmom
  by_cases hjone : j = 1
  · subst j
    norm_num [CoveredZeroExterior.explicitDual] at hBA
    have hmass : A + B + E = 1 := CoveredZeroExterior.block_mass label hlabel
    have hrow : (A - B + E) * (1 - m') = 0 := by
      dsimp only [A, B, E]
      nlinarith only [hBA]
    have hfactor : 1 - m' ≠ 0 := by linarith [hell.1]
    have hbalance := (mul_eq_zero.mp hrow).resolve_right hfactor
    linarith
  · apply no_integer_row_above_two_thirds (ell := -m') (by omega) hb
      (by linarith [hell.1]) hfirst
    simpa only [CoveredZeroExterior.explicitDual, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons] using hAE
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspThreeENull
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_cusp_three_zero_body_two_neighbor
    (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hdk : d = 4 / 9)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a)) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a)
    (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by rw [hdk]; norm_num
  obtain ⟨hy, V, hV, hmom, hphysical, _⟩ :=
    S.exists_covered_two_neighbor_entry r a z1 z2 hW hd hgap hpair hzero hE hR
      hz1r hz1a hz2r hz2a hz12 hatoms
  have hslope (U : Model Ω μ) (m' : ℝ) (hU : FullStationaryClass d c U m') :
      1 / 2 < -m' := by
    have hglobalU : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
        FullFeasible T → objective T - benchmark (density T) ≤
          objective U - benchmark (density U) := by
      intro ν _ T hT
      simpa only [hW.objective_eq, hW.density_eq, hU.objective_eq, hU.density_eq] using
        hglobal ν T hT
    obtain ⟨_, _, hell, _⟩ := hU.cusp_contact_parameters 3 (by omega)
      (by norm_num; exact hdk) hgap hglobalU
    linarith [hell.1]
  have hD : 0 < μ S.D := hR.trans_le (measure_mono inter_subset_left)
  exact CoveredTwoExteriorNeighbor.no_optimum_of_own_half_slope hV hd hgap hslope hphysical
    (S.coveredTwoBoundaryLabel r a z1) (S.measurable_coveredTwoBoundaryLabel r a z1)
    (S.coveredTwoBoundaryLabel_fibers_positive r a z1 z2 hpair.1
      hz1r hz1a hz2r hz2a hz12 hatoms hD)
    (S.coveredTwoBoundaryEntry r a z1) hy hmom
theorem no_cusp_three_zero_body_E_null_of_R_positive
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hdk : d = 4 / 9)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a)) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by rw [hdk]; norm_num
  obtain ⟨_, hell, _, _, _, _, hratio, _⟩ :=
    S.cusp_atom_contact_guards r hW 3 (by omega) (by norm_num; exact hdk) hgap hglobal
  have hD : 0 < μ S.D := hR.trans_le (measure_mono inter_subset_left)
  by_cases hfirst : ∃ z1 : S.I, z1 ≠ r ∧ z1 ≠ a
  · obtain ⟨z1, hz1r, hz1a⟩ := hfirst
    by_cases hsecond : ∃ z2 : S.I, z2 ≠ r ∧ z2 ≠ a ∧ z2 ≠ z1
    · obtain ⟨z2, hz2r, hz2a, hz21⟩ := hsecond
      have hatoms := S.covered_boundary_atoms_eq_four true r a z1 z2 hW hd hgap hpair
        hzero hD (by simpa using hE) (by linarith [hell.1]) hratio
        (Ne.symm hz1r) (Ne.symm hz1a) (Ne.symm hz2r) (Ne.symm hz2a) (Ne.symm hz21)
      exact S.no_cusp_three_zero_body_two_neighbor r a z1 z2 hW hdk hgap hglobal
        hpair hzero hE hR hz1r hz1a hz2r hz2a (Ne.symm hz21) hatoms
    · have hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 := by
        intro u
        by_cases hur : u = r
        · exact Or.inl hur
        by_cases hua : u = a
        · exact Or.inr (Or.inl hua)
        have huz : u = z1 := by
          by_contra hn
          exact hsecond ⟨u, hur, hua, hn⟩
        exact Or.inr (Or.inr huz)
      exact S.not_coveredNeighbor_boundary r a z1 hW hd hgap hpair hzero hE hatoms
  · have hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = r := by
      intro u
      by_cases hur : u = r
      · exact Or.inl hur
      have hua : u = a := by
        by_contra hn
        exact hfirst ⟨u, hur, hn⟩
      exact Or.inr (Or.inl hua)
    exact S.not_coveredNeighbor_boundary r a r hW hd hgap hpair hzero hE hatoms
theorem no_cusp_three_zero_body_E_null
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hdk : d = 4 / 9)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hE : μ (S.D \ S.rootNeighborhood a) = 0) : False := by
  by_cases hR : μ (S.D ∩ S.rootNeighborhood a) = 0
  · have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by rw [hdk]; norm_num
    obtain ⟨_, hell, _, _, _, _, hratio, _⟩ :=
      S.cusp_atom_contact_guards r hW 3 (by omega) (by norm_num; exact hdk) hgap hglobal
    have hD : μ S.D = 0 := by
      have hparts : S.D = (S.D ∩ S.rootNeighborhood a) ∪
          (S.D \ S.rootNeighborhood a) := (inter_union_sdiff _ _).symm
      apply le_antisymm _ zero_le
      calc
        μ S.D = μ ((S.D ∩ S.rootNeighborhood a) ∪ (S.D \ S.rootNeighborhood a)) :=
          congrArg μ hparts
        _ ≤ μ (S.D ∩ S.rootNeighborhood a) + μ (S.D \ S.rootNeighborhood a) :=
          measure_union_le _ _
        _ = 0 := by rw [hR, hE, add_zero]
    exact S.not_covered_null_diffuse r a hW hd hgap hpair (by linarith [hell.1]) hzero hD hratio
  · exact S.no_cusp_three_zero_body_E_null_of_R_positive r a hW hdk hgap hglobal
      hpair hzero hE (pos_iff_ne_zero.mpr hR)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspThreeRNull
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_cusp_three_zero_body_one_exterior
    (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hdk : d = 4 / 9)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by rw [hdk]; norm_num
  obtain ⟨hy, V, hV, hmom, hphysical, _⟩ :=
    S.exists_covered_one_exterior_entry r a z hW hd hgap hpair hzero hR hE hzr hza hatoms
  have hslope (U : Model Ω μ) (m' : ℝ) (hU : FullStationaryClass d c U m') :
      1 / 2 < -m' := by
    have hglobalU : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
        FullFeasible T → objective T - benchmark (density T) ≤
          objective U - benchmark (density U) := by
      intro ν _ T hT
      simpa only [hW.objective_eq, hW.density_eq, hU.objective_eq, hU.density_eq] using
        hglobal ν T hT
    obtain ⟨_, _, hell, _⟩ := hU.cusp_contact_parameters 3 (by omega)
      (by norm_num; exact hdk) hgap hglobalU
    linarith [hell.1]
  have hD : 0 < μ S.D := hE.trans_le (measure_mono sdiff_subset)
  exact CoveredOneExterior.no_optimum_of_own_half_slope hV hd hgap hslope hphysical
    (S.coveredBoundaryLabel r a) (S.measurable_coveredBoundaryLabel r a)
    (S.coveredBoundaryLabel_fibers_positive r a z hpair.1 hzr hza hatoms hD)
    (S.coveredBoundaryEntry r a) hy hmom
theorem no_cusp_three_zero_body_two_exterior
    (S : SelectedHighLowStructure W m) (r a z1 z2 : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hdk : d = 4 / 9)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hz1r : z1 ≠ r) (hz1a : z1 ≠ a)
    (hz2r : z2 ≠ r) (hz2a : z2 ≠ a) (hz12 : z1 ≠ z2)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 ∨ u = z2) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by rw [hdk]; norm_num
  obtain ⟨hy, V, hV, hmom, hphysical, _⟩ :=
    S.exists_covered_two_exterior_entry r a z1 z2 hW hd hgap hpair hzero hR hE
      hz1r hz1a hz2r hz2a hz12 hatoms
  have hslope (U : Model Ω μ) (m' : ℝ) (hU : FullStationaryClass d c U m') :
      1 / 2 < -m' := by
    have hglobalU : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
        FullFeasible T → objective T - benchmark (density T) ≤
          objective U - benchmark (density U) := by
      intro ν _ T hT
      simpa only [hW.objective_eq, hW.density_eq, hU.objective_eq, hU.density_eq] using
        hglobal ν T hT
    obtain ⟨_, _, hell, _⟩ := hU.cusp_contact_parameters 3 (by omega)
      (by norm_num; exact hdk) hgap hglobalU
    linarith [hell.1]
  have hD : 0 < μ S.D := hE.trans_le (measure_mono sdiff_subset)
  exact CoveredTwoExterior.no_optimum_of_own_half_slope hV hd hgap hslope hphysical
    (S.coveredTwoBoundaryLabel r a z1) (S.measurable_coveredTwoBoundaryLabel r a z1)
    (S.coveredTwoBoundaryLabel_fibers_positive r a z1 z2 hpair.1
      hz1r hz1a hz2r hz2a hz12 hatoms hD)
    (S.coveredTwoBoundaryEntry r a z1) hy hmom
theorem no_cusp_three_zero_body_R_null_of_E_positive
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hdk : d = 4 / 9)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0)
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by rw [hdk]; norm_num
  obtain ⟨_, hell, _, _, _, _, hratio, _⟩ :=
    S.cusp_atom_contact_guards r hW 3 (by omega) (by norm_num; exact hdk) hgap hglobal
  have hD : 0 < μ S.D := hE.trans_le (measure_mono sdiff_subset)
  by_cases hfirst : ∃ z1 : S.I, z1 ≠ r ∧ z1 ≠ a
  · obtain ⟨z1, hz1r, hz1a⟩ := hfirst
    by_cases hsecond : ∃ z2 : S.I, z2 ≠ r ∧ z2 ≠ a ∧ z2 ≠ z1
    · obtain ⟨z2, hz2r, hz2a, hz21⟩ := hsecond
      have hatoms := S.covered_boundary_atoms_eq_four false r a z1 z2 hW hd hgap hpair
        hzero hD (by simpa using hR) (by linarith [hell.1]) hratio
        (Ne.symm hz1r) (Ne.symm hz1a) (Ne.symm hz2r) (Ne.symm hz2a) (Ne.symm hz21)
      exact S.no_cusp_three_zero_body_two_exterior r a z1 z2 hW hdk hgap hglobal
        hpair hzero hR hE hz1r hz1a hz2r hz2a (Ne.symm hz21) hatoms
    · have hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z1 := by
        intro u
        by_cases hur : u = r
        · exact Or.inl hur
        by_cases hua : u = a
        · exact Or.inr (Or.inl hua)
        have huz : u = z1 := by
          by_contra hn
          exact hsecond ⟨u, hur, hua, hn⟩
        exact Or.inr (Or.inr huz)
      exact S.no_cusp_three_zero_body_one_exterior r a z1 hW hdk hgap hglobal
        hpair hzero hR hE hz1r hz1a hatoms
  · have hatoms : ∀ u : S.I, u = r ∨ u = a := by
      intro u
      by_cases hur : u = r
      · exact Or.inl hur
      have hua : u = a := by
        by_contra hn
        exact hfirst ⟨u, hur, hn⟩
      exact Or.inr hua
    exact S.no_cusp_three_zero_body_zero_exterior r a hW hdk hgap hglobal
      hpair hzero hR hE hatoms
theorem no_cusp_three_zero_body_R_null
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hdk : d = 4 / 9)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : μ (S.D ∩ S.rootNeighborhood a) = 0) : False := by
  by_cases hE : μ (S.D \ S.rootNeighborhood a) = 0
  · exact S.no_cusp_three_zero_body_E_null r a hW hdk hgap hglobal
      hpair hzero hE
  · exact S.no_cusp_three_zero_body_R_null_of_E_positive r a hW hdk hgap hglobal
      hpair hzero hR (pos_iff_ne_zero.mpr hE)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspThreePositiveRegions
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_cusp_three_zero_body_of_two_atoms
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hdk : d = 4 / 9)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hatoms : ∀ u : S.I, u = r ∨ u = a) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by rw [hdk]; norm_num
  let label := S.coveredFourLabel a
  have hlabel : Measurable label := S.measurable_coveredFourLabel a
  have hpositive : ∀ i, 0 < μ (label ⁻¹' {i}) :=
    S.coveredFourLabel_fibers_positive r a hpair.1 hatoms hR hE
  obtain ⟨hA, hB, hRl, hEl⟩ := S.coveredFourLabel_fibers r a hpair.1 hatoms
  let aMass := μ.real (label ⁻¹' {0})
  let bMass := μ.real (label ⁻¹' {1})
  let uMass := μ.real (label ⁻¹' {2})
  let eMass := μ.real (label ⁻¹' {3})
  have hpos (i : Fin 4) : 0 < μ.real (label ⁻¹' {i}) :=
    ENNReal.toReal_pos (hpositive i).ne' (measure_ne_top _ _)
  have hb : 0 < bMass := hpos 1
  have hu : 0 < uMass := hpos 2
  have he : 0 < eMass := hpos 3
  obtain ⟨V, hV, hmom, hphysical, hh, hx, hentryValue⟩ :=
    S.exists_covered_four_region_entry r a hW hd hgap hpair hzero hR hE hatoms
  have hrows := TwoAtomCountGate.fourRegionShiftedRows_of_block_stationary
    hV label hlabel hpositive (S.coveredEntry r a) hmom
  obtain ⟨hAR, _, _, _, hBE, _⟩ := TwoAtomCountGate.own_block_present_floors
    hV hd hgap label hpositive (S.coveredEntry r a) hmom
  have hab : aMass < bMass := hrows.a_lt_b hh hu.le he (by linarith) hBE
  have hweak : uMass ≤ bMass := by
    change μ.real (label ⁻¹' {2}) ≤ μ.real (label ⁻¹' {1})
    rw [hRl, hB]
    exact S.covered_R_mass_le_root r a hW hd hgap hpair hzero
  have hbu : uMass < bMass := TwoAtomCountGate.u_lt_b_of_fullStationaryClass
    hV hd hgap hphysical label hlabel hpositive (S.coveredEntry r a) hx hh hmom hweak
  have hopt : objective V = FractionalGraph.densityLimit (density V) := by
    rw [hV.objective_eq, hV.density_eq]
    exact hV.optimal
  have hmax (x : TwoAtomCountGate.Coefficients) (hx : x ∈ TwoAtomCountGate.feasible) :
      TwoAtomCountGate.objective aMass bMass uMass eMass x ≤ c := by
    have h := TwoAtomCountGate.block_objective_le_full_optimum V hopt label hlabel
      (Eventually.of_forall (fun p => (hmom p).1)) x hx
    rwa [hV.objective_eq] at h
  have hentryCost : TwoAtomCountGate.objective aMass bMass uMass eMass
      (S.coveredEntry r a) = c := by
    dsimp only [aMass, bMass, uMass, eMass, label]
    rw [hA, hB, hRl, hEl]
    exact hentryValue
  have hgraph := S.ae_covered_four_graph r a hW hd hgap hpair hzero hatoms
  obtain ⟨P, hdata⟩ := S.exists_covered_active_tight_moment_data r a hW hd hgap
    hpair hzero hR hE label hlabel hA hB hRl hEl hgraph
  apply TwoAtomCountGate.no_optimal_face_with_own_rows_moments hab hb hu he hbu
    ⟨S.coveredEntry r a, ⟨hx, hentryCost⟩, hh⟩ hmax
  intro x hx hh
  obtain ⟨U, m', hU, hmomU, _, _⟩ :=
    TwoAtomCountGate.exists_active_block_fullStationaryClass V hV.full hopt hphysical
      (by rwa [hV.density_eq]) (by rwa [hV.density_eq, hV.objective_eq])
      label hlabel hpositive (TwoAtomCountGate.blockCharge (S.coveredEntry r a))
      (Eventually.of_forall hmom) x hx.1
      (by simpa only [hV.objective_eq] using hx.2)
  have hU' : FullStationaryClass d c U m' := by
    rwa [hV.density_eq, hV.objective_eq] at hU
  have hglobalU : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
      FullFeasible T → objective T - benchmark (density T) ≤
        objective U - benchmark (density U) := by
    intro ν _ T hT
    simpa only [hW.objective_eq, hW.density_eq, hU'.objective_eq, hU'.density_eq] using
      hglobal ν T hT
  let I := label ⁻¹' {1}
  have hI : MeasurableSet I := hlabel (measurableSet_singleton 1)
  have hind : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict I),
      adjacencyKernel U p.1 p.2 = 0 := by
    rw [Measure.prod_restrict]
    apply (ae_restrict_iff' (hI.prod hI)).mpr
    exact Eventually.of_forall (fun p hp => by
      have hi : label p.1 = 1 := hp.1
      have hj : label p.2 = 1 := hp.2
      change U.moment CappedColor.adjacency p = 0
      simp [(hmomU p).1, hi, hj, TwoAtomCountGate.blockAdjacency])
  obtain ⟨_, hell, _, _, _, _, hbonus, _⟩ :=
    hU'.cusp_independent_set_contact_guards 3 (by omega) (by norm_num; exact hdk)
      hgap hglobalU I hI hind
  obtain ⟨hguards, hownRows⟩ := TwoAtomCountGate.own_count_data_of_half_slope_bonus hU'
    hd hgap label hlabel hpositive x hx.1 hh hmomU hbu (by linarith [hell.1]) hbonus
  have hcost : TwoAtomCountGate.objective
      (μ.real {v | S.ρ v = a.val}) (μ.real {v | S.ρ v = r.val})
      (μ.real (S.D ∩ S.rootNeighborhood a)) (μ.real (S.D \ S.rootNeighborhood a)) x = c := by
    have h := hx.2
    dsimp only [aMass, bMass, uMass, eMass, label] at h
    rwa [hA, hB, hRl, hEl] at h
  obtain ⟨D, hDlaw⟩ := hdata x hx.1 hcost
  have hfixedLaw : D.law = PhysicalPrimal.countMeasure P.orderCap
      (PhysicalPrimal.withoutRegion P.laws {v | S.ρ v = a.val})
      (S.D ∩ S.rootNeighborhood a) (S.D \ S.rootNeighborhood a) := hDlaw
  refine ⟨-m', hguards, hownRows, ?_⟩
  rw [← hA, ← hB, ← hRl, ← hEl] at D
  exact ⟨D⟩
theorem no_cusp_three_zero_body_of_positive_regions
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hdk : d = 4 / 9)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by rw [hdk]; norm_num
  obtain ⟨_, hell, _, _, _, _, hbonus, _⟩ :=
    S.cusp_atom_contact_guards r hW 3 (by omega) (by norm_num; exact hdk) hgap hglobal
  have hatoms := S.covered_atoms_eq_root_or_saturated r a hW hd hgap hpair hzero hR hE
    (by linarith [hell.1]) hbonus
  exact S.no_cusp_three_zero_body_of_two_atoms r a hW hdk hgap hglobal
    hpair hzero hR hE hatoms
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspUnsaturatedZeroBody
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {W : Model Ω μ} {m : ℝ}
theorem not_cusp_zero_body_of_no_saturated_partner
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (k : ℕ) (hk : 3 ≤ k) (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hnosat : ∀ u : S.I, u ≠ r → ¬S.IsSaturatedAtomPair r u) : False := by
  obtain ⟨hd, _, hell, _, _⟩ := hW.cusp_contact_parameters k hk hdk hgap hglobal
  obtain ⟨_, _, _, _, _, _, hbonus, _⟩ := S.cusp_atom_contact_guards r hW k hk hdk hgap hglobal
  exact S.not_zero_body_of_no_saturated_partner r hW hd hgap (by linarith [hell.1]) hzero hbonus hnosat
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspThreeZeroBody
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_cusp_three_saturated_zero_body
    (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hdk : d = 4 / 9)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) : False := by
  by_cases hR : μ (S.D ∩ S.rootNeighborhood a) = 0
  · exact S.no_cusp_three_zero_body_R_null r a hW hdk hgap hglobal hpair hzero hR
  · by_cases hE : μ (S.D \ S.rootNeighborhood a) = 0
    · exact S.no_cusp_three_zero_body_E_null r a hW hdk hgap hglobal hpair hzero hE
    · exact S.no_cusp_three_zero_body_of_positive_regions r a hW hdk hgap hglobal
        hpair hzero (pos_iff_ne_zero.mpr hR) (pos_iff_ne_zero.mpr hE)
theorem no_cusp_three_zero_body
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hdk : d = 4 / 9)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0) : False := by
  by_cases hsat : ∃ a : S.I, S.IsSaturatedAtomPair r a
  · obtain ⟨a, hpair⟩ := hsat
    exact S.no_cusp_three_saturated_zero_body r a hW hdk hgap hglobal hpair hzero
  · exact S.not_cusp_zero_body_of_no_saturated_partner r hW 3 (by omega)
      (by norm_num; exact hdk) hgap hglobal
      hzero (fun a _ hpair => hsat ⟨a, hpair⟩)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspThreeLowSlopeUniversal
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m d c : ℝ}
theorem no_cusp_three_low_slope_universal_peak
    (S : SelectedHighLowStructure W m) (i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i)
    (huniv : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = i.val then 0 else 1) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by norm_num [hdk]
  obtain ⟨_, hA, hmass⟩ := S.cusp_three_low_slope_peak_bounds i hdk hW hgap hglobal hell hpeak
  have hN := S.universal_atom_neutral i hW hd hgap huniv
  have hpositive : 0 < PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) {x | S.ρ x = i.val} := by
    have hne : PhysicalPrimal.bodyPositiveEnergy μ
        (Function.uncurry (chargeKernel W)) {x | S.ρ x = i.val} ≠ 0 :=
      fun hzero => S.no_cusp_three_zero_body i hW hdk hgap hglobal hzero
    exact lt_of_le_of_ne (bodyPositiveEnergy_nonnegative W _) (Ne.symm hne)
  rw [hW.bodyPositiveEnergy_eq_physicalBody hd hgap _ (S.hfibers i.val i.property).1]
    at hpositive
  have htrace := S.universal_positive_body_trace i hW hd hgap hN hpositive
  have hgamma := (hW.strict_gap_structure hd hgap).gamma_pos
  change 11 / 39 < μ.real {x | S.ρ x = i.val} at hA
  change 2 / 9 < 3 * (μ.real {x | S.ρ x = i.val}) ^ 2 at hmass
  have hcross := mul_nonneg
    (show 0 ≤ μ.real {x | S.ρ x = i.val} by linarith only [hA]) hgamma.le
  rw [hdk] at htrace hcross
  nlinarith only [hmass, htrace, hcross, sq_nonneg (2 * (c - m * (4 / 9)) + m)]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CuspThreeDominantScalar
section
noncomputable section
open scoped BigOperators unitInterval
namespace Erdos1017.CuspThreeDominantScalar
private def radicalCoefficient (B : ℝ) : ℝ :=
  8 * (19 / 20) * (B - 11 / 39) * (1 / 27 - (B - 11 / 39) / 20)
private def signPolynomial (B : ℝ) : ℝ :=
  radicalCoefficient B * (11 / 39) -
    (1 - B) * ((41 / 20) * (B - 11 / 39) - 1 / 27) ^ 2
private def squarePolynomial (B : ℝ) : ℝ :=
  signPolynomial B ^ 2 - radicalCoefficient B ^ 2 * (2 * (1 / 9 - B ^ 2))
private theorem bernstein_sum_pos (n : ℕ) (c : Fin (n + 1) → ℝ)
    (hc : ∀ i, 1 ≤ c i) (x : I) :
    0 < ∑ i, c i * bernstein n i x := by
  have hsum : 1 ≤ ∑ i, c i * bernstein n i x := by
    rw [← bernstein.probability n x]
    apply Finset.sum_le_sum
    intro i _
    exact (one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right (hc i) bernstein_nonneg)
  linarith only [hsum]
private theorem sign_chart (x : I) :
    0 < signPolynomial (2339 / 7371 + (1 / 3 - 2339 / 7371) * x) := by
  let coeff : Fin 4 → ℝ := ![36397192000, 33656026040, 26071396680, 13988546019]
  have hpos := bernstein_sum_pos 3 coeff
    (by intro i; fin_cases i <;> norm_num [coeff]) x
  have hid : (20023926290550 : ℝ) *
      signPolynomial (2339 / 7371 + (1 / 3 - 2339 / 7371) * x) =
      ∑ i : Fin 4, coeff i * bernstein 3 i x := by
    norm_num [signPolynomial, radicalCoefficient, coeff, Fin.sum_univ_succ,
      bernstein_apply, Nat.choose]
    ring
  rw [← hid] at hpos
  exact (mul_pos_iff_of_pos_left (by norm_num)).mp hpos
set_option maxHeartbeats 800000 in
private theorem square_chart (x : I) :
    0 < squarePolynomial (2339 / 7371 + (1 / 3 - 2339 / 7371) * x) := by
  let coeff : Fin 7 → ℝ :=
    ![963123303064000000000, 820300868673832000000, 625590720337272872000,
      412910421311942124480, 238615607785377994416, 178689175142727067560,
      326132366209467913935]
  have hpos := bernstein_sum_pos 6 coeff
    (by intro i; fin_cases i <;> norm_num [coeff]) x
  have hid : (668262706815632471698837500 : ℝ) *
      squarePolynomial (2339 / 7371 + (1 / 3 - 2339 / 7371) * x) =
      ∑ i : Fin 7, coeff i * bernstein 6 i x := by
    norm_num [squarePolynomial, signPolynomial, radicalCoefficient, coeff,
      Fin.sum_univ_succ, bernstein_apply, Nat.choose]
    ring
  rw [← hid] at hpos
  exact (mul_pos_iff_of_pos_left (by norm_num)).mp hpos
theorem limiting_radical_bound {B : ℝ}
    (hB : B ∈ Set.Icc (2339 / 7371 : ℝ) (1 / 3)) :
    (1 - B) * ((41 / 20) * (B - 11 / 39) - 1 / 27) ^ 2 <
      8 * (19 / 20) * (B - 11 / 39) * (1 / 27 - (B - 11 / 39) / 20) *
        (11 / 39 - Real.sqrt (2 * (1 / 9 - B ^ 2))) := by
  let x : I := ⟨(B - 2339 / 7371) / (1 / 3 - 2339 / 7371), by
    constructor <;> norm_num <;> linarith only [hB.1, hB.2]⟩
  have hx : 2339 / 7371 + (1 / 3 - 2339 / 7371) * (x : ℝ) = B := by
    dsimp [x]
    ring
  have hsign := sign_chart x
  have hsquare := square_chart x
  rw [hx] at hsign hsquare
  have hrad : 0 ≤ 2 * (1 / 9 - B ^ 2) := by
    nlinarith only [hB.1, hB.2]
  have hs := Real.sq_sqrt hrad
  have hcoeff : 0 ≤ radicalCoefficient B := by
    unfold radicalCoefficient
    have hfirst : 0 ≤ B - 11 / 39 := by linarith only [hB.1]
    have hsecond : 0 ≤ 1 / 27 - (B - 11 / 39) / 20 := by linarith only [hB.2]
    positivity
  have hroot : radicalCoefficient B * Real.sqrt (2 * (1 / 9 - B ^ 2)) <
      signPolynomial B := by
    apply (sq_lt_sq₀ (mul_nonneg hcoeff (Real.sqrt_nonneg _)) hsign.le).mp
    rw [mul_pow, hs]
    exact sub_pos.mp hsquare
  dsimp [signPolynomial, radicalCoefficient] at hroot
  linarith only [hroot]
private theorem ratio_cross {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (hlarge : 1 / 27 ≤ (21 / 20) * b) :
    ((41 / 20) * b - 1 / 27) ^ 2 * (B * (1 / 27 - B / 20)) ≤
      ((41 / 20) * B - 1 / 27) ^ 2 * (b * (1 / 27 - b / 20)) := by
  have hfirst := mul_nonneg
    (show 0 ≤ (41 / 20) * b - 1 / 27 by linarith only [hlarge, hb])
    (show 0 ≤ (39 / 20) * b + 1 / 27 by positivity)
  have hsecond := mul_nonneg (sub_nonneg.mpr hbB)
    (show 0 ≤ (1599 / 400) * b + 1 / 540 by positivity)
  have hbracket : 0 ≤ (1599 / 400) * b * B + (b + B) / 540 - 1 / 729 := by
    nlinarith only [hfirst, hsecond]
  have hpaid := mul_nonneg (sub_nonneg.mpr hbB) hbracket
  nlinarith only [hpaid]
set_option maxHeartbeats 800000 in
theorem dominant_contradiction {A b r : ℝ}
    (hA : 11 / 39 ≤ A) (hb : 0 < b) (hrcap : r ≤ b / 20)
    (hmass : A + b ≤ 1 / 3) (hlarge : 1 / 27 ≤ b + r)
    (hcopy : 8 * (b - r) * (1 / 27 - r) *
        (A - Real.sqrt (2 * (1 / 9 - (A + b) ^ 2))) ≤
      (1 - A - b) * (2 * b - 1 / 27 + r) ^ 2) : False := by
  let B := A + b
  let b₀ := B - 11 / 39
  let s := Real.sqrt (2 * (1 / 9 - B ^ 2))
  let D := b * (1 / 27 - b / 20)
  let D₀ := b₀ * (1 / 27 - b₀ / 20)
  let N := ((41 / 20) * b - 1 / 27) ^ 2
  let N₀ := ((41 / 20) * b₀ - 1 / 27) ^ 2
  have hbcap : b ≤ 2 / 39 := by linarith only [hA, hmass]
  have hbb₀ : b ≤ b₀ := by dsimp [b₀, B]; linarith only [hA]
  have hb₀ : 0 < b₀ := hb.trans_le hbb₀
  have hb₀cap : b₀ ≤ 2 / 39 := by dsimp [b₀, B]; linarith only [hmass]
  have hlarge' : 1 / 27 ≤ (21 / 20) * b := by linarith only [hlarge, hrcap]
  have hB : B ∈ Set.Icc (2339 / 7371 : ℝ) (1 / 3) := by
    dsimp [B]
    constructor <;> linarith only [hlarge', hA, hmass]
  have hrad : 0 ≤ 2 * (1 / 9 - B ^ 2) := by nlinarith only [hB.1, hB.2]
  have hs : s ^ 2 = 2 * (1 / 9 - B ^ 2) := Real.sq_sqrt hrad
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsL : s < 11 / 39 := by nlinarith only [hs, hs0, hB.1]
  have hd : 0 < A - s := by linarith only [hsL, hA]
  have hD : 0 < D := mul_pos hb (by linarith only [hbcap])
  have hD₀ : 0 < D₀ := mul_pos hb₀ (by linarith only [hb₀cap])
  have hB1 : 0 ≤ 1 - B := by linarith only [hB.2]
  have hcoefficient : 8 * (19 / 20) * D ≤ 8 * (b - r) * (1 / 27 - r) := by
    have hprod := mul_le_mul
      (show (19 / 20) * b ≤ b - r by linarith only [hrcap])
      (show 1 / 27 - b / 20 ≤ 1 / 27 - r by linarith only [hrcap])
      (show 0 ≤ 1 / 27 - b / 20 by linarith only [hbcap])
      (show 0 ≤ b - r by linarith only [hb, hrcap])
    dsimp [D]
    nlinarith only [hprod]
  have hnum : (2 * b - 1 / 27 + r) ^ 2 ≤ N := by
    have hleft : 0 ≤ 2 * b - 1 / 27 + r := by linarith only [hlarge, hb]
    have hright : 2 * b - 1 / 27 + r ≤ (41 / 20) * b - 1 / 27 := by
      linarith only [hrcap]
    exact (sq_le_sq₀ hleft (hleft.trans hright)).mpr hright
  have hpaid : 8 * (19 / 20) * D * (A - s) ≤ (1 - B) * N := by
    calc
      _ ≤ 8 * (b - r) * (1 / 27 - r) * (A - s) :=
        mul_le_mul_of_nonneg_right hcoefficient hd.le
      _ ≤ (1 - B) * (2 * b - 1 / 27 + r) ^ 2 := by
        convert hcopy using 1
        dsimp [s, B]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnum hB1
  have hratio : N * D₀ ≤ N₀ * D := ratio_cross hb hbb₀ hlarge'
  have hpaid₀ : 8 * (19 / 20) * D₀ * (11 / 39 - s) ≤ (1 - B) * N₀ := by
    apply (mul_le_mul_iff_right₀ hD).mp
    calc
      D * (8 * (19 / 20) * D₀ * (11 / 39 - s)) ≤
          D * (8 * (19 / 20) * D₀ * (A - s)) := by
        gcongr
      _ = (8 * (19 / 20) * D * (A - s)) * D₀ := by ring
      _ ≤ ((1 - B) * N) * D₀ := mul_le_mul_of_nonneg_right hpaid hD₀.le
      _ = (1 - B) * (N * D₀) := by ring
      _ ≤ (1 - B) * (N₀ * D) := mul_le_mul_of_nonneg_left hratio hB1
      _ = D * ((1 - B) * N₀) := by ring
  have hlim := limiting_radical_bound hB
  change (1 - B) * N₀ < 8 * (19 / 20) * b₀ * (1 / 27 - b₀ / 20) *
    (11 / 39 - s) at hlim
  dsimp [D₀] at hpaid₀
  nlinarith only [hlim, hpaid₀]
end Erdos1017.CuspThreeDominantScalar
end
end
-- CuspThreeDominantPayment
section
noncomputable section
namespace Erdos1017.CuspThreeDominantPayment
theorem dominant_payment_contradiction {A b r ell gamma tau n H C L X R : ℝ}
    (hA : 11 / 39 ≤ A) (hb : 0 < b) (hr : 0 ≤ r) (hrb : r ≤ b / 20)
    (hsum : A + b ≤ 1 / 3) (hell : ell ∈ Set.Ioo (5 / 6 : ℝ) 1)
    (hgamma : (4 / 3 - ell) / 9 ≤ gamma)
    (htau : 0 < tau) (hn : 0 ≤ n) (hncap : n ≤ 1 - A - b)
    (hH : 0 ≤ H) (hHcap : H ≤ 1 / 9 - (A + b) ^ 2)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hX : 0 < X)
    (hR : R ≤ L - C) (hCL : 2 * C ≤ L)
    (hpay : (ell * b - r) * tau ≤ R)
    (htrace : (A - Real.sqrt (2 * H)) * X + (gamma - r) * L ≤ 2 * b * C)
    (hCS : 2 * C ^ 2 ≤ tau * n * X) : False := by
  let d := A - Real.sqrt (2 * H)
  let d₀ := A - Real.sqrt (2 * (1 / 9 - (A + b) ^ 2))
  let p := 2 * b - gamma + r
  let g := (ell * b - r) * (gamma - r)
  have hbcap : b ≤ 2 / 39 := by linarith only [hA, hsum]
  have hrcap : r ≤ 1 / 390 := by linarith only [hrb, hbcap]
  have hkr : 0 < 1 / 27 - r := by linarith only [hrcap]
  have hbr : 0 < b - r := by linarith only [hb, hrb]
  have hgam : 1 / 27 ≤ gamma := by linarith only [hgamma, hell.2]
  have hgr : 0 < gamma - r := lt_of_lt_of_le hkr (by linarith only [hgam])
  have helb : 0 < ell * b - r := by
    nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr hell.1.le), hb, hrb]
  have hg : 0 < g := mul_pos helb hgr
  have hrad : 0 ≤ 1 / 9 - (A + b) ^ 2 := hH.trans hHcap
  have hs₀ := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hrad)
  have hd₀ : 0 < d₀ := by
    dsimp only [d₀]
    nlinarith only [hs₀, Real.sqrt_nonneg (2 * (1 / 9 - (A + b) ^ 2)),
      hA, hb, sq_nonneg (A - 11 / 39), mul_nonneg (by linarith only [hA] : 0 ≤ A) hb.le]
  have hdle : d₀ ≤ d := by
    have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hHcap (by norm_num : (0 : ℝ) ≤ 2))
    dsimp only [d₀, d]
    linarith only [hs]
  have hd : 0 < d := hd₀.trans_le hdle
  change d * X + (gamma - r) * L ≤ 2 * b * C at htrace
  have hdX : 0 < d * X := mul_pos hd hX
  have hbg : gamma - r < b := by
    by_contra h
    have hm := mul_le_mul_of_nonneg_right (le_of_not_gt h) hL
    have hc := mul_le_mul_of_nonneg_left hCL hb.le
    nlinarith only [hm, hc, htrace, hdX]
  have hlarge : 1 / 27 ≤ b + r := by linarith only [hbg, hgam]
  have hp : 0 < p := by dsimp only [p]; linarith only [hbg, hb]
  have hcombined : d * X + g * tau ≤ p * C := by
    have hm := mul_le_mul_of_nonneg_left (hpay.trans hR) hgr.le
    dsimp only [g, p]
    nlinarith only [hm, htrace]
  have hleft : 0 ≤ d * X + g * tau := by positivity
  have hright : 0 ≤ p * C := mul_nonneg hp.le hC
  have hsquare : (d * X + g * tau) ^ 2 ≤ (p * C) ^ 2 :=
    pow_le_pow_left₀ hleft hcombined 2
  have hcs := mul_le_mul_of_nonneg_left hCS (sq_nonneg p)
  have hprod : (8 * g * d) * (tau * X) ≤ (n * p ^ 2) * (tau * X) := by
    nlinarith only [hsquare, hcs, sq_nonneg (d * X - g * tau)]
  have hnecessary : 8 * g * d ≤ n * p ^ 2 :=
    (mul_le_mul_iff_left₀ (mul_pos htau hX)).mp hprod
  have hcoupled : (b - r) * (1 / 27 - r) ≤ g := by
    have hbase := mul_le_mul_of_nonneg_left hgamma helb.le
    have hbracket : 0 ≤ b * (ell / 9 - 1 / 27 + r) - r / 9 := by
      nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr hell.1.le),
        mul_nonneg hb.le hr, hrb, hb]
    have hid : (ell * b - r) * ((4 / 3 - ell) / 9 - r) -
        (b - r) * (1 / 27 - r) =
        (1 - ell) * (b * (ell / 9 - 1 / 27 + r) - r / 9) := by ring
    have hnonneg := mul_nonneg (sub_nonneg.mpr hell.2.le) hbracket
    dsimp only [g]
    nlinarith only [hbase, hid, hnonneg]
  have hlow : 8 * (b - r) * (1 / 27 - r) * d₀ ≤ 8 * g * d := by
    have hfirst := mul_le_mul_of_nonneg_left hdle
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (mul_pos hbr hkr).le)
    have hsecond := mul_le_mul_of_nonneg_right hcoupled hd.le
    nlinarith only [hfirst, hsecond]
  have hpcap : p ≤ 2 * b - 1 / 27 + r := by dsimp only [p]; linarith only [hgam]
  have hpsq : p ^ 2 ≤ (2 * b - 1 / 27 + r) ^ 2 :=
    pow_le_pow_left₀ hp.le hpcap 2
  have hupper : n * p ^ 2 ≤ (1 - A - b) * (2 * b - 1 / 27 + r) ^ 2 :=
    (mul_le_mul_of_nonneg_left hpsq hn).trans
      (mul_le_mul_of_nonneg_right hncap (sq_nonneg _))
  exact CuspThreeDominantScalar.dominant_contradiction hA hb hrb hsum hlarge
    (hlow.trans (hnecessary.trans hupper))
end Erdos1017.CuspThreeDominantPayment
end
end
-- SelectedCuspThreeDominantMissing
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m d c : ℝ}
theorem no_cusp_three_dominant_missing_atom (S : SelectedHighLowStructure W m) (i j : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i)
    (hdom : μ.real (S.cuspThreeMissingRegion i \ S.cuspThreeDominantAtom i j) ≤
      μ.real (S.cuspThreeDominantAtom i j) / 20) : False := by
  let P := S.cuspThreeDominantAtom i j
  let J := S.cuspThreeMissingRegion i
  let D := S.rootNeighborhood i
  let U := S.cuspThreeDominantSource i j
  let N := D ∩ S.rootNeighborhood j
  let A := S.originalAtomMass i
  let b := μ.real P
  let r := μ.real (J \ P)
  let t := μ.real J
  let tau := μ.real U
  let n := μ.real N
  let ell := -m
  let gamma := 2 * (c - m * d) + m
  let K := IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m) Dᶜ
  let Z := IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m) Dᶜ
  let H := ∫ p : Ω × Ω, (Z p.1 p.2) ^ 2 ∂μ.prod μ
  let X := ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ
  let L := ∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ
  let C := ∫ p in U ×ˢ N, max (PhysicalRepresentative.charge W m p.1 p.2) 0 ∂μ.prod μ
  let R := ∫ p in U ×ˢ D, max (PhysicalRepresentative.charge W m p.1 p.2) 0 ∂μ.prod μ
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by norm_num [hdk]
  have hnonuniv : ¬(∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = i.val then 0 else 1) :=
    fun huniv => S.no_cusp_three_low_slope_universal_peak i hdk hW hgap hglobal hell hpeak huniv
  obtain ⟨hells, hA, _⟩ := S.cusp_three_low_slope_peak_bounds i hdk hW hgap hglobal hell hpeak
  change ell ∈ Ioo (5 / 6 : ℝ) 1 at hells
  change 11 / 39 < A at hA
  obtain ⟨ht, _, hAt, _, _⟩ :=
    S.cusp_three_low_slope_missing_region i hdk hW hgap hglobal hell hpeak hnonuniv
  change 0 < t at ht
  change A + t < 1 / 3 at hAt
  have hmass := S.cusp_three_dominant_masses i j
  change b + r = t ∧ n ≤ 1 - A - b at hmass
  have hr : 0 ≤ r := measureReal_nonneg
  change r ≤ b / 20 at hdom
  have hb : 0 < b := by linarith only [ht, hmass.1, hdom]
  have hAb : A + b ≤ 1 / 3 := by linarith only [hAt, hmass.1, hr]
  have hgamma : (4 / 3 - ell) / 9 ≤ gamma := by
    have hmargin := (hW.split_cusp_gamma_margin 3 (by norm_num) (by norm_num [hdk]) hgap hglobal).2
    norm_num at hmargin
    change (4 / 3 - -m) / 9 ≤ 2 * (c - m * d) + m
    linarith only [hmargin]
  have htau := S.cusp_three_dominant_source_pos i j hdk hW hgap hglobal hell hpeak hnonuniv hb
  change 0 < tau at htau
  have hn : 0 ≤ n := measureReal_nonneg
  have hH0 : 0 ≤ H := integral_nonneg (fun _ => sq_nonneg _)
  have hH := S.cusp_three_dominant_missing_body_square_le i j hW hd hgap
  change H ≤ 1 - 2 * d - (A + b) ^ 2 at hH
  rw [hdk] at hH
  norm_num at hH
  have hbody := S.cusp_three_dominant_body_moments i j
  change 0 ≤ X ∧ 0 ≤ L ∧ 0 ≤ C ∧ 0 ≤ R ∧ R + C ≤ L ∧ 2 * C ≤ L ∧
    L ^ 2 ≤ X ∧ 2 * C ^ 2 ≤ tau * n * X at hbody
  obtain ⟨_, hL, hC, _, hRC, htwoC, hLsq, hCauchy⟩ := hbody
  have hpay := S.cusp_three_dominant_atom_payment i j hW hd hgap
  change (ell * b - r) * tau ≤ R at hpay
  have hcoef : 0 < ell * b - r := by
    have hmul := mul_lt_mul_of_pos_right hells.1 hb
    nlinarith only [hmul, hdom, hb]
  have hRpos : 0 < R := (mul_pos hcoef htau).trans_le hpay
  have hLpos : 0 < L := by linarith only [hRpos, hRC, hC]
  have hXpos : 0 < X := (sq_pos_of_pos hLpos).trans_le hLsq
  have htrace := S.cusp_three_dominant_positive_body_trace i j hW hd hgap hXpos
  change (A - Real.sqrt (2 * H)) * X + (gamma - r) * L ≤ 2 * b * C at htrace
  exact CuspThreeDominantPayment.dominant_payment_contradiction hA.le hb hr hdom hAb hells hgamma
    htau hn hmass.2 hH0 hH hC hL hXpos (by linarith only [hRC]) htwoC hpay htrace hCauchy
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- DispersedMissingEdit
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.DispersedMissingEdit
variable {Ω : Type*}
def removed (J : Set Ω) (x y : Ω) : Prop := x ∈ J ∧ y ∈ J
def filled (J N : Set Ω) (x y : Ω) : Prop := (x ∈ J ∧ y ∈ N) ∨ (y ∈ J ∧ x ∈ N)
def body (N : Set Ω) (x y : Ω) : Prop := x ∈ N ∧ y ∈ N
def adjacency (A : Ω → Ω → Bool) (J N : Set Ω) (x y : Ω) : Bool :=
  if removed J x y then false else if filled J N x y then true else A x y
def charge (Y : Ω → Ω → ℝ) (J N : Set Ω) (x y : Ω) : ℝ :=
  if removed J x y then 0 else if body N x y then min (Y x y) 0 else Y x y
theorem removed_symm (J : Set Ω) (x y : Ω) : removed J x y ↔ removed J y x := and_comm
theorem filled_symm (J N : Set Ω) (x y : Ω) : filled J N x y ↔ filled J N y x := or_comm
theorem body_symm (N : Set Ω) (x y : Ω) : body N x y ↔ body N y x := and_comm
theorem adjacency_symm (A : Ω → Ω → Bool) (J N : Set Ω)
    (hA : ∀ x y, A x y = A y x) (x y : Ω) :
    adjacency A J N x y = adjacency A J N y x := by
  simp only [adjacency, removed_symm J x y, filled_symm J N x y, hA x y]
theorem charge_symm (Y : Ω → Ω → ℝ) (J N : Set Ω)
    (hY : ∀ x y, Y x y = Y y x) (x y : Ω) :
    charge Y J N x y = charge Y J N y x := by
  simp only [charge, removed_symm J x y, body_symm N x y, hY x y]
theorem charge_bound (Y : Ω → Ω → ℝ) (J N : Set Ω) (B : ℝ)
    (hB : 0 ≤ B) (hY : ∀ x y, ‖Y x y‖ ≤ B) (x y : Ω) : ‖charge Y J N x y‖ ≤ B := by
  unfold charge
  split_ifs
  · simpa using hB
  · have h := hY x y
    rw [Real.norm_eq_abs] at h ⊢
    rw [abs_of_nonpos (min_le_right _ _), neg_le]
    exact le_min (neg_le_of_abs_le h) (by linarith)
  · exact hY _ _
theorem charge_zero_of_nonedge (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (J N : Set Ω)
    (hzero : ∀ x y, A x y = false → Y x y = 0) (x y : Ω)
    (h : adjacency A J N x y = false) : charge Y J N x y = 0 := by
  unfold adjacency at h
  unfold charge
  split_ifs at h ⊢ <;> first | rfl | contradiction | simp [hzero _ _ h]
theorem charge_le (Y : Ω → Ω → ℝ) (J N : Set Ω) (x y : Ω) (h : ¬removed J x y) :
    charge Y J N x y ≤ Y x y := by
  unfold charge
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl
private theorem pairCharge_le_filter {α : Type*} [Fintype α] [DecidableEq α]
    (y Y : α → α → ℝ) (P : α → Prop) [DecidablePred P]
    (hkeep : ∀ i j, P i ∧ P j → y i j ≤ Y i j) (hdrop : ∀ i j, ¬(P i ∧ P j) → y i j ≤ 0) :
    FiniteArity.pairCharge Finset.univ y ≤ FiniteArity.pairCharge (Finset.univ.filter P) Y := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  unfold FiniteArity.crossSum
  calc
    _ ≤ ∑ i, ∑ j, if P i ∧ P j then Y i j else 0 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : P i ∧ P j
      · rw [ite_eq_left h]
        exact hkeep i j h
      · rw [ite_eq_right h]
        exact hdrop i j h
    _ = _ := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : P i <;> simp [hi]
theorem tuple_test {n : ℕ} (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (J N : Set Ω)
    (hAsym : ∀ x y, A x y = A y x) (hYsym : ∀ x y, Y x y = Y y x)
    (v : Fin n → Ω)
    (hmiss : ∀ i j, i ≠ j → v i ∈ J → v j ∉ J ∪ N → A (v i) (v j) = false)
    (hzero : ∀ i j, i ≠ j → A (v i) (v j) = false → Y (v i) (v j) = 0)
    (hfull : ∀ k, k ≤ n → ∀ e : Fin k ↪ Fin n,
      FiniteArity.TupleClique A (fun i => v (e i)) →
        FiniteArity.tupleCharge Y (fun i => v (e i)) ≤ 1)
    (hv : FiniteArity.TupleClique (adjacency A J N) v) :
    FiniteArity.tupleCharge (charge Y J N) v ≤ 1 := by
  have hrem {i j : Fin n} (hij : i ≠ j) : ¬removed J (v i) (v j) := by
    intro h
    have hc := hv i j hij
    simp only [adjacency, h, ite_true, Bool.false_eq_true] at hc
  have hother {r i : Fin n} (hr : v r ∈ J) (hir : i ≠ r) : v i ∈ N := by
    have hiJ : v i ∉ J := fun hiJ => hrem hir.symm ⟨hr, hiJ⟩
    by_contra hiN
    have hfill : ¬filled J N (v r) (v i) := fun h => h.elim
      (fun h => hiN h.2) (fun h => hiJ h.1)
    have hc := hv r i hir.symm
    have hz := hmiss r i hir.symm hr (by simpa only [mem_union, not_or] using ⟨hiJ, hiN⟩)
    simp only [adjacency, hrem hir.symm, hfill, ite_false, hz, Bool.false_eq_true] at hc
  let P : Fin n → Prop := fun i => ∀ r, v r ∈ J → i = r ∨ A (v r) (v i) = true
  let T := Finset.univ.filter P
  let e := (T.orderEmbOfFin rfl).toEmbedding
  have he (i : Fin T.card) : P (e i) := (Finset.mem_filter.mp (T.orderEmbOfFin_mem rfl i)).2
  have hold : FiniteArity.TupleClique A (fun i => v (e i)) := by
    intro i j hij
    change A (v (e i)) (v (e j)) = true
    have heij : e i ≠ e j := fun h => hij (e.injective h)
    by_cases hi : v (e i) ∈ J
    · exact (he j (e i) hi).resolve_left heij.symm
    · by_cases hj : v (e j) ∈ J
      · rw [hAsym]
        exact (he i (e j) hj).resolve_left heij
      · have hfill : ¬filled J N (v (e i)) (v (e j)) := fun h => h.elim
          (fun h => hi h.1) (fun h => hj h.1)
        simpa only [adjacency, hrem heij, hfill, ite_false] using hv (e i) (e j) heij
  have ht := hfull T.card (by simpa using Finset.card_le_univ T) e hold
  rw [FiniteArity.tupleCharge_subtuple Y v e, Finset.map_orderEmbOfFin_univ T rfl] at ht
  refine (pairCharge_le_filter _ _ P ?_ ?_).trans ht
  · intro i j _
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ite_false]
      exact charge_le Y J N _ _ (hrem hij)
  have hrow {i : Fin n} (hi : ¬P i) (j : Fin n) :
      (if i = j then 0 else charge Y J N (v i) (v j)) ≤ 0 := by
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_right hij]
      obtain ⟨r, hP⟩ := not_forall.mp hi
      obtain ⟨hr, hP⟩ := not_imp.mp hP
      obtain ⟨hir, hA⟩ := not_or.mp hP
      have hNi := hother hr hir
      by_cases hjr : j = r
      · subst j
        have hz : Y (v i) (v r) = 0 := by
          rw [hYsym]
          exact hzero r i (Ne.symm hir) (Bool.eq_false_iff.mpr hA)
        unfold charge
        split_ifs <;> simp [hz]
      · have hbody : body N (v i) (v j) := ⟨hNi, hother hr hjr⟩
        simp only [charge, hrem hij, hbody, ite_true, ite_false]
        exact min_le_right _ _
  intro i j hij
  by_cases hi : P i
  · have hj : ¬P j := fun hj => hij ⟨hi, hj⟩
    have h := hrow hj i
    simpa only [eq_comm, charge_symm Y J N hYsym] using h
  · exact hrow hi j
variable [MeasurableSpace Ω]
private theorem measurableSet_removed (J : Set Ω) (hJ : MeasurableSet J) :
    MeasurableSet {p : Ω × Ω | removed J p.1 p.2} :=
  (hJ.preimage measurable_fst).inter (hJ.preimage measurable_snd)
private theorem measurableSet_filled (J N : Set Ω) (hJ : MeasurableSet J) (hN : MeasurableSet N) :
    MeasurableSet {p : Ω × Ω | filled J N p.1 p.2} :=
  ((hJ.preimage measurable_fst).inter (hN.preimage measurable_snd)).union
    ((hJ.preimage measurable_snd).inter (hN.preimage measurable_fst))
private theorem measurableSet_body (N : Set Ω) (hN : MeasurableSet N) :
    MeasurableSet {p : Ω × Ω | body N p.1 p.2} :=
  (hN.preimage measurable_fst).inter (hN.preimage measurable_snd)
theorem measurable_adjacency (A : Ω → Ω → Bool) (J N : Set Ω)
    (hA : Measurable (Function.uncurry A)) (hJ : MeasurableSet J) (hN : MeasurableSet N) :
    Measurable (Function.uncurry (adjacency A J N)) := by
  exact measurable_const.ite (measurableSet_removed J hJ)
    (measurable_const.ite (measurableSet_filled J N hJ hN) hA)
theorem measurable_charge (Y : Ω → Ω → ℝ) (J N : Set Ω)
    (hY : Measurable (Function.uncurry Y)) (hJ : MeasurableSet J) (hN : MeasurableSet N) :
    Measurable (Function.uncurry (charge Y J N)) := by
  exact measurable_const.ite (measurableSet_removed J hJ)
    ((hY.min measurable_const).ite (measurableSet_body N hN) hY)
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem feasibleOrder_ac (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (J N : Set Ω)
    (hAsym : ∀ x y, A x y = A y x) (hYsym : ∀ x y, Y x y = Y y x)
    (hmiss : ∀ᵐ p ∂μ.prod μ, p.1 ∈ J → p.2 ∉ J ∪ N → A p.1 p.2 = false)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hac : ν ≪ μ) (n : ℕ) :
    FiniteArity.FeasibleOrder ν (adjacency A J N) (charge Y J N) n := by
  have hfull' (k : ℕ) : FiniteArity.FeasibleOrder ν A Y k :=
    (DecoratedKernel.pi_absolutelyContinuous hac k).ae_le (hfull k)
  have hpairs := FiniteArity.ae_all_pairs ν n _
    ((hac.prod hac).ae_le (hmiss.and hzero))
  have hsub := FiniteArity.ae_all_subtuples ν n n
    (fun _ v => FiniteArity.TupleClique A v → FiniteArity.tupleCharge Y v ≤ 1) (fun k _ => hfull' k)
  filter_upwards [hpairs, hsub] with v hp hs hv
  apply tuple_test A Y J N hAsym hYsym v
    (fun i j hij => (hp i j hij).1)
    (fun i j hij => (hp i j hij).2) _ hv
  intro k hk e
  exact hs k hk e
theorem objective_le_densityLimit_ac
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (J N : Set Ω)
    (hA : Measurable (Function.uncurry A)) (hY : Measurable (Function.uncurry Y))
    (hJ : MeasurableSet J) (hN : MeasurableSet N)
    (hAsym : ∀ x y, A x y = A y x) (hYsym : ∀ x y, Y x y = Y y x)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (hzero : ∀ x y, A x y = false → Y x y = 0)
    (hmiss : ∀ᵐ p ∂μ.prod μ, p.1 ∈ J → p.2 ∉ J ∪ N → A p.1 p.2 = false)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hac : ν ≪ μ) :
    FiniteCappedSamplingCost.physicalObjective ν (charge Y J N) ≤
      FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity ν
        (adjacency A J N)) := by
  exact FiniteCappedSamplingCost.physicalObjective_le_densityLimit_of_bounded_full_scalar_tests
    _ (adjacency_symm A J N hAsym) (measurable_adjacency A J N hA hJ hN)
    _ (measurable_charge Y J N hY hJ hN) B (fun p => charge_bound Y J N B hB hbound p.1 p.2)
    (Eventually.of_forall (fun p => charge_symm Y J N hYsym p.1 p.2))
    (Eventually.of_forall (fun p => charge_zero_of_nonedge A Y J N hzero p.1 p.2))
    (fun n => feasibleOrder_ac A Y J N hAsym hYsym hmiss
      (Eventually.of_forall (fun p => hzero p.1 p.2)) hfull ν hac n)
end Erdos1017.DispersedMissingEdit
end
end
-- DispersedMissingEditValues
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.DispersedMissingEdit
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [MeasurableSpace Ω] in
private theorem density_pointwise (A : Ω → Ω → Bool) (J N : Set Ω) (hdis : Disjoint J N)
    (x y : Ω) :
    (if adjacency A J N x y = true then (1 : ℝ) else 0) =
      (if A x y = true then 1 else 0) +
        (J ×ˢ N).indicator (fun p => 1 - if A p.1 p.2 = true then 1 else 0) (x, y) +
        (N ×ˢ J).indicator (fun p => 1 - if A p.1 p.2 = true then 1 else 0) (x, y) -
        (J ×ˢ J).indicator (fun p => if A p.1 p.2 = true then 1 else 0) (x, y) := by
  by_cases hxJ : x ∈ J <;> by_cases hyJ : y ∈ J <;>
    by_cases hxN : x ∈ N <;> by_cases hyN : y ∈ N
  all_goals first
    | exact False.elim (disjoint_left.mp hdis hxJ hxN)
    | exact False.elim (disjoint_left.mp hdis hyJ hyN)
    | skip
  all_goals cases ha : A x y <;>
    simp [adjacency, removed, filled, Set.indicator, hxJ, hyJ, hxN, hyN, ha]
omit [MeasurableSpace Ω] in
private theorem objective_pointwise (Y : Ω → Ω → ℝ) (J N : Set Ω) (hdis : Disjoint J N)
    (x y : Ω) :
    charge Y J N x y =
      Y x y - (J ×ˢ J).indicator (Function.uncurry Y) (x, y) -
        (N ×ˢ N).indicator (fun p => max (Y p.1 p.2) 0) (x, y) := by
  have hm := min_add_max (Y x y) 0
  by_cases hxJ : x ∈ J <;> by_cases hyJ : y ∈ J <;>
    by_cases hxN : x ∈ N <;> by_cases hyN : y ∈ N
  all_goals first
    | exact False.elim (disjoint_left.mp hdis hxJ hxN)
    | exact False.elim (disjoint_left.mp hdis hyJ hyN)
    | skip
  all_goals simp [charge, removed, body, Set.indicator, hxJ, hyJ, hxN, hyN]
  linarith
theorem density_eq (A : Ω → Ω → Bool) (J N : Set Ω)
    (hA : Measurable (Function.uncurry A)) (hJ : MeasurableSet J) (hN : MeasurableSet N)
    (hdis : Disjoint J N) (hAsym : ∀ x y, A x y = A y x) :
    FiniteCappedSamplingCost.physicalDensity μ (adjacency A J N) =
      FiniteCappedSamplingCost.physicalDensity μ A +
        (∫ p, (J ×ˢ N).indicator (fun p => 1 - if A p.1 p.2 = true then 1 else 0) p
          ∂μ.prod μ) -
        (∫ p, (J ×ˢ J).indicator (fun p => if A p.1 p.2 = true then 1 else 0) p
          ∂μ.prod μ) / 2 := by
  let G : Ω × Ω → ℝ := fun p => if A p.1 p.2 = true then 1 else 0
  let K : Ω × Ω → ℝ := fun p => 1 - G p
  have hGmeas : Measurable G :=
    measurable_const.ite (measurableSet_eq_fun hA measurable_const) measurable_const
  have hG : Integrable G (μ.prod μ) := Integrable.of_bound hGmeas.aestronglyMeasurable 1
    (Eventually.of_forall (fun p => by cases ha : A p.1 p.2 <;> norm_num [G, ha]))
  have hK : Integrable K (μ.prod μ) := (integrable_const 1).sub hG
  have hJJ := hG.indicator (hJ.prod hJ)
  have hJN := hK.indicator (hJ.prod hN)
  have hNJ := hK.indicator (hN.prod hJ)
  unfold FiniteCappedSamplingCost.physicalDensity
  simp_rw [density_pointwise A J N hdis]
  have hsub := integral_sub ((hG.add hJN).add hNJ) hJJ
  simp only [Pi.add_apply] at hsub
  rw [hsub]
  have hadd := integral_add (hG.add hJN) hNJ
  simp only [Pi.add_apply] at hadd
  rw [hadd, integral_add hG hJN]
  have hswap : (∫ p, (N ×ˢ J).indicator K p ∂μ.prod μ) =
      ∫ p, (J ×ˢ N).indicator K p ∂μ.prod μ := by
    rw [← integral_prod_swap (fun p : Ω × Ω => (J ×ˢ N).indicator K p)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro p
    by_cases hx : p.1 ∈ N <;> by_cases hy : p.2 ∈ J <;>
      simp [Set.indicator, hx, hy, K, G, hAsym]
  rw [hswap]
  ring
theorem objective_eq (Y : Ω → Ω → ℝ) (J N : Set Ω)
    (hY : Measurable (Function.uncurry Y)) (hJ : MeasurableSet J) (hN : MeasurableSet N)
    (hdis : Disjoint J N) (B : ℝ) (hbound : ∀ x y, ‖Y x y‖ ≤ B) :
    FiniteCappedSamplingCost.physicalObjective μ (charge Y J N) =
      FiniteCappedSamplingCost.physicalObjective μ Y -
        (∫ p, (J ×ˢ J).indicator (Function.uncurry Y) p ∂μ.prod μ) / 2 -
        (∫ p, (N ×ˢ N).indicator (fun p => max (Y p.1 p.2) 0) p ∂μ.prod μ) / 2 := by
  have hi : Integrable (Function.uncurry Y) (μ.prod μ) :=
    Integrable.of_bound hY.aestronglyMeasurable B (Eventually.of_forall (fun p => hbound _ _))
  have hpos : Integrable (fun p : Ω × Ω => max (Y p.1 p.2) 0) (μ.prod μ) := hi.pos_part
  unfold FiniteCappedSamplingCost.physicalObjective
  simp_rw [objective_pointwise Y J N hdis]
  have hsub := integral_sub (hi.sub (hi.indicator (hJ.prod hJ))) (hpos.indicator (hN.prod hN))
  simp only [Pi.sub_apply, Function.uncurry] at hsub
  rw [hsub]
  have hsub' := integral_sub hi (hi.indicator (hJ.prod hJ))
  simp only [Function.uncurry] at hsub'
  rw [hsub']
  ring
theorem objective_le_densityLimit_values
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (J N : Set Ω)
    (hA : Measurable (Function.uncurry A)) (hY : Measurable (Function.uncurry Y))
    (hJ : MeasurableSet J) (hN : MeasurableSet N) (hdis : Disjoint J N)
    (hAsym : ∀ x y, A x y = A y x) (hYsym : ∀ x y, Y x y = Y y x)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (hzero : ∀ x y, A x y = false → Y x y = 0)
    (hmiss : ∀ᵐ p ∂μ.prod μ, p.1 ∈ J → p.2 ∉ J ∪ N → A p.1 p.2 = false)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hac : ν ≪ μ) :
    FiniteCappedSamplingCost.physicalObjective ν Y -
        (∫ p, (J ×ˢ J).indicator (Function.uncurry Y) p ∂ν.prod ν) / 2 -
        (∫ p, (N ×ˢ N).indicator (fun p => max (Y p.1 p.2) 0) p ∂ν.prod ν) / 2 ≤
      FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity ν A +
        (∫ p, (J ×ˢ N).indicator (fun p => 1 - if A p.1 p.2 = true then 1 else 0) p
          ∂ν.prod ν) -
        (∫ p, (J ×ˢ J).indicator (fun p => if A p.1 p.2 = true then 1 else 0) p
          ∂ν.prod ν) / 2) := by
  rw [← objective_eq Y J N hY hJ hN hdis B hbound, ← density_eq A J N hA hJ hN hdis hAsym]
  exact objective_le_densityLimit_ac A Y J N hA hY hJ hN hAsym hYsym B hB hbound hzero
    hmiss hfull ν hac
end Erdos1017.DispersedMissingEdit
end
end
-- MarkedMissingEditValues
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
namespace Erdos1017.MarkedMissingEdit
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def densityLinear (A : Ω → Ω → Bool) (J N : Set Ω) (x y : Ω) : ℝ :=
  (J ×ˢ N).indicator (fun p => 1 - if A p.1 p.2 = true then 1 else 0) (x, y) -
    (J ×ˢ J).indicator (fun p => if A p.1 p.2 = true then 1 else 0) (x, y)
def densityQuadratic (A : Ω → Ω → Bool) (J : Set Ω) (x y : Ω) : ℝ :=
  (J ×ˢ J).indicator (fun p => if A p.1 p.2 = true then 1 else 0) (x, y) / 2
def objectiveLinear (Y : Ω → Ω → ℝ) (J : Set Ω) (x y : Ω) : ℝ :=
  -(J ×ˢ J).indicator (Function.uncurry Y) (x, y)
private theorem integral_marked (alpha : unitInterval) (H : (Ω × Bool) → (Ω × Bool) → ℝ)
    (hH : Measurable (Function.uncurry H)) (B : ℝ) (hB : ∀ x y, ‖H x y‖ ≤ B) :
    (∫ p, H p.1 p.2 ∂(CappedModel.universalMeasure μ alpha).prod
      (CappedModel.universalMeasure μ alpha)) =
      ∫ p : Ω × Ω, (alpha : ℝ) ^ 2 * H (p.1, true) (p.2, true) +
        (alpha : ℝ) * (1 - (alpha : ℝ)) * H (p.1, true) (p.2, false) +
        (1 - (alpha : ℝ)) * (alpha : ℝ) * H (p.1, false) (p.2, true) +
        (1 - (alpha : ℝ)) ^ 2 * H (p.1, false) (p.2, false) ∂μ.prod μ := by
  let F : (Ω × Ω) × (Bool × Bool) → ℝ :=
    fun p => H (p.1.1, p.2.1) (p.1.2, p.2.2)
  have hF : Measurable F := hH.comp
    (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  have hi : Integrable F ((μ.prod μ).prod
      ((bernoulliMeasure true false alpha).prod (bernoulliMeasure true false alpha))) :=
    Integrable.of_bound hF.aestronglyMeasurable B (Eventually.of_forall (fun p => hB _ _))
  have hm := integral_map_of_stronglyMeasurable
    (μ := (CappedModel.universalMeasure μ alpha).prod (CappedModel.universalMeasure μ alpha))
    (CappedModel.universal_pair_shuffle (μ := μ) alpha).measurable hF.stronglyMeasurable
  rw [(CappedModel.universal_pair_shuffle (μ := μ) alpha).map_eq] at hm
  change (∫ p, F ((p.1.1, p.2.1), (p.1.2, p.2.2))
    ∂(CappedModel.universalMeasure μ alpha).prod (CappedModel.universalMeasure μ alpha)) = _
  rw [← hm, integral_prod _ hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  dsimp only [F]
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_bernoulliMeasure, smul_eq_mul]
  ring
theorem measurable_densityLinear (A : Ω → Ω → Bool) (J N : Set Ω)
    (hA : Measurable (Function.uncurry A)) (hJ : MeasurableSet J) (hN : MeasurableSet N) :
    Measurable (Function.uncurry (densityLinear A J N)) := by
  have hG : Measurable (fun p : Ω × Ω => if A p.1 p.2 = true then (1 : ℝ) else 0) :=
    measurable_const.ite (measurableSet_eq_fun hA measurable_const) measurable_const
  exact ((measurable_const.sub hG).indicator (hJ.prod hN)).sub (hG.indicator (hJ.prod hJ))
theorem measurable_densityQuadratic (A : Ω → Ω → Bool) (J : Set Ω)
    (hA : Measurable (Function.uncurry A)) (hJ : MeasurableSet J) :
    Measurable (Function.uncurry (densityQuadratic A J)) := by
  have hG : Measurable (fun p : Ω × Ω => if A p.1 p.2 = true then (1 : ℝ) else 0) :=
    measurable_const.ite (measurableSet_eq_fun hA measurable_const) measurable_const
  exact (hG.indicator (hJ.prod hJ)).div_const 2
theorem measurable_objectiveLinear (Y : Ω → Ω → ℝ) (J : Set Ω)
    (hY : Measurable (Function.uncurry Y)) (hJ : MeasurableSet J) :
    Measurable (Function.uncurry (objectiveLinear Y J)) :=
  (hY.indicator (hJ.prod hJ)).neg
omit [MeasurableSpace Ω] in
theorem densityLinear_bound (A : Ω → Ω → Bool) (J N : Set Ω) (x y : Ω) :
    ‖densityLinear A J N x y‖ ≤ 2 := by
  by_cases hx : x ∈ J <;> by_cases hy : y ∈ J <;> by_cases hn : y ∈ N <;>
    cases ha : A x y <;> norm_num [densityLinear, Set.indicator, hx, hy, hn, ha]
omit [MeasurableSpace Ω] in
theorem densityQuadratic_bound (A : Ω → Ω → Bool) (J : Set Ω) (x y : Ω) :
    ‖densityQuadratic A J x y‖ ≤ 1 := by
  by_cases hx : x ∈ J <;> by_cases hy : y ∈ J <;>
    cases ha : A x y <;> norm_num [densityQuadratic, Set.indicator, hx, hy, ha]
omit [MeasurableSpace Ω] in
theorem objectiveLinear_bound (Y : Ω → Ω → ℝ) (J : Set Ω) (B : ℝ)
    (hB : 0 ≤ B) (hY : ∀ x y, ‖Y x y‖ ≤ B) (x y : Ω) : ‖objectiveLinear Y J x y‖ ≤ B := by
  by_cases hx : x ∈ J <;> by_cases hy : y ∈ J <;>
    simp only [objectiveLinear, Set.mem_prod, hx, hy, and_self, and_true, and_false,
      ite_true, ite_false, Set.indicator_apply, neg_zero, norm_zero, norm_neg]
  all_goals first | exact hY _ _ | exact hB
omit [MeasurableSpace Ω] in
private theorem density_coins (A : Ω → Ω → Bool) (J N : Set Ω) (hdis : Disjoint J N)
    (alpha : ℝ) (x y : Ω) :
    alpha ^ 2 * (if adjacency A J N (x, true) (y, true) = true then 1 else 0) +
      alpha * (1 - alpha) * (if adjacency A J N (x, true) (y, false) = true then 1 else 0) +
      (1 - alpha) * alpha * (if adjacency A J N (x, false) (y, true) = true then 1 else 0) +
      (1 - alpha) ^ 2 * (if adjacency A J N (x, false) (y, false) = true then 1 else 0) =
      (if A x y = true then 1 else 0) +
        alpha * ((J ×ˢ N).indicator (fun p => 1 - if A p.1 p.2 = true then 1 else 0) (x, y) +
          (N ×ˢ J).indicator (fun p => 1 - if A p.1 p.2 = true then 1 else 0) (x, y)) -
        (2 * alpha - alpha ^ 2) *
          (J ×ˢ J).indicator (fun p => if A p.1 p.2 = true then 1 else 0) (x, y) := by
  by_cases hxJ : x ∈ J <;> by_cases hyJ : y ∈ J <;>
    by_cases hxN : x ∈ N <;> by_cases hyN : y ∈ N
  all_goals first
    | exact False.elim (disjoint_left.mp hdis hxJ hxN)
    | exact False.elim (disjoint_left.mp hdis hyJ hyN)
    | skip
  all_goals cases ha : A x y <;>
    simp [adjacency, active, removed, filled, Set.indicator, hxJ, hyJ, hxN, hyN, ha] <;> ring
omit [MeasurableSpace Ω] in
private theorem objective_coins (Y : Ω → Ω → ℝ) (J : Set Ω) (alpha : ℝ) (x y : Ω) :
    alpha ^ 2 * charge Y J (x, true) (y, true) +
      alpha * (1 - alpha) * charge Y J (x, true) (y, false) +
      (1 - alpha) * alpha * charge Y J (x, false) (y, true) +
      (1 - alpha) ^ 2 * charge Y J (x, false) (y, false) =
      Y x y - (2 * alpha - alpha ^ 2) * (J ×ˢ J).indicator (Function.uncurry Y) (x, y) := by
  by_cases hxJ : x ∈ J <;> by_cases hyJ : y ∈ J <;>
    simp [charge, removed, Set.indicator, hxJ, hyJ] <;> ring
theorem objective_marked (alpha : unitInterval) (Y : Ω → Ω → ℝ) (J : Set Ω)
    (hY : Measurable (Function.uncurry Y)) (hJ : MeasurableSet J)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ x y, ‖Y x y‖ ≤ B) :
    FiniteCappedSamplingCost.physicalObjective (CappedModel.universalMeasure μ alpha) (charge Y J) =
      FiniteCappedSamplingCost.physicalObjective μ Y +
        (alpha : ℝ) * (∫ p : Ω × Ω, objectiveLinear Y J p.1 p.2 ∂μ.prod μ) -
        (alpha : ℝ) ^ 2 * (∫ p : Ω × Ω, objectiveLinear Y J p.1 p.2 ∂μ.prod μ) / 2 := by
  have hi : Integrable (Function.uncurry Y) (μ.prod μ) :=
    Integrable.of_bound hY.aestronglyMeasurable B (Eventually.of_forall (fun p => hbound _ _))
  unfold FiniteCappedSamplingCost.physicalObjective
  rw [integral_marked alpha _ (measurable_charge Y J hY hJ) B (charge_bound Y J B hB hbound)]
  simp_rw [objective_coins]
  simp only [Prod.eta]
  have hsub := integral_sub hi ((hi.indicator (hJ.prod hJ)).const_mul (2 * (alpha : ℝ) - (alpha : ℝ) ^ 2))
  simp only [Function.uncurry] at hsub
  rw [hsub, integral_const_mul]
  have hlin : (∫ p : Ω × Ω, objectiveLinear Y J p.1 p.2 ∂μ.prod μ) =
      -(∫ p, (J ×ˢ J).indicator (Function.uncurry Y) p ∂μ.prod μ) := by
    exact integral_neg _
  rw [hlin]
  ring
theorem density_marked (alpha : unitInterval) (A : Ω → Ω → Bool) (J N : Set Ω)
    (hA : Measurable (Function.uncurry A)) (hJ : MeasurableSet J) (hN : MeasurableSet N)
    (hdis : Disjoint J N) (hAsym : ∀ x y, A x y = A y x) :
    FiniteCappedSamplingCost.physicalDensity (CappedModel.universalMeasure μ alpha) (adjacency A J N) =
      FiniteCappedSamplingCost.physicalDensity μ A +
        (alpha : ℝ) * (∫ p : Ω × Ω, densityLinear A J N p.1 p.2 ∂μ.prod μ) +
        (alpha : ℝ) ^ 2 * (∫ p : Ω × Ω, densityQuadratic A J p.1 p.2 ∂μ.prod μ) := by
  let G : Ω × Ω → ℝ := fun p => if A p.1 p.2 = true then 1 else 0
  let K : Ω × Ω → ℝ := fun p => 1 - G p
  have hGmeas : Measurable G :=
    measurable_const.ite (measurableSet_eq_fun hA measurable_const) measurable_const
  have hG : Integrable G (μ.prod μ) := Integrable.of_bound hGmeas.aestronglyMeasurable 1
    (Eventually.of_forall (fun p => by cases ha : A p.1 p.2 <;> norm_num [G, ha]))
  have hK : Integrable K (μ.prod μ) := (integrable_const 1).sub hG
  have hJJ := hG.indicator (hJ.prod hJ)
  have hJN := hK.indicator (hJ.prod hN)
  have hNJ := hK.indicator (hN.prod hJ)
  have hAdj := measurable_adjacency A J N hA hJ hN
  have hAdjReal : Measurable (fun p : (Ω × Bool) × (Ω × Bool) =>
      if adjacency A J N p.1 p.2 = true then (1 : ℝ) else 0) :=
    measurable_const.ite (measurableSet_eq_fun hAdj measurable_const) measurable_const
  unfold FiniteCappedSamplingCost.physicalDensity
  rw [integral_marked alpha (fun x y => if adjacency A J N x y = true then (1 : ℝ) else 0) hAdjReal 1
    (fun x y => by cases ha : adjacency A J N x y <;> norm_num [ha])]
  simp_rw [density_coins A J N hdis]
  have hsub := integral_sub (hG.add ((hJN.add hNJ).const_mul (alpha : ℝ)))
    (hJJ.const_mul (2 * (alpha : ℝ) - (alpha : ℝ) ^ 2))
  simp only [Pi.add_apply] at hsub
  rw [hsub]
  have hadd := integral_add hG ((hJN.add hNJ).const_mul (alpha : ℝ))
  simp only [Pi.add_apply] at hadd
  rw [hadd, integral_const_mul, integral_const_mul, integral_add hJN hNJ]
  have hswap : (∫ p, (N ×ˢ J).indicator K p ∂μ.prod μ) =
      ∫ p, (J ×ˢ N).indicator K p ∂μ.prod μ := by
    rw [← integral_prod_swap (fun p : Ω × Ω => (J ×ˢ N).indicator K p)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro p
    by_cases hx : p.1 ∈ N <;> by_cases hy : p.2 ∈ J <;>
      simp [Set.indicator, hx, hy, K, G, hAsym]
  rw [hswap]
  have hlin : (∫ p : Ω × Ω, densityLinear A J N p.1 p.2 ∂μ.prod μ) =
      (∫ p, (J ×ˢ N).indicator K p ∂μ.prod μ) -
        ∫ p, (J ×ˢ J).indicator G p ∂μ.prod μ := integral_sub hJN hJJ
  have hquad : (∫ p : Ω × Ω, densityQuadratic A J p.1 p.2 ∂μ.prod μ) =
      (∫ p, (J ×ˢ J).indicator G p ∂μ.prod μ) / 2 := integral_div _ _
  rw [hlin, hquad]
  ring
end Erdos1017.MarkedMissingEdit
end
end
-- SelectedCuspThreeMissingReturn
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ}
private theorem missing_direction_data (S : SelectedHighLowStructure W m) (i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) :
    let I := {x | S.ρ x = i.val}
    let J := S.cuspThreeMissingRegion i
    let N := S.rootNeighborhood i
    let f := MissingFlow.OneCenter.sourceDirection μ I J
    (∫ x, f x ∂μ) = 0 ∧
      (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x * f x ∂μ) =
        μ.real J * μ.real N - ∫ x in J, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x ∂μ ∧
      (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x * f x ∂μ) =
        (∫ p in J ×ˢ N, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ) -
          ∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ ∧
      kernelEnergy (μ := μ) (adjacencyKernel W) f =
        ∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ ∧
      kernelEnergy (μ := μ) (shiftedKernel W m) f =
        ∫ p in J ×ˢ J, shiftedKernel W m p.1 p.2 ∂μ.prod μ := by
  let I := {x | S.ρ x = i.val}
  let J := S.cuspThreeMissingRegion i
  let N := S.rootNeighborhood i
  let f := MissingFlow.OneCenter.sourceDirection μ I J
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hJ : MeasurableSet J := S.measurableSet_cuspThreeMissingRegion i
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood i
  have hA : 0 < μ.real I :=
    ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne' (measure_ne_top μ _)
  have hdisIJ : Disjoint I J := disjoint_left.mpr (fun _ hx hy => hy.1 hx)
  have hdisIN : Disjoint I N := S.rootNeighborhood_disjoint i
  have hdisJN : Disjoint J N := disjoint_left.mpr (fun _ hx hy => hx.2 hy)
  have hpartition (x : Ω) : x ∈ I ∨ x ∈ J ∨ x ∈ N := by
    by_cases hxI : x ∈ I
    · exact Or.inl hxI
    · by_cases hxN : x ∈ N
      · exact Or.inr (Or.inr hxN)
      · exact Or.inr (Or.inl ⟨hxI, hxN⟩)
  have hGzero : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I ∪ J →
      adjacencyKernel W p.1 p.2 = 0 := by
    filter_upwards [S.ae_original_root_adjacency i hW hd hgap] with p hp hx hy
    rw [hp hx]
    have hn : p.2 ∉ N := hy.elim
      (fun h => disjoint_left.mp hdisIN h) (fun h => h.2)
    exact ite_eq_right hn
  have hGII := hGzero.mono (fun _ hp hx hy => hp hx (Or.inl hy))
  have hGIJ := hGzero.mono (fun _ hp hx hy => hp hx (Or.inr hy))
  have hGJI : ∀ᵐ p ∂μ.prod μ, p.1 ∈ J → p.2 ∈ I →
      adjacencyKernel W p.1 p.2 = 0 := by
    filter_upwards [adjacencyKernel_symm W,
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hGIJ] with p hs hp hx hy
    exact hs.trans (hp hy hx)
  have hMzero : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I ∪ J →
      shiftedKernel W m p.1 p.2 = 0 := by
    filter_upwards [hW.complementary, hGzero] with p hc hz hx hy
    change (1 - adjacencyKernel W p.1 p.2) * shiftedKernel W m p.1 p.2 = 0 at hc
    simpa only [hz hx hy, sub_zero, one_mul] using hc
  have hMII := hMzero.mono (fun _ hp hx hy => hp hx (Or.inl hy))
  have hMIJ := hMzero.mono (fun _ hp hx hy => hp hx (Or.inr hy))
  have hmean : (∫ x, f x ∂μ) = 0 := by
    dsimp [f, MissingFlow.OneCenter.sourceDirection]
    rw [integral_sub ((MissingFlow.OneCenter.integrable_recipientDensity hI).const_mul _)
      ((integrable_const 1).indicator hJ), integral_const_mul,
      MissingFlow.OneCenter.integral_recipientDensity hI hA, integral_indicator hJ,
      setIntegral_const, smul_eq_mul]
    ring
  have hg : Integrable (g : Ω → ℝ) μ := (Lp.memLp g).integrable (by norm_num)
  have hgi : (∫ x in I, g x ∂μ) = μ.real I * μ.real N := by
    have he := wholeRowFiber_degree W m S.ρ i.val (S.hfibers i.val i.property).2.2.2
    rw [S.wholeRowDegree_eq_neighborhood_mass i] at he
    rw [integral_congr_ae he, setIntegral_const, smul_eq_mul]
  have hdegree : (∫ x, g x * f x ∂μ) =
      μ.real J * μ.real N - ∫ x in J, g x ∂μ := by
    have he : (fun x => g x * f x) = fun x =>
        μ.real J / μ.real I * I.indicator g x - J.indicator g x := by
      funext x
      by_cases hxI : x ∈ I <;> by_cases hxJ : x ∈ J <;>
        simp [f, MissingFlow.OneCenter.sourceDirection,
          MissingFlow.AtomicAssignment.recipientDensity, hxI, hxJ, div_eq_mul_inv] <;> ring
    rw [he, integral_sub ((hg.indicator hI).const_mul _) (hg.indicator hJ),
      integral_const_mul, integral_indicator hI, integral_indicator hJ, hgi]
    field_simp
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear (adjacencyKernel_measurable W)
      (adjacencyKernel_bound W) (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hprod := ((integrable_const (1 : ℝ) (μ := μ)).indicator hJ).mul_prod
    ((integrable_const (1 : ℝ) (μ := μ)).indicator hN)
  have hGj := integrable_kernel_bilinear (adjacencyKernel_measurable W)
    (adjacencyKernel_bound W) (integrable_const (1 : ℝ)) ((integrable_const 1).indicator hJ)
  have hGJJ := hG.indicator (hJ.prod hJ)
  have hinventory : (∫ p in J ×ˢ N, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ) =
      μ.real J * μ.real N - (∫ x in J, g x ∂μ) +
        ∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ := by
    rw [← integral_indicator (hJ.prod hN)]
    have he : (fun p : Ω × Ω => (J ×ˢ N).indicator
        (fun p => 1 - adjacencyKernel W p.1 p.2) p) =ᵐ[μ.prod μ]
        fun p => J.indicator (fun _ => (1 : ℝ)) p.1 * N.indicator (fun _ => (1 : ℝ)) p.2 -
          adjacencyKernel W p.1 p.2 * 1 * J.indicator (fun _ => (1 : ℝ)) p.1 +
          (J ×ˢ J).indicator (fun p => adjacencyKernel W p.1 p.2) p := by
      filter_upwards [hGJI] with p hz
      by_cases hx : p.1 ∈ J
      · rcases hpartition p.2 with hy | hy | hy
        · have hnJ : p.2 ∉ J := disjoint_left.mp hdisIJ hy
          have hnN : p.2 ∉ N := disjoint_left.mp hdisIN hy
          simp [hx, hnJ, hnN, hz hx hy]
        · have hnN : p.2 ∉ N := disjoint_left.mp hdisJN hy
          simp [hx, hy, hnN]
        · have hnJ : p.2 ∉ J := disjoint_right.mp hdisJN hy
          simp [hx, hy, hnJ]
      · simp [hx]
    rw [integral_congr_ae he]
    have hadd := integral_add (hprod.sub hGj) hGJJ
    simp only [Pi.sub_apply] at hadd
    rw [hadd, integral_sub hprod hGj, integral_prod_mul, integral_indicator hJ, integral_indicator hN,
      setIntegral_const, setIntegral_const, integral_indicator (hJ.prod hJ)]
    have hgj := adjacency_kernelPairing_one_eq_degree W (J.indicator (fun _ => 1))
      ((integrable_const 1).indicator hJ)
    rw [kernelPairing] at hgj
    have hright : (∫ x, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x *
        J.indicator (fun _ => 1) x ∂μ) = ∫ x in J, g x ∂μ := by
      rw [← integral_indicator hJ]
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by by_cases hx : x ∈ J <;> simp [hx, g])
    rw [hright] at hgj
    simp only [smul_eq_mul, mul_one] at hgj ⊢
    rw [hgj]
  have hGenergy := MissingFlow.OneCenter.energy_sourceDirection _
    (adjacencyKernel_measurable W) (adjacencyKernel_bound W) (adjacencyKernel_symm W) hI hJ hGII hGIJ
  have hMenergy := MissingFlow.OneCenter.energy_sourceDirection _
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m)
    ((shiftedMoment_symm W m).mono (fun _ hp => hp.symm)) hI hJ hMII hMIJ
  exact ⟨hmean, hdegree, by linarith only [hdegree, hinventory], hGenergy, hMenergy⟩
theorem cusp_three_missing_return (S : SelectedHighLowStructure W m) (i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonuniv : ¬(∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = i.val then 0 else 1)) :
    let J := S.cuspThreeMissingRegion i
    let A := S.originalAtomMass i
    let t := μ.real J
    let z := (∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2
    let v := ∫ p in J ×ˢ S.rootNeighborhood i, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
    let FJ := ∫ p in J ×ˢ J, shiftedKernel W m p.1 p.2 ∂μ.prod μ
    0 ≤ z ∧ 0 ≤ FJ ∧ 0 < v - 2 * z ∧
      (0 < z → 0 < FJ ∧ (2 + A / t) * z < v) ∧
      (z = 0 → FJ = 0 ∧ 0 < v) ∧ FJ ≤ 2 * (1 - m) * z := by
  let I := {x | S.ρ x = i.val}
  let J := S.cuspThreeMissingRegion i
  let N := S.rootNeighborhood i
  let A := S.originalAtomMass i
  let t := μ.real J
  let z := (∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2
  let v := ∫ p in J ×ˢ N, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
  let FJ := ∫ p in J ×ˢ J, shiftedKernel W m p.1 p.2 ∂μ.prod μ
  let f := MissingFlow.OneCenter.sourceDirection μ I J
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by norm_num [hdk]
  obtain ⟨ht, hlow, _, _, _⟩ :=
    S.cusp_three_low_slope_missing_region i hdk hW hgap hglobal hell hpeak hnonuniv
  change 0 < t at ht
  change ∀ᵐ x ∂μ.restrict J, x ∈ S.L ∧ g x < wholeRowDegree i.val at hlow
  rw [S.wholeRowDegree_eq_neighborhood_mass i] at hlow
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hJ : MeasurableSet J := S.measurableSet_cuspThreeMissingRegion i
  have hA : 0 < A :=
    ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne' (measure_ne_top μ _)
  have hA0 : A ≠ 0 := hA.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have hg : Integrable (g : Ω → ℝ) μ := (Lp.memLp g).integrable (by norm_num)
  obtain ⟨hmean, hconst, hdegree, hGenergy, hMenergy⟩ := missing_direction_data S i hW hd hgap
  change (∫ x, f x ∂μ) = 0 at hmean
  change (∫ x, g x * f x ∂μ) = t * μ.real N - ∫ x in J, g x ∂μ at hconst
  have hdegree' : (∫ x, g x * f x ∂μ) = v - 2 * z := by
    change (∫ x, g x * f x ∂μ) = v - ∫ p in J ×ˢ J,
      adjacencyKernel W p.1 p.2 ∂μ.prod μ at hdegree
    dsimp [z]
    linarith only [hdegree]
  have hGenergy' : kernelEnergy (μ := μ) (adjacencyKernel W) f = 2 * z := by
    dsimp [z]
    linarith only [hGenergy]
  change kernelEnergy (μ := μ) (shiftedKernel W m) f = FJ at hMenergy
  have hL : 0 < v - 2 * z := by
    have hi : Integrable (fun x => μ.real N - g x) (μ.restrict J) :=
      (integrable_const _).sub hg.integrableOn
    have hnonneg : ∀ᵐ x ∂μ.restrict J, 0 ≤ μ.real N - g x :=
      hlow.mono (fun _ hx => sub_nonneg.mpr hx.2.le)
    have hne : (∫ x in J, μ.real N - g x ∂μ) ≠ 0 := by
      intro hz
      have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hi).mp hz
      have hJne : μ J ≠ 0 := by
        intro he
        have hreal : t = 0 := by dsimp [t, measureReal_def]; rw [he]; rfl
        exact ht0 hreal
      obtain ⟨x, _, hx, hxzero⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hJne (hlow.and hzero)
      change μ.real N - g x = 0 at hxzero
      have hxlt : g x < μ.real N := hx.2
      linarith only [hxlt, hxzero]
    have hpos := lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) (Ne.symm hne)
    rw [integral_sub (integrable_const _) hg.integrableOn, setIntegral_const, smul_eq_mul] at hpos
    change 0 < t * μ.real N - ∫ x in J, g x ∂μ at hpos
    linarith only [hpos, hconst, hdegree']
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear (adjacencyKernel_measurable W)
      (adjacencyKernel_bound W) (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hM : Integrable (fun p : Ω × Ω => shiftedKernel W m p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear (shiftedKernel_measurable W m)
      (shiftedKernel_bound W m) (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hz : 0 ≤ z := div_nonneg (integral_nonneg (fun p => (adjacency_moment_mem W p).1)) (by norm_num)
  have hFJ : 0 ≤ FJ := integral_nonneg_of_ae (ae_restrict_of_ae
    (hW.moment_mem.mono (fun _ hx => hx.1)))
  have hcap : FJ ≤ 2 * (1 - m) * z := by
    have hbound : ∀ᵐ p ∂μ.prod μ,
        shiftedKernel W m p.1 p.2 ≤ (1 - m) * adjacencyKernel W p.1 p.2 := by
      apply Eventually.of_forall
      intro p
      have hc := charge_moment_le_adjacency W p
      have he := shiftedMoment_eq W m p
      change shiftedMoment W m p ≤ (1 - m) * W.moment CappedColor.adjacency p
      linarith only [hc, he]
    have hpaid : (∫ p in J ×ˢ J, shiftedKernel W m p.1 p.2 ∂μ.prod μ) ≤
        ∫ p in J ×ˢ J, (1 - m) * adjacencyKernel W p.1 p.2 ∂μ.prod μ :=
      integral_mono_ae hM.integrableOn (hG.integrableOn.const_mul (1 - m))
        (ae_restrict_of_ae hbound)
    rw [integral_const_mul] at hpaid
    dsimp [FJ, z]
    nlinarith only [hpaid]
  have hpositive (hzpos : 0 < z) : 0 < FJ := by
    by_contra hn
    have he : FJ = 0 := le_antisymm (le_of_not_gt hn) hFJ
    have hzero := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_ae (hW.moment_mem.mono (fun _ hx => hx.1))) hM.integrableOn).mp he
    have hGzero : ∀ᵐ p ∂(μ.prod μ).restrict (J ×ˢ J), adjacencyKernel W p.1 p.2 = 0 := by
      filter_upwards [hzero, ae_restrict_of_ae (hW.strict_gap_structure hd hgap).strict_support]
        with p hz hs
      change adjacencyKernel W p.1 p.2 = if 0 < shiftedKernel W m p.1 p.2 then 1 else 0 at hs
      change shiftedKernel W m p.1 p.2 = 0 at hz
      simpa only [hz, lt_self_iff_false, ite_false] using hs
    have hz0 : z = 0 := by dsimp [z]; rw [integral_eq_zero_of_ae hGzero]; norm_num
    linarith only [hzpos, hz0]
  have hreturn (hzpos : 0 < z) : (2 + A / t) * z < v := by
    let a := A / t
    let w := fun x => J.indicator (fun _ => a) x - I.indicator (fun _ => (1 : ℝ)) x
    have ha : 0 < a := div_pos hA ht
    have ha0 : a ≠ 0 := ha.ne'
    have hz0 : z ≠ 0 := hzpos.ne'
    have hw : Integrable w μ := ((integrable_const a).indicator hJ).sub ((integrable_const 1).indicator hI)
    have hscale : w = fun x => -a * f x := by
      funext x
      change J.indicator (fun _ => a) x - I.indicator (fun _ => (1 : ℝ)) x =
        -a * (t * I.indicator (fun _ => A⁻¹) x - J.indicator (fun _ => (1 : ℝ)) x)
      by_cases hxI : x ∈ I <;> by_cases hxJ : x ∈ J <;> simp [hxI, hxJ]
      all_goals dsimp [a]
      all_goals field_simp
      all_goals ring
    have hwm : (∫ x, w x ∂μ) = 0 := by rw [hscale, integral_const_mul, hmean, mul_zero]
    have hbelow : ∀ᵐ x ∂μ, -1 ≤ w x := by
      apply Eventually.of_forall
      intro x
      have hnonneg : 0 ≤ J.indicator (fun _ => a) x := indicator_nonneg (fun _ _ => ha.le) x
      have hone : I.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
        by_cases hx : x ∈ I <;> simp [hx]
      change -1 ≤ J.indicator (fun _ => a) x - I.indicator (fun _ => (1 : ℝ)) x
      linarith only [hnonneg, hone]
    have henergy_scale (K : Ω → Ω → ℝ) :
        kernelEnergy (μ := μ) K w = a ^ 2 * kernelEnergy (μ := μ) K f := by
      rw [hscale, kernelEnergy, kernelEnergy, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun p => by ring)
    have hwG : kernelEnergy (μ := μ) (adjacencyKernel W) w = a ^ 2 * (2 * z) := by
      rw [henergy_scale, hGenergy']
    have hwM : 0 < kernelEnergy (μ := μ) (shiftedKernel W m) w := by
      rw [henergy_scale, hMenergy]
      exact mul_pos (sq_pos_of_pos ha) (hpositive hzpos)
    have hwd : (∫ x, g x * w x ∂μ) = -a * (v - 2 * z) := by
      have he : (fun x => g x * w x) = fun x => -a * (g x * f x) := by
        rw [hscale]
        funext x
        ring
      rw [he, integral_const_mul, hdegree']
    by_contra hn
    have hbound : v - 2 * z ≤ a * z := by dsimp [a]; linarith only [le_of_not_gt hn]
    let tau := (v - 2 * z) / (a * z)
    have htau : tau ∈ Icc (0 : ℝ) 1 :=
      ⟨(div_pos hL (mul_pos ha hzpos)).le, (div_le_one (mul_pos ha hzpos)).mpr hbound⟩
    have htaupos : 0 < tau := div_pos hL (mul_pos ha hzpos)
    apply hW.no_density_return_of_positive_energy w hw hwm hbelow hwM tau htau htaupos
    rw [density_integrableTilt, hW.density_eq, hwd, hwG]
    dsimp [tau]
    field_simp
    ring
  refine ⟨hz, hFJ, hL, (fun hzpos => ⟨hpositive hzpos, hreturn hzpos⟩), ?_, hcap⟩
  intro hz0
  change z = 0 at hz0
  change FJ = 0 ∧ 0 < v
  refine ⟨by rw [hz0] at hcap; nlinarith only [hcap, hFJ], ?_⟩
  rw [hz0] at hL
  linarith only [hL]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
