import Conjectures.Erdos.P269.Part37
noncomputable section
/- Inlined local module OrdinaryWallPointPacket. -/
section


/-! Singleton differential packet and its quantitative point symbol. -/
namespace Erdos269Proof

open scoped Classical

variable {E σ τ ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype σ] [Fintype τ] [DecidableEq ι]

theorem ordinaryWall_residual_card (rays own : Finset ι) {n : ℕ}
    (hsub : own ⊆ rays) (hcard : own.card = n) :
    (rays \ own).card = rays.card - n := by
  rw [Finset.card_sdiff_of_subset hsub, hcard]

omit [NormedSpace ℝ E] [DecidableEq ι] in
theorem ordinaryWall_packet_direction_list (rays : Finset ι) (direction : ι → E) (e : E) :
    List.ofFn (pointDirectionTuple (rays.card + 2) ([e, e] ++ rays.toList.map direction)) =
      [e, e] ++ rays.toList.map direction :=
  ofFn_pointDirectionTuple (by simp)

omit [NormedSpace ℝ E] in
theorem ordinaryWall_packet_residual_list (rays own : Finset ι) (direction : ι → E) {n : ℕ}
    (hsub : own ⊆ rays) (hcard : own.card = n) :
    List.ofFn (pointDirectionTuple (rays.card - n) ((rays \ own).toList.map direction)) =
      (rays \ own).toList.map direction :=
  ofFn_pointDirectionTuple (by simpa using ordinaryWall_residual_card rays own hsub hcard)

/-- The singleton front factor has coefficient one and leaves the cone symbol unchanged. -/
theorem pointDistributionCoordinateSymbol_singleton_product
    (coord : E ≃L[ℝ] (σ → ℝ)) (cones : Finset J) (weight : J → ℝ)
    {k : ℕ} (residual : J → Fin k → E) :
    pointDistributionCoordinateSymbol (({()} : Finset Unit) ×ˢ cones)
      (fun jc => (1 : ℝ) * weight jc.2) coord (fun jc => residual jc.2) =
      pointDistributionCoordinateSymbol cones weight coord residual := by
  simp only [pointDistributionCoordinateSymbol, Finset.sum_product, Finset.sum_singleton, one_mul]

omit [DecidableEq ι] in
/-- The wall filter keeps all own rays of each retained cone, with their occurrence labels. -/
theorem ordinarySymbolWallCones_own_subset
    (rays : Finset ι) (cones : Finset J) (own : J → Finset ι)
    (hsub : ∀ c ∈ cones, own c ⊆ rays) (coordinate : ι → σ → ℝ) (normal : σ → ℝ)
    {c : J} (hc : c ∈ ordinarySymbolWallCones cones own coordinate normal) :
    own c ⊆ ordinarySymbolWallRays rays coordinate normal := by
  simp only [ordinarySymbolWallCones, Finset.mem_filter] at hc
  intro i hi
  simp only [ordinarySymbolWallRays, Finset.mem_filter]
  exact ⟨hsub c hc.1 hi, hc.2 i hi⟩

/-- A single exact power lower bounds one coefficient of the packet's residual symbol. -/
theorem exists_ordinaryWall_packet_coefficient {n : ℕ}
    (coord : E ≃L[ℝ] (σ → ℝ)) (rays : Finset ι) (direction : ι → E)
    (cones : Finset J) (own : J → Finset ι) (weight : J → ℝ)
    (hsub : ∀ c ∈ cones, own c ⊆ rays) (hcard : ∀ c ∈ cones, (own c).card = n)
    (normal : σ → ℝ) (rationalCoordinate : ι → τ → ℚ) (rationalWeight : J → ℚ)
    {R scaleDepth chartHeight dualHeight gapDepth scale : ℝ}
    (hR : 1 ≤ R) (hchartHeight : 0 ≤ chartHeight) (hdualHeight : 0 ≤ dualHeight)
    (hgapDepth : 0 ≤ gapDepth) (hscale : R ^ (-scaleDepth) ≤ |scale|)
    (hnormal : ∀ j, |normal j| ≤ R ^ dualHeight)
    (hgap : ∀ i ∈ rays, (∑ j, coord (direction i) j * normal j) ≠ 0 →
      R ^ (-gapDepth) ≤ |∑ j, coord (direction i) j * normal j|) :
    let coordinate := fun i => coord (direction i)
    let wallRays := ordinarySymbolWallRays rays coordinate normal
    let wallCones := ordinarySymbolWallCones cones own coordinate normal
    let kWall := wallRays.card - n
    let q := wallCones.card + wallRays.card * Fintype.card τ * kWall
    let exponent := scaleDepth + chartHeight * (q : ℝ) +
      (gapDepth + dualHeight) * (rays.card : ℝ)
    let cost := wallInterpolationCost rays.card * (rays.card + 1 : ℝ) ^ Fintype.card σ *
      (rays.card + 1 : ℝ) ^ rays.card
    wallRosterSymbol wallRays rationalCoordinate wallCones own rationalWeight ≠ 0 →
    (∀ i ∈ wallRays, ∀ j, ((rationalCoordinate i j).den : ℝ) ≤ R ^ chartHeight) →
    (∀ i ∈ wallRays, ∀ j, |(rationalCoordinate i j : ℝ)| ≤ R ^ chartHeight) →
    (∀ c ∈ wallCones, ((rationalWeight c).den : ℝ) ≤ R ^ chartHeight) →
    (∀ c ∈ wallCones, |(rationalWeight c : ℝ)| ≤ R ^ chartHeight) →
    (∀ c ∈ wallCones, weight c = scale * (rationalWeight c : ℝ)) →
    (∀ x : τ → ℕ, (∀ j, x j ≤ kWall) →
      ∃ base : σ → ℝ, (∀ j, |base j| ≤ R ^ dualHeight) ∧ ∀ i ∈ wallRays,
        (∑ j, coordinate i j * base j) = ((∑ j, rationalCoordinate i j * (x j : ℚ) : ℚ) : ℝ)) →
    ∃ α, 0 < R ^ (-exponent) / cost ∧ R ^ (-exponent) / cost ≤
      |(pointDistributionCoordinateSymbol (({()} : Finset Unit) ×ˢ cones)
        (fun jc => (1 : ℝ) * weight jc.2) coord
        (fun jc => pointDirectionTuple (rays.card - n) ((rays \ own jc.2).toList.map direction))).coeff α| := by
  intro coordinate wallRays wallCones kWall q exponent cost hwall hden hcoords hweightDen
    hweight hconvert hlift
  have hk (c : J) (hc : c ∈ cones) : (rays \ own c).card = rays.card - n :=
    ordinaryWall_residual_card rays (own c) (hsub c hc) (hcard c hc)
  have hkWall (c : J) (hc : c ∈ wallCones) : (wallRays \ own c).card = kWall := by
    have hmem : c ∈ cones := (Finset.mem_filter.mp hc).1
    exact ordinaryWall_residual_card wallRays (own c)
      (ordinarySymbolWallCones_own_subset rays cones own hsub coordinate normal hc) (hcard c hmem)
  obtain ⟨α, hα⟩ := exists_point_coefficient_of_rational_wall coord rays direction cones own weight
    normal rationalCoordinate rationalWeight hsub hk hR hchartHeight hdualHeight hgapDepth hscale
    hnormal hgap hkWall hwall hden hcoords hweightDen hweight hconvert hlift
  refine ⟨α, point_coefficient_power_lower_positive (zero_lt_one.trans_le hR) _ _, ?_⟩
  rw [pointDistributionCoordinateSymbol_singleton_product coord cones weight
    (fun c => pointDirectionTuple (rays.card - n) ((rays \ own c).toList.map direction))]
  exact hα

end Erdos269Proof

end

/- Inlined local module ForcingSampleDistributionShift. -/
section





/-! Translation of a cone resolution to the actual main-copy vertices. -/

namespace Erdos269Proof

open MeasureTheory Set
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def forcingTranslateTest (a : E) (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) :
    𝓓((⊤ : TopologicalSpace.Opens E), ℝ) :=
  ⟨fun x => φ (x - a), φ.contDiff.comp (contDiff_id.sub contDiff_const),
    by simpa only [Function.comp_def, Homeomorph.coe_addRight, sub_eq_add_neg] using
      φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-a)), by simp⟩

theorem forcingTranslateTest_apply (a : E)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) (x : E) :
    forcingTranslateTest a φ x = φ (x - a) := rfl

theorem forcingTranslateTest_directions (a : E) (vs : List E)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) :
    pointTestDirections vs (forcingTranslateTest a φ) =
      forcingTranslateTest a (pointTestDirections vs φ) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    ext x
    simp only [pointTestDirections, testFunction_directional_apply, ih]
    change fderiv ℝ (fun x => pointTestDirections vs φ (x - a)) x v =
      fderiv ℝ (pointTestDirections vs φ) (x - a) v
    rw [show (fun x => pointTestDirections vs φ (x - a)) =
      (fun x => pointTestDirections vs φ (x + -a)) by simp only [sub_eq_add_neg],
      fderiv_comp_add_right]
    rw [sub_eq_add_neg]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem forcing_shift_ofFun_apply (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f : E → ℝ) (a : E)
    (hf : LocallyIntegrableOn f (⊤ : TopologicalSpace.Opens E) μ)
    (hfa : LocallyIntegrableOn (fun x => f (x + a)) (⊤ : TopologicalSpace.Opens E) μ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) :
    (Distribution.ofFun ⊤ (fun x => f (x + a)) μ ⊤) φ =
      (Distribution.ofFun ⊤ f μ ⊤) (forcingTranslateTest a φ) := by
  rw [Distribution.ofFun_apply hfa, Distribution.ofFun_apply hf]
  have h := integral_add_right_eq_self (μ := μ) (fun x => φ (x - a) * f x) a
  simpa only [add_sub_cancel_right, smul_eq_mul, forcingTranslateTest_apply] using h

theorem forcing_shift_directions_apply (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (vs : List E) (f : E → ℝ) (a : E)
    (hf : LocallyIntegrableOn f (⊤ : TopologicalSpace.Opens E) μ)
    (hfa : LocallyIntegrableOn (fun x => f (x + a)) (⊤ : TopologicalSpace.Opens E) μ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) :
    distributionDirections vs (Distribution.ofFun ⊤ (fun x => f (x + a)) μ ⊤) φ =
      distributionDirections vs (Distribution.ofFun ⊤ f μ ⊤) (forcingTranslateTest a φ) := by
  rw [distributionDirections_apply_pointTestDirections,
    forcing_shift_ofFun_apply μ f a hf hfa, ← forcingTranslateTest_directions,
    distributionDirections_apply_pointTestDirections]

theorem forcing_shift_cone_apply {n : ℕ} (x a : E) (ray : Fin n → E)
    (hray : LinearIndependent ℝ ray) (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) :
    simplicialConeDistribution (x - a) ray φ =
      simplicialConeDistribution x ray (forcingTranslateTest a φ) := by
  rw [simplicialConeDistribution_apply _ hray, simplicialConeDistribution_apply _ hray]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp only [forcingTranslateTest_apply, simplicialConeParameter]
    congr 1
    abel

theorem forcing_shift_cone_resolution (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {K : Type*} (cones : Finset K) (dim : K → ℕ) (ray : ∀ c, Fin (dim c) → E)
    (amp : K → ℝ) (first : List E) (f : E → ℝ) (a : E)
    (hf : LocallyIntegrableOn f (⊤ : TopologicalSpace.Opens E) μ)
    (hfa : LocallyIntegrableOn (fun x => f (x + a)) (⊤ : TopologicalSpace.Opens E) μ)
    (hray : ∀ c ∈ cones, LinearIndependent ℝ (ray c))
    (hcone : distributionDirections first (Distribution.ofFun ⊤ f μ ⊤) =
      ∑ c ∈ cones, amp c • simplicialConeDistribution (0 : E) (ray c)) :
    distributionDirections first (Distribution.ofFun ⊤ (fun x => f (x + a)) μ ⊤) =
      ∑ c ∈ cones, amp c • simplicialConeDistribution (-a) (ray c) := by
  ext φ
  rw [forcing_shift_directions_apply μ first f a hf hfa, hcone]
  simp only [sum_apply, smul_apply]
  apply Finset.sum_congr rfl
  intro c hc
  rw [← forcing_shift_cone_apply (0 : E) a (ray c) (hray c hc), zero_sub]

end Erdos269Proof

end

/- Inlined local module DistributionLocalAffine. -/
section



/-! Two derivatives annihilate an affine function locally on the support of a test. -/

namespace Erdos269Proof

open MeasureTheory Set
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem testFunction_directional_tsupport_subset (v : E)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) :
    tsupport (TestFunction.lineDerivCLM ℝ v φ : 𝓓(⊤, ℝ)) ⊆ tsupport φ := by
  have h : ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(⊤, ℝ)) : E → ℝ) =
      fun y => fderiv ℝ φ y v := funext (testFunction_directional_apply v φ)
  rw [h]
  exact tsupport_fderiv_apply_subset ℝ v

theorem distributionDirections_apply_congr_of_tsupport (vs : List E)
    (T U : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (h : ∀ ψ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ), tsupport ψ ⊆ tsupport φ → T ψ = U ψ) :
    distributionDirections vs T φ = distributionDirections vs U φ := by
  induction vs generalizing T U with
  | nil => exact h φ Subset.rfl
  | cons v vs ih =>
    rw [distributionDirections_cons, distributionDirections_cons]
    apply ih
    intro ψ hψ
    simp only [Distribution.lineDerivCLM_apply]
    rw [h _ ((testFunction_directional_tsupport_subset v ψ).trans hψ)]

variable [MeasurableSpace E] [BorelSpace E]

theorem distributionDirections_ofFun_eq_of_eqOn_tsupport (μ : Measure E) (vs : List E)
    {f g : E → ℝ} (hf : LocallyIntegrableOn f (⊤ : TopologicalSpace.Opens E) μ)
    (hg : LocallyIntegrableOn g (⊤ : TopologicalSpace.Opens E) μ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) (h : EqOn f g (tsupport φ)) :
    distributionDirections vs (Distribution.ofFun ⊤ f μ ⊤) φ =
      distributionDirections vs (Distribution.ofFun ⊤ g μ ⊤) φ := by
  apply distributionDirections_apply_congr_of_tsupport
  intro ψ hψ
  rw [Distribution.ofFun_apply hf, Distribution.ofFun_apply hg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change ψ y • f y = ψ y • g y
    by_cases hy : y ∈ tsupport φ
    · rw [h hy]
    · have hzero : ψ y = 0 := by
        by_contra hm
        exact hy (hψ (subset_closure hm))
      simp only [hzero, zero_smul]

variable [FiniteDimensional ℝ E]

theorem distribution_lineDeriv_affine (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (v : E) (b : ℝ) (ℓ : E →L[ℝ] ℝ) :
    Distribution.lineDerivCLM v (Distribution.ofFun ⊤ (fun x : E => b + ℓ x) μ ⊤) =
      Distribution.ofFun ⊤ (fun _ : E => ℓ v) μ ⊤ := by
  ext φ
  let f : E → ℝ := fun x => b + ℓ x
  let ψ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ) := TestFunction.lineDerivCLM ℝ v φ
  have hf : Continuous f := continuous_const.add ℓ.continuous
  have hloc : LocallyIntegrableOn f (⊤ : TopologicalSpace.Opens E) μ :=
    hf.locallyIntegrable.locallyIntegrableOn _
  have hc : LocallyIntegrableOn (fun _ : E => ℓ v) (⊤ : TopologicalSpace.Opens E) μ :=
    locallyIntegrableOn_const _
  have hdf (x : E) : HasFDerivAt f ℓ x := ℓ.hasFDerivAt.const_add b
  have hψ (x : E) : ψ x = fderiv ℝ φ x v := testFunction_directional_apply v φ x
  rw [Distribution.lineDerivCLM_apply, Distribution.ofFun_apply hloc, Distribution.ofFun_apply hc]
  simp only [smul_eq_mul]
  change -(∫ x, ψ x * f x ∂μ) = ∫ x, φ x * ℓ v ∂μ
  have hi₁ : Integrable (fun x => ℓ v * φ x) μ :=
    ((φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _)
  have hi₂ : Integrable (fun x => f x * fderiv ℝ φ x v) μ := by
    simpa only [hψ, smul_eq_mul, mul_comm] using ψ.integrable_smul hloc
  have hi₃ : Integrable (fun x => f x * φ x) μ := by
    simpa only [smul_eq_mul, mul_comm] using φ.integrable_smul hloc
  have hbp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := f) (g := (φ : E → ℝ)) (v := v)
    (by simp_rw [(hdf _).fderiv]; exact hi₁) hi₂ hi₃
    (fun x _ => (hdf x).differentiableAt) (fun x _ => (φ.contDiff.differentiable (by simp) x))
  simp_rw [(hdf _).fderiv, ← hψ] at hbp
  simp_rw [mul_comm (ψ _) (f _), hbp, neg_neg, mul_comm (ℓ v) (φ _)]

theorem distributionDirections_ofFun_eq_zero_of_eqOn_affine
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (vs : List E) (hlen : 2 ≤ vs.length)
    (f : E → ℝ) (hf : LocallyIntegrableOn f (⊤ : TopologicalSpace.Opens E) μ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) (b : ℝ) (ℓ : E →L[ℝ] ℝ)
    (h : EqOn f (fun x => b + ℓ x) (tsupport φ)) :
    distributionDirections vs (Distribution.ofFun ⊤ f μ ⊤) φ = 0 := by
  have hloc : LocallyIntegrableOn (fun x : E => b + ℓ x) (⊤ : TopologicalSpace.Opens E) μ :=
    (continuous_const.add ℓ.continuous).locallyIntegrable.locallyIntegrableOn _
  rw [distributionDirections_ofFun_eq_of_eqOn_tsupport μ vs hf hloc φ h]
  cases vs with
  | nil => simp at hlen
  | cons v vs =>
    cases vs with
    | nil => simp at hlen
    | cons u rest =>
      rw [distributionDirections_cons, distribution_lineDeriv_affine, distributionDirections_cons]
      have hc : Distribution.lineDerivCLM u (Distribution.ofFun ⊤ (fun _ : E => ℓ v) μ ⊤) =
          (0 : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) := by
        calc
          _ = Distribution.ofFun ⊤ (0 : E → ℝ) μ ⊤ := by
            simpa only [zero_apply, add_zero, Pi.zero_def] using
              distribution_lineDeriv_affine μ u (ℓ v) (0 : E →L[ℝ] ℝ)
          _ = 0 := Distribution.ofFun_zero
      rw [hc, map_zero]
      rfl

end Erdos269Proof

end

/- Inlined local module ForcingSampleLocalPoint. -/
section




/-! Only the empty main vertex survives on a small test support. -/

namespace Erdos269Proof

open MeasureTheory Set
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem forcing_continuous_distribution_sum {D : Type*} (s : Finset D)
    (f : D → E → ℝ) (hf : ∀ d ∈ s, Continuous (f d)) :
    (Distribution.ofFun ⊤ (∑ d ∈ s, f d) μ ⊤ : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) =
      ∑ d ∈ s, Distribution.ofFun ⊤ (f d) μ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert d s hd ih =>
    have hfd := hf d (Finset.mem_insert_self _ _)
    have hfs : ∀ j ∈ s, Continuous (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum : Continuous (∑ j ∈ s, f j) := by
      simpa only [← Finset.sum_apply] using continuous_finsetSum s hfs
    rw [Finset.sum_insert hd, Finset.sum_insert hd,
      Distribution.ofFun_add (hfd.locallyIntegrable.locallyIntegrableOn _)
        (hsum.locallyIntegrable.locallyIntegrableOn _), ih hfs]

theorem forcing_shifted_cones_to_points {K : Type*} (cones : Finset K) {n : ℕ}
    (ray : K → Fin n → E) (amp : K → ℝ) (first tail : List E)
    (residual : K → List E) (base : E → ℝ) (offset : E)
    (hbase : LocallyIntegrableOn base (⊤ : TopologicalSpace.Opens E) μ)
    (hshift : LocallyIntegrableOn (fun y => base (y + offset)) (⊤ : TopologicalSpace.Opens E) μ)
    (hray : ∀ c ∈ cones, LinearIndependent ℝ (ray c))
    (hperm : ∀ c ∈ cones, tail.Perm (List.ofFn (ray c) ++ residual c))
    (hcone : distributionDirections first (Distribution.ofFun ⊤ base μ ⊤) =
      ∑ c ∈ cones, amp c • simplicialConeDistribution (0 : E) (ray c)) :
    distributionDirections (first ++ tail)
        (Distribution.ofFun ⊤ (fun y => base (y + offset)) μ ⊤) =
      ∑ c ∈ cones, amp c • distributionDirections (residual c)
        (Distribution.delta (-offset) : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) := by
  rw [distributionDirections_append,
    forcing_shift_cone_resolution μ cones (fun _ => n) ray amp first base offset hbase hshift hray hcone]
  exact distributionDirections_cone_sum_to_points cones (fun _ => n) (fun _ => -offset)
    ray amp tail residual hray hperm

theorem forcing_local_packet_point {D J K : Type*} [Fintype D] [DecidableEq D]
    (main : Finset D) (empty : D) (hempty : empty ∈ main)
    (base : E → ℝ) (phase : D → E → ℝ) (offset : D → E) (weight : D → ℝ)
    (hbase : Continuous base)
    (hphase : ∀ d, Continuous (phase d)) {w : ℝ}
    (hmain : ∀ d ∈ main, ∃ b : ℝ, ∃ ℓ : E →L[ℝ] ℝ, EqOn (phase d)
      (fun y => base (y + offset d) + (b + ℓ y)) (Metric.closedBall (0 : E) w))
    (hzero : offset empty = 0)
    (hgap : ∀ d ∈ main, d ≠ empty → -offset d ∉ Metric.closedBall (0 : E) w)
    (haux : ∀ d ∉ main, ∃ b : ℝ, ∃ ℓ : E →L[ℝ] ℝ,
      EqOn (phase d) (fun y => b + ℓ y) (Metric.closedBall (0 : E) w))
    (opTerms : Finset J) (opCoeff : J → ℝ) {L k n : ℕ} (hL : 2 ≤ L)
    (dirs : J → Fin L → E) (first : List E) (tail : J → List E)
    (hdirs : ∀ j ∈ opTerms, List.ofFn (dirs j) = first ++ tail j)
    (cones : Finset K) (ray : K → Fin n → E) (amp : K → ℝ)
    (residual : J → K → Fin k → E)
    (hray : ∀ c ∈ cones, LinearIndependent ℝ (ray c))
    (hperm : ∀ j ∈ opTerms, ∀ c ∈ cones,
      (tail j).Perm (List.ofFn (ray c) ++ List.ofFn (residual j c)))
    (hcone : distributionDirections first (Distribution.ofFun ⊤ base μ ⊤) =
      ∑ c ∈ cones, amp c • simplicialConeDistribution (0 : E) (ray c))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (hφ : tsupport φ ⊆ Metric.closedBall 0 w) :
    pointHomogeneousOperator opTerms opCoeff dirs
      (Distribution.ofFun ⊤ (fun y => ∑ d, weight d * phase d y) μ ⊤) φ =
      weight empty * pointHomogeneousOperator (opTerms ×ˢ cones)
        (fun jc => opCoeff jc.1 * amp jc.2) (fun jc => residual jc.1 jc.2)
        (Distribution.delta 0 : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) φ := by
  classical
  have hlocal (j : J) (hj : j ∈ opTerms) (d : D) :
      distributionDirections (List.ofFn (dirs j)) (Distribution.ofFun ⊤ (phase d) μ ⊤) φ =
        if d = empty then
          (∑ c ∈ cones, amp c • distributionDirections (List.ofFn (residual j c))
            (Distribution.delta 0 : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ))) φ
        else 0 := by
    by_cases hd : d ∈ main
    · obtain ⟨b, ℓ, hdlocal⟩ := hmain d hd
      have hshiftCont : Continuous (fun y => base (y + offset d)) :=
        hbase.comp (continuous_id.add continuous_const)
      have hshift : LocallyIntegrableOn (fun y => base (y + offset d))
          (⊤ : TopologicalSpace.Opens E) μ := by
        exact hshiftCont.locallyIntegrable.locallyIntegrableOn _
      have hlin : LocallyIntegrableOn (fun y : E => b + ℓ y) (⊤ : TopologicalSpace.Opens E) μ :=
        (continuous_const.add ℓ.continuous).locallyIntegrable.locallyIntegrableOn _
      have hsum : LocallyIntegrableOn (fun y => base (y + offset d) + (b + ℓ y))
          (⊤ : TopologicalSpace.Opens E) μ := hshift.add hlin
      have hann := distributionDirections_ofFun_eq_zero_of_eqOn_affine μ (List.ofFn (dirs j))
        (by simpa using hL) (fun y : E => b + ℓ y) hlin φ b ℓ (fun _ _ => rfl)
      rw [distributionDirections_ofFun_eq_of_eqOn_tsupport μ _
        ((hphase d).locallyIntegrable.locallyIntegrableOn _) hsum φ
        (fun y hy => hdlocal (hφ hy)),
        show (fun y => base (y + offset d) + (b + ℓ y)) =
          (fun y => base (y + offset d)) + (fun y => b + ℓ y) from rfl,
        Distribution.ofFun_add hshift hlin, map_add, add_apply, hann, add_zero, hdirs j hj,
        forcing_shifted_cones_to_points μ cones ray amp first (tail j)
          (fun c => List.ofFn (residual j c)) base (offset d)
          (hbase.locallyIntegrable.locallyIntegrableOn _) hshift hray (hperm j hj) hcone]
      by_cases he : d = empty
      · simp only [he, hzero, neg_zero, ite_true]
      · rw [ite_eq_right he]
        simp only [sum_apply, smul_apply]
        apply Finset.sum_eq_zero
        intro c hc
        rw [distributionDirections_delta_apply_eq_zero _ _ φ (fun h => hgap d hd he (hφ h)),
          smul_zero]
    · have he : d ≠ empty := fun he => hd (he ▸ hempty)
      rw [ite_eq_right he]
      obtain ⟨b, ℓ, hℓ⟩ := haux d hd
      exact distributionDirections_ofFun_eq_zero_of_eqOn_affine μ (List.ofFn (dirs j))
        (by simpa using hL) (phase d) ((hphase d).locallyIntegrable.locallyIntegrableOn _)
        φ b ℓ (fun y hy => hℓ (hφ hy))
  have hdistr : (Distribution.ofFun ⊤ (fun y => ∑ d, weight d * phase d y) μ ⊤ :
      𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) =
      ∑ d, weight d • Distribution.ofFun ⊤ (phase d) μ ⊤ := by
    have he : (fun y => ∑ d, weight d * phase d y) =
        ∑ d, weight d • phase d := by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum := forcing_continuous_distribution_sum μ Finset.univ
      (fun d => weight d • phase d) (fun d _ => (hphase d).const_smul _)
    rw [he]
    simpa only [Distribution.ofFun_smul] using hsum
  rw [hdistr]
  simp only [pointHomogeneousOperator, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp_rw [hlocal j hj]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    sum_apply, smul_apply, smul_eq_mul]
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  ring

end Erdos269Proof

end

/- Inlined local module WeightedMinClockLocalPoint. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The actual ordinary-wall operator isolates the empty main copy on its phase ball. -/
namespace Erdos269Proof

open MeasureTheory MeasureTheory.Measure Set
open scoped Distributions Classical



variable {r d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {u : EuclideanSpace ℝ (Fin r)}
  {ref : Fin r} {split : clockReferenceSection W ref ≃L[ℝ] E × ℝ}
  {s : Finset (Fin r)} {H : ℝ} (D : WeightedMinClockRosterData W u ref split s H)
  (hu : u ∈ W) (hs : ∀ i, 0 < u i) (base : Module.Basis (Fin d) ℝ E)
  (μ : Measure E) [IsAddHaarMeasure μ] (prime : Fin r → ℝ)













theorem weightedMinClock_local_packet_point {I : Type*} [Fintype I] [DecidableEq I]
    (main : Finset I) (empty : I) (hempty : empty ∈ main)
    (phase : I → (E × ℝ) → ℝ) (offset : I → (E × ℝ)) (packetWeight : I → ℝ)
    (hphase : ∀ i, Continuous (phase i)) {w : ℝ}
    (hmain : ∀ i ∈ main, ∃ b : ℝ, ∃ ℓ : (E × ℝ) →L[ℝ] ℝ, EqOn (phase i)
      (fun y => (Erdos269Proof.verticalWeightedMinimum s prime (Erdos269Proof.clockGraphSlope W u ref split) (fun y i => Erdos269Proof.clockGraphOffset W u ref split i y)) (y + offset i) + (b + ℓ y)) (Metric.closedBall (0 : (E × ℝ)) w))
    (hzero : offset empty = 0)
    (hgap : ∀ i ∈ main, i ≠ empty → -offset i ∉ Metric.closedBall (0 : (E × ℝ)) w)
    (haux : ∀ i ∉ main, ∃ b : ℝ, ∃ ℓ : (E × ℝ) →L[ℝ] ℝ,
      EqOn (phase i) (fun y => b + ℓ y) (Metric.closedBall (0 : (E × ℝ)) w))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) (hφ : tsupport φ ⊆ Metric.closedBall 0 w) :
    pointHomogeneousOperator ({()} : Finset Unit) (fun _ => 1)
      (fun _ => pointDirectionTuple ((((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card + 2) ([(((0 : E), (1 : ℝ))), (((0 : E), (1 : ℝ)))] ++ (((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).toList.map (Erdos269Proof.weightedMinClockDirection D hu hs)))
      (Distribution.ofFun ⊤ (fun y => ∑ i, packetWeight i * phase i y) (μ.prod volume) ⊤) φ =
    packetWeight empty * pointHomogeneousOperator (({()} : Finset Unit) ×ˢ ((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d))))
      (fun jc => (1 : ℝ) * (Erdos269Proof.weightedMinClockConeWeight D hu hs base μ prime) jc.2)
      (fun jc => pointDirectionTuple ((((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card - d) ((((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d))) \ ((fun c : (Erdos269Proof.WeightedMinClockCones D d) => Finset.univ.image (Prod.mk c : Fin d → (Erdos269Proof.WeightedMinClockCones D d × Fin d)))) jc.2).toList.map (Erdos269Proof.weightedMinClockDirection D hu hs)))
      (Distribution.delta 0 : 𝓓'((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) φ := by
  have hcont : Continuous (Erdos269Proof.verticalWeightedMinimum s prime (Erdos269Proof.clockGraphSlope W u ref split) (fun y i => Erdos269Proof.clockGraphOffset W u ref split i y)) :=
    continuous_verticalWeightedMinimum s prime (clockGraphSlope W u ref split) (clockGraphOffset W u ref split)
  exact forcing_local_packet_point (μ.prod volume) main empty hempty (Erdos269Proof.verticalWeightedMinimum s prime (Erdos269Proof.clockGraphSlope W u ref split) (fun y i => Erdos269Proof.clockGraphOffset W u ref split i y)) phase offset packetWeight
    hcont hphase hmain hzero hgap haux ({()} : Finset Unit) (fun _ => 1)
    (L := (((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card + 2) (k := (((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card - d) (n := d) (by omega)
    (fun _ => pointDirectionTuple ((((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card + 2) ([(((0 : E), (1 : ℝ))), (((0 : E), (1 : ℝ)))] ++ (((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).toList.map (Erdos269Proof.weightedMinClockDirection D hu hs)))
    [(((0 : E), (1 : ℝ))), (((0 : E), (1 : ℝ)))] (fun _ => (((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).toList.map (Erdos269Proof.weightedMinClockDirection D hu hs)) (fun _ _ => ordinaryWall_packet_direction_list ((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d))) (Erdos269Proof.weightedMinClockDirection D hu hs) (((0 : E), (1 : ℝ))))
    ((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d))) (weightedMinClockRay D hu hs) (Erdos269Proof.weightedMinClockConeWeight D hu hs base μ prime)
    (fun _ c => pointDirectionTuple ((((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card - d) ((((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d))) \ ((fun c : (Erdos269Proof.WeightedMinClockCones D d) => Finset.univ.image (Prod.mk c : Fin d → (Erdos269Proof.WeightedMinClockCones D d × Fin d)))) c).toList.map (Erdos269Proof.weightedMinClockDirection D hu hs)))
    (fun c _ => LinearIndependent.of_comp (LinearMap.fst ℝ E ℝ)
      (weightedMinClockRay_projected_independent D hu hs c))
    (fun _ _ c _ => by
      rw [ordinaryWall_packet_residual_list ((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d))) (((fun c : (Erdos269Proof.WeightedMinClockCones D d) => Finset.univ.image (Prod.mk c : Fin d → (Erdos269Proof.WeightedMinClockCones D d × Fin d)))) c) (Erdos269Proof.weightedMinClockDirection D hu hs) (Finset.subset_univ _)
        (wallRoster_own_occurrences_card c)]
      exact wallRoster_occurrences_perm (weightedMinClockRay D hu hs) c)
    (weightedMinClock_second_derivative_eq_cones D hu hs base μ prime
      (hcont.locallyIntegrable.locallyIntegrableOn _)) φ hφ

end Erdos269Proof

end

/- Inlined local module ForcingSampleCurvatureProbe. -/
section



/-! The empty translated order term supplies the quantitative curvature at each time. -/

namespace Erdos269Proof

open MeasureTheory Set
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem pointDistributionCoordinateSymbol_coeff_const_mul {ι J : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (coord : E ≃L[ℝ] (ι → ℝ)) (terms : Finset J) (coeff : J → ℝ)
    (dirs : J → Fin k → E) (α : ι →₀ ℕ) (a : ℝ) :
    (pointDistributionCoordinateSymbol terms (fun j => a * coeff j) coord dirs).coeff α =
      a * (pointDistributionCoordinateSymbol terms coeff coord dirs).coeff α := by
  simp only [pointDistributionCoordinateSymbol, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    Finset.mul_sum, mul_assoc]

theorem exists_projected_curvature_of_local_symbol {D J K ι : Type*}
    [Fintype D] [Fintype ι] [DecidableEq ι]
    (P : Finset ℕ) (shift : D → ℝ) (sign : D → ℤ) (phase : D → E → ℝ)
    (empty : D) (hphase : ∀ d, Continuous (phase d))
    (coord : E ≃L[ℝ] (ι → ℝ)) {k L : ℕ} (hdegree : k + Module.finrank ℝ E + 1 = L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {w M b : ℝ}, 0 < w → 0 < M → 0 < b →
      ∀ (opTerms : Finset J) (opCoeff : J → ℝ) (dirs : J → Fin L → E),
        (∑ j ∈ opTerms, |opCoeff j| * ∏ i, ‖dirs j i‖) ≤ M →
      ∀ (pointTerms : Finset K) (pointCoeff : K → ℝ) (pointDirs : K → Fin k → E) (α : ι →₀ ℕ),
        b ≤ |(pointDistributionCoordinateSymbol pointTerms pointCoeff coord pointDirs).coeff α| →
      (∀ (weight : D → ℝ) (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)),
        tsupport φ ⊆ Metric.closedBall 0 w →
        pointHomogeneousOperator opTerms opCoeff dirs
          (Distribution.ofFun ⊤ (fun y => ∑ d, weight d * phase d y) μ ⊤) φ =
          weight empty * pointHomogeneousOperator pointTerms pointCoeff pointDirs
            (Distribution.delta 0 : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) φ) →
      ∀ {t a : ℝ}, 0 < a → a ≤ |(sign empty : ℝ) * forcingPrincipal P 3 (t + shift empty)| →
        ∃ y ∈ Metric.closedBall (0 : E) w,
          a * b * w / (2 * M * C) ≤ |forcingProjectedCurvature P shift sign phase t y| := by
  obtain ⟨C, hC, hextract⟩ := exists_uniform_ball_value_of_point_symbol
    (J := J) (K := K) μ coord hdegree
  refine ⟨C, hC, ?_⟩
  intro w M b hw hM hb opTerms opCoeff dirs hop pointTerms pointCoeff pointDirs α hcoeff
    hlocal t a ha hweight
  let weight (d : D) := (sign d : ℝ) * forcingPrincipal P 3 (t + shift d)
  have he : forcingProjectedCurvature P shift sign phase t = fun y => ∑ d, weight d * phase d y := by
    funext y
    unfold forcingProjectedCurvature forcingTimePacket
    exact Finset.sum_congr rfl (fun d _ => by dsimp [weight]; ring)
  have hf : Continuous (forcingProjectedCurvature P shift sign phase t) := by
    rw [he]
    exact continuous_finsetSum _ (fun d _ => (hphase d).const_mul _)
  apply hextract hw hM (mul_pos ha hb) opTerms opCoeff dirs hop
    pointTerms (fun j => weight empty * pointCoeff j) pointDirs α _
    (hf.locallyIntegrable.locallyIntegrableOn _) _
  · rw [pointDistributionCoordinateSymbol_coeff_const_mul, abs_mul]
    exact mul_le_mul hweight hcoeff hb.le (abs_nonneg _)
  · intro φ hφ
    rw [he, hlocal weight φ hφ]
    simp only [pointHomogeneousOperator, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

end Erdos269Proof

end

/- Inlined local module PointBumpIsometric. -/
section


/-! Transfer a fixed bump family to isometric phase spaces with their intrinsic Haar measures. -/
namespace Erdos269Proof

open MeasureTheory Set Filter Topology Function
open scoped Distributions Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def isometricPointTest (iso : E ≃ₗᵢ[ℝ] F)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ)) :
    𝓓((⊤ : TopologicalSpace.Opens E), ℝ) :=
  ⟨φ ∘ iso, φ.contDiff.comp iso.toContinuousLinearEquiv.contDiff,
    φ.hasCompactSupport.comp_homeomorph iso.toContinuousLinearEquiv.toHomeomorph, by simp⟩

theorem isometricPointTest_tsupport_subset (iso : E ≃ₗᵢ[ℝ] F)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ))
    (hφ : tsupport φ ⊆ Metric.closedBall 0 1) :
    tsupport (isometricPointTest iso φ) ⊆ Metric.closedBall 0 1 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hs : iso x ∈ support φ := hx
  have hn := mem_closedBall_zero_iff.mp (hφ (subset_tsupport φ hs))
  rw [iso.norm_map] at hn
  exact mem_closedBall_zero_iff.mpr hn

theorem isometricPointTest_eventuallyEq {ι : Type*} [Fintype ι]
    (iso : E ≃ₗᵢ[ℝ] F) (coord : F ≃L[ℝ] (ι → ℝ)) (α : ι → ℕ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ))
    (hφ : (φ : F → ℝ) =ᶠ[𝓝 0] pointCoordinateMonomial coord α) :
    (isometricPointTest iso φ : E → ℝ) =ᶠ[𝓝 0]
      pointCoordinateMonomial (iso.toContinuousLinearEquiv.trans coord) α := by
  have hi : Tendsto iso (𝓝 (0 : E)) (𝓝 (0 : F)) := by
    simpa only [map_zero] using iso.continuous.continuousAt.tendsto (x := (0 : E))
  exact hφ.comp_tendsto hi

section Haar

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

theorem isometricPointTest_derivative_integral (iso : E ≃ₗᵢ[ℝ] F)
    (μ : Measure E) (ν : Measure F) (hiso : MeasurePreserving iso μ ν)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ)) (L : ℕ) :
    (∫ x, ‖iteratedFDeriv ℝ L (isometricPointTest iso φ) x‖ ∂μ) =
      ∫ y, ‖iteratedFDeriv ℝ L φ y‖ ∂ν := by
  calc
    _ = ∫ x, ‖iteratedFDeriv ℝ L φ (iso x)‖ ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => iso.norm_iteratedFDeriv_comp_right φ x L)
    _ = _ := hiso.integral_comp iso.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
      (fun y : F => ‖iteratedFDeriv ℝ L φ y‖)

end Haar

/-- Choose the derivative bound in the fixed model before choosing a phase space. -/
theorem exists_isometric_pointCoordinateTestFamily.{u, v, w}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (ν : Measure F)
    {ι : Type w} [Fintype ι] [DecidableEq ι] (coord : F ≃L[ℝ] (ι → ℝ)) (k L : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
        (μ : Measure E) (iso : E ≃ₗᵢ[ℝ] F), MeasurePreserving iso μ ν →
        ∀ α : ι → ℕ, (∀ i, α i ≤ k) →
          ∃ probe : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ),
            tsupport probe ⊆ Metric.closedBall 0 1 ∧
            (probe : E → ℝ) =ᶠ[𝓝 0]
              pointCoordinateMonomial (iso.toContinuousLinearEquiv.trans coord) α ∧
            (∫ x, ‖iteratedFDeriv ℝ L probe x‖ ∂μ) ≤ C := by
  obtain ⟨probe, C, hC, hbound⟩ := exists_pointCoordinateTestFamily ν coord k L
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ _ μ iso hiso α hα
  obtain ⟨hs, heq, hnorm⟩ := hbound α hα
  refine ⟨isometricPointTest iso (probe α), isometricPointTest_tsupport_subset iso _ hs,
    isometricPointTest_eventuallyEq iso coord α _ heq, ?_⟩
  rwa [isometricPointTest_derivative_integral iso μ ν hiso]

/-- This bound is uniform over phase spaces and all operators with the supplied order ceilings. -/
theorem exists_uniform_isometric_ball_value_of_point_symbol.{u, v, w, a, b}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (ν : Measure F)
    {ι : Type w} [Fintype ι] [DecidableEq ι] (coord : F ≃L[ℝ] (ι → ℝ)) (maxK maxL : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
        (iso : E ≃ₗᵢ[ℝ] F), MeasurePreserving iso μ ν →
      ∀ {k L : ℕ}, k ≤ maxK → L ≤ maxL → k + Module.finrank ℝ E + 1 = L →
      ∀ {w M c : ℝ}, 0 < w → 0 < M → 0 < c →
      ∀ {J : Type a} (opTerms : Finset J) (opCoeff : J → ℝ) (dirs : J → Fin L → E),
        (∑ j ∈ opTerms, |opCoeff j| * ∏ i, ‖dirs j i‖) ≤ M →
      ∀ {K : Type b} (pointTerms : Finset K) (pointCoeff : K → ℝ) (pointDirs : K → Fin k → E)
        (α : ι →₀ ℕ),
        c ≤ |(pointDistributionCoordinateSymbol pointTerms pointCoeff
          (iso.toContinuousLinearEquiv.trans coord) pointDirs).coeff α| →
      ∀ {f : E → ℝ}, LocallyIntegrableOn f (⊤ : TopologicalSpace.Opens E) μ →
        (∀ φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ),
          tsupport φ ⊆ Metric.closedBall 0 w →
          pointHomogeneousOperator opTerms opCoeff dirs (Distribution.ofFun ⊤ f μ ⊤) φ =
            pointHomogeneousOperator pointTerms pointCoeff pointDirs
              (Distribution.delta 0 : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) φ) →
        ∃ x ∈ Metric.closedBall (0 : E) w, c * w / (2 * M * C) ≤ |f x| := by
  have hfamily := fun k L => exists_isometric_pointCoordinateTestFamily.{u, v, w} ν coord k L
  choose bound hbound hprobe using hfamily
  let orders := Finset.range (maxK + 1) ×ˢ Finset.range (maxL + 1)
  let C := 1 + ∑ p ∈ orders, bound p.1 p.2
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun p _ => (hbound p.1 p.2).le))
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ _ _ μ _ iso hiso k L hk hL hdegree w M c hw hM hc
    J opTerms opCoeff dirs hop K pointTerms pointCoeff pointDirs α hcoeff f hf hlocal
  let chart := iso.toContinuousLinearEquiv.trans coord
  have hnz : (pointDistributionCoordinateSymbol pointTerms pointCoeff chart pointDirs).coeff α ≠ 0 := by
    intro hz
    change c ≤ |(pointDistributionCoordinateSymbol pointTerms pointCoeff chart pointDirs).coeff α| at hcoeff
    rw [hz, abs_zero] at hcoeff
    exact hc.not_ge hcoeff
  obtain ⟨probe, hs, hjet, hnorm⟩ := hprobe k L E μ iso hiso α
    (pointDistributionCoordinateSymbol_coordinate_le pointTerms pointCoeff chart pointDirs α hnz)
  have hm : (k, L) ∈ orders := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), Finset.mem_range.mpr (Nat.lt_succ_of_le hL)⟩
  have hcap : bound k L ≤ C := (Finset.single_le_sum
    (fun p _ => (hbound p.1 p.2).le) hm).trans (le_add_of_nonneg_left zero_le_one)
  apply exists_ball_value_of_adjoint_pairing μ hdegree hw hC hM hc
    opTerms opCoeff dirs hop probe hs (hnorm.trans hcap) hf
  rw [hlocal _ (scalePointTest_tsupport_subset hw hs), pointHomogeneousOperator,
    pointDistribution_scaled_symbol_coefficient pointTerms pointCoeff chart pointDirs α probe hjet hw]
  exact mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hw.le _)

end Erdos269Proof

end

/- Inlined local module ForcingSampleCurvatureUniform. -/
section



/-! The curvature value constant stays uniform as the physical phase space varies. -/

namespace Erdos269Proof

open MeasureTheory Set
open scoped Distributions

theorem exists_uniform_isometric_projected_curvature_of_local_symbol.{u, v, w, a, b, d}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (ν : Measure F)
    {ι : Type w} [Fintype ι] [DecidableEq ι] (coord : F ≃L[ℝ] (ι → ℝ)) (maxK maxL : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
        (iso : E ≃ₗᵢ[ℝ] F), MeasurePreserving iso μ ν →
      ∀ {D : Type d} [Fintype D] (P : Finset ℕ) (shift : D → ℝ) (sign : D → ℤ)
        (phase : D → E → ℝ) (empty : D), (∀ j, Continuous (phase j)) →
      ∀ {k L : ℕ}, k ≤ maxK → L ≤ maxL → k + Module.finrank ℝ E + 1 = L →
      ∀ {r M c : ℝ}, 0 < r → 0 < M → 0 < c →
      ∀ {J : Type a} (opTerms : Finset J) (opCoeff : J → ℝ) (dirs : J → Fin L → E),
        (∑ j ∈ opTerms, |opCoeff j| * ∏ i, ‖dirs j i‖) ≤ M →
      ∀ {K : Type b} (pointTerms : Finset K) (pointCoeff : K → ℝ) (pointDirs : K → Fin k → E) (α : ι →₀ ℕ),
        c ≤ |(pointDistributionCoordinateSymbol pointTerms pointCoeff
          (iso.toContinuousLinearEquiv.trans coord) pointDirs).coeff α| →
      (∀ (weight : D → ℝ) (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)),
        tsupport φ ⊆ Metric.closedBall 0 r →
        pointHomogeneousOperator opTerms opCoeff dirs
          (Distribution.ofFun ⊤ (fun y => ∑ j, weight j * phase j y) μ ⊤) φ =
          weight empty * pointHomogeneousOperator pointTerms pointCoeff pointDirs
            (Distribution.delta 0 : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) φ) →
      ∀ {t A : ℝ}, 0 < A → A ≤ |(sign empty : ℝ) * forcingPrincipal P 3 (t + shift empty)| →
        ∃ y ∈ Metric.closedBall (0 : E) r,
          A * c * r / (2 * M * C) ≤ |forcingProjectedCurvature P shift sign phase t y| := by
  obtain ⟨C, hC, hextract⟩ :=
    exists_uniform_isometric_ball_value_of_point_symbol.{u, v, w, a, b} ν coord maxK maxL
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ _ _ μ _ iso hiso D _ P shift sign phase empty hphase k L hk hL hdegree
    r M c hr hM hc J opTerms opCoeff dirs hop K pointTerms pointCoeff pointDirs α hcoeff hlocal t A hA hweight
  let weight (j : D) := (sign j : ℝ) * forcingPrincipal P 3 (t + shift j)
  have he : forcingProjectedCurvature P shift sign phase t = fun y => ∑ j, weight j * phase j y := by
    funext y
    unfold forcingProjectedCurvature forcingTimePacket
    exact Finset.sum_congr rfl (fun j _ => by dsimp [weight]; ring)
  have hf : Continuous (forcingProjectedCurvature P shift sign phase t) := by
    rw [he]
    exact continuous_finsetSum _ (fun j _ => (hphase j).const_mul _)
  apply hextract E μ iso hiso hk hL hdegree hr hM (mul_pos hA hc)
    opTerms opCoeff dirs hop pointTerms (fun j => weight empty * pointCoeff j) pointDirs α _
    (hf.locallyIntegrable.locallyIntegrableOn _) _
  · rw [pointDistributionCoordinateSymbol_coeff_const_mul, abs_mul]
    exact mul_le_mul hweight hcoeff hc.le (abs_nonneg _)
  · intro φ hφ
    rw [he, hlocal weight φ hφ]
    simp only [pointHomogeneousOperator, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem forcing_projectedCurvature_value_of_linear_split {D E F : Type*}
    [Fintype D] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : Finset ℕ) (shift : D → ℝ) (sign : D → ℤ) (phase : D → E → ℝ) (t : ℝ)
    (split : E ≃L[ℝ] F) {C r A : ℝ} (hC : 0 < C) (hsplit : ‖split.symm.toContinuousLinearMap‖ ≤ C)
    (hvalue : ∃ z ∈ Metric.closedBall (0 : F) (r / C),
      A ≤ |forcingProjectedCurvature P shift sign (fun j z => phase j (split.symm z)) t z|) :
    ∃ y ∈ Metric.closedBall (0 : E) r, A ≤ |forcingProjectedCurvature P shift sign phase t y| := by
  obtain ⟨z, hz, hlarge⟩ := hvalue
  refine ⟨split.symm z, mem_closedBall_zero_iff.mpr ?_, hlarge⟩
  calc
    ‖split.symm z‖ ≤ ‖split.symm.toContinuousLinearMap‖ * ‖z‖ := split.symm.toContinuousLinearMap.le_opNorm z
    _ ≤ C * (r / C) := mul_le_mul hsplit (mem_closedBall_zero_iff.mp hz) (norm_nonneg _) hC.le
    _ = r := by field_simp

end Erdos269Proof

end

/- Inlined local module WeightedMinClockCurvature. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The ordinary-wall roster gives a localized curvature value with a uniform bump constant. -/
namespace Erdos269Proof

open MeasureTheory MeasureTheory.Measure Set
open scoped Classical


theorem exists_uniform_weightedMinClock_curvature.{u, v, w, a}
    {r d : ℕ} (hd : d ≤ r)
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (ν : Measure F)
    {σ : Type w} [Fintype σ] [DecidableEq σ] (coord : F ≃L[ℝ] (σ → ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
        (iso : (E × ℝ) ≃ₗᵢ[ℝ] F), MeasurePreserving iso (μ.prod volume) ν →
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
        (ref : Fin r) (split : clockReferenceSection W ref ≃L[ℝ] E × ℝ) (s : Finset (Fin r))
        {H : ℝ} (D : WeightedMinClockRosterData W u ref split s H)
        (hu : u ∈ W) (hs : ∀ i, 0 < u i) (base : Module.Basis (Fin d) ℝ E) (prime : Fin r → ℝ),
      let Cones := WeightedMinClockCones D d
      let Labels := Cones × Fin d
      let rays : Finset Labels := Finset.univ
      let cones : Finset Cones := Finset.univ
      let own (c : Cones) := Finset.univ.image (Prod.mk c : Fin d → Labels)
      let direction := weightedMinClockDirection D hu hs (d := d)
      let coneWeight := weightedMinClockConeWeight D hu hs base μ prime
      let minimum := verticalWeightedMinimum s prime (clockGraphSlope W u ref split)
        (fun y i => clockGraphOffset W u ref split i y)
      Nonempty Cones →
      ∀ {B M c w : ℝ}, 0 ≤ B → 0 < M → 0 < c → 0 < w →
      B ^ rays.card ≤ M → (∀ i : Labels, ‖direction i‖ ≤ B) →
      ∀ α : σ →₀ ℕ, c ≤
        |(pointDistributionCoordinateSymbol (({()} : Finset Unit) ×ˢ cones)
          (fun jc => (1 : ℝ) * coneWeight jc.2) (iso.toContinuousLinearEquiv.trans coord)
          (fun jc => pointDirectionTuple (rays.card - d) ((rays \ own jc.2).toList.map direction))).coeff α| →
      ∀ {I : Type a} [Fintype I] [DecidableEq I]
        (P : Finset ℕ) (shift : I → ℝ) (sign : I → ℤ) (phase : I → E × ℝ → ℝ)
        (main : Finset I) (empty : I), empty ∈ main → (∀ i, Continuous (phase i)) →
      ∀ offset : I → E × ℝ,
        (∀ i ∈ main, ∃ b : ℝ, ∃ ℓ : (E × ℝ) →L[ℝ] ℝ, EqOn (phase i)
          (fun y => minimum (y + offset i) + (b + ℓ y)) (Metric.closedBall 0 w)) →
        offset empty = 0 →
        (∀ i ∈ main, i ≠ empty → -offset i ∉ Metric.closedBall 0 w) →
        (∀ i ∉ main, ∃ b : ℝ, ∃ ℓ : (E × ℝ) →L[ℝ] ℝ,
          EqOn (phase i) (fun y => b + ℓ y) (Metric.closedBall 0 w)) →
      ∀ {t A : ℝ}, 0 < A → A ≤ |(sign empty : ℝ) * forcingPrincipal P 3 (t + shift empty)| →
        ∃ y ∈ Metric.closedBall (0 : E × ℝ) w,
          A * c * w / (2 * M * C) ≤ |forcingProjectedCurvature P shift sign phase t y| := by
  let N := (r ^ 3 * (2 ^ r * 2 ^ (2 * 2 ^ r))) * r
  obtain ⟨C, hC, hdetect⟩ := exists_uniform_isometric_projected_curvature_of_local_symbol.{u, v, w, 0, u, a}
    ν coord N (N + 2)
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ _ _ μ _ iso hiso W vel ref split s H D hu hs base prime
    Cones Labels rays cones own direction coneWeight minimum hne B M c w hB hM hc hw hMpow hdirections
    α hcoeff I _ _ P shift sign phase main empty hempty hphase offset hmain hzero hgap haux t A hA haWeight
  have hN : rays.card ≤ N := weightedMinClockDirection_count_le (d := d) D hd
  have hk : rays.card - d ≤ N := (Nat.sub_le _ _).trans hN
  have hL : rays.card + 2 ≤ N + 2 := Nat.add_le_add_right hN 2
  have hdegree : (rays.card - d) + Module.finrank ℝ (E × ℝ) + 1 = rays.card + 2 :=
    weightedMinClockOrder D base hne
  let e : E × ℝ := (0, 1)
  let dirs : Unit → Fin (rays.card + 2) → E × ℝ :=
    fun _ => pointDirectionTuple (rays.card + 2) ([e, e] ++ rays.toList.map direction)
  have hop : (∑ j ∈ ({()} : Finset Unit), |(1 : ℝ)| * ∏ i, ‖dirs j i‖) ≤ M :=
    (weightedMinClockOperator_norm_le D hu hs hB hdirections).trans hMpow
  refine hdetect (E × ℝ) (μ.prod volume) iso hiso P shift sign phase empty hphase hk hL hdegree
    hw hM hc ({()} : Finset Unit) (fun _ => 1) dirs hop (({()} : Finset Unit) ×ˢ cones)
    (fun jc => (1 : ℝ) * coneWeight jc.2)
    (fun jc => pointDirectionTuple (rays.card - d) ((rays \ own jc.2).toList.map direction))
    α hcoeff ?_ hA haWeight
  intro packetWeight φ hφ
  exact weightedMinClock_local_packet_point D hu hs base μ prime main empty hempty phase offset packetWeight
    hphase hmain hzero hgap haux φ hφ

end Erdos269Proof

end

/- Inlined local module SpectralClockSignedCurvature. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! One curvature scale and radius work on every full time block of the actual spectral frame. -/
namespace Erdos269Proof

open Filter MeasureTheory Set
open scoped Classical




noncomputable abbrev clockCurvatureBasisIsometry {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (basis : Module.Basis (Fin d) ℝ E) : (E × ℝ) ≃ₗᵢ[ℝ] ClockCurvatureModel d :=
  clockCurvatureProductIsometry ((Module.finrank_eq_card_basis basis).trans (Fintype.card_fin d))

noncomputable abbrev clockCurvatureBasisChart {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (basis : Module.Basis (Fin d) ℝ E) : (E × ℝ) ≃L[ℝ] ((Fin d ⊕ Unit) → ℝ) :=
  (clockCurvatureBasisIsometry basis).toContinuousLinearEquiv.trans (clockCurvatureModelChart d)

/-- The rank-uniform extraction constant is fixed before the frame or any of the copy data. -/
theorem eventually_spectralClock_signedCurvature.{v} {r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hr : 3 ≤ P.card) (labels : Fin r ≃ P) (ref : Fin r)
    {U S L B₀ a θ ω β cT cW : ℝ}
    (hU : 1 ≤ U) (hS : 0 ≤ S) (hL : 0 ≤ L) (hB₀ : 0 ≤ B₀)
    (ha : 4 * a < 1) (hθ : 0 ≤ θ) (hω : 0 ≤ ω) (hβ : 0 ≤ β)
    (hloss : θ + ω + β < a) (hcT : 0 < cT) (hcW : 0 < cW) :
    ∃ cB cq : ℝ, 0 < cB ∧ 0 < cq ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ {X h H τ ℓ μ g c : ℝ}
        (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (labels i : ℕ)))
          ref X h H τ ℓ μ g c) (hc : 0 < c) (p q : Fin r),
      let W := integerColumnSpace frame.columns
      let u : EuclideanSpace ℝ (Fin r) := frame.speed
      ∀ hwall : clockWallTargetForm W u ref p q ≠ 0,
      let K := clockWallTargetBase W u ref p q
      let wallInner : InnerProductSpace ℝ K := Submodule.innerProductSpace (clockReferenceWall W u ref p q)
      letI wallSpace : NormedSpace ℝ K := wallInner.toNormedSpace
      letI wallProduct : NormedSpace ℝ (K × ℝ) := @Prod.normedSpace ℝ K ℝ _ _ _ wallSpace _
      let split := clockWallTargetSplit W u ref p q hwall
      let physical := frame.clockCurvaturePhaseSplit hc p q hwall
      let hs := fun i => hc.trans_le (frame.speed_ge i)
      ∀ {d : ℕ}, d ≤ r → ∀ (base : Module.Basis (Fin d) ℝ K) {height : ℝ}
        (D : @WeightedMinClockRosterData r K _ wallSpace W u ref split Finset.univ height),
      let wallVolume := @volume (clockWallTargetBase W u ref p q) _
      let chart := @clockCurvatureBasisChart K _ wallInner _ d base
      let Cones := @WeightedMinClockCones r K _ wallSpace W u ref split Finset.univ height D d
      let cones : Finset Cones := Finset.univ
      let rays : Finset (Cones × Fin d) := Finset.univ
      let own (k : Cones) := Finset.univ.image (Prod.mk k)
      let direction := @weightedMinClockDirection witnessLatticeDiscrete columnSpaceLatticeFull r d K _ wallSpace W u ref split Finset.univ height
        D frame.speed.property hs
      let minimum := verticalWeightedMinimum Finset.univ (fun i => ((labels i : ℕ) : ℝ))
        (clockGraphSlope (E := K) (wallNormed := wallSpace) W u ref split)
        (fun y i => clockGraphOffset (E := K) (wallNormed := wallSpace) W u ref split i y)
      Nonempty Cones →
      ∀ {B M coeff : ℝ}, 0 ≤ B → 0 < M → B ^ rays.card ≤ M → (∀ i, ‖direction i‖ ≤ B) →
      M * Y ^ (-β) ≤ coeff →
      (∃ α : (Fin d ⊕ Unit) →₀ ℕ, coeff ≤ |(@pointDistributionCoordinateSymbol (K × ℝ) (Fin d ⊕ Unit) _ wallProduct (inferInstance : Fintype (Fin d ⊕ Unit))
        (Unit × Cones) (rays.card - d) (({()} : Finset Unit) ×ˢ cones)
        (fun jc => (1 : ℝ) * @weightedMinClockConeWeight witnessLatticeDiscrete columnSpaceLatticeFull r d K _ wallSpace _ W u ref split Finset.univ height
          D frame.speed.property hs base
          wallVolume (fun i => ((labels i : ℕ) : ℝ)) jc.2)
        chart
        (fun jc => pointDirectionTuple (rays.card - d) ((rays \ own jc.2).toList.map direction))).coeff α|) →
      ∀ {I : Type v} [Fintype I] [DecidableEq I]
        (shift : I → ℝ) (sign : I → ℤ) (phase : I → K × ℝ → ℝ)
        (main : Finset I) (empty : I) (offset : I → K × ℝ) (T w : ℝ),
      let T₀ := Y ^ (1 - 2 * a)
      let b := cB * w * Y ^ (-β)
      let q₀ := cq * w * Y ^ (-β) * T ^ (P.card - 3)
      cT * Y ^ (1 - θ) ≤ T → cW * Y ^ (-a - ω) ≤ w →
      empty ∈ main → shift empty = 0 → |(sign empty : ℝ)| = 1 → offset empty = 0 →
      (∑ i, |(sign i : ℝ)|) ≤ S →
      (∀ t ∈ Icc (T / 2) T, ∀ i, 1 ≤ t + shift i ∧ t + shift i ≤ U * T) →
      (∀ i, Continuous (phase i)) →
      (∀ i x y, |phase i x - phase i y| ≤ L * dist x y) →
      (∀ i y, y ∈ Metric.closedBall 0 (2 * w) → |phase i y| ≤ B₀) →
      (∀ i ∈ main, ∃ k : ℝ, ∃ l : (K × ℝ) →L[ℝ] ℝ,
        EqOn (phase i) (fun y => minimum (y + offset i) + (k + l y)) (Metric.closedBall 0 (w / 2))) →
      (∀ i ∈ main, i ≠ empty → -offset i ∉ Metric.closedBall 0 (w / 2)) →
      (∀ i ∉ main, ∃ k : ℝ, ∃ l : (K × ℝ) →L[ℝ] ℝ,
        EqOn (phase i) (fun y => k + l y) (Metric.closedBall 0 (w / 2))) →
      0 < b ∧ b ≤ w ∧ 0 < q₀ ∧
        ∃ center : Fin ⌊T / (2 * T₀)⌋₊ → frame.time.toLinearMap.ker, ∀ i,
          center i ∈ Metric.closedBall (0 : frame.time.toLinearMap.ker) w ∧
          ForcingBlockCurvature
            (forcingProjectedCurvature P shift sign (fun j y => phase j (physical y)))
            (forcingFullBlock T T₀ i) (center i) b q₀ := by
  have hdetect (k : Fin (r + 1)) := exists_uniform_weightedMinClock_curvature.{0, 0, 0, v}
    (r := r) (d := k.val) (Nat.le_of_lt_succ k.isLt)
    ((volume : Measure (EuclideanSpace ℝ (Fin k.val))).prod volume) (clockCurvatureModelChart k.val)
  choose C hC hdetect using hdetect
  let Csum := ∑ k, C k
  have hCsum₀ : 0 < Csum := by
    apply Finset.sum_pos (fun k _ => hC k)
    exact Finset.univ_nonempty
  have hCsum (k : Fin (r + 1)) : C k ≤ Csum :=
    Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ k)
  obtain ⟨cp, _, _, hcp, _, _, hprincipal⟩ := forcing_principal_curvature_scales hP hr hU
  let cq := cp / (12 * Csum)
  have hcq : 0 < cq := by dsimp [cq]; positivity
  obtain ⟨cB, hcB, hsignRadius⟩ := eventually_forcing_sign_radius hP hr hU hS hL hB₀
    ha hθ hω hβ hloss hcq hcT hcW
  have htlarge : ∀ᶠ Y : ℝ in atTop, 2 / cT ≤ Y ^ (1 - θ) :=
    (tendsto_rpow_atTop (by linarith only [ha, hloss, hω, hβ] : 0 < 1 - θ)).eventually
      (eventually_ge_atTop _)
  refine ⟨cB, cq, hcB, hcq, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), htlarge, hsignRadius] with Y hY htlarge hfinish
  intro X h H τ ℓ μ g c frame hc p q W u hwall K wallInner split physical hs d hd base height D wallVolume chart
    Cones cones rays own direction minimum hcones B M coeff hB hM hpow hdirs hbudget hcoeff
    I _ _ shift sign phase main empty offset T w T₀ b q₀ hT hw hempty hshift₀ hsign₀ hoffset₀
    hmass hshift hcont hLip hbound hmain hgap haux
  let wallSpace : NormedSpace ℝ K := wallInner.toNormedSpace
  let wallProduct : NormedSpace ℝ (K × ℝ) := @Prod.normedSpace ℝ K ℝ _ _ _ wallSpace _
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hT₂ : 2 ≤ T := by
    have hh := (div_le_iff₀ hcT).mp htlarge
    exact (by simpa only [mul_comm] using hh : 2 ≤ cT * Y ^ (1 - θ)).trans hT
  have hT₀ : 0 < T := by linarith
  have hw₀ : 0 < w := (mul_pos hcW (Real.rpow_pos_of_pos hY₀ _)).trans_le hw
  have hcoeff₀ : 0 < coeff := (mul_pos hM (Real.rpow_pos_of_pos hY₀ _)).trans_le hbudget
  obtain ⟨α, hα⟩ := hcoeff
  let k : Fin (r + 1) := ⟨d, Nat.lt_succ_of_le hd⟩
  let physicalPhase (j : I) (y : frame.time.toLinearMap.ker) := phase j (physical y)
  have hcontract (y : frame.time.toLinearMap.ker) : ‖physical y‖ ≤ ‖y‖ :=
    frame.clockCurvaturePhaseSplit_point_norm_le hc p q hwall y
  have hpoint (t : ℝ) (ht : t ∈ Icc (T / 2) T) :
      ∃ y ∈ Metric.closedBall (0 : frame.time.toLinearMap.ker) w,
        3 * q₀ ≤ |forcingProjectedCurvature P shift sign physicalPhase t y| := by
    let A := cp * T ^ (P.card - 3)
    have hA : 0 < A := mul_pos hcp (pow_pos hT₀ _)
    have hweight : A ≤ |(sign empty : ℝ) * forcingPrincipal P 3 (t + shift empty)| := by
      rw [abs_mul, hsign₀, one_mul, hshift₀, add_zero]
      exact ((hprincipal hT₂ ht.1 (hshift t ht empty).1 (hshift t ht empty).2).1).trans (le_abs_self _)
    have hdetect' := (@hdetect k K _ wallSpace _ _ _ wallVolume _
      (@clockCurvatureBasisIsometry K _ wallInner _ d base)
      (@clockCurvatureProductIsometry_measurePreserving witnessLatticeDiscrete columnSpaceLatticeFull
        K _ wallInner _ _ _ d
        ((Module.finrank_eq_card_basis base).trans (Fintype.card_fin d))) W u ref split Finset.univ height D
      frame.speed.property hs base (fun i => ((labels i : ℕ) : ℝ)))
      hcones hB hM hcoeff₀ (half_pos hw₀) hpow hdirs α hα
      P shift sign phase main empty hempty hcont offset hmain hoffset₀ hgap haux hA hweight
    have hextract := @forcing_projectedCurvature_value_of_linear_split I ↥(frame.time.toLinearMap.ker) (K × ℝ)
      _ _ (Submodule.normedSpace frame.time.toLinearMap.ker) _ wallProduct
      P shift sign physicalPhase t physical
      2 w (A * coeff * (w / 2) / (2 * M * C k))
      (by norm_num : (0 : ℝ) < 2) (frame.clockCurvaturePhaseSplit_inverse_norm_le hc p q hwall)
      (by simpa only [physicalPhase, ContinuousLinearEquiv.apply_symm_apply] using hdetect')
    obtain ⟨y, hy, hyValue⟩ := hextract
    have hCprod : 2 * M * C k ≤ 2 * M * Csum := mul_le_mul_of_nonneg_left (hCsum k) (by positivity)
    refine ⟨y, hy, le_trans ?_ hyValue⟩
    calc
      3 * q₀ = A * (M * Y ^ (-β)) * (w / 2) / (2 * M * Csum) := by
        dsimp only [q₀, cq, A]
        field_simp [hM.ne', hCsum₀.ne']
        ring
      _ ≤ A * coeff * (w / 2) / (2 * M * Csum) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbudget hA.le) (half_pos hw₀).le) (by positivity)
      _ ≤ A * coeff * (w / 2) / (2 * M * C k) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity [hC k]) hCprod
  apply hfinish shift sign physicalPhase T w hT hw hmass hshift _ _ hpoint
  · intro j x y
    apply (hLip j (physical x) (physical y)).trans
    apply mul_le_mul_of_nonneg_left _ hL
    rw [dist_eq_norm, dist_eq_norm, ← physical.map_sub]
    exact hcontract (x - y)
  · intro j y hy
    exact hbound j (physical y) (mem_closedBall_zero_iff.mpr
      ((hcontract y).trans (mem_closedBall_zero_iff.mp hy)))

end Erdos269Proof

end

/- Inlined local module OrdinaryWallLine. -/
section


/-! The least-distance proof of the finite real ordinary-line theorem. -/

namespace Erdos269Proof

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Membership in the line through two points, with the singleton convention if they coincide. -/
def OnAffineLine (a b c : V) : Prop :=
  ∃ t : ℝ, a = b + t • (c - b)

private noncomputable def lineCoefficient (x y : V) : ℝ :=
  ⟪x, y⟫_ℝ / ‖y‖ ^ 2

private noncomputable def lineDistanceSq (a b c : V) : ℝ :=
  ‖a - b - lineCoefficient (a - b) (c - b) • (c - b)‖ ^ 2

private theorem lineDistanceSq_eq (a b c : V) (hbc : c ≠ b) :
    lineDistanceSq a b c = ‖a - b‖ ^ 2 - ⟪a - b, c - b⟫_ℝ ^ 2 / ‖c - b‖ ^ 2 := by
  have hn : ‖c - b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hbc)
  unfold lineDistanceSq lineCoefficient
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

private theorem lineDistanceSq_zero_of_mem {a b c : V} (hbc : c ≠ b)
    (ha : OnAffineLine a b c) : lineDistanceSq a b c = 0 := by
  obtain ⟨t, rfl⟩ := ha
  rw [lineDistanceSq_eq _ _ _ hbc]
  have he : b + t • (c - b) - b = t • (c - b) := by abel
  have hn : ‖c - b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hbc)
  rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  field_simp
  ring

private theorem line_distance_swap {w e f : V} {s t : ℝ}
    (hw : w ≠ 0) (he : e ≠ 0) (hwe : ⟪w, e⟫_ℝ = 0)
    (hst : s ≠ t) (hnear : (s - t) ^ 2 ≤ t ^ 2) :
    let d := lineDistanceSq (f + s • e) (f + t • e) (f + w)
    0 < d ∧ d < ‖w‖ ^ 2 := by
  let x := (s - t) • e
  let y := w - t • e
  have hx : f + s • e - (f + t • e) = x := by dsimp [x]; rw [sub_smul]; abel
  have hy : f + w - (f + t • e) = y := by dsimp [y]; abel
  have hnormE : 0 < ‖e‖ ^ 2 := pow_pos (norm_pos_iff.mpr he) _
  have hnormW : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) _
  have hynorm : ‖y‖ ^ 2 = ‖w‖ ^ 2 + t ^ 2 * ‖e‖ ^ 2 := by
    dsimp [y]
    rw [norm_sub_sq_real, real_inner_smul_right, hwe, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hden : 0 < ‖w‖ ^ 2 + t ^ 2 * ‖e‖ ^ 2 :=
    (add_pos_of_pos_of_nonneg) hnormW (by positivity)
  have hyne : f + w ≠ f + t • e := by
    intro h
    have hzero : y = 0 := by rw [← hy, h, sub_self]
    rw [hzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hynorm
    linarith
  have hxnorm : ‖x‖ ^ 2 = (s - t) ^ 2 * ‖e‖ ^ 2 := by
    simp only [x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hxy : ⟪x, y⟫_ℝ = -(s - t) * t * ‖e‖ ^ 2 := by
    dsimp [x, y]
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_comm w e, hwe, real_inner_self_eq_norm_sq]
    ring
  dsimp only
  rw [lineDistanceSq_eq _ _ _ hyne, hx, hy, hxnorm, hynorm, hxy]
  have heq : (s - t) ^ 2 * ‖e‖ ^ 2 -
      (-(s - t) * t * ‖e‖ ^ 2) ^ 2 / (‖w‖ ^ 2 + t ^ 2 * ‖e‖ ^ 2) =
      ‖w‖ ^ 2 * (((s - t) ^ 2 * ‖e‖ ^ 2) / (‖w‖ ^ 2 + t ^ 2 * ‖e‖ ^ 2)) := by
    field_simp
    ring
  rw [heq]
  have hnum : 0 < (s - t) ^ 2 * ‖e‖ ^ 2 :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hst)) hnormE
  have hdiv : (s - t) ^ 2 * ‖e‖ ^ 2 / (‖w‖ ^ 2 + t ^ 2 * ‖e‖ ^ 2) < 1 := by
    apply (div_lt_iff₀ hden).mpr
    have h := mul_le_mul_of_nonneg_right hnear hnormE.le
    linarith
  exact ⟨mul_pos hnormW (div_pos hnum hden), by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hdiv hnormW⟩

private theorem near_far_of_same_side {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : t i ≠ t j)
    (hs : (0 ≤ t i ∧ 0 ≤ t j) ∨ (t i ≤ 0 ∧ t j ≤ 0)) :
    ∃ a ∈ S, ∃ b ∈ S, t a ≠ t b ∧ (t a - t b) ^ 2 ≤ t b ^ 2 := by
  have hpos {a b : ℝ} (h₁ : 0 ≤ a) (h₂ : a ≤ b) : (a - b) ^ 2 ≤ b ^ 2 := by
    nlinarith [mul_nonneg h₁ (show 0 ≤ 2 * b - a by linarith)]
  rcases hs with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · rcases le_total (t i) (t j) with h | h
    · exact ⟨i, hi, j, hj, hij, hpos hp h⟩
    · exact ⟨j, hj, i, hi, hij.symm, hpos hq h⟩
  · rcases le_total (t i) (t j) with h | h
    · have h' := hpos (a := -t j) (b := -t i) (by linarith) (by linarith)
      exact ⟨j, hj, i, hi, hij.symm, by nlinarith⟩
    · have h' := hpos (a := -t i) (b := -t j) (by linarith) (by linarith)
      exact ⟨i, hi, j, hj, hij, by nlinarith⟩

private theorem near_far_of_three {ι : Type*} [DecidableEq ι] (t : ι → ℝ) (i j k : ι)
    (hij : t i ≠ t j) (hik : t i ≠ t k) (hjk : t j ≠ t k) :
    ∃ a ∈ ({i, j, k} : Finset ι), ∃ b ∈ ({i, j, k} : Finset ι),
      t a ≠ t b ∧ (t a - t b) ^ 2 ≤ t b ^ 2 := by
  let S : Finset ι := {i, j, k}
  have hi : i ∈ S := by simp [S]
  have hj : j ∈ S := by simp [S]
  have hk : k ∈ S := by simp [S]
  by_cases h₁ : 0 ≤ t i <;> by_cases h₂ : 0 ≤ t j
  · exact near_far_of_same_side t hi hj hij (Or.inl ⟨h₁, h₂⟩)
  · by_cases h₃ : 0 ≤ t k
    · exact near_far_of_same_side t hi hk hik (Or.inl ⟨h₁, h₃⟩)
    · exact near_far_of_same_side t hj hk hjk (Or.inr ⟨by linarith, by linarith⟩)
  · by_cases h₃ : 0 ≤ t k
    · exact near_far_of_same_side t hj hk hjk (Or.inl ⟨h₂, h₃⟩)
    · exact near_far_of_same_side t hi hk hik (Or.inr ⟨by linarith, by linarith⟩)
  · exact near_far_of_same_side t hi hj hij (Or.inr ⟨by linarith, by linarith⟩)

/-- A finite, injective, noncollinear real configuration determines a line through exactly two points. -/
theorem exists_ordinary_line {ι : Type*} [Fintype ι] (P : ι → V)
    (hP : Function.Injective P) (hconf : ∃ a b c, b ≠ c ∧ ¬ OnAffineLine (P a) (P b) (P c)) :
    ∃ b c, b ≠ c ∧ ∀ d, OnAffineLine (P d) (P b) (P c) → d = b ∨ d = c := by
  classical
  let S : Finset (ι × ι × ι) := Finset.univ.filter
    (fun T => T.2.1 ≠ T.2.2 ∧ ¬ OnAffineLine (P T.1) (P T.2.1) (P T.2.2))
  let D : ι × ι × ι → ℝ := fun T => lineDistanceSq (P T.1) (P T.2.1) (P T.2.2)
  have hS : S.Nonempty := by
    obtain ⟨a, b, c, hbc, habc⟩ := hconf
    exact ⟨(a, b, c), by simp [S, hbc, habc]⟩
  obtain ⟨⟨a, b, c⟩, hmem, hmin⟩ := S.exists_min_image D hS
  have habc : b ≠ c ∧ ¬ OnAffineLine (P a) (P b) (P c) := by simpa [S] using hmem
  refine ⟨b, c, habc.1, fun d hd => ?_⟩
  by_contra! hthird
  let e := P c - P b
  let q := lineCoefficient (P a - P b) e
  let F := P b + q • e
  let w := P a - F
  have he : e ≠ 0 := sub_ne_zero.mpr (hP.ne habc.1.symm)
  have hA : P a = F + w := by dsimp [w]; abel
  have hw : w ≠ 0 := by
    intro hz
    apply habc.2
    exact ⟨q, by simpa [hz] using hA⟩
  have hres : w = P a - P b - q • e := by dsimp [w, F]; abel
  have hwe : ⟪w, e⟫_ℝ = 0 := by
    have hn : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he
    rw [hres, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    dsimp [q, lineCoefficient]
    field_simp
    ring
  let T : Finset ι := {b, c, d}
  let t : ι → ℝ := fun i => lineCoefficient (P i - F) e
  have hrepr (i : ι) (hi : i ∈ T) : P i = F + t i • e := by
    have hiLine : OnAffineLine (P i) (P b) (P c) := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact hd
    obtain ⟨u, hu⟩ := hiLine
    have hidiff : P i - F = (u - q) • e := by
      rw [hu]
      dsimp [F, e]
      rw [sub_smul]
      abel
    have ht : t i = u - q := by
      dsimp [t, lineCoefficient]
      rw [hidiff, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr he))
    rw [ht, ← hidiff]
    abel
  have hti (i j : ι) (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j) : t i ≠ t j := by
    intro h
    exact hP.ne hij ((hrepr i hi).trans (by rw [h, ← hrepr j hj]))
  obtain ⟨n, hn, f, hf, hnf, hnear⟩ := near_far_of_three t b c d
    (hti b c (by simp [T]) (by simp [T]) habc.1)
    (hti b d (by simp [T]) (by simp [T]) hthird.1.symm)
    (hti c d (by simp [T]) (by simp [T]) hthird.2.symm)
  obtain ⟨hpos, hlt⟩ : 0 < D (n, f, a) ∧ D (n, f, a) < ‖w‖ ^ 2 := by
    dsimp only [D]
    rw [hrepr n hn, hrepr f hf, hA]
    exact line_distance_swap hw he hwe hnf hnear
  have hfa : f ≠ a := by
    intro h
    apply habc.2
    have hfL := hrepr f hf
    rw [h] at hfL
    refine ⟨q + t a, ?_⟩
    simpa [F, e, add_smul, add_assoc] using hfL
  have hnew : (n, f, a) ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hfa, fun h => ?_⟩
    have hz := lineDistanceSq_zero_of_mem ((hP.ne hfa).symm) h
    exact (ne_of_gt hpos) hz
  have hOld : D (a, b, c) = ‖w‖ ^ 2 := by
    dsimp only [D, lineDistanceSq]
    rw [hres]
  rw [← hOld] at hlt
  exact (not_lt_of_ge (hmin _ hnew)) hlt

end Erdos269Proof



end

/- Inlined local module OrdinaryWallFrame. -/
section


/-! Ordinary planes of frames whose covectors are normalized on a common time direction. -/

namespace Erdos269Proof

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def normalizedCovector (L : V →ₗ[ℝ] ℝ) (x : V) : V := (L x)⁻¹ • x

theorem normalizedCovector_value (L : V →ₗ[ℝ] ℝ) {x : V} (h : L x ≠ 0) :
    L (normalizedCovector L x) = 1 := by
  rw [normalizedCovector, map_smul, smul_eq_mul, inv_mul_cancel₀ h]

private theorem scale_normalizedCovector (L : V →ₗ[ℝ] ℝ) {x : V} (h : L x ≠ 0) :
    L x • normalizedCovector L x = x := by
  rw [normalizedCovector, smul_smul, mul_inv_cancel₀ h, one_smul]

theorem normalizedCovector_pair_span (L : V →ₗ[ℝ] ℝ) {x y : V}
    (hx : L x ≠ 0) (hy : L y ≠ 0) :
    Submodule.span ℝ ({normalizedCovector L x, normalizedCovector L y} : Set V) =
      Submodule.span ℝ ({x, y} : Set V) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · have h := Submodule.smul_mem
        (Submodule.span ℝ ({normalizedCovector L z, normalizedCovector L y} : Set V))
        (L z) (Submodule.subset_span (by simp : normalizedCovector L z ∈
          ({normalizedCovector L z, normalizedCovector L y} : Set V)))
      rwa [scale_normalizedCovector L hx] at h
    · have h := Submodule.smul_mem
        (Submodule.span ℝ ({normalizedCovector L x, normalizedCovector L z} : Set V))
        (L z) (Submodule.subset_span (by simp : normalizedCovector L z ∈
          ({normalizedCovector L x, normalizedCovector L z} : Set V)))
      rwa [scale_normalizedCovector L hy] at h

theorem onNormalizedCovector_line_iff (L : V →ₗ[ℝ] ℝ) {x y z : V}
    (hx : L x ≠ 0) (hy : L y ≠ 0) (hz : L z ≠ 0) :
    OnAffineLine (normalizedCovector L z) (normalizedCovector L x) (normalizedCovector L y) ↔
      z ∈ Submodule.span ℝ ({x, y} : Set V) := by
  let X := normalizedCovector L x
  let Y := normalizedCovector L y
  let Z := normalizedCovector L z
  let W := Submodule.span ℝ ({X, Y} : Set V)
  have hx' : L X = 1 := normalizedCovector_value L hx
  have hy' : L Y = 1 := normalizedCovector_value L hy
  have hz' : L Z = 1 := normalizedCovector_value L hz
  have hW : W = Submodule.span ℝ ({x, y} : Set V) :=
    normalizedCovector_pair_span L hx hy
  change OnAffineLine Z X Y ↔ z ∈ _
  rw [← hW]
  have hX : X ∈ W := Submodule.subset_span (by simp)
  have hY : Y ∈ W := Submodule.subset_span (by simp)
  constructor
  · rintro ⟨t, ht⟩
    have hZ : Z ∈ W := by rw [ht]; exact W.add_mem hX (W.smul_mem _ (W.sub_mem hY hX))
    rw [← scale_normalizedCovector L hz]
    exact W.smul_mem _ hZ
  · intro hZ
    have hZ' : Z ∈ W := W.smul_mem _ hZ
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hZ'
    have hab' : a + b = 1 := by
      simpa only [map_add, map_smul, smul_eq_mul, hx', hy', hz', mul_one] using congrArg L hab
    have hc : a = 1 - b := by linarith
    refine ⟨b, ?_⟩
    rw [← hab, hc, sub_smul, one_smul, smul_sub]
    abel

/-- If a row frame spans at least three dimensions, some pair plane contains only its two labels. -/
theorem normalized_covector_ordinary_plane {r : ℕ} [FiniteDimensional ℝ V]
    (hr : 2 ≤ r) (hdim : 3 ≤ Module.finrank ℝ V) (L : V →ₗ[ℝ] ℝ) (q : Fin r → V)
    (hval : ∀ i, L (q i) ≠ 0) (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![q i, q j])
    (hspan : Submodule.span ℝ (Set.range q) = ⊤) :
    ∃ i j : Fin r, i ≠ j ∧ ∀ k,
      q k ∈ Submodule.span ℝ ({q i, q j} : Set V) → k = i ∨ k = j := by
  classical
  let P : Fin r → V := fun i => normalizedCovector L (q i)
  have hP : Function.Injective P := by
    intro i j h
    by_contra hn
    have hrel : (L (q i))⁻¹ • q i + (-(L (q j))⁻¹) • q j = 0 := by
      rw [neg_smul]
      change P i + -(P j) = 0
      rw [h, add_neg_cancel]
    exact inv_ne_zero (hval i) ((LinearIndependent.pair_iff.mp (hind i j hn) _ _ hrel).1)
  have hconf : ∃ k i j, i ≠ j ∧ ¬ OnAffineLine (P k) (P i) (P j) := by
    let i : Fin r := ⟨0, by omega⟩
    let j : Fin r := ⟨1, by omega⟩
    have hij : i ≠ j := by intro h; have h' := congrArg Fin.val h; simp [i, j] at h'
    by_contra! hc
    let W := Submodule.span ℝ ({q i, q j} : Set V)
    have hle : ⊤ ≤ W := by
      rw [← hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact (onNormalizedCovector_line_iff L (hval i) (hval j) (hval k)).mp (hc k i j hij)
    have hW : W = ⊤ := le_antisymm le_top hle
    have h₂ : Module.finrank ℝ W ≤ 2 := by
      have hcard : ({q i, q j} : Finset V).card ≤ 2 := by
        have hne : q i ≠ q j := (hind i j hij).injective.ne (by decide : (0 : Fin 2) ≠ 1)
        rw [Finset.card_pair hne]
      have hco : (({q i, q j} : Finset V) : Set V) = ({q i, q j} : Set V) := by simp
      have hb := (finrank_span_finset_le_card (R := ℝ) ({q i, q j} : Finset V)).trans hcard
      change Module.finrank ℝ (Submodule.span ℝ (({q i, q j} : Finset V) : Set V)) ≤ 2 at hb
      rw [hco] at hb
      exact hb
    rw [hW, finrank_top] at h₂
    omega
  obtain ⟨i, j, hij, ho⟩ := exists_ordinary_line P hP hconf
  exact ⟨i, j, hij, fun k hk =>
    ho k ((onNormalizedCovector_line_iff L (hval i) (hval j) (hval k)).mpr hk)⟩

/-- The kernel of evaluation in a two-label plane is the line of its normalized difference. -/
theorem normalizedCovector_kernel_in_plane (L : V →ₗ[ℝ] ℝ) {x y z : V}
    (hx : L x ≠ 0) (hy : L y ≠ 0)
    (hz : z ∈ Submodule.span ℝ ({x, y} : Set V)) (hzero : L z = 0) :
    z ∈ Submodule.span ℝ ({normalizedCovector L x - normalizedCovector L y} : Set V) := by
  rw [← normalizedCovector_pair_span L hx hy] at hz
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hz
  have heval : a + b = 0 := by
    simpa only [map_add, map_smul, smul_eq_mul, normalizedCovector_value L hx,
      normalizedCovector_value L hy, mul_one, hzero] using congrArg L hab
  refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
  have hb : b = -a := by linarith
  rw [hb, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hab
  exact hab

theorem normalizedCovector_pair_mem_span (L : V →ₗ[ℝ] ℝ) {x y : V} :
    normalizedCovector L x - normalizedCovector L y ∈ Submodule.span ℝ ({x, y} : Set V) :=
  Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem normalizedCovector_pair_span_of_off_wall (L : V →ₗ[ℝ] ℝ) {x y z : V}
    (hx : L x ≠ 0) (hy : L y ≠ 0)
    (hz : z ∈ Submodule.span ℝ ({x, y} : Set V)) (hzero : L z ≠ 0) :
    Submodule.span ℝ ({normalizedCovector L x - normalizedCovector L y, z} : Set V) =
      Submodule.span ℝ ({x, y} : Set V) := by
  let D := normalizedCovector L x - normalizedCovector L y
  let W := Submodule.span ℝ ({x, y} : Set V)
  let Z := Submodule.span ℝ ({D, z} : Set V)
  have hD : D ∈ W := normalizedCovector_pair_mem_span L
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · exact hD
    · exact hz
  · intro u hu
    let a := L u / L z
    let v := u - a • z
    have hv : v ∈ W := W.sub_mem hu (W.smul_mem _ hz)
    have hvzero : L v = 0 := by
      dsimp [v, a]
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hzero, sub_self]
    have hvline := normalizedCovector_kernel_in_plane L hx hy hv hvzero
    have hvZ : v ∈ Z := (Submodule.span_mono (by simp : ({D} : Set V) ⊆ {D, z})) hvline
    have hzZ : z ∈ Z := Submodule.subset_span (by simp)
    have hu' : u = v + a • z := by dsimp [v]; abel
    rw [hu']
    exact Z.add_mem hvZ (Z.smul_mem _ hzZ)

end Erdos269Proof



end

/- Inlined local module OrdinaryWallInteger. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Application to integral rows of a lattice basis for the pure clock space. -/

namespace Erdos269Proof

open Matrix

noncomputable def clockCoordinateCovector {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ)
    (i : Fin r) : EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 (fun j => (A i j : ℝ))

noncomputable def clockCovectorEvaluation {s : ℕ} (w : Fin s → ℝ) :
    EuclideanSpace ℝ (Fin s) →ₗ[ℝ] ℝ where
  toFun x := ∑ k, x k * w k
  map_add' x y := by
    change (∑ k, (x k + y k) * w k) = _
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ k, (c * x k) * w k) = c * (∑ k, x k * w k)
    simp only [mul_assoc, Finset.mul_sum]

theorem clockCovectorEvaluation_coordinate {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ)
    (w : Fin s → ℝ) (i : Fin r) :
    clockCovectorEvaluation w (clockCoordinateCovector A i) =
      ((A.map (Int.castRingHom ℝ)) *ᵥ w) i := rfl

theorem clockCovectorEvaluation_wall {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ)
    (w z : Fin s → ℝ) (i j : Fin r) :
    let L := clockCovectorEvaluation w
    let a := clockCoordinateCovector A
    let u := (A.map (Int.castRingHom ℝ)) *ᵥ w
    let y := (A.map (Int.castRingHom ℝ)) *ᵥ z
    clockCovectorEvaluation z (normalizedCovector L (a i) - normalizedCovector L (a j)) =
      y i / u i - y j / u j := by
  dsimp only
  rw [map_sub, normalizedCovector, normalizedCovector, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  simp only [clockCovectorEvaluation_coordinate, div_eq_mul_inv, mul_comm]

/-- Two nonzero covectors with the same zero hyperplane are nonzero scalar multiples. -/
theorem clock_covectors_scaled_of_same_wall {s : ℕ} {f g : EuclideanSpace ℝ (Fin s)}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hsame : ∀ z : Fin s → ℝ, clockCovectorEvaluation z f = 0 ↔
      clockCovectorEvaluation z g = 0) :
    ∃ t : ℝ, t ≠ 0 ∧ f = t • g := by
  classical
  have hgcoord : ∃ k, g k ≠ 0 := by
    by_contra! h
    exact hg (by ext k; exact h k)
  obtain ⟨k, hk⟩ := hgcoord
  let t := f k / g k
  have heval (v : EuclideanSpace ℝ (Fin s)) (j : Fin s) :
      clockCovectorEvaluation (Pi.single (M := fun _ : Fin s => ℝ) j (g k) - Pi.single (M := fun _ : Fin s => ℝ) k (g j)) v =
        v j * g k - v k * g j := by
    change (∑ l, v l * ((Pi.single (M := fun _ : Fin s => ℝ) j (g k)) l - (Pi.single (M := fun _ : Fin s => ℝ) k (g j)) l)) = _
    simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_ite]
  have heq : f = t • g := by
    ext j
    let z := Pi.single (M := fun _ : Fin s => ℝ) j (g k) - Pi.single (M := fun _ : Fin s => ℝ) k (g j)
    have hzg : clockCovectorEvaluation z g = 0 := by
      rw [heval]; ring
    have hzf := (hsame z).mpr hzg
    rw [heval] at hzf
    change f j = (f k / g k) * g j
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hk).mpr
    exact sub_eq_zero.mp hzf
  exact ⟨t, fun ht => hf (heq.trans (by rw [ht, zero_smul])), heq⟩

private theorem clockCoordinateCovector_span {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ)
    (hA : Function.Injective A.mulVec) :
    Submodule.span ℝ (Set.range (clockCoordinateCovector A)) = ⊤ := by
  let C := A.map (Int.castRingHom ℝ)
  let E := (WithLp.linearEquiv 2 ℝ (Fin s → ℝ)).symm
  have hdim : C.rank = s := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj (integer_matrix_real_injective A hA)]
    simp
  have hspan : Submodule.span ℝ (Set.range C.row) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [← Matrix.rank_eq_finrank_span_row, hdim, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hmap : Submodule.span ℝ (Set.range (clockCoordinateCovector A)) =
      Submodule.map E.toLinearMap (Submodule.span ℝ (Set.range C.row)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hmap, hspan, Submodule.map_top, LinearMap.range_eq_top.mpr E.surjective]

theorem clockCoordinateCovector_pair_independent {r s : ℕ}
    (A : Matrix (Fin r) (Fin s) ℤ) (w : Fin s → ℝ) {B M : ℝ}
    (hA : ∀ i j, |(A i j : ℝ)| ≤ B) (hM : 1 + 2 * B ≤ M)
    (hpos : ∀ i, 0 < clockCovectorEvaluation w (clockCoordinateCovector A i))
    (hsep : ∀ i j, i ≠ j → ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
      1 + |(a : ℝ)| + |(b : ℝ)| ≤ M →
      (a : ℝ) * clockCovectorEvaluation w (clockCoordinateCovector A i) +
        (b : ℝ) * clockCovectorEvaluation w (clockCoordinateCovector A j) ≠ 0)
    {i j : Fin r} (hij : i ≠ j) :
    LinearIndependent ℝ ![clockCoordinateCovector A i, clockCoordinateCovector A j] := by
  let L := clockCovectorEvaluation w
  let q := clockCoordinateCovector A
  apply LinearIndependent.pair_iff.mpr
  intro a b hab
  by_cases hb : b = 0
  · have hval := congrArg L hab
    simp [hb, map_smul] at hval
    exact ⟨hval.resolve_right (hpos i).ne', hb⟩
  have hentry : ∃ k, A i k ≠ 0 := by
    by_contra! hz
    have hi : q i = 0 := by
      ext k
      change (A i k : ℝ) = 0
      rw [hz k, Int.cast_zero]
    exact (hpos i).ne' (show L (q i) = 0 by rw [hi, map_zero])
  obtain ⟨k, hk⟩ := hentry
  let α := A j k
  let β := -A i k
  have hheight : 1 + |(α : ℝ)| + |(β : ℝ)| ≤ M := by
    have h := hA j k
    have h' := hA i k
    dsimp [α, β]
    rw [Int.cast_neg, abs_neg]
    linarith
  have hzero : (α : ℝ) • q i + (β : ℝ) • q j = 0 := by
    ext l
    have hkl (m : Fin s) : a * (A i m : ℝ) + b * (A j m : ℝ) = 0 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin s) => x m) hab
    change (α : ℝ) * (A i l : ℝ) + (β : ℝ) * (A j l : ℝ) = 0
    apply (mul_eq_zero.mp ?_).resolve_left hb
    dsimp [α, β]
    push_cast
    linear_combination (A i l : ℝ) * hkl k - (A i k : ℝ) * hkl l
  have hnz : (α : ℝ) * L (q i) + (β : ℝ) * L (q j) ≠ 0 :=
    hsep i j hij α β (Or.inr (neg_ne_zero.mpr hk)) hheight
  exact (hnz (by simpa only [map_add, map_smul, smul_eq_mul, map_zero] using congrArg L hzero)).elim

private theorem bounded_dependence_of_integer_matrix (s n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ A : Matrix (Fin s) (Fin n) ℤ, ∀ B : ℝ, 0 ≤ B →
      (∀ i j, |(A i j : ℝ)| ≤ B) →
      ¬ Function.Injective (A.map (Int.castRingHom ℝ)).mulVec →
      ∃ z : Fin n → ℤ, z ≠ 0 ∧ A *ᵥ z = 0 ∧ ∀ j, |(z j : ℝ)| ≤ C * (B + 1) ^ d := by
  let g : Fin (s + 1) → ℝ → ℝ := fun q => meshKernelHeight s n q
  obtain ⟨C, hC, d, h⟩ := polynomialUpperBound_finite_sup g
    (fun q => meshKernelHeight_polynomial s n q)
  refine ⟨max C 1, le_max_right _ _, d, ?_⟩
  intro A B hB hA hdep
  have hnonzero : A.mulVecLin.ker ≠ ⊥ := by
    intro hz
    exact hdep (integer_matrix_real_injective A (LinearMap.ker_eq_bot.mp hz))
  obtain ⟨q, hq, k, b, _, _, hb⟩ := arbitrary_integer_matrix_kernel_basis A hB hA
  have hpos : 0 < k := by
    by_contra! hk
    have heq : k = 0 := by omega
    subst k
    apply hnonzero
    apply bot_unique
    intro x hx
    change x = 0
    have hy : b.equivFun ⟨x, hx⟩ = 0 := Subsingleton.elim _ _
    have hz : (⟨x, hx⟩ : A.mulVecLin.ker) = 0 := b.equivFun.injective (by simpa using hy)
    exact congrArg Subtype.val hz
  let i : Fin k := ⟨0, hpos⟩
  let q' : Fin (s + 1) := ⟨q, by omega⟩
  refine ⟨b i, fun hz => b.ne_zero i (Subtype.ext hz), (b i).property, fun j => ?_⟩
  have hb' : |(((b i : Fin n → ℤ) j : ℤ) : ℝ)| ≤ g q' B := by
    dsimp [g, q', meshKernelHeight]
    exact_mod_cast hb i j
  exact hb'.trans ((Finset.le_sup' (fun q => g q B) (Finset.mem_univ q')).trans
    (((h B hB).2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))

/-- In a bounded integral row frame the ordinary pair can be chosen with a unique equality wall. -/
theorem clockCovector_exists_unique_wall {r s : ℕ} (hr : 2 ≤ r) (hs : 3 ≤ s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ (A : Matrix (Fin r) (Fin s) ℤ) (w : Fin s → ℝ)
      (B M : ℝ), 0 ≤ B → (∀ i j, |(A i j : ℝ)| ≤ B) → Function.Injective A.mulVec →
        1 + 2 * B ≤ M → 1 + 2 * (C * (B + 1) ^ d) ≤ M →
      let L := clockCovectorEvaluation w
      let q := clockCoordinateCovector A
      let D := fun i j => normalizedCovector L (q i) - normalizedCovector L (q j)
      (∀ i, 0 < L (q i)) →
      (∀ i j, i ≠ j → ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → 1 + |(a : ℝ)| + |(b : ℝ)| ≤ M →
        (a : ℝ) * L (q i) + (b : ℝ) * L (q j) ≠ 0) →
      ∃ p q' : Fin r, p ≠ q' ∧ D p q' ≠ 0 ∧
        (∀ j, q j ∈ Submodule.span ℝ ({q p, q q'} : Set _) → j = p ∨ j = q') ∧
        ∀ i j, i ≠ j → (∃ t : ℝ, t ≠ 0 ∧ D i j = t • D p q') →
          (i = p ∧ j = q') ∨ (i = q' ∧ j = p) := by
  obtain ⟨C, hC, d, hdep⟩ := bounded_dependence_of_integer_matrix s 4
  refine ⟨C, hC, d, ?_⟩
  intro A w B M hB hA hAinj hlim hlim'
  dsimp only
  intro hpos hsep
  let L := clockCovectorEvaluation w
  let q := clockCoordinateCovector A
  let D := fun i j => normalizedCovector L (q i) - normalizedCovector L (q j)
  have hind (i j : Fin r) (hij : i ≠ j) := clockCoordinateCovector_pair_independent A w hA hlim hpos hsep hij
  have hval (i : Fin r) : L (q i) ≠ 0 := (hpos i).ne'
  have hd : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin s)) := by
    rw [← (WithLp.linearEquiv 2 ℝ (Fin s → ℝ)).symm.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    exact hs
  obtain ⟨p, p', hpp', hordinary⟩ := normalized_covector_ordinary_plane hr hd L q hval hind
    (clockCoordinateCovector_span A hAinj)
  have hnonzero : D p p' ≠ 0 := by
    intro h0
    have hrel : (L (q p))⁻¹ • q p + (-(L (q p'))⁻¹) • q p' = 0 := by
      rw [neg_smul]
      exact h0
    exact inv_ne_zero (hval p) ((LinearIndependent.pair_iff.mp (hind p p' hpp') _ _ hrel).1)
  refine ⟨p, p', hpp', hnonzero, hordinary, fun i j hij hsame => ?_⟩
  obtain ⟨t, ht, hsame⟩ := hsame
  change D i j = t • D p p' at hsame
  let F : Matrix (Fin s) (Fin 4) ℤ := fun k l => ![A p k, A p' k, A i k, A j k] l
  let x : Fin 4 → ℝ := ![-t * (L (q p))⁻¹, t * (L (q p'))⁻¹, (L (q i))⁻¹, -(L (q j))⁻¹]
  have hx : x ≠ 0 := by
    intro h
    exact inv_ne_zero (hval i) (congrFun h (2 : Fin 4))
  have hFr : (F.map (Int.castRingHom ℝ)) *ᵥ x = 0 := by
    ext k
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin s) => v k) hsame
    change (L (q i))⁻¹ * (A i k : ℝ) - (L (q j))⁻¹ * (A j k : ℝ) =
      t * ((L (q p))⁻¹ * (A p k : ℝ) - (L (q p'))⁻¹ * (A p' k : ℝ)) at h
    change (∑ l : Fin 4, (F k l : ℝ) * x l) = 0
    simp [Fin.sum_univ_four, F, x]
    linear_combination h
  have hFdep : ¬ Function.Injective (F.map (Int.castRingHom ℝ)).mulVec := fun h =>
    hx (h (hFr.trans (Matrix.mulVec_zero _).symm))
  have hFB (k : Fin s) (l : Fin 4) : |(F k l : ℝ)| ≤ B := by
    fin_cases l <;> exact hA _ _
  obtain ⟨z, hz, hFz, hzB⟩ := hdep F B hB hFB hFdep
  let Z := (z 0 : ℝ) • q p + (z 1 : ℝ) • q p'
  have hZ : Z = (-(z 2 : ℝ)) • q i + (-(z 3 : ℝ)) • q j := by
    ext k
    have h := congrFun hFz k
    change (∑ l : Fin 4, F k l * z l) = 0 at h
    have hh := congrArg (fun v : ℤ => (v : ℝ)) h
    simp [Fin.sum_univ_four, F] at hh
    change (z 0 : ℝ) * (A p k : ℝ) + (z 1 : ℝ) * (A p' k : ℝ) =
      (-(z 2 : ℝ)) * (A i k : ℝ) + (-(z 3 : ℝ)) * (A j k : ℝ)
    linear_combination hh
  have hpair : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra! h
    have hzero : (-(z 2 : ℝ)) • q i + (-(z 3 : ℝ)) • q j = 0 := by
      rw [← hZ]
      simp [Z, h.1, h.2]
    obtain ⟨ha, hb⟩ := (LinearIndependent.pair_iff.mp (hind i j hij) _ _ hzero)
    apply hz
    ext k
    fin_cases k
    · exact h.1
    · exact h.2
    · exact_mod_cast neg_eq_zero.mp ha
    · exact_mod_cast neg_eq_zero.mp hb
  have hZE : L Z ≠ 0 := by
    dsimp only [Z]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    apply hsep p p' hpp' _ _ hpair
    linarith [hzB 0, hzB 1]
  have hZp : Z ∈ Submodule.span ℝ ({q p, q p'} : Set _) :=
    Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩
  have hZi : Z ∈ Submodule.span ℝ ({q i, q j} : Set _) :=
    Submodule.mem_span_pair.mpr ⟨_, _, hZ.symm⟩
  have hplanes : Submodule.span ℝ ({q i, q j} : Set _) = Submodule.span ℝ ({q p, q p'} : Set _) := by
    rw [← normalizedCovector_pair_span_of_off_wall L (hval i) (hval j) hZi hZE,
      ← normalizedCovector_pair_span_of_off_wall L (hval p) (hval p') hZp hZE]
    change Submodule.span ℝ ({D i j, Z} : Set _) = Submodule.span ℝ ({D p p', Z} : Set _)
    rw [hsame, Submodule.span_insert, Submodule.span_insert,
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ht)]
  have hi : i = p ∨ i = p' :=
    hordinary i (hplanes ▸ Submodule.subset_span (by simp))
  have hj : j = p ∨ j = p' :=
    hordinary j (hplanes ▸ Submodule.subset_span (by simp))
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> tauto

end Erdos269Proof




end

/- Inlined local module OrdinaryWallQuantitativeFrame. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Transfer the ordinary pair selected in integral coordinates to the physical section. -/
namespace Erdos269Proof

open Matrix

set_option maxHeartbeats 2000000 in
theorem clockReferenceWall_covector_ne_zero_of_ordinary_pair {r d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref p q : Fin r) (hu : u ∈ W) (href : u ref ≠ 0) (hp : u p ≠ 0) (hq : u q ≠ 0)
    (A : Matrix (Fin r) (Fin d) ℤ) (b : Module.Basis (Fin d) ℝ W)
    (hb : ∀ j, (b j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col j))
    (w : Fin d → ℝ)
    (hw : ∀ i, u i = clockCovectorEvaluation w (clockCoordinateCovector A i))
    (hD : normalizedCovector (clockCovectorEvaluation w) (clockCoordinateCovector A p) -
      normalizedCovector (clockCovectorEvaluation w) (clockCoordinateCovector A q) ≠ 0) :
    (clockWallCovector u p q).comp (clockReferenceSection W ref).subtypeL ≠ 0 := by
  intro hzero
  apply hD
  ext j
  let y := clockWallReferenceProjection u ref (b j : EuclideanSpace ℝ (Fin r))
  have hy : y ∈ clockReferenceSection W ref :=
    clockWallReferenceProjection_mem_section W u (b j) ref hu href (b j).property
  have he : clockWallCovector u p q y = 0 :=
    DFunLike.congr_fun hzero ⟨y, hy⟩
  dsimp only [y] at he
  rw [hb, clockWallCovector_reference_integer u hp hq] at he
  change (clockCovectorEvaluation w (clockCoordinateCovector A p))⁻¹ * (A p j : ℝ) -
    (clockCovectorEvaluation w (clockCoordinateCovector A q))⁻¹ * (A q j : ℝ) = 0
  rw [← hw p, ← hw q, ← div_eq_inv_mul, ← div_eq_inv_mul]
  exact he

end Erdos269Proof

end

/- Inlined local module OrdinaryWallClockTargetBlock. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Identify the sole transverse block on the horizontal target graph. -/
namespace Erdos269Proof

open Matrix



noncomputable abbrev normalizedClockCovectorDiff {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℤ)
    (w : Fin d → ℝ) (i j : Fin r) : EuclideanSpace ℝ (Fin d) :=
  normalizedCovector (clockCovectorEvaluation w) (clockCoordinateCovector A i) -
    normalizedCovector (clockCovectorEvaluation w) (clockCoordinateCovector A j)

theorem normalizedClockCovector_sub_ne_zero {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℤ)
    (w : Fin d → ℝ) {i j : Fin r}
    (hpos : 0 < clockCovectorEvaluation w (clockCoordinateCovector A i))
    (hind : LinearIndependent ℝ ![clockCoordinateCovector A i, clockCoordinateCovector A j]) :
    normalizedCovector (clockCovectorEvaluation w) (clockCoordinateCovector A i) -
      normalizedCovector (clockCovectorEvaluation w) (clockCoordinateCovector A j) ≠ 0 := by
  intro h
  have hrel : (clockCovectorEvaluation w (clockCoordinateCovector A i))⁻¹ •
        clockCoordinateCovector A i +
      (-(clockCovectorEvaluation w (clockCoordinateCovector A j))⁻¹) • clockCoordinateCovector A j = 0 := by
    rw [neg_smul]
    exact h
  exact inv_ne_zero hpos.ne' ((LinearIndependent.pair_iff.mp hind _ _ hrel).1)

section Geometry

variable {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
  (ref p q : Fin r) (hwall : clockWallTargetForm W u ref p q ≠ 0)







/-- The slopes on the intrinsic target-wall product. -/
noncomputable abbrev clockWallTargetSlope : Fin r → ℝ :=
  clockGraphSlope (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref
    (clockWallTargetSplit W u ref p q hwall)

/-- The horizontal phase forms on the intrinsic target-wall product. -/
noncomputable abbrev clockWallTargetOffset : Fin r → (clockWallTargetBase W u ref p q →L[ℝ] ℝ) :=
  clockGraphOffset (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref
    (clockWallTargetSplit W u ref p q hwall)

theorem clockWallTarget_offsets_eq :
    clockWallTargetOffset W u ref p q hwall p = clockWallTargetOffset W u ref p q hwall q := by
  have h := clockWallGraph_eq_crossing (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref
    (clockWallTargetSplit W u ref p q hwall) p q
  have hzero := (clockWallTargetGraph_eq_zero W u ref p q hwall).symm.trans h
  have hn := sub_ne_zero.mpr (clockWallTargetSplit_transverse W u ref p q hwall)
  apply DFunLike.ext
  intro x
  have hx := DFunLike.congr_fun hzero x
  rw [zero_apply, smul_apply, sub_apply, smul_eq_mul] at hx
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_left (inv_ne_zero hn))).symm

theorem clockWallTargetGraph_zero_mem (s : Finset (Fin r)) (hp : p ∈ s) (hq : q ∈ s) :
    (0 : clockWallTargetBase W u ref p q →L[ℝ] ℝ) ∈
        @affineCrossingMaps (Fin r) (clockWallTargetBase W u ref p q) _
        (clockReferenceWallNormedSpace W u ref p q) s (clockWallTargetSlope W u ref p q hwall)
          (clockWallTargetOffset W u ref p q hwall) := by
  rw [← clockWallTargetGraph_eq_zero W u ref p q hwall]
  exact clockWallGraph_mem_crossingMaps (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (p := p) (q := q) W u ref (clockWallTargetSplit W u ref p q hwall) s hp hq
    (clockWallTargetSplit_transverse W u ref p q hwall)

theorem clockWallTargetForm_apply_of_split (i j : Fin r) (x : clockReferenceSection W ref) :
    clockWallTargetForm W u ref i j x =
      ((clockWallTargetSlope W u ref p q hwall) i - (clockWallTargetSlope W u ref p q hwall) j) * ((clockWallTargetSplit W u ref p q hwall) x).2 + ((clockWallTargetOffset W u ref p q hwall) i - (clockWallTargetOffset W u ref p q hwall) j) ((clockWallTargetSplit W u ref p q hwall) x).1 := by
  have h (k : Fin r) : clockReferencePhaseForm W u ref k x =
      (clockWallTargetSlope W u ref p q hwall) k * ((clockWallTargetSplit W u ref p q hwall) x).2 + (clockWallTargetOffset W u ref p q hwall) k ((clockWallTargetSplit W u ref p q hwall) x).1 := by
    have hz := @transverseWall_eval (clockReferenceSection W ref) (clockWallTargetBase W u ref p q)
      _ _ _ (clockReferenceWallNormedSpace W u ref p q) (clockWallTargetSplit W u ref p q hwall) (clockReferencePhaseForm W u ref k) ((clockWallTargetSplit W u ref p q hwall) x).1 ((clockWallTargetSplit W u ref p q hwall) x).2
    change clockReferencePhaseForm W u ref k ((clockWallTargetSplit W u ref p q hwall).symm ((clockWallTargetSplit W u ref p q hwall) x)) = _ at hz
    rwa [ContinuousLinearEquiv.symm_apply_apply] at hz
  change ((clockWallCovector u i j).comp (clockReferenceSection W ref).subtypeL) x = _
  rw [← clockReferencePhaseForm_sub, sub_apply, h i, h j, sub_apply]
  ring

theorem clockWallTargetForm_smul_of_offset (i j : Fin r) (hij : (clockWallTargetOffset W u ref p q hwall) i = (clockWallTargetOffset W u ref p q hwall) j) :
    clockWallTargetForm W u ref i j = (((clockWallTargetSlope W u ref p q hwall) i - (clockWallTargetSlope W u ref p q hwall) j) / ‖clockWallTargetForm W u ref p q‖) • clockWallTargetForm W u ref p q := by
  ext x
  have hL := clockWallTargetForm_eq_vertical W u ref p q hwall x
  have hn : ‖clockWallTargetForm W u ref p q‖ ≠ 0 := by
    rw [← clockWallTargetSplit_slope_sub W u ref p q hwall]
    exact sub_ne_zero.mpr (clockWallTargetSplit_transverse W u ref p q hwall)
  rw [clockWallTargetForm_apply_of_split W u ref p q hwall i j x, hij,
    sub_apply, sub_self, add_zero, smul_apply, smul_eq_mul, hL,
    ← mul_assoc, div_mul_cancel₀ _ hn]

variable {d : ℕ} (hu : u ∈ W) (hs : ∀ i, 0 < u i)
  (basis : Module.Basis (Fin d) ℝ W) (A : Matrix (Fin r) (Fin d) ℤ)
  (hbasis : ∀ k, (basis k : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col k))
  (w : Fin d → ℝ) (hw : ∀ i, u i = clockCovectorEvaluation w (clockCoordinateCovector A i))

include hu hs basis hbasis hw in
/-- Proportional physical covectors have proportional rows in the bounded integral frame. -/
theorem clockWallTarget_frame_smul_of_form (i j : Fin r) (t : ℝ)
    (hij : clockWallTargetForm W u ref i j = t • clockWallTargetForm W u ref p q) :
    normalizedClockCovectorDiff A w i j = t • normalizedClockCovectorDiff A w p q := by
  ext k
  let x := clockWallReferenceProjection u ref (basis k : EuclideanSpace ℝ (Fin r))
  have hx : x ∈ clockReferenceSection W ref :=
    clockWallReferenceProjection_mem_section W u _ ref hu (hs ref).ne' (basis k).property
  have ht := DFunLike.congr_fun hij ⟨x, hx⟩
  change clockWallCovector u i j x = t * clockWallCovector u p q x at ht
  dsimp only [x] at ht
  rw [hbasis, clockWallCovector_reference_integer u (hs i).ne' (hs j).ne',
    clockWallCovector_reference_integer u (hs p).ne' (hs q).ne'] at ht
  change (clockCovectorEvaluation w (clockCoordinateCovector A i))⁻¹ * (A i k : ℝ) -
      (clockCovectorEvaluation w (clockCoordinateCovector A j))⁻¹ * (A j k : ℝ) =
    t * ((clockCovectorEvaluation w (clockCoordinateCovector A p))⁻¹ * (A p k : ℝ) -
      (clockCovectorEvaluation w (clockCoordinateCovector A q))⁻¹ * (A q k : ℝ))
  rwa [← hw i, ← hw j, ← hw p, ← hw q, ← div_eq_inv_mul, ← div_eq_inv_mul,
    ← div_eq_inv_mul, ← div_eq_inv_mul]

variable (hne : ∀ i j, i ≠ j → normalizedClockCovectorDiff A w i j ≠ 0)
  (hunique : ∀ i j, i ≠ j → (∃ t : ℝ, t ≠ 0 ∧
    normalizedClockCovectorDiff A w i j = t • normalizedClockCovectorDiff A w p q) →
      (i = p ∧ j = q) ∨ (i = q ∧ j = p))

include hu hs basis A hbasis w hw hne hunique in
theorem clockWallTarget_pair_of_offset_eq (i j : Fin r) (hij : i ≠ j) (he : (clockWallTargetOffset W u ref p q hwall) i = (clockWallTargetOffset W u ref p q hwall) j) :
    (i = p ∧ j = q) ∨ (i = q ∧ j = p) := by
  let t := ((clockWallTargetSlope W u ref p q hwall) i - (clockWallTargetSlope W u ref p q hwall) j) / ‖clockWallTargetForm W u ref p q‖
  have hD := clockWallTarget_frame_smul_of_form W u ref p q hu hs basis A hbasis w hw i j t
    (clockWallTargetForm_smul_of_offset W u ref p q hwall i j he)
  exact hunique i j hij ⟨t, fun ht => hne i j hij (by rw [hD, ht, zero_smul]), hD⟩

include hu hs basis A hbasis w hw hne hunique in
/-- The target graph has just the genuine two-label block as a nonzero jump source. -/
theorem clockWallTarget_blocks (s : Finset (Fin r)) (hp : p ∈ s) (hq : q ∈ s) :
    @transverseWallPhaseBlocks (Fin r) (clockWallTargetBase W u ref p q) _
        (clockReferenceWallNormedSpace W u ref p q) s (clockWallTargetSlope W u ref p q hwall) (clockWallTargetOffset W u ref p q hwall) 0 = {(clockWallTargetOffset W u ref p q hwall) p} ∧
      @wallBlockLabels (Fin r) (clockWallTargetBase W u ref p q) _
        (clockReferenceWallNormedSpace W u ref p q) s (clockWallTargetSlope W u ref p q hwall) (clockWallTargetOffset W u ref p q hwall) 0 ((clockWallTargetOffset W u ref p q hwall) p) = {p, q} := by
  classical
  have hpq := clockWallTarget_offsets_eq W u ref p q hwall
  have hphase (i : Fin r) : @wallPhaseMap (Fin r) (clockWallTargetBase W u ref p q) _
        (clockReferenceWallNormedSpace W u ref p q) (clockWallTargetSlope W u ref p q hwall) (clockWallTargetOffset W u ref p q hwall) 0 i = (clockWallTargetOffset W u ref p q hwall) i := by
    simp [wallPhaseMap]
  have hlabels (i : Fin r) (l : clockWallTargetBase W u ref p q →L[ℝ] ℝ) :
      i ∈ @wallBlockLabels (Fin r) (clockWallTargetBase W u ref p q) _
        (clockReferenceWallNormedSpace W u ref p q) s (clockWallTargetSlope W u ref p q hwall) (clockWallTargetOffset W u ref p q hwall) 0 l ↔ i ∈ s ∧ (clockWallTargetOffset W u ref p q hwall) i = l := by
    simp only [wallBlockLabels, Finset.mem_filter, hphase]
  have hpair := clockWallTarget_pair_of_offset_eq W u ref p q hwall hu hs basis A hbasis w hw hne hunique
  constructor
  · ext l
    simp only [Finset.mem_singleton]
    constructor
    · intro hl
      obtain ⟨i, _, j, _, hi, hj, ha, _⟩ := @transverseWallPhaseBlock_pair (Fin r) (clockWallTargetBase W u ref p q) _
        (clockReferenceWallNormedSpace W u ref p q) s (clockWallTargetSlope W u ref p q hwall) (clockWallTargetOffset W u ref p q hwall) _ _ hl
      rw [hphase] at hi hj
      have hij : i ≠ j := fun h => ha (congrArg (clockWallTargetSlope W u ref p q hwall) h)
      rcases hpair i j hij (hi.trans hj.symm) with h | h
      · exact hi.symm.trans (congrArg (clockWallTargetOffset W u ref p q hwall) h.1)
      · exact hj.symm.trans (congrArg (clockWallTargetOffset W u ref p q hwall) h.2)
    · rintro rfl
      simp only [transverseWallPhaseBlocks, Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨p, hp, hphase p⟩, p, (hlabels p _).mpr ⟨hp, rfl⟩,
        q, (hlabels q _).mpr ⟨hq, hpq.symm⟩, clockWallTargetSplit_transverse W u ref p q hwall⟩
  · ext i
    rw [hlabels]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hei⟩
      by_cases hip : i = p
      · exact Or.inl hip
      · rcases hpair i p hip hei with h | h
        · exact Or.inl h.1
        · exact Or.inr h.1
    · rintro (rfl | rfl)
      · exact ⟨hp, rfl⟩
      · exact ⟨hq, hpq.symm⟩

end Geometry

theorem forcingCoincidentJump_pair {ι : Type*} [DecidableEq ι]
    {p q : ι} (hpq : p ≠ q) (prime a : ι → ℝ) :
    forcingCoincidentJump {p, q} prime a = -((prime p - 1) * (prime q - 1) * |a p - a q|) := by
  let s : Finset ι := {p, q}
  have hpq' : p ∉ ({q} : Finset ι) := by simpa using hpq
  have hp : p ∈ s := Finset.mem_insert_self _ _
  have hq : q ∈ s := Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have hS : s.Nonempty := ⟨p, hp⟩
  have hmin : s.inf' hS a = min (a p) (a q) := by
    refine le_antisymm (le_min (Finset.inf'_le _ hp) (Finset.inf'_le _ hq)) ?_
    apply Finset.le_inf'
    intro i hi
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hmax : s.sup' hS a = max (a p) (a q) := by
    refine le_antisymm ?_ (max_le (Finset.le_sup' _ hp) (Finset.le_sup' _ hq))
    apply Finset.sup'_le
    intro i hi
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hj (S : Finset ι) (hS : S.Nonempty) :
      affineSubsetSlopeJump S a (fun _ => 0) 0 = S.inf' hS a - S.sup' hS a := by
    have hactive : finiteAffineActive S hS a (fun _ => 0) 0 = S := by
      simp [finiteAffineActive, finiteAffineMin, Finset.inf'_const]
    simp only [affineSubsetSlopeJump, dite_eq_left hS, finiteAffineSlopeJump]
    congr 1
    · exact Finset.inf'_congr _ hactive (fun _ _ => rfl)
    · exact Finset.sup'_congr _ hactive (fun _ _ => rfl)
  unfold forcingCoincidentJump forcingWeightedSlopeJump
  change (∑ S ∈ s.powerset, _) = _
  rw [Finset.sum_eq_single s]
  · rw [hj s hS, hmin, hmax]
    simp only [s, Finset.prod_insert hpq', Finset.prod_singleton]
    rcases le_total (a p) (a q) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  · intro S hSP hne
    have hsub := Finset.mem_powerset.mp hSP
    have hproper (hp : p ∈ S) (hq : q ∈ S) : False := by
      apply hne (Finset.Subset.antisymm hsub ?_)
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hp
      · simpa only [Finset.mem_singleton.mp hk] using hq
    by_cases hSn : S.Nonempty
    · obtain ⟨i, hi⟩ := hSn
      have hSn : S.Nonempty := ⟨i, hi⟩
      have he (j : ι) (hj : j ∈ S) : a j = a i := by
        have hi' := hsub hi
        have hj' := hsub hj
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hi' hj'
        rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
        · rfl
        · exact (hproper hi hj).elim
        · exact (hproper hj hi).elim
        · rfl
      rw [hj S hSn, Finset.inf'_congr hSn rfl he, Finset.sup'_congr hSn rfl he,
        Finset.inf'_const, Finset.sup'_const, sub_self, mul_zero]
    · simp [affineSubsetSlopeJump, hSn]
  · intro h
    exact (h (Finset.mem_powerset.mpr (fun _ hi => hi))).elim

/-- The exact coefficient on the ordinary graph is the negative normal jump magnitude. -/
theorem clockWallTargetCoincidentJump_eq {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref p q : Fin r) (hwall : clockWallTargetForm W u ref p q ≠ 0) (hpq : p ≠ q)
    (prime : Fin r → ℕ) :
    forcingCoincidentJump {p, q} (fun i => (prime i : ℝ))
      (clockWallTargetSlope W u ref p q hwall) = -clockWallTargetJump W u ref p q prime := by
  rw [forcingCoincidentJump_pair hpq, clockWallTargetJump_eq_slope W u ref p q hwall] <;> rfl

end Erdos269Proof

end

/- Inlined local module OrdinaryWallClockTargetRoster. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Choose the ordinary pair in its original order for the horizontal roster block. -/
namespace Erdos269Proof



section TargetRoster

variable {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
  (ref p q : Fin r) (hwall : clockWallTargetForm W u ref p q ≠ 0)






variable (s : Finset (Fin r))

private noncomputable abbrev clockWallTargetRosterBlocks :=
  WeightedMinClockBlocks (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref
    (clockWallTargetSplit W u ref p q hwall) s

private noncomputable abbrev clockWallTargetRosterPair
    (k : clockWallTargetRosterBlocks W u ref p q hwall s) :=
  WeightedMinClockBlockPair (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref
    (clockWallTargetSplit W u ref p q hwall) s k

variable (hp : p ∈ s) (hq : q ∈ s)



/-- The actual horizontal wall block, with the ordinary pair's common phase. -/
noncomputable def clockWallTargetBlockIndex : clockWallTargetRosterBlocks W u ref p q hwall s := by
  classical
  let g : @affineCrossingMaps (Fin r) (clockWallTargetBase W u ref p q) _
      (clockReferenceWallNormedSpace W u ref p q) s (clockWallTargetSlope W u ref p q hwall)
      (clockWallTargetOffset W u ref p q hwall) := ⟨0, clockWallTargetGraph_zero_mem W u ref p q hwall s hp hq⟩
  refine ⟨g, ⟨(clockWallTargetOffset W u ref p q hwall) p, ?_⟩⟩
  simp only [transverseWallPhaseBlocks, Finset.mem_filter]
  constructor
  · apply Finset.mem_image.mpr
    exact ⟨p, hp, by simp [g, wallPhaseMap]⟩
  · refine ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩, q, Finset.mem_filter.mpr ⟨hq, ?_⟩,
      clockWallTargetSplit_transverse W u ref p q hwall⟩
    · simp [g, wallPhaseMap]
    · simpa [g, wallPhaseMap] using (clockWallTarget_offsets_eq W u ref p q hwall).symm

theorem clockWallTargetBlockIndex_unique
    (hlevels :
      @transverseWallPhaseBlocks (Fin r) (clockWallTargetBase W u ref p q) _
      (clockReferenceWallNormedSpace W u ref p q) s (clockWallTargetSlope W u ref p q hwall)
        (clockWallTargetOffset W u ref p q hwall) 0 = {clockWallTargetOffset W u ref p q hwall p})
    (k : clockWallTargetRosterBlocks W u ref p q hwall s) (hg : k.1.val = 0) :
    k = clockWallTargetBlockIndex W u ref p q hwall s hp hq := by
  have hbase : k.1 = (clockWallTargetBlockIndex W u ref p q hwall s hp hq).1 := Subtype.ext hg
  obtain ⟨g, l⟩ := k
  dsimp only at hbase hg
  subst g
  have hm := l.property
  change l.val ∈ @transverseWallPhaseBlocks (Fin r) (clockWallTargetBase W u ref p q) _
      (clockReferenceWallNormedSpace W u ref p q) s (clockWallTargetSlope W u ref p q hwall)
    (clockWallTargetOffset W u ref p q hwall) 0 at hm
  rw [hlevels, Finset.mem_singleton] at hm
  exact congrArg (Sigma.mk _) (Subtype.ext hm)

noncomputable def clockWallTargetPair : clockWallTargetRosterPair W u ref p q hwall s
    (clockWallTargetBlockIndex W u ref p q hwall s hp hq) := by
  refine WeightedMinClockBlockPair.mk (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (W := W) (u := u) (ref := ref) (split := clockWallTargetSplit W u ref p q hwall) (s := s) (k := clockWallTargetBlockIndex W u ref p q hwall s hp hq) p q hp hq ?_ ?_
    (clockWallTargetSplit_transverse W u ref p q hwall)
    (clockWallTargetGraph_eq_zero W u ref p q hwall).symm
  · change @wallPhaseMap (Fin r) (clockWallTargetBase W u ref p q) _
      (clockReferenceWallNormedSpace W u ref p q) (clockWallTargetSlope W u ref p q hwall)
      (clockWallTargetOffset W u ref p q hwall) 0 p = clockWallTargetOffset W u ref p q hwall p
    simp [wallPhaseMap]
  · change @wallPhaseMap (Fin r) (clockWallTargetBase W u ref p q) _
      (clockReferenceWallNormedSpace W u ref p q) (clockWallTargetSlope W u ref p q hwall)
      (clockWallTargetOffset W u ref p q hwall) 0 q = clockWallTargetOffset W u ref p q hwall p
    simpa [wallPhaseMap] using (clockWallTarget_offsets_eq W u ref p q hwall).symm

/-- The bounded roster can use this selector to keep the integral basis on the ordinary block. -/
noncomputable def clockWallTargetPairSelector (k : clockWallTargetRosterBlocks W u ref p q hwall s) :
    clockWallTargetRosterPair W u ref p q hwall s k :=
  weightedMinClockBlockPair_select (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) s (clockWallTargetBlockIndex W u ref p q hwall s hp hq)
    (clockWallTargetPair W u ref p q hwall s hp hq) k

theorem clockWallTargetPairSelector_at_target :
    let target := clockWallTargetBlockIndex W u ref p q hwall s hp hq
    WeightedMinClockBlockPair.p (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (W := W) (u := u) (ref := ref) (split := clockWallTargetSplit W u ref p q hwall) (s := s) (k := target)
      (clockWallTargetPairSelector W u ref p q hwall s hp hq target) = p ∧
    WeightedMinClockBlockPair.q (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (W := W) (u := u) (ref := ref) (split := clockWallTargetSplit W u ref p q hwall) (s := s) (k := target)
      (clockWallTargetPairSelector W u ref p q hwall s hp hq target) = q := by
  dsimp only
  rw [clockWallTargetPairSelector,
    weightedMinClockBlockPair_select_self (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref
      (clockWallTargetSplit W u ref p q hwall) s]
  exact ⟨rfl, rfl⟩

theorem clockWallTargetPairSelector_horizontal
    (hlevels :
      @transverseWallPhaseBlocks (Fin r) (clockWallTargetBase W u ref p q) _
      (clockReferenceWallNormedSpace W u ref p q) s (clockWallTargetSlope W u ref p q hwall)
        (clockWallTargetOffset W u ref p q hwall) 0 = {clockWallTargetOffset W u ref p q hwall p})
    (k : clockWallTargetRosterBlocks W u ref p q hwall s) (hg : k.1.val = 0) :
    WeightedMinClockBlockPair.p (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (W := W) (u := u) (ref := ref) (split := clockWallTargetSplit W u ref p q hwall) (s := s) (k := k)
      (clockWallTargetPairSelector W u ref p q hwall s hp hq k) = p ∧
    WeightedMinClockBlockPair.q (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (W := W) (u := u) (ref := ref) (split := clockWallTargetSplit W u ref p q hwall) (s := s) (k := k)
      (clockWallTargetPairSelector W u ref p q hwall s hp hq k) = q := by
  rw [clockWallTargetBlockIndex_unique W u ref p q hwall s hp hq hlevels k hg]
  exact clockWallTargetPairSelector_at_target W u ref p q hwall s hp hq

end TargetRoster

end Erdos269Proof

end

/- Inlined local module SignDensityCutoff. -/
section


/-! Vertical cutoffs permit the same cone decomposition before and after projection. -/

namespace Erdos269Proof

open MeasureTheory Set
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_horizontal_test_vertical_cutoff
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) {B : ℝ} (hB : 0 ≤ B) :
    ∃ ψ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ),
      ∀ x : E, ∀ t : ℝ, (|t| ≤ B ∨ φ x = 0) → ψ (x, t) = φ x := by
  let bump : ContDiffBump (0 : ℝ) :=
    ⟨B + 1, B + 2, by linarith, by linarith⟩
  let f : E × ℝ → ℝ := fun z => φ z.1 * bump z.2
  have hs : tsupport f ⊆ tsupport φ ×ˢ tsupport bump := by
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro z hz
    have h := mul_ne_zero_iff.mp (show φ z.1 * bump z.2 ≠ 0 from hz)
    exact ⟨subset_tsupport φ h.1, subset_tsupport bump h.2⟩
  let ψ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ) :=
    ⟨f, (φ.contDiff.comp contDiff_fst).mul (bump.contDiff.comp contDiff_snd),
      (φ.hasCompactSupport.prod bump.hasCompactSupport).of_isClosed_subset (isClosed_tsupport f) hs,
      by simp⟩
  refine ⟨ψ, fun x t ht => ?_⟩
  change φ x * bump t = φ x
  rcases ht with hb | hz
  · have ht : t ∈ Metric.closedBall (0 : ℝ) bump.rIn := by
      apply mem_closedBall_iff_norm.mpr
      rw [sub_zero, Real.norm_eq_abs]
      change |t| ≤ B + 1
      linarith
    rw [bump.one_of_mem_closedBall ht, mul_one]
  · rw [hz, zero_mul]

theorem projected_cone_vertical_bounded_on_compact {n : ℕ}
    (ray : Fin n → E × ℝ)
    (hLI : LinearIndependent ℝ (fun i => (ray i).1))
    {K : Set E} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ z : Fin n → ℝ, (simplicialConeParameter 0 ray z).1 ∈ K →
        |(simplicialConeParameter 0 ray z).2| ≤ B := by
  let p : (E × ℝ) →L[ℝ] E := ContinuousLinearMap.fst ℝ E ℝ
  let projected := simplicialConeParameter 0 (fun i => (ray i).1)
  have hcompact : IsCompact (projected ⁻¹' K) :=
    (simplicialConeParameter_isClosedEmbedding (0 : E) hLI).isProperMap.isCompact_preimage hK
  have hcont : Continuous (simplicialConeParameter 0 ray) :=
    continuous_const.add (Fintype.linearCombination ℝ ray).continuous_of_finiteDimensional
  have hVertCompact : IsCompact ((fun z => (simplicialConeParameter 0 ray z).2) '' (projected ⁻¹' K)) :=
    hcompact.image hcont.snd
  obtain ⟨B, hB, hbound⟩ := hVertCompact.isBounded.exists_pos_norm_le
  refine ⟨B, hB.le, fun z hz => ?_⟩
  have hproj : (simplicialConeParameter 0 ray z).1 = projected z := by
    have h := simplicialConeParameter_project p 0 ray z
    rw [map_zero] at h
    exact h
  rw [hproj] at hz
  simpa only [Real.norm_eq_abs] using hbound _ ⟨z, hz, rfl⟩

theorem projected_cone_test_integrals_of_ambient_fibers {J : Type*}
    [MeasurableSpace E] (μ : Measure E)
    (cones : Finset J) (dim : J → ℕ) (ray : ∀ j, Fin (dim j) → E × ℝ) (weight : J → ℝ)
    (hLI : ∀ j ∈ cones, LinearIndependent ℝ (fun i => (ray j i).1))
    (knots : E → List (ℝ × ℝ))
    (hKnots : ∀ K : Set E, IsCompact K →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, ∀ q ∈ knots y, |q.1| ≤ B)
    (hAmbient : ∀ ψ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ),
      (∑ j ∈ cones, weight j *
        ∫ z, ψ (simplicialConeParameter 0 (ray j) z) ∂positiveOrthantMeasure (dim j)) =
        ∫ y, ((knots y).map fun q => q.2 * ψ (y, q.1)).sum ∂μ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) :
    (∑ j ∈ cones, weight j *
      ∫ z, φ (simplicialConeParameter 0 (ray j) z).1 ∂positiveOrthantMeasure (dim j)) =
      ∫ y, ((knots y).map fun q => q.2 * φ y).sum ∂μ := by
  classical
  obtain ⟨base, hbase, hbaseBound⟩ := hKnots (tsupport φ) φ.hasCompactSupport
  have hEach j (hj : j ∈ cones) :=
    projected_cone_vertical_bounded_on_compact (ray j) (hLI j hj) φ.hasCompactSupport
  choose R hR hRBound using hEach
  let r (j : J) : ℝ := if hj : j ∈ cones then R j hj else 0
  have hr (j : J) (hj : j ∈ cones) : 0 ≤ r j := by simpa [r, hj] using hR j hj
  let B := base + ∑ j ∈ cones, r j
  have hSumNonneg : 0 ≤ ∑ j ∈ cones, r j := Finset.sum_nonneg hr
  have hB : 0 ≤ B := add_nonneg hbase hSumNonneg
  have hBd (j : J) (hj : j ∈ cones) : R j hj ≤ B := by
    have hs : r j ≤ ∑ i ∈ cones, r i := Finset.single_le_sum (fun i hi => hr i hi) hj
    have heq : r j = R j hj := by simp [r, hj]
    rw [heq] at hs
    exact hs.trans (le_add_of_nonneg_left hbase)
  obtain ⟨ψ, hψ⟩ := exists_horizontal_test_vertical_cutoff φ hB
  have hzero (x : E) (hx : x ∉ tsupport φ) : φ x = 0 :=
    Function.notMem_support.mp (fun h => hx (subset_tsupport φ h))
  calc
    _ = ∑ j ∈ cones, weight j *
        ∫ z, ψ (simplicialConeParameter 0 (ray j) z) ∂positiveOrthantMeasure (dim j) := by
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        let point := simplicialConeParameter 0 (ray j) z
        change φ point.1 = ψ point
        apply (hψ point.1 point.2 ?_).symm
        by_cases hp : point.1 ∈ tsupport φ
        · exact Or.inl ((hRBound j hj z hp).trans (hBd j hj))
        · exact Or.inr (hzero point.1 hp)
    _ = ∫ y, ((knots y).map fun q => q.2 * ψ (y, q.1)).sum ∂μ := hAmbient ψ
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun y => congrArg List.sum ?_)
      apply List.map_congr_left
      intro q hq
      congr 1
      apply hψ
      by_cases hy : y ∈ tsupport φ
      · exact Or.inl ((hbaseBound y hy q hq).trans (le_add_of_nonneg_right hSumNonneg))
      · exact Or.inr (hzero y hy)

end Erdos269Proof

end
