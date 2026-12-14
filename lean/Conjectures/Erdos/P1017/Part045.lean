import Conjectures.Erdos.P1017.Part044

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedTwoCenterSourceDirection
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
def headReceipt (r u : S.I) : ℝ := μ.real (S.twoCenterPrivate r u) + R.sharedReceipt r u
theorem headFraction_zero_off_source (r u : S.I) (hru : r ≠ u) (hp : R.plateau = {r, u}) :
    ∀ᵐ x ∂μ, x ∉ S.reverseCompulsorySource {r, u} → R.headFraction r x = 0 := by
  filter_upwards [R.headFraction_pattern_decomposition r u hru hp] with x hx hn
  have hP : x ∉ S.twoCenterPrivate r u := fun h => hn h.1.1
  have hS : x ∉ S.twoCenterShared r u := fun h => hn h.1.1
  simpa only [indicator_of_notMem hP, indicator_of_notMem hS, add_zero] using hx
theorem integral_headFraction [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (r u : S.I) (hru : r ≠ u) (hp : R.plateau = {r, u}) :
    (∫ x, R.headFraction r x ∂μ) = R.headReceipt r u := by
  have hr : r ∈ R.plateau := by rw [hp]; simp
  have hc := (R.data.code_mem_iff_plateauLabels R.codePlateau R.active_codePlateau r).mpr hr
  have hm := (R.mass_eq_iff (R.data.code r)).mpr hc
  have hbase : R.data.a (R.data.code r) = μ.real {x | S.ρ x = r.val} := by
    rw [R.data.ha]
    simp only [reverseAtomMass, R.data.label_at_code r (R.plateau_eligible r hr)]
  rw [ReverseAssignment.mass, hbase, ← (R.headFraction_properties r).2.2] at hm
  have hb := R.twoCenter_head_balance r u hru hp
  dsimp only [headReceipt]
  linarith only [hm, hb]
theorem sourceSlice_twoCenter_density [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (r u : S.I) (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hp : R.plateau = {r, u}) :
    MissingFlow.sourceSlice (S.reverseCompulsorySource {r, u}) R.flow =ᵐ[μ.prod μ]
      (fun p => MissingFlow.AtomicAssignment.recipientDensity μ {x | S.ρ x = r.val} p.1 * R.headFraction r p.2 +
        MissingFlow.AtomicAssignment.recipientDensity μ {x | S.ρ x = u.val} p.1 * R.headFraction u p.2) := by
  have hpr := R.headFraction_zero_off_source r u hru hp
  have hpu := R.headFraction_zero_off_source u r hru.symm (by simpa only [Finset.pair_comm] using hp)
  filter_upwards [R.ae_plateau_source_iff hW,
    Measure.quasiMeasurePreserving_snd.ae hpr, Measure.quasiMeasurePreserving_snd.ae hpu]
    with p hs hr hu
  by_cases hc : p.2 ∈ S.reverseCompulsorySource {r, u}
  · simp only [MissingFlow.sourceSlice, ite_eq_left hc]
    by_cases hi : S.ρ p.1 = r.val
    · have hir : p.1 ∈ {x | S.ρ x = r.val} := hi
      have hiu : p.1 ∉ {x | S.ρ x = u.val} := fun h => hru (Subtype.ext (hi.symm.trans h))
      change R.flow (p.1, p.2) = _
      rw [R.flow_on_original_atom r p.2 p.1 hi]
      simp only [MissingFlow.AtomicAssignment.recipientDensity, indicator_of_mem hir,
        indicator_of_notMem hiu, zero_mul, add_zero, headFraction]
    · by_cases hj : S.ρ p.1 = u.val
      · have hir : p.1 ∉ {x | S.ρ x = r.val} := hi
        have hiu : p.1 ∈ {x | S.ρ x = u.val} := hj
        change R.flow (p.1, p.2) = _
        rw [R.flow_on_original_atom u p.2 p.1 hj]
        simp only [MissingFlow.AtomicAssignment.recipientDensity, indicator_of_notMem hir,
          indicator_of_mem hiu, zero_mul, zero_add, headFraction]
      · have hz : R.flow p = 0 := by
          by_contra hne
          have hm := (hs hne).mpr (by simpa only [hp] using hc)
          rw [R.plateauRegion_eq_pair r u hp] at hm
          exact hm.elim hi hj
        have hir : p.1 ∉ {x | S.ρ x = r.val} := hi
        have hiu : p.1 ∉ {x | S.ρ x = u.val} := hj
        simp only [hz, MissingFlow.AtomicAssignment.recipientDensity,
          indicator_of_notMem hir, indicator_of_notMem hiu, zero_mul, add_zero]
  · have hzero_r := hr hc
    have hzero_u := hu (by simpa only [Finset.pair_comm] using hc)
    simp only [MissingFlow.sourceSlice, ite_eq_right hc, hzero_r, hzero_u, mul_zero, add_zero]
theorem receipt_sourceSlice_twoCenter [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (r u : S.I) (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hp : R.plateau = {r, u}) :
    MissingFlow.receipt μ (MissingFlow.sourceSlice (S.reverseCompulsorySource {r, u}) R.flow) =ᵐ[μ]
      fun x => R.headReceipt r u * MissingFlow.AtomicAssignment.recipientDensity μ {x | S.ρ x = r.val} x +
        R.headReceipt u r * MissingFlow.AtomicAssignment.recipientDensity μ {x | S.ρ x = u.val} x := by
  filter_upwards [Measure.ae_ae_of_ae_prod (R.sourceSlice_twoCenter_density r u hru hW hp)]
    with x hx
  change (∫ y, MissingFlow.sourceSlice (S.reverseCompulsorySource {r, u}) R.flow (x, y) ∂μ) = _
  rw [integral_congr_ae hx,
    integral_add ((R.headFraction_properties r).1.const_mul _) ((R.headFraction_properties u).1.const_mul _),
    integral_const_mul, integral_const_mul, R.integral_headFraction r u hru hp,
    R.integral_headFraction u r hru.symm (by simpa only [Finset.pair_comm] using hp)]
  ring
theorem direction_sourceSlice_twoCenter [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (r u : S.I) (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hp : R.plateau = {r, u}) :
    MissingFlow.direction μ (MissingFlow.sourceSlice (S.reverseCompulsorySource {r, u}) R.flow) =ᵐ[μ]
      fun x => R.headReceipt r u * MissingFlow.AtomicAssignment.recipientDensity μ {x | S.ρ x = r.val} x +
        R.headReceipt u r * MissingFlow.AtomicAssignment.recipientDensity μ {x | S.ρ x = u.val} x -
          (S.reverseCompulsorySource {r, u}).indicator (fun _ => 1) x := by
  filter_upwards [R.receipt_sourceSlice_twoCenter r u hru hW hp,
    R.isFullReverseFlow.sourceSlice_supply (show S.reverseCompulsorySource {r, u} ⊆ S.H from fun _ h => h.1)]
    with x hr hs
  change MissingFlow.receipt μ _ x - MissingFlow.supply μ _ x = _
  rw [hr, hs]
def entireSourceMean : Lp ℝ 2 μ :=
  indicatorVector (S.reverseCompulsorySource R.plateau) R.measurableSet_source
theorem entireSourceMean_coe : (R.entireSourceMean : Ω → ℝ) =ᵐ[μ]
    (S.reverseCompulsorySource R.plateau).indicator (fun _ => 1) := by
  change (indicatorConstLp 2 R.measurableSet_source
    (measure_ne_top μ (S.reverseCompulsorySource R.plateau)) (1 : ℝ) : Ω → ℝ) =ᵐ[μ] _
  exact indicatorConstLp_coeFn
def privateMean [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (r u : S.I) (hp : R.plateau = {r, u}) : Lp ℝ 2 μ :=
  indicatorVector (S.twoCenterPrivate r u) (R.measurableSet_twoCenter_patterns r u hp).1
def sharedMean [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (r u : S.I) (hp : R.plateau = {r, u}) : Lp ℝ 2 μ :=
  indicatorVector (S.twoCenterShared r u) (R.measurableSet_twoCenter_patterns r u hp).2.2
theorem privateMean_coe [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (r u : S.I) (hp : R.plateau = {r, u}) :
    (R.privateMean r u hp : Ω → ℝ) =ᵐ[μ] (S.twoCenterPrivate r u).indicator (fun _ => 1) := by
  change (indicatorConstLp 2 (R.measurableSet_twoCenter_patterns r u hp).1
    (measure_ne_top μ (S.twoCenterPrivate r u)) (1 : ℝ) : Ω → ℝ) =ᵐ[μ] _
  exact indicatorConstLp_coeFn
theorem sharedMean_coe [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (r u : S.I) (hp : R.plateau = {r, u}) :
    (R.sharedMean r u hp : Ω → ℝ) =ᵐ[μ] (S.twoCenterShared r u).indicator (fun _ => 1) := by
  change (indicatorConstLp 2 (R.measurableSet_twoCenter_patterns r u hp).2.2
    (measure_ne_top μ (S.twoCenterShared r u)) (1 : ℝ) : Ω → ℝ) =ᵐ[μ] _
  exact indicatorConstLp_coeFn
theorem sharedMean_comm [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (r u : S.I) (hp : R.plateau = {r, u}) :
    R.sharedMean u r (by simpa only [Finset.pair_comm] using hp) = R.sharedMean r u hp := by
  apply Lp.ext
  filter_upwards [R.sharedMean_coe u r (by simpa only [Finset.pair_comm] using hp),
    R.sharedMean_coe r u hp] with x hx hy
  rw [S.twoCenterShared_comm u r] at hx
  exact hx.trans hy.symm
theorem sourceMeans_add [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (r u : S.I) (hp : R.plateau = {r, u}) :
    R.privateMean r u hp + R.privateMean u r (by simpa only [Finset.pair_comm] using hp) +
      R.sharedMean r u hp = R.entireSourceMean := by
  let c₁ := R.privateMean r u hp
  let c₂ := R.privateMean u r (by simpa only [Finset.pair_comm] using hp)
  let c₁₂ := R.sharedMean r u hp
  have hd := S.twoCenter_patterns_disjoint r u
  have hds : Disjoint (S.twoCenterPrivate r u ∪ S.twoCenterPrivate u r) (S.twoCenterShared r u) :=
    disjoint_union_left.mpr ⟨hd.2.1, hd.2.2⟩
  have hi : (S.reverseCompulsorySource R.plateau).indicator (fun _ => (1 : ℝ)) =
      (S.twoCenterPrivate r u).indicator (fun _ => 1) +
        (S.twoCenterPrivate u r).indicator (fun _ => 1) + (S.twoCenterShared r u).indicator (fun _ => 1) := by
    rw [hp, S.twoCenter_source_partition r u, indicator_union_of_disjoint hds,
      indicator_union_of_disjoint hd.1]
    funext x
    rfl
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (c₁ + c₂) c₁₂, Lp.coeFn_add c₁ c₂,
    R.privateMean_coe r u hp,
    R.privateMean_coe u r (by simpa only [Finset.pair_comm] using hp),
    R.sharedMean_coe r u hp,
    R.entireSourceMean_coe]
    with x ha hb hc hd he hf
  change (c₁ + c₂ + c₁₂) x = R.entireSourceMean x
  rw [ha, Pi.add_apply, hb, Pi.add_apply, hc, hd, he, hf]
  exact (congrFun hi x).symm
def sourceDirectionL2 (r u : S.I) : Lp ℝ 2 μ :=
  R.headReceipt r u • S.normalizedHead r + R.headReceipt u r • S.normalizedHead u - R.entireSourceMean
theorem sourceDirectionL2_coe [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (r u : S.I) (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hp : R.plateau = {r, u}) :
    (R.sourceDirectionL2 r u : Ω → ℝ) =ᵐ[μ]
      MissingFlow.direction μ (MissingFlow.sourceSlice (S.reverseCompulsorySource R.plateau) R.flow) := by
  have hdir : MissingFlow.direction μ
      (MissingFlow.sourceSlice (S.reverseCompulsorySource R.plateau) R.flow) =ᵐ[μ]
      fun x => R.headReceipt r u * MissingFlow.AtomicAssignment.recipientDensity μ {x | S.ρ x = r.val} x +
        R.headReceipt u r * MissingFlow.AtomicAssignment.recipientDensity μ {x | S.ρ x = u.val} x -
          (S.reverseCompulsorySource R.plateau).indicator (fun _ => 1) x := by
    simpa only [hp] using R.direction_sourceSlice_twoCenter r u hru hW hp
  filter_upwards [Lp.coeFn_sub
    (R.headReceipt r u • S.normalizedHead r + R.headReceipt u r • S.normalizedHead u) R.entireSourceMean,
    Lp.coeFn_add (R.headReceipt r u • S.normalizedHead r) (R.headReceipt u r • S.normalizedHead u),
    Lp.coeFn_smul (R.headReceipt r u) (S.normalizedHead r),
    Lp.coeFn_smul (R.headReceipt u r) (S.normalizedHead u),
    S.normalizedHead_coe r, S.normalizedHead_coe u,
    R.entireSourceMean_coe,
    hdir] with x ha hb hc hd he hf hg hh
  change (R.headReceipt r u • S.normalizedHead r +
    R.headReceipt u r • S.normalizedHead u - R.entireSourceMean) x = _
  rw [ha, Pi.sub_apply, hb, Pi.add_apply, hc, hd, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, he, hf, hg, hh]
theorem sourceDirectionL2_energy [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (r u : S.I) (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hp : R.plateau = {r, u}) :
    schurForm W m (R.sourceDirectionL2 r u) (R.sourceDirectionL2 r u) =
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ (MissingFlow.sourceSlice (S.reverseCompulsorySource R.plateau) R.flow)) :=
  schurForm_energy_of_ae_coe _ _ (R.sourceDirectionL2_coe r u hru hW hp)
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem source_energy_le_full {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ (MissingFlow.sourceSlice (S.reverseCompulsorySource R.plateau) R.flow)) ≤
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) := by
  have hsum := R.isFullReverseFlow.sourceSlice_energy_add_le hW hd hgap R.measurableSet_source
  have hc := R.isFullReverseFlow.sourceSlice_energy_nonnegative hW hd hgap R.measurableSet_source.compl
  linarith only [hsum, hc]
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- TwoCenterSharedMassBound
section
namespace Erdos1017.TwoCenterSharedMassBound
theorem shared_mass_lt (ell gamma t u E : ℝ)
    (hell : ell ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (ht0 : 0 ≤ t) (htHalf : t ≤ 1 / 2) (hu : 0 ≤ u)
    (hgamma : (1 - ell) / 4 < gamma) (hE : 0 ≤ E)
    (hshared : u * (2 * (1 + ell) * t - 1 + gamma) ≤ E)
    (hbudget : gamma + E ≤ 2 * (1 - ell) * t ^ 2) :
    u < (1 - ell) / (4 * ell) := by
  let δ := 1 - ell
  let ν := gamma + ell
  let L := 2 * (1 + ell) * t - 1 + gamma
  let C := 2 * δ * t ^ 2 - gamma
  let D := δ / 2 - gamma
  have hell0 : 0 < ell := by linarith [hell.1]
  have hδ : 0 < δ := by dsimp only [δ]; linarith [hell.2]
  have hγ : δ / 4 < gamma := hgamma
  have hγ0 : 0 < gamma := lt_trans (by positivity : (0 : ℝ) < δ / 4) hγ
  have hν : 0 < ν := add_pos hγ0 hell0
  have hνell : ell ≤ ν := by dsimp only [ν]; linarith only [hγ0]
  have htSq : (1 / 8 : ℝ) < t ^ 2 := by
    apply (mul_lt_mul_iff_right₀ hδ).mp
    change δ * (1 / 8) < δ * t ^ 2
    have hb : gamma + E ≤ 2 * δ * t ^ 2 := hbudget
    nlinarith only [hγ, hb, hE]
  have htThird : (1 / 3 : ℝ) < t := by
    by_contra hn
    have hle : t ≤ 1 / 3 := le_of_not_gt hn
    have hs := mul_self_le_mul_self ht0 hle
    nlinarith only [htSq, hs]
  have hL : 0 < L := by
    have hm := mul_pos (by linarith [hell.1] : 0 < 2 * (1 + ell)) (sub_pos.mpr htThird)
    dsimp only [L, δ] at *
    nlinarith only [hm, hgamma, hell.1]
  have hC : u * L ≤ C := by
    dsimp only [C, δ, L]
    linarith only [hshared, hbudget]
  have hbracket : 0 < 2 * δ * ν * t - δ + gamma * (3 + ell) := by
    have h1 := mul_nonneg (by positivity : 0 ≤ 2 * δ * ν) (sub_pos.mpr htThird).le
    have h2 := mul_nonneg (by positivity : 0 ≤ 2 * δ / 3) (sub_nonneg.mpr hνell)
    have h3 := mul_pos (sub_pos.mpr hγ) (by linarith [hell.1] : 0 < 3 + ell)
    have h4 := mul_pos hδ (by linarith [hell.1] : 0 < 11 * ell - 3)
    nlinarith only [h1, h2, h3, h4]
  have hid : D * L - ν * C =
      (1 / 2 - t) * (2 * δ * ν * t - δ + gamma * (3 + ell)) := by
    dsimp only [D, L, C, ν, δ]
    ring
  have hbound : ν * C ≤ D * L := by
    have hp := mul_nonneg (sub_nonneg.mpr htHalf) hbracket.le
    linarith only [hid, hp]
  have huν : u * ν ≤ D := by
    apply (mul_le_mul_iff_right₀ hL).mp
    have hm := mul_le_mul_of_nonneg_left hC hν.le
    nlinarith only [hm, hbound]
  have hD : D < δ / 4 := by dsimp only [D]; linarith only [hγ]
  have huell : u * ell ≤ u * ν := mul_le_mul_of_nonneg_left hνell hu
  apply (lt_div_iff₀ (by positivity : 0 < 4 * ell)).mpr
  change u * (4 * ell) < δ
  linarith only [huell, huν, hD]
end Erdos1017.TwoCenterSharedMassBound
end
-- SelectedTwoCenterSchurEnergy
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
theorem original_headPrice_eq_headPairing (r u : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    MultipartiteHeadPrice.headPrice W {x | S.ρ x = r.val} {x | S.ρ x = u.val} =
      S.headPairing r u + m * (if 0 < S.headPairing r u then 1 else 0) := by
  obtain ⟨q, _, hκ, hblock⟩ := S.exists_original_head_block r u hW
  let I := {x | S.ρ x = r.val}
  let J := {x | S.ρ x = u.val}
  have hI := (S.hfibers r.val r.property).1
  have hJ := (S.hfibers u.val u.property).1
  have hprobI := PhysicalCliqueRepresentative.cellLaw_probability μ I (S.hfibers r.val r.property).2.1.ne'
  have hprobJ := PhysicalCliqueRepresentative.cellLaw_probability μ J (S.hfibers u.val u.property).2.1.ne'
  let := hprobI
  let := hprobJ
  have hy : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ J →
      chargeKernel W p.1 p.2 = q + m * (if 0 < q then 1 else 0) := by
    have hh := hblock.mono (fun _ hp => hp.2.2)
    rw [Measure.prod_restrict] at hh
    exact ((ae_restrict_iff' (hI.prod hJ)).mp hh).mono (fun _ hp hi hj => hp ⟨hi, hj⟩)
  have hc := ((PhysicalCliqueRepresentative.cellLaw_absolutelyContinuous μ I).prod
    (PhysicalCliqueRepresentative.cellLaw_absolutelyContinuous μ J)).ae_le hy
  have heq : (fun p : Ω × Ω => chargeKernel W p.1 p.2) =ᵐ[
      (MultipartiteHeadPrice.headLaw μ I).prod (MultipartiteHeadPrice.headLaw μ J)]
      fun _ => q + m * (if 0 < q then 1 else 0) := by
    filter_upwards [hc,
      Measure.quasiMeasurePreserving_fst.ae (MultipartiteHeadPrice.ae_mem_headLaw (μ := μ) hI),
      Measure.quasiMeasurePreserving_snd.ae (MultipartiteHeadPrice.ae_mem_headLaw (μ := μ) hJ)]
      with p hp hi hj
    exact hp hi hj
  change (∫ p, chargeKernel W p.1 p.2 ∂
    (MultipartiteHeadPrice.headLaw μ I).prod (MultipartiteHeadPrice.headLaw μ J)) = _
  rw [integral_congr_ae heq, hκ]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
namespace ReverseRecovery
variable (R : S.ReverseRecovery)
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem headPairing_ge_two_stationary (r u : S.I) (hru : r ≠ u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u}) (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m) :
    2 * (2 * (c - m * d)) ≤ S.headPairing r u := by
  have hcard : R.plateau.card = 2 := by rw [hp, Finset.card_pair hru]
  have hr : r ∈ R.plateau := by rw [hp]; simp
  have hu : u ∈ R.plateau := by rw [hp]; simp
  have hprice := R.original_head_price_lower_bound hW hd hgap hcard hintercept r u hru hr hu
  rw [S.collapsedPartLabel_fiber, S.collapsedPartLabel_fiber,
    S.original_headPrice_eq_headPairing r u hW] at hprice
  have hs := hW.strict_gap_structure hd hgap
  obtain ⟨q, hq, hκ, _⟩ := S.exists_original_head_block r u hW
  have hnonnegative : 0 ≤ S.headPairing r u := hκ ▸ hq.1
  have hpositive : 0 < S.headPairing r u := by
    by_contra hn
    have hz : S.headPairing r u = 0 := le_antisymm (le_of_not_gt hn) hnonnegative
    rw [hz] at hprice
    norm_num at hprice
    linarith [hs.multiplier_neg, hs.gamma_pos]
  rw [ite_eq_left hpositive, mul_one] at hprice
  linarith only [hprice]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem shared_entire_pairing (r u : S.I) (hp : R.plateau = {r, u}) :
    schurForm W m (R.sharedMean r u hp) R.entireSourceMean =
      KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m)
        ((S.twoCenterShared r u).indicator (fun _ => 1))
        ((S.reverseCompulsorySource R.plateau).indicator (fun _ => 1)) := by
  rw [schurForm_eq_kernelPairing, KernelOperator.kernelPairing, KernelOperator.kernelPairing]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (R.sharedMean_coe r u hp),
    Measure.quasiMeasurePreserving_fst.ae R.entireSourceMean_coe] with p hs hc
  rw [hs, hc]
theorem source_energy_ge_shared_of_headPairing (r u : S.I) (hru : r ≠ u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u}) (hκ : 2 * (2 * (c - m * d)) ≤ S.headPairing r u)
    (hshared : 0 < μ (S.twoCenterShared r u)) :
    KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m)
        ((S.twoCenterShared r u).indicator (fun _ => 1))
        ((S.reverseCompulsorySource R.plateau).indicator (fun _ => 1)) ≤
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ (MissingFlow.sourceSlice (S.reverseCompulsorySource R.plateau) R.flow)) := by
  have hp' : R.plateau = {u, r} := by simpa only [Finset.pair_comm] using hp
  let ν := 2 * (c - m * d)
  have hν : 0 < ν := (hW.strict_gap_structure hd hgap).stationary_pos
  have hm := R.measurableSet_twoCenter_patterns r u hp
  have hmu := R.measurableSet_twoCenter_patterns u r hp'
  let c₁ := R.privateMean r u hp
  let c₂ := R.privateMean u r hp'
  let c₁₂ := R.sharedMean r u hp
  have hQ₁ : 0 ≤ schurForm W m c₁ c₁ := schurForm_indicator_nonnegative _ _ hW
  have hQ₂ : 0 ≤ schurForm W m c₂ c₂ := schurForm_indicator_nonnegative _ _ hW
  have hQ₁₂ : 0 ≤ schurForm W m c₁₂ c₁₂ := schurForm_indicator_nonnegative _ _ hW
  have hE₁ : schurForm W m (Lp.const 2 μ (1 : ℝ)) c₁ = ν * μ.real (S.twoCenterPrivate r u) :=
    schurForm_constant_indicator _ _ hW
  have hE₂ : schurForm W m (Lp.const 2 μ (1 : ℝ)) c₂ = ν * μ.real (S.twoCenterPrivate u r) :=
    schurForm_constant_indicator _ _ hW
  have hE₁₂ : 0 < schurForm W m (Lp.const 2 μ (1 : ℝ)) c₁₂ := by
    rw [show c₁₂ = indicatorVector _ hm.2.2 from rfl, schurForm_constant_indicator _ _ hW]
    exact mul_pos hν (ENNReal.toReal_pos hshared.ne' (measure_ne_top _ _))
  have hA₁ : schurForm W m (S.normalizedHead r) c₁ = 0 :=
    S.schurForm_head_indicator_zero_of_missing r _ hm.1 (fun _ hx => hx.1.2) hW
  have hB₂ : schurForm W m (S.normalizedHead u) c₂ = 0 :=
    S.schurForm_head_indicator_zero_of_missing u _ hmu.1 (fun _ hx => hx.1.2) hW
  have hA₁₂ : schurForm W m (S.normalizedHead r) c₁₂ = 0 :=
    S.schurForm_head_indicator_zero_of_missing r _ hm.2.2 (fun _ hx => hx.1.2) hW
  have hB₁₂ : schurForm W m (S.normalizedHead u) c₁₂ = 0 :=
    S.schurForm_head_indicator_zero_of_missing u _ hm.2.2 (fun _ hx => hx.2) hW
  have hcross₁ : c₁ ≠ 0 → 0 < schurForm W m c₁₂ c₁ :=
    fun hc => S.schurForm_shared_private_positive R r u hp hW hshared hc
  have hcross₂ : c₂ ≠ 0 → 0 < schurForm W m c₁₂ c₂ := by
    intro hc
    have hh := S.schurForm_shared_private_positive R u r hp' hW
      (by simpa only [S.twoCenterShared_comm u r] using hshared) hc
    change 0 < schurForm W m (R.sharedMean u r hp') (R.privateMean u r hp') at hh
    rw [R.sharedMean_comm r u hp] at hh
    exact hh
  have hr₁ : μ.real (S.twoCenterPrivate r u) ≤ R.headReceipt r u := by
    dsimp only [headReceipt]
    linarith only [R.sharedReceipt_nonnegative r u]
  have hr₂ : μ.real (S.twoCenterPrivate u r) ≤ R.headReceipt u r := by
    dsimp only [headReceipt]
    linarith only [R.sharedReceipt_nonnegative u r]
  have hbound := SchurHeadPlane.source_energy_ge_shared (schurForm W m)
    (fun f g => schurForm_symm f g) (schurForm_positiveIndexOn hW)
    (S.normalizedHead r) (S.normalizedHead u) (Lp.const 2 μ (1 : ℝ)) c₁ c₂ c₁₂
    ν (μ.real (S.twoCenterPrivate r u)) (μ.real (S.twoCenterPrivate u r))
    (R.headReceipt r u) (R.headReceipt u r) hν hκ
    (S.schurForm_head_self r) (S.schurForm_head_self u)
    (schurForm_constant_self hW) (S.schurForm_constant_head r hW) (S.schurForm_constant_head u hW)
    hE₁ hE₂ hE₁₂ hA₁ hB₂ hA₁₂ hB₁₂ hQ₁ hQ₂ hQ₁₂ hcross₁ hcross₂ hr₁ hr₂
  change schurForm W m (R.sharedMean r u hp) (R.privateMean r u hp + R.privateMean u r hp' + R.sharedMean r u hp) ≤
    schurForm W m
      (R.headReceipt r u • S.normalizedHead r + R.headReceipt u r • S.normalizedHead u -
        (R.privateMean r u hp + R.privateMean u r hp' + R.sharedMean r u hp))
      (R.headReceipt r u • S.normalizedHead r + R.headReceipt u r • S.normalizedHead u -
        (R.privateMean r u hp + R.privateMean u r hp' + R.sharedMean r u hp)) at hbound
  rw [R.sourceMeans_add r u hp] at hbound
  change schurForm W m (R.sharedMean r u hp) R.entireSourceMean ≤
    schurForm W m (R.sourceDirectionL2 r u) (R.sourceDirectionL2 r u) at hbound
  rw [R.shared_entire_pairing r u hp, R.sourceDirectionL2_energy r u hru hW hp] at hbound
  exact hbound
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem shared_entire_pairing_zero_of_null (r u : S.I) (hp : R.plateau = {r, u})
    (hn : μ (S.twoCenterShared r u) = 0) :
    KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m)
      ((S.twoCenterShared r u).indicator (fun _ => 1))
      ((S.reverseCompulsorySource R.plateau).indicator (fun _ => 1)) = 0 := by
  rw [← R.shared_entire_pairing r u hp]
  have hz : R.sharedMean r u hp = 0 := indicatorVector_zero_of_null _ _ hn
  rw [hz, map_zero, LinearMap.zero_apply]
theorem twoCenter_source_energy_ge_shared (r u : S.I) (hru : r ≠ u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u}) (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m) :
    KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m)
        ((S.twoCenterShared r u).indicator (fun _ => 1))
        ((S.reverseCompulsorySource R.plateau).indicator (fun _ => 1)) ≤
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ (MissingFlow.sourceSlice (S.reverseCompulsorySource R.plateau) R.flow)) := by
  by_cases hs : 0 < μ (S.twoCenterShared r u)
  · exact R.source_energy_ge_shared_of_headPairing r u hru hW hd hgap hp
      (R.headPairing_ge_two_stationary r u hru hW hd hgap hp hintercept) hs
  · have hz : μ (S.twoCenterShared r u) = 0 := le_antisymm (le_of_not_gt hs) zero_le
    rw [R.shared_entire_pairing_zero_of_null r u hp hz]
    exact R.isFullReverseFlow.sourceSlice_energy_nonnegative hW hd hgap R.measurableSet_source
theorem twoCenter_shared_energy_chain (r u : S.I) (hru : r ≠ u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u}) (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m) :
    KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ (MissingFlow.sourceSlice (S.reverseCompulsorySource R.plateau) R.flow)) ≤
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) ∧
    KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m)
        ((S.twoCenterShared r u).indicator (fun _ => 1))
        ((S.reverseCompulsorySource R.plateau).indicator (fun _ => 1)) ≤
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ (MissingFlow.sourceSlice (S.reverseCompulsorySource R.plateau) R.flow)) :=
  ⟨R.source_energy_le_full hW hd hgap,
    R.twoCenter_source_energy_ge_shared r u hru hW hd hgap hp hintercept⟩
end ReverseRecovery
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedTwoCenterSharedMass
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
omit [IsProbabilityMeasure μ] in
theorem shiftedKernel_le_one_sub (hm : m ≤ 1) (p : Ω × Ω) :
    shiftedKernel W m p.1 p.2 ≤ 1 - m := by
  have hy := charge_moment_le_adjacency W p
  have ha := adjacency_moment_mem W p
  have hmul := mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr hm)
  change shiftedMoment W m p ≤ 1 - m
  rw [shiftedMoment_eq]
  nlinarith only [hy, hmul]
private theorem indicator_coe (A : Set Ω) (hA : MeasurableSet A) :
    (indicatorVector (μ := μ) A hA : Ω → ℝ) =ᵐ[μ] A.indicator (fun _ => 1) := by
  change (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ) : Ω → ℝ) =ᵐ[μ] _
  exact indicatorConstLp_coeFn
theorem schurForm_indicators_le_one_sub (A B : Set Ω) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hm : m ≤ 1) :
    schurForm W m (indicatorVector A hA) (indicatorVector B hB) ≤
      (1 - m) * μ.real A * μ.real B := by
  rw [schurForm_indicators]
  have hi : Integrable (fun p : Ω × Ω => shiftedKernel W m p.1 p.2) (μ.prod μ) :=
    (integrable_const _).mono' (shiftedKernel_measurable W m) (shiftedKernel_bound W m)
  calc
    _ ≤ ∫ _ in B ×ˢ A, (1 - m) ∂μ.prod μ :=
      integral_mono_ae hi.integrableOn (integrable_const _)
        (Eventually.of_forall (fun p => shiftedKernel_le_one_sub hm p))
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, measureReal_prod_prod]
      ring
theorem indicator_head_eq_mass_smul (r : S.I) :
    indicatorVector (μ := μ) {x | S.ρ x = r.val} (S.hfibers r.val r.property).1 =
      μ.real {x | S.ρ x = r.val} • S.normalizedHead r := by
  have hn : μ.real {x | S.ρ x = r.val} ≠ 0 :=
    (ENNReal.toReal_pos (S.hfibers r.val r.property).2.1.ne' (measure_ne_top _ _)).ne'
  rw [normalizedHead, KernelOperator.normalizedSetL2, smul_smul, mul_inv_cancel₀ hn, one_smul]
  rfl
namespace ReverseRecovery
variable (R : S.ReverseRecovery)
def outsideMean : Lp ℝ 2 μ := indicatorVector R.outsidePlateauSource R.measurableSet_outsidePlateauSource
theorem original_partition_mean (r u : S.I) (hru : r ≠ u) (hp : R.plateau = {r, u}) :
    Lp.const 2 μ (1 : ℝ) =
      μ.real {x | S.ρ x = r.val} • S.normalizedHead r +
        μ.real {x | S.ρ x = u.val} • S.normalizedHead u + R.entireSourceMean + R.outsideMean := by
  let I := {x | S.ρ x = r.val}
  let J := {x | S.ρ x = u.val}
  let ir := indicatorVector (μ := μ) I (S.hfibers r.val r.property).1
  let iu := indicatorVector (μ := μ) J (S.hfibers u.val u.property).1
  have hfun : ∀ᵐ x ∂μ, (1 : ℝ) = I.indicator (fun _ => 1) x + J.indicator (fun _ => 1) x +
      (S.reverseCompulsorySource R.plateau).indicator (fun _ => 1) x +
        R.outsidePlateauSource.indicator (fun _ => 1) x := by
    filter_upwards [R.ae_plateau_not_high] with x hx
    by_cases hr : S.ρ x = r.val
    · have hI : x ∈ I := hr
      have hnJ : x ∉ J := fun h => hru (Subtype.ext (hr.symm.trans h))
      have hregion : x ∈ R.plateauRegion := by rw [R.plateauRegion_eq_pair r u hp]; exact Or.inl hr
      have hnC : x ∉ S.reverseCompulsorySource R.plateau := fun h => hx hregion h.1
      have hnO : x ∉ R.outsidePlateauSource := fun h => h (Or.inl hregion)
      simp only [indicator_of_mem hI, indicator_of_notMem hnJ,
        indicator_of_notMem hnC, indicator_of_notMem hnO, add_zero]
    · by_cases hu : S.ρ x = u.val
      · have hnI : x ∉ I := hr
        have hJ : x ∈ J := hu
        have hregion : x ∈ R.plateauRegion := by rw [R.plateauRegion_eq_pair r u hp]; exact Or.inr hu
        have hnC : x ∉ S.reverseCompulsorySource R.plateau := fun h => hx hregion h.1
        have hnO : x ∉ R.outsidePlateauSource := fun h => h (Or.inl hregion)
        simp only [indicator_of_notMem hnI, indicator_of_mem hJ,
          indicator_of_notMem hnC, indicator_of_notMem hnO, zero_add, add_zero]
      · have hnI : x ∉ I := hr
        have hnJ : x ∉ J := hu
        have hnregion : x ∉ R.plateauRegion := by
          rw [R.plateauRegion_eq_pair r u hp]
          exact fun h => h.elim hr hu
        by_cases hc : x ∈ S.reverseCompulsorySource R.plateau
        · have hnO : x ∉ R.outsidePlateauSource := fun h => h (Or.inr hc)
          simp only [indicator_of_notMem hnI, indicator_of_notMem hnJ,
            indicator_of_mem hc, indicator_of_notMem hnO, zero_add, add_zero]
        · have hO : x ∈ R.outsidePlateauSource := fun h => h.elim hnregion hc
          simp only [indicator_of_notMem hnI, indicator_of_notMem hnJ,
            indicator_of_notMem hc, indicator_of_mem hO, zero_add]
  have heq : Lp.const 2 μ (1 : ℝ) = ir + iu + R.entireSourceMean + R.outsideMean := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ), Lp.coeFn_add (ir + iu + R.entireSourceMean) R.outsideMean,
      Lp.coeFn_add (ir + iu) R.entireSourceMean, Lp.coeFn_add ir iu,
      indicator_coe I (S.hfibers r.val r.property).1, indicator_coe J (S.hfibers u.val u.property).1,
      R.entireSourceMean_coe, indicator_coe R.outsidePlateauSource R.measurableSet_outsidePlateauSource,
      hfun] with x ha hb hc hd he hf hg hh hi
    change R.outsideMean x = _ at hh
    rw [ha, hb, Pi.add_apply, hc, Pi.add_apply, hd, Pi.add_apply, he, hf, hg, hh]
    exact hi
  rw [heq]
  change indicatorVector I _ + indicatorVector J _ + _ + _ = _
  rw [S.indicator_head_eq_mass_smul r, S.indicator_head_eq_mass_smul u]
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem shared_pairing_linear_credit (r u : S.I) (hru : r ≠ u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u}) :
    μ.real (S.twoCenterShared r u) *
        (2 * (1 - m) * R.height - 1 + (2 * (c - m * d) + m)) ≤
      KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m)
        ((S.twoCenterShared r u).indicator (fun _ => 1))
        ((S.reverseCompulsorySource R.plateau).indicator (fun _ => 1)) := by
  let ν := 2 * (c - m * d)
  let z := R.sharedMean r u hp
  have hmeas := (R.measurableSet_twoCenter_patterns r u hp).2.2
  have hzero₁ : schurForm W m z (S.normalizedHead r) = 0 :=
    (schurForm_symm _ _).trans (S.schurForm_head_indicator_zero_of_missing r _ hmeas
      (fun _ hx => hx.1.2) hW)
  have hzero₂ : schurForm W m z (S.normalizedHead u) = 0 :=
    (schurForm_symm _ _).trans (S.schurForm_head_indicator_zero_of_missing u _ hmeas
      (fun _ hx => hx.2) hW)
  have he : schurForm W m z (Lp.const 2 μ (1 : ℝ)) = ν * μ.real (S.twoCenterShared r u) :=
    (schurForm_symm _ _).trans (schurForm_constant_indicator _ _ hW)
  rw [R.original_partition_mean r u hru hp] at he
  simp only [map_add, map_smul, smul_eq_mul, hzero₁, hzero₂, mul_zero, zero_add] at he
  have hm : m ≤ 1 := by linarith [(hW.strict_gap_structure hd hgap).multiplier_neg]
  have hupper : schurForm W m z R.outsideMean ≤
      (1 - m) * μ.real (S.twoCenterShared r u) * μ.real R.outsidePlateauSource :=
    schurForm_indicators_le_one_sub _ _ hmeas R.measurableSet_outsidePlateauSource hm
  rw [R.outsidePlateauSource_mass r u hru hp] at hupper
  rw [← R.shared_entire_pairing r u hp]
  change μ.real (S.twoCenterShared r u) * (2 * (1 - m) * R.height - 1 + (ν + m)) ≤
    schurForm W m z R.entireSourceMean
  nlinarith only [he, hupper]
theorem full_shared_linear_energy_credit (r u : S.I) (hru : r ≠ u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u}) (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m) :
    μ.real (S.twoCenterShared r u) *
        (2 * (1 - m) * R.height - 1 + (2 * (c - m * d) + m)) ≤
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) := by
  have hchain := R.twoCenter_shared_energy_chain r u hru hW hd hgap hp hintercept
  exact (R.shared_pairing_linear_credit r u hru hW hd hgap hp).trans (hchain.2.trans hchain.1)
theorem twoCenter_shared_mass_lt (r u : S.I) (hru : r ≠ u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u}) (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m)
    (hslope : (1 / 2 : ℝ) < -m) :
    μ.real (S.twoCenterShared r u) < (1 + m) / (4 * (-m)) ∧ (1 + m) / (4 * (-m)) < 1 / 4 := by
  have hcard : R.plateau.card = 2 := by rw [hp, Finset.card_pair hru]
  have hparameters := R.two_center_parameters hW hd hgap hcard hintercept
  have hE := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have hplateau : ∀ v ∈ R.plateau, S.reverseClassMass R.flow v = R.height :=
    fun v hv => (R.classMass_eq_iff hW v).mpr hv
  have hbudget := R.isFullReverseFlow.plateau_budget hW hd hgap R.plateau R.height
    (R.classMass_le hW) hplateau
  rw [hcard] at hbudget
  norm_num only [Nat.cast_ofNat] at hbudget
  have hpaid : (2 * (c - m * d) + m) +
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) ≤
        2 * (1 - (-m)) * R.height ^ 2 := by
    nlinarith only [hbudget.1, hbudget.2]
  have hlinear : μ.real (S.twoCenterShared r u) *
      (2 * (1 + (-m)) * R.height - 1 + (2 * (c - m * d) + m)) ≤
        KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) := by
    simpa only [sub_eq_add_neg] using R.full_shared_linear_energy_credit r u hru hW hd hgap hp hintercept
  have hbound := TwoCenterSharedMassBound.shared_mass_lt (-m) (2 * (c - m * d) + m)
    R.height (μ.real (S.twoCenterShared r u))
    (KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow))
    ⟨hslope, hparameters.2.1⟩ R.height_pos.le hparameters.2.2.2 measureReal_nonneg
    (by simpa only [sub_neg_eq_add] using hintercept) hE hlinear hpaid
  refine ⟨by simpa only [sub_neg_eq_add] using hbound, ?_⟩
  apply (div_lt_iff₀ (by positivity : 0 < 4 * (-m))).mpr
  linarith only [hslope]
end ReverseRecovery
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSmoothWOneCenterGeometry
section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Erdos1017.Benchmark
private theorem mixedValue_sigmaZero_gt_ninth : (1 / 9 : ℝ) < mixedValue sigmaZero := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have hn := Real.sqrt_nonneg (21 : ℝ)
  rw [mixedValue_sigmaZero, sqrt_two_epsilonStar,
    splitValue_index_two (by nlinarith : (1 / 3 : ℝ) ≤ (9 - Real.sqrt 21) / 10)
      (by nlinarith : (9 - Real.sqrt 21) / 10 < (1 / 2 : ℝ))]
  have hroot : (41 / 9 : ℝ) < Real.sqrt 21 := by nlinarith
  nlinarith
private theorem benchmark_gt_ninth_of_smoothW {d : ℝ}
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (he : 1 / 2 - d ∈ Ioo epsilonStar epsilonD)
    (hactive : twoHeadCurve (1 / 2 - d) < mixedCurve (1 / 2 - d)) :
    (1 / 9 : ℝ) < benchmark d := by
  have hi := mixedInverse_spec ⟨he.1.le, he.2.le⟩
  have hzero : sigmaZero ∈ Icc sigmaD sigmaZero := ⟨hi.1.1.trans hi.1.2, le_rfl⟩
  have hmin := mixedValue_strictAntiOn.antitoneOn hi.1 hzero hi.1.2
  have hvalue : benchmark d = mixedValue (mixedInverse (1 / 2 - d)) := by
    simp only [Erdos1017.benchmark, not_le.mpr hd.1, ite_false, hd.2, ite_true,
      max_eq_left hactive.le]
    simp only [mixedCurve, not_le.mpr he.1, ite_false, he.2.le, ite_true]
  rw [hvalue]
  exact mixedValue_sigmaZero_gt_ninth.trans_le hmin
end Erdos1017.Benchmark
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
private theorem singleton_objective_le_height_sq
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r : S.I) (hr : R.plateau = {r}) :
    c ≤ R.height ^ 2 := by
  let C := S.reverseCompulsorySource {r}
  have hA : 0 ≤ ∫ p in C ×ˢ C, adjacencyKernel W p.1 p.2 ∂μ.prod μ := by
    apply integral_nonneg_of_ae
    exact ae_restrict_of_ae (Filter.Eventually.of_forall (fun p => (adjacency_moment_mem W p).1))
  have hM : 0 ≤ ∫ p in C ×ˢ C, shiftedKernel W m p.1 p.2 ∂μ.prod μ := by
    apply integral_nonneg_of_ae
    exact ae_restrict_of_ae (hW.moment_mem.mono (fun _ hp => hp.1))
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hcredit := R.singleton_source_credit hW hd hgap r hr
  rw [← R.singleton_height_eq_mass_add_source r hr] at hcredit
  nlinarith [mul_nonneg (show 0 ≤ -m by linarith) hA]
private theorem singleton_height_gt_third
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (r : S.I) (hr : R.plateau = {r}) : 1 / 3 < R.height := by
  have hc : 1 / 9 < c :=
    (Benchmark.benchmark_gt_ninth_of_smoothW hd he hactive).trans hgap
  have hle := R.singleton_objective_le_height_sq hW hd hgap r hr
  have hnonneg : 0 ≤ R.height := by
    rw [R.singleton_height_eq_mass_add_source r hr]
    exact add_nonneg (measureReal_nonneg) (measureReal_nonneg)
  nlinarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem singleton_peak_ne_head
    (hW : FullStationaryClass d c W m) (r : S.I) (hr : R.plateau = {r})
    (hsource : 0 < μ (S.reverseCompulsorySource R.plateau))
    (k : S.I) (hpeak : S.IsCommonForwardPeak d c k) : k ≠ r := by
  intro heq
  subst k
  have hmass := R.common_peak_head_mass r (by rw [hr]; simp) hW hpeak
  have hheight := R.singleton_height_eq_mass_add_source r hr
  rw [← hmass] at hheight
  have hs : 0 < μ.real (S.reverseCompulsorySource {r}) := by
    rw [hr] at hsource
    exact ENNReal.toReal_pos hsource.ne' (measure_ne_top μ _)
  linarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem singleton_whole_row_le (r : S.I) (hm : m ≤ 1) :
    ∀ᵐ x ∂μ, r.val x ≤ 1 - m := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  have hpair : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir → r.val p.2 ≤ 1 - m := by
    filter_upwards [S.ae_kernel_eq_fiber_row r.val r.property] with p hp hIr
    exact (hp hIr) ▸ shiftedKernel_le_one_sub hm p
  obtain ⟨x, hx, hsection⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair))
  exact hsection.mono (fun _ hy => hy hx)
private theorem singleton_stationary_row_le_neighborhood
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r : S.I) :
    2 * (c - m * d) ≤ (1 - m) * μ.real (S.rootNeighborhood r) := by
  let N := S.rootNeighborhood r
  have hN := S.measurableSet_rootNeighborhood r
  have hf : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
  have hoff : (r.val : Ω → ℝ) =ᵐ[μ.restrict Nᶜ] fun _ => 0 := by
    filter_upwards [ae_restrict_mem hN.compl, ae_restrict_of_ae (S.ae_rootNeighborhood_iff r),
      ae_restrict_of_ae (S.ae_whole_row_nonneg r hW)] with x hx hiff hnonneg
    exact le_antisymm (le_of_not_gt (fun h => hx (hiff.mpr h))) hnonneg
  have hoffint : (∫ x in Nᶜ, (r.val : Ω → ℝ) x ∂μ) = 0 := integral_eq_zero_of_ae hoff
  have hNint : (∫ x in N, (r.val : Ω → ℝ) x ∂μ) = 2 * (c - m * d) := by
    have hpart := integral_add_compl hN hf
    rw [hoffint, add_zero, S.row_integral_of_stationary r hW] at hpart
    exact hpart
  have hm : m ≤ 1 := le_of_lt (lt_trans
    (hW.strict_gap_structure hd hgap).multiplier_neg (by norm_num))
  have hbound : (∫ x in N, (r.val : Ω → ℝ) x ∂μ) ≤
      (∫ x in N, (1 - m : ℝ) ∂μ) :=
    integral_mono_ae hf.integrableOn (integrable_const (1 - m)).integrableOn
      (ae_restrict_of_ae (singleton_whole_row_le (S := S) r hm))
  rw [hNint, setIntegral_const, smul_eq_mul] at hbound
  simpa only [N, mul_comm] using hbound
private theorem singleton_neighborhood_mass_gt_third
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) (r : S.I) :
    1 / 3 < μ.real (S.rootNeighborhood r) := by
  obtain ⟨_, _, hell, _, hgamma, _⟩ :=
    hW.smoothW_contact_parameters hd hgap he hactive hglobal
  have hrow := singleton_stationary_row_le_neighborhood (S := S) hW hd hgap r
  have hn : 0 ≤ μ.real (S.rootNeighborhood r) := measureReal_nonneg
  by_contra h
  have hnle : μ.real (S.rootNeighborhood r) ≤ 1 / 3 := le_of_not_gt h
  have hprod := mul_nonneg (show 0 ≤ 1 - m by linarith [hell.2])
    (show 0 ≤ 1 / 3 - μ.real (S.rootNeighborhood r) by linarith)
  nlinarith [hell.1]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem singleton_mass_partition
    (r : S.I) (hr : R.plateau = {r}) :
    μ.real (({x | S.ρ x = r.val} ∪ S.reverseCompulsorySource {r}) ∪
      S.rootNeighborhood r) = R.height + μ.real (S.rootNeighborhood r) := by
  let I : Set Ω := {x | S.ρ x = r.val}
  let C : Set Ω := S.reverseCompulsorySource {r}
  let N := S.rootNeighborhood r
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hC : MeasurableSet C := R.singleton_measurableSet_source r hr
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood r
  have hIC : Disjoint I C := S.disjoint_singleton_fiber_source r
  have hIN : Disjoint I N := S.rootNeighborhood_disjoint r
  have hCN : Disjoint C N := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (not_le_of_gt hy.2) (S.mem_singleton_compulsorySource_missing r hx).2
  have hUC : Disjoint (I ∪ C) N := disjoint_union_left.mpr ⟨hIN, hCN⟩
  rw [measureReal_union hUC hN, measureReal_union hIC hC,
    R.singleton_height_eq_mass_add_source r hr]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem singleton_height_add_neighborhood_le_one
    (r : S.I) (hr : R.plateau = {r}) :
    R.height + μ.real (S.rootNeighborhood r) ≤ 1 := by
  rw [← R.singleton_mass_partition r hr]
  exact measureReal_le_one
private theorem singleton_outside_mass_lt_third
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) (r : S.I) (hr : R.plateau = {r}) :
    μ.real ((({x | S.ρ x = r.val} ∪ S.reverseCompulsorySource {r}) ∪
      S.rootNeighborhood r)ᶜ) < 1 / 3 := by
  have hm := R.singleton_mass_partition r hr
  have ht := R.singleton_height_gt_third hW hd hgap he hactive r hr
  have hn := singleton_neighborhood_mass_gt_third (S := S) hW hd hgap he hactive hglobal r
  rw [measureReal_compl ((S.hfibers r.val r.property).1.union
    (R.singleton_measurableSet_source r hr) |>.union (S.measurableSet_rootNeighborhood r)),
    probReal_univ, hm]
  linarith
private theorem singleton_peak_source_or_neighborhood
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (r k : S.I) (hr : R.plateau = {r}) (hkr : k ≠ r)
    (hA : 1 / 3 < μ.real {x | S.ρ x = k.val}) :
    (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
      x ∈ S.reverseCompulsorySource {r}) ∨
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.rootNeighborhood r) := by
  by_cases hC : S.fiberCompulsoryPredicate k {r}
  · left
    exact (S.ae_compulsorySource_iff_fiberPredicate k {r} hW).mono
      (fun _ hx => hx.mpr hC)
  have hnotC : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
      x ∉ S.reverseCompulsorySource {r} :=
    (S.ae_compulsorySource_iff_fiberPredicate k {r} hW).mono
      (fun _ hx h => hC (hx.mp h))
  rcases S.ae_fiber_missing_or_not k r hW with hmissing | hjoined
  · have hK : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
        x ∈ ((({y | S.ρ y = r.val} ∪ S.reverseCompulsorySource {r}) ∪
          S.rootNeighborhood r)ᶜ) := by
      filter_upwards [hmissing, hnotC, ae_restrict_mem (S.hfibers k.val k.property).1]
        with x hm hc hk
      have hxr : S.ρ x ≠ r.val := fun heq => hkr (Subtype.ext (hk.symm.trans heq))
      have hnotN : x ∉ S.rootNeighborhood r := fun hN => not_le_of_gt hN.2 hm.2
      exact fun h => h.elim (fun h => h.elim (fun h => hxr h) hc) hnotN
    have hle : μ.real {x | S.ρ x = k.val} ≤
        μ.real ((({y | S.ρ y = r.val} ∪ S.reverseCompulsorySource {r}) ∪
          S.rootNeighborhood r)ᶜ) :=
      ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono_ae ((ae_restrict_iff' (S.hfibers k.val k.property).1).mp hK))
    have hsmall := R.singleton_outside_mass_lt_third hW hd hgap he hactive hglobal r hr
    exact False.elim (not_le_of_gt hA (hle.trans_lt hsmall).le)
  · right
    filter_upwards [hjoined, ae_restrict_mem (S.hfibers k.val k.property).1] with x hx hk
    have hxr : S.ρ x ≠ r.val := fun heq => hkr (Subtype.ext (hk.symm.trans heq))
    exact ⟨hxr, lt_of_not_ge (fun h => hx ⟨hxr, h⟩)⟩
private theorem singleton_joined_unsaturated_mass
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (k r : S.I) (hkr : k ≠ r)
    (hjoined : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.rootNeighborhood r)
    (hnot : ¬S.IsSaturatedAtomPair k r) :
    2 * μ.real {x | S.ρ x = k.val} ≤ μ.real (S.rootNeighborhood r) := by
  let I : Set Ω := {x | S.ρ x = k.val}
  let P : Set Ω := {x | S.ρ x = r.val}
  let N := S.rootNeighborhood r
  let Z := N \ I
  have hI : MeasurableSet I := (S.hfibers k.val k.property).1
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood r
  have hZ : MeasurableSet Z := hN.diff hI
  have hblock : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = r.val →
      adjacencyKernel W p.1 p.2 = if true = true then 1 else 0 := by
    have hjoined' := (ae_restrict_iff' hI).mp hjoined
    filter_upwards [(Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
      (S.ae_original_root_adjacency r hW hd hgap),
      Measure.quasiMeasurePreserving_fst.ae hjoined', adjacencyKernel_symm W]
      with p hr hj hs hk _
    have h := hr (show S.ρ p.2 = r.val from ‹S.ρ p.2 = r.val›)
    change adjacencyKernel W p.2 p.1 = if p.1 ∈ N then 1 else 0 at h
    rw [ite_eq_left (hj hk)] at h
    exact hs.trans h
  have hmem : ∀ᵐ x ∂μ.restrict P, x ∈ S.rootNeighborhood k := by
    have h := S.ae_rootNeighborhood_on_constant_block k r hW hd hgap true hblock
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem (S.hfibers r.val r.property).1]
      with x hx hρ
    exact (hx hρ).mpr rfl
  have hslack := S.ae_rootChargeRow_lt_one_of_not_saturated k r hkr hW hd hgap hnot
  have hcover : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ S.rootNeighborhood k →
      p.2 ∉ Z → adjacencyKernel W p.1 p.2 = 0 := by
    filter_upwards [S.ae_original_root_adjacency r hW hd hgap] with p hp hP hNk hnotZ
    by_cases hAdj : adjacencyKernel W p.1 p.2 = 0
    · exact hAdj
    have hNr : p.2 ∈ N := by
      have he := hp hP
      by_cases hz : p.2 ∈ N
      · exact hz
      · change adjacencyKernel W p.1 p.2 = if p.2 ∈ N then 1 else 0 at he
        rw [ite_eq_right hz] at he
        exact False.elim (hAdj he)
    have hI' : p.2 ∈ I := by
      by_contra h
      exact hnotZ ⟨hNr, h⟩
    exact False.elim (hNk.1 hI')
  have hcap := S.root_mass_le_cover_of_unsaturated_head k hW hd hgap
    P Z (S.hfibers r.val r.property).1 (S.hfibers r.val r.property).2.1 hZ
    hmem hslack hcover
  have hsub := (ae_restrict_iff' hI).mp hjoined
  have hinter : μ.real (N ∩ I) = μ.real I := by
    apply measureReal_congr
    filter_upwards [hsub] with x hx
    exact ⟨And.right, fun hi => ⟨hx hi, hi⟩⟩
  have hsplit := measureReal_sdiff_add_inter (μ := μ) (s := N) hI
  rw [hinter] at hsplit
  change μ.real Z + μ.real I = μ.real N at hsplit
  linarith
private theorem singleton_source_fiber_private_row (k p : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {p})
    (hsource : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
      x ∈ S.reverseCompulsorySource {p}) :
    ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = k.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = k.val ∨ S.ρ z.2 = p.val then 0 else 1 := by
  have hsrc := (ae_restrict_iff' (S.hfibers k.val k.property).1).mp hsource
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsrc,
    singleton_zero_II (S := S) k,
    hswap.ae (singleton_zero_IC (S := S) p hW hd hgap),
    adjacencyKernel_symm W, hW.moment_mem, hW.complementary, S.hcoverage, S.hrelation,
    hswap.ae (R.ae_reverse_pair_to_singleton_source p hW hp),
    actualZeroRelation_symm W m S.ρ] with z hC hself hhead hsym hm hc hcover hrel hraw hZsym hk
  have hxC := hC hk
  by_cases hy : S.ρ z.2 = k.val ∨ S.ρ z.2 = p.val
  · rw [ite_eq_left hy]
    rcases hy with hy | hy
    · exact hself hk hy
    · exact hsym.trans (hhead hy hxC)
  · rw [ite_eq_right hy]
    have hpos : 0 < shiftedKernel W m z.1 z.2 := by
      apply lt_of_le_of_ne hm.1
      intro he
      rcases hcover he.symm with ⟨q, _, hxq, hyq⟩ | hZ
      · exact hy (Or.inl (hyq.trans (hxq.symm.trans hk)))
      · rcases hrel hZ with h | h
        · have hR : (z.2, z.1) ∈ S.reverseAssignmentRelation := ⟨hZsym.mp hZ, h.2.2⟩
          exact hy (Or.inr (hraw hxC hR))
        · exact disjoint_left.mp S.hpartition.2.2.2.2.1 hxC.1 h.2.1
    have hz := (mul_eq_zero.mp hc).resolve_right (ne_of_gt hpos)
    change 1 - adjacencyKernel W z.1 z.2 = 0 at hz
    linarith only [hz]
theorem exists_smoothW_one_center_peak_geometry
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hcard : R.plateau.card = 1)
    (hsource : 0 < μ (S.reverseCompulsorySource R.plateau))
    (k : S.I) (hpeak : S.IsCommonForwardPeak d c k) :
    ∃ p : S.I, R.plateau = {p} ∧ k ≠ p ∧
      ((∀ᵐ z ∂μ.prod μ, S.ρ z.1 = k.val →
          adjacencyKernel W z.1 z.2 =
            if S.ρ z.2 = k.val ∨ S.ρ z.2 = p.val then 0 else 1) ∨
        (S.IsSaturatedAtomPair k p ∧
          ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = k.val →
            adjacencyKernel W z.1 z.2 = if S.ρ z.2 = k.val then 0 else 1)) := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨hΔ, i, hA, _, _, hi, _, _⟩ :=
    S.exists_sharp_smoothW_peak hW hd hgap he hactive hglobal
  have heq : i = k := (hi S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  subst i
  change 357 / 1000 < μ.real {x | S.ρ x = k.val} at hA
  have hkr := R.singleton_peak_ne_head hW p hp hsource k hpeak
  have hloc := R.singleton_peak_source_or_neighborhood hW hd hgap he hactive hglobal
    p k hp hkr (by linarith : 1 / 3 < μ.real {x | S.ρ x = k.val})
  refine ⟨p, hp, hkr, ?_⟩
  rcases hloc with hsrc | hjoin
  · exact Or.inl (R.singleton_source_fiber_private_row k p hW hd hgap hp hsrc)
  · right
    have hpair : S.IsSaturatedAtomPair k p := by
      by_contra hnot
      have hmass := singleton_joined_unsaturated_mass (S := S) hW hd hgap k p hkr hjoin hnot
      have ht := R.singleton_height_gt_third hW hd hgap he hactive p hp
      have hpartition := R.singleton_height_add_neighborhood_le_one p hp
      linarith
    obtain ⟨hΔ', j, _, hside, hj, _, _, _⟩ :=
      S.exists_original_atomic_square_reserve hW hd hgap
    have heq' : j = k := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
      (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ'
    subst j
    have hell := (hW.smoothW_contact_parameters hd hgap he hactive hglobal).2.2.1.2
    have hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.N := by
      rcases hside with hH | hN
      · have hz := hpair.high_head_null hW hd hgap (hell.trans (by norm_num))
        have hraw := (ae_restrict_iff' (S.hfibers k.val k.property).1).mp hH
        have heq : μ ({x | S.ρ x = k.val} ∩ S.H) = μ {x | S.ρ x = k.val} := by
          apply measure_congr
          filter_upwards [hraw] with x hx
          exact ⟨fun h => h.1, fun h => ⟨h, hx h⟩⟩
        rw [heq] at hz
        exact False.elim ((S.hfibers k.val k.property).2.1.ne' hz)
      · exact hN
    exact ⟨hpair, S.neutral_atom_adjacency k hW hd hgap hN⟩
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- FreshIndependentStar
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.FreshIndependentStar
variable {Ω : Type*}
def adjacency (A : Ω → Ω → Bool) (D : Set Ω) (z w : Ω × Bool) : Bool :=
  if z.2 then (if w.2 then false else decide (w.1 ∈ D))
  else if w.2 then decide (z.1 ∈ D) else A z.1 w.1
def charge (Y : Ω → Ω → ℝ) (D : Set Ω) : Ω × Bool → Ω × Bool → ℝ :=
  IndependentAtomCopy.extension (Function.uncurry Y) (D.indicator (fun _ => (1 : ℝ)))
theorem adjacency_symm (A : Ω → Ω → Bool) (D : Set Ω)
    (hA : ∀ x y, A x y = A y x) (z w : Ω × Bool) :
    adjacency A D z w = adjacency A D w z := by
  cases hz : z.2 <;> cases hw : w.2 <;> simp [adjacency, hz, hw, hA]
theorem charge_symm (Y : Ω → Ω → ℝ) (D : Set Ω)
    (hY : ∀ x y, Y x y = Y y x) (z w : Ω × Bool) :
    charge Y D z w = charge Y D w z := by
  cases hz : z.2 <;> cases hw : w.2 <;>
    simp [charge, IndependentAtomCopy.extension, hz, hw, hY]
theorem charge_bound (Y : Ω → Ω → ℝ) (D : Set Ω) (B : ℝ)
    (hB : 1 ≤ B) (hY : ∀ x y, ‖Y x y‖ ≤ B) (z w : Ω × Bool) :
    ‖charge Y D z w‖ ≤ B := by
  cases hz : z.2 <;> cases hw : w.2 <;>
    simp [charge, IndependentAtomCopy.extension, hz, hw]
  all_goals by_cases h : z.1 ∈ D <;> by_cases h' : w.1 ∈ D <;>
    simp [Set.indicator, h, h'] at * <;> first | exact hY _ _ | linarith
theorem charge_zero_of_nonedge (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (D : Set Ω) (hzero : ∀ x y, A x y = false → Y x y = 0)
    (z w : Ω × Bool) (h : adjacency A D z w = false) :
    charge Y D z w = 0 := by
  cases hz : z.2 <;> cases hw : w.2 <;>
    simp [adjacency, charge, IndependentAtomCopy.extension, hz, hw] at h ⊢
  · exact hzero _ _ h
  all_goals by_cases hzD : z.1 ∈ D <;> by_cases hwD : w.1 ∈ D <;>
    simp [hzD, hwD] at h ⊢
theorem tuple_test {n : ℕ} (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (D : Set Ω) (v : Fin n → Ω × Bool)
    (hold : FiniteArity.TupleClique A (fun i => (v i).1) →
      FiniteArity.tupleCharge Y (fun i => (v i).1) ≤ 1)
    (hind : ∀ i j : Fin n, i ≠ j →
      (v i).1 ∈ D → (v j).1 ∈ D → A (v i).1 (v j).1 = false)
    (hv : FiniteArity.TupleClique (adjacency A D) v) :
    FiniteArity.tupleCharge (charge Y D) v ≤ 1 := by
  by_cases hfresh : ∃ r : Fin n, (v r).2 = true
  · obtain ⟨r, hr⟩ := hfresh
    have hother : ∀ i : Fin n, i ≠ r → (v i).2 = false := by
      intro i hir
      cases hi : (v i).2
      · rfl
      · have h := hv i r hir
        simp [adjacency, hi, hr] at h
    have hn : n ≤ 2 := by
      by_contra hnot
      have hthree : 2 < n := by omega
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
      obtain ⟨s, hs⟩ := exists_ne r
      obtain ⟨t, htr, hts⟩ := Fin.exists_ne_and_ne_of_two_lt r s hthree
      have hsD : (v s).1 ∈ D := by
        have h := hv r s hs.symm
        simpa [adjacency, hr, hother s hs] using h
      have htD : (v t).1 ∈ D := by
        have h := hv r t htr.symm
        simpa [adjacency, hr, hother t htr] using h
      have hst := hv s t hts.symm
      have hA : A (v s).1 (v t).1 = true := by
        simpa [adjacency, hother s hs, hother t htr] using hst
      exact Bool.false_ne_true ((hind s t hts.symm hsD htD).symm.trans hA)
    interval_cases n
    · rw [FiniteArity.tupleCharge_small (by omega : 0 ≤ 1)]
      norm_num
    · rw [FiniteArity.tupleCharge_small (by omega : 1 ≤ 1)]
      norm_num
    · have hr0 : r = 0 ∨ r = 1 := by fin_cases r <;> simp
      rcases hr0 with rfl | rfl
      · have hD : (v 1).1 ∈ D := by
          have h := hv 0 1 (by decide)
          simpa [adjacency, hr, hother 1 (by decide)] using h
        simp [FiniteArity.tupleCharge, FiniteArity.pairCharge,
          FiniteArity.crossSum, Fin.sum_univ_two, charge,
          IndependentAtomCopy.extension, hr, hother 1 (by decide),
          Set.indicator_of_mem hD]
      · have hD : (v 0).1 ∈ D := by
          have h := hv 1 0 (by decide)
          simpa [adjacency, hr, hother 0 (by decide)] using h
        simp [FiniteArity.tupleCharge, FiniteArity.pairCharge,
          FiniteArity.crossSum, Fin.sum_univ_two, charge,
          IndependentAtomCopy.extension, hr, hother 0 (by decide),
          Set.indicator_of_mem hD]
  · have hmark : ∀ i : Fin n, (v i).2 = false := by
      intro i
      cases hi : (v i).2
      · rfl
      · exact (hfresh ⟨i, hi⟩).elim
    have hclique : FiniteArity.TupleClique A (fun i => (v i).1) := by
      intro i j hij
      simpa [adjacency, hmark i, hmark j] using hv i j hij
    have heq : FiniteArity.tupleCharge (charge Y D) v =
        FiniteArity.tupleCharge Y (fun i => (v i).1) := by
      unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
      simp [charge, IndependentAtomCopy.extension, hmark]
    rw [heq]
    exact hold hclique
variable [MeasurableSpace Ω]
theorem measurable_adjacency (A : Ω → Ω → Bool) (D : Set Ω)
    (hA : Measurable (Function.uncurry A)) (hD : MeasurableSet D) :
    Measurable (Function.uncurry (adjacency A D)) := by
  have hfst : Measurable (fun p : (Ω × Bool) × (Ω × Bool) => p.1.1) :=
    measurable_fst.comp measurable_fst
  have hsnd : Measurable (fun p : (Ω × Bool) × (Ω × Bool) => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hm1 : Measurable (fun p : (Ω × Bool) × (Ω × Bool) => p.1.2) :=
    measurable_snd.comp measurable_fst
  have hm2 : Measurable (fun p : (Ω × Bool) × (Ω × Bool) => p.2.2) :=
    measurable_snd.comp measurable_snd
  have hD1 : Measurable (fun p : (Ω × Bool) × (Ω × Bool) => decide (p.1.1 ∈ D)) := by
    have he : (fun p : (Ω × Bool) × (Ω × Bool) => decide (p.1.1 ∈ D)) =
        fun p => if p.1.1 ∈ D then true else false := by
      funext p
      by_cases hp : p.1.1 ∈ D <;> simp [hp]
    rw [he]
    exact Measurable.ite (hD.preimage hfst) measurable_const measurable_const
  have hD2 : Measurable (fun p : (Ω × Bool) × (Ω × Bool) => decide (p.2.1 ∈ D)) := by
    have he : (fun p : (Ω × Bool) × (Ω × Bool) => decide (p.2.1 ∈ D)) =
        fun p => if p.2.1 ∈ D then true else false := by
      funext p
      by_cases hp : p.2.1 ∈ D <;> simp [hp]
    rw [he]
    exact Measurable.ite (hD.preimage hsnd) measurable_const measurable_const
  change Measurable (fun p : (Ω × Bool) × (Ω × Bool) =>
    if p.1.2 then (if p.2.2 then false else decide (p.2.1 ∈ D))
    else if p.2.2 then decide (p.1.1 ∈ D) else A p.1.1 p.2.1)
  exact Measurable.ite (measurableSet_eq_fun hm1 measurable_const)
    (Measurable.ite (measurableSet_eq_fun hm2 measurable_const) measurable_const hD2)
    (Measurable.ite (measurableSet_eq_fun hm2 measurable_const) hD1
      (hA.comp (hfst.prodMk hsnd)))
theorem measurable_charge (Y : Ω → Ω → ℝ) (D : Set Ω)
    (hY : Measurable (Function.uncurry Y)) (hD : MeasurableSet D) :
    Measurable (Function.uncurry (charge Y D)) := by
  have hf : Measurable (D.indicator (fun _ : Ω => (1 : ℝ))) :=
    measurable_const.indicator hD
  have hl : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.1.2 = true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const
  have hr : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.2.2 = true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const
  change Measurable (fun p : (Ω × Bool) × (Ω × Bool) =>
    if p.1.2 = true then (if p.2.2 = true then 0 else D.indicator (fun _ => 1) p.2.1)
    else if p.2.2 = true then D.indicator (fun _ => 1) p.1.1 else Y p.1.1 p.2.1)
  exact Measurable.ite hl
    (Measurable.ite hr measurable_const (hf.comp (measurable_fst.comp measurable_snd)))
    (Measurable.ite hr (hf.comp (measurable_fst.comp measurable_fst))
      (hY.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))))
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem feasibleOrder_ac (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (D : Set Ω)
    (hind : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → A p.1 p.2 = false)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hac : ν ≪ μ)
    (t : unitInterval) (n : ℕ) :
    FiniteArity.FeasibleOrder (CappedModel.universalMeasure ν t)
      (adjacency A D) (charge Y D) n := by
  have h_old : FiniteArity.FeasibleOrder ν A Y n :=
    (DecoratedKernel.pi_absolutelyContinuous hac n).ae_le (hfull n)
  have h_ind : ∀ᵐ p ∂ν.prod ν, p.1 ∈ D → p.2 ∈ D → A p.1 p.2 = false :=
    (hac.prod hac).ae_le hind
  have h_pairs := FiniteArity.ae_all_pairs ν n
    (fun p => p.1 ∈ D → p.2 ∈ D → A p.1 p.2 = false) h_ind
  have hmp := measurePreserving_pi (fun _ : Fin n => CappedModel.universalMeasure ν t)
    (fun _ => ν) (fun _ => CappedModel.universal_fst_measurePreserving (μ := ν) t)
  filter_upwards [hmp.quasiMeasurePreserving.ae h_old,
    hmp.quasiMeasurePreserving.ae h_pairs] with v hv hp
  exact tuple_test A Y D v hv hp
theorem objective_le_densityLimit_ac
    (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (hYsym : ∀ x y, Y x y = Y y x)
    (D : Set Ω) (hD : MeasurableSet D)
    (B : ℝ) (hB : 1 ≤ B) (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (hzero : ∀ x y, A x y = false → Y x y = 0)
    (hind : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → A p.1 p.2 = false)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hac : ν ≪ μ) (t : unitInterval) :
    FiniteCappedSamplingCost.physicalObjective (CappedModel.universalMeasure ν t)
        (charge Y D) ≤
      FractionalGraph.densityLimit
        (FiniteCappedSamplingCost.physicalDensity (CappedModel.universalMeasure ν t)
          (adjacency A D)) := by
  exact FiniteCappedSamplingCost.physicalObjective_le_densityLimit_of_bounded_full_scalar_tests
    (adjacency A D) (adjacency_symm A D hsym) (measurable_adjacency A D hA hD)
    (charge Y D) (measurable_charge Y D hY hD) B
    (fun p => charge_bound Y D B hB hbound p.1 p.2)
    (Eventually.of_forall (fun p => charge_symm Y D hYsym p.1 p.2))
    (Eventually.of_forall (fun p => charge_zero_of_nonedge A Y D hzero p.1 p.2))
    (fun n => feasibleOrder_ac A Y D hind hfull ν hac t n)
end Erdos1017.FreshIndependentStar
end
end
-- FreshIndependentStarValues
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Erdos1017.FreshIndependentStar
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [MeasurableSpace Ω] in
private theorem adjacency_real_eq_extension (A : Ω → Ω → Bool) (D : Set Ω)
    (z w : Ω × Bool) :
    (if adjacency A D z w = true then (1 : ℝ) else 0) =
      IndependentAtomCopy.extension
        (fun p : Ω × Ω => if A p.1 p.2 = true then (1 : ℝ) else 0)
        (D.indicator (fun _ => (1 : ℝ))) z w := by
  cases hz : z.2 <;> cases hw : w.2 <;>
    by_cases hzD : z.1 ∈ D <;> by_cases hwD : w.1 ∈ D <;>
      simp [adjacency, IndependentAtomCopy.extension, hz, hw, hzD, hwD, Set.indicator]
theorem density_marked (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (D : Set Ω) (hD : MeasurableSet D)
    (t : unitInterval) :
    FiniteCappedSamplingCost.physicalDensity (CappedModel.universalMeasure μ t)
        (adjacency A D) =
      (1 - (t : ℝ)) ^ 2 * FiniteCappedSamplingCost.physicalDensity μ A +
        (t : ℝ) * (1 - (t : ℝ)) *
          ∫ z, D.indicator (fun _ => (1 : ℝ)) z ∂μ := by
  unfold FiniteCappedSamplingCost.physicalDensity
  simp_rw [adjacency_real_eq_extension]
  have hK : StronglyMeasurable
      (fun p : Ω × Ω => if A p.1 p.2 = true then (1 : ℝ) else 0) :=
    (Measurable.ite (measurableSet_eq_fun hA measurable_const)
      measurable_const measurable_const).stronglyMeasurable
  have hf : StronglyMeasurable (D.indicator (fun _ => (1 : ℝ))) :=
    (measurable_const.indicator hD).stronglyMeasurable
  rw [IndependentAtomCopy.integral_extension (μ := μ) t _ _ hK hf 1 1
    (fun p => by split_ifs <;> norm_num) (fun z => by
      by_cases hz : z ∈ D <;> simp [Set.indicator, hz])]
  ring
theorem objective_marked (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (D : Set Ω) (hD : MeasurableSet D)
    (B : ℝ) (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (t : unitInterval) :
    FiniteCappedSamplingCost.physicalObjective (CappedModel.universalMeasure μ t)
        (charge Y D) =
      (1 - (t : ℝ)) ^ 2 * FiniteCappedSamplingCost.physicalObjective μ Y +
        (t : ℝ) * (1 - (t : ℝ)) *
          ∫ z, D.indicator (fun _ => (1 : ℝ)) z ∂μ := by
  unfold FiniteCappedSamplingCost.physicalObjective
  change (∫ p, IndependentAtomCopy.extension (Function.uncurry Y)
    (D.indicator (fun _ => (1 : ℝ))) p.1 p.2
    ∂(CappedModel.universalMeasure μ t).prod (CappedModel.universalMeasure μ t)) / 2 = _
  have hf : StronglyMeasurable (D.indicator (fun _ => (1 : ℝ))) :=
    (measurable_const.indicator hD).stronglyMeasurable
  rw [IndependentAtomCopy.integral_extension t _ _ hY.stronglyMeasurable hf B 1
    (fun p => hbound p.1 p.2) (fun z => by
      by_cases hz : z ∈ D <;> simp [Set.indicator, hz])]
  dsimp only [Function.uncurry]
  ring
theorem density_marked_mass (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (D : Set Ω) (hD : MeasurableSet D)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    FiniteCappedSamplingCost.physicalDensity
        (CappedModel.universalMeasure μ (CappedModel.universalFraction τ hτ))
        (adjacency A D) =
      (FiniteCappedSamplingCost.physicalDensity μ A +
        τ * ∫ z, D.indicator (fun _ => (1 : ℝ)) z ∂μ) / (1 + τ) ^ 2 := by
  rw [density_marked A hA D hD]
  simp only [CappedModel.universalFraction]
  field_simp [show 1 + τ ≠ 0 by linarith]
  ring
theorem objective_marked_mass (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (D : Set Ω) (hD : MeasurableSet D)
    (B : ℝ) (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    FiniteCappedSamplingCost.physicalObjective
        (CappedModel.universalMeasure μ (CappedModel.universalFraction τ hτ))
        (charge Y D) =
      (FiniteCappedSamplingCost.physicalObjective μ Y +
        τ * ∫ z, D.indicator (fun _ => (1 : ℝ)) z ∂μ) / (1 + τ) ^ 2 := by
  rw [objective_marked Y hY D hD B hbound]
  simp only [CappedModel.universalFraction]
  field_simp [show 1 + τ ≠ 0 by linarith]
  ring
end Erdos1017.FreshIndependentStar
end
end
-- FullFreshIndependentStarCap
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.independent_set_mass_le_stationary
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (D : Set Ω) (hD : MeasurableSet D)
    (hind : ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ D → p.2 ∈ D → adjacencyKernel W p.1 p.2 = 0) :
    (1 - m) * μ.real D ≤ 2 * (c - m * d) := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let f := D.indicator (fun _ => (1 : ℝ))
  have hA := PhysicalRepresentative.measurable_adjacency W m
  have hY := PhysicalRepresentative.measurable_charge W m
  have hbound := PhysicalRepresentative.charge_bound W m
  have hYzero := PhysicalRepresentative.charge_zero_of_nonedge W m
  have hstructure := hW.strict_gap_structure hd hgap
  have hindependent : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → A p.1 p.2 = false := by
    filter_upwards [hind, PhysicalRepresentative.adjacency_moment_ae_eq W m
      hstructure.strict_support] with p hp he hx hy
    have hz := hp hx hy
    change W.moment CappedColor.adjacency p = 0 at hz
    change W.moment CappedColor.adjacency p = (if A p.1 p.2 = true then 1 else 0) at he
    exact Bool.eq_false_iff.mpr (fun ha => by simp [ha, hz] at he)
  have hcomparison := FreshIndependentStar.objective_le_densityLimit_ac
    A (PhysicalRepresentative.adjacency_symm W m) hA Y hY
    (PhysicalRepresentative.charge_symm W m) D hD 3 (by norm_num) hbound hYzero hindependent
    (PhysicalRepresentative.full_feasible W hW.full m hstructure.strict_support hW.deterministic)
  obtain ⟨u, hu⟩ : ∃ u : Variation.WeightDirections μ,
      0 < Variation.weightFirstVariation (adjacencyOperator W) u := by
    have hex : ∃ u, Variation.weightFirstVariation (adjacencyOperator W) u ≠ 0 := by
      by_contra h
      push Not at h
      exact hstructure.regular (LinearMap.ext h)
    obtain ⟨u, hu⟩ := hex
    rcases lt_or_gt_of_ne hu with hu | hu
    · exact ⟨-u, by simpa using neg_pos.mpr hu⟩
    · exact ⟨u, hu⟩
  have hm := firstVariation_identity_of_shifted_zero W m
    (shiftedFirstVariation_zero_of_stationary W m (2 * (c - m * d)) hW.stationary)
  have hmfirst := LinearMap.congr_fun hm u
  simp only [LinearMap.smul_apply, smul_eq_mul] at hmfirst
  let ε := 1 / (‖u‖ + 1)
  have hε : 0 < ε := div_pos (by norm_num) (by positivity)
  have hεeq : ε * (‖u‖ + 1) = 1 := div_mul_cancel₀ _ (by positivity)
  have hf : StronglyMeasurable f := (measurable_const.indicator hD).stronglyMeasurable
  have hfbound : ∀ z, ‖f z‖ ≤ 1 := by
    intro z
    by_cases hz : z ∈ D <;> simp [f, hz]
  let a := (∫ z, f z ∂μ) - 2 * d
  let b := Variation.weightFirstVariation (adjacencyOperator W) u / 2
  let b₂ := Variation.weightSecondVariation (adjacencyOperator W) u u / 2
  let a₁ := ∫ z, f z * Variation.directionToL2 u z ∂μ
  let C := (∫ z, f z ∂μ) - 2 * c
  let B := Variation.weightFirstVariation (chargeOperator W) u / 2
  let B₂ := Variation.weightSecondVariation (chargeOperator W) u u / 2
  have hsign : C - m * a ≤ 0 := by
    apply Variation.copy_mass_sign_of_local_max a (-d) b a₁ b₂ C (-c) B a₁ B₂ m
      (by dsimp only [b]; linarith) (by dsimp only [B, b]; linarith) ε hε
    intro τ s hτ hτε hs hroot
    have hnorm : ‖s • u‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hmul := mul_le_mul_of_nonneg_right hs.le (norm_nonneg u)
      nlinarith [norm_nonneg u]
    let ν := weightedMeasure (μ := μ) (Variation.vertexWeight (s • u))
    let : IsProbabilityMeasure ν := weightedMeasure_probability
      ((Lp.memLp (Variation.vertexWeight (s • u))).integrable (by norm_num))
      (Variation.vertexWeight_nonnegative _ hnorm) (Variation.vertexWeight_integral _)
    have hac : ν ≪ μ := withDensity_absolutelyContinuous _ _
    have hden := FreshIndependentStar.density_marked_mass (μ := ν) A hA D hD τ hτ
    have hcost := FreshIndependentStar.objective_marked_mass (μ := ν)
      Y hY D hD 3 hbound τ hτ
    have hdold := physicalDensity_vertexWeight_curve W m hstructure.strict_support u s hnorm
    have hcold := physicalObjective_vertexWeight_curve W m hstructure.strict_support u s hnorm
    have hfrow := integral_vertexWeight_curve u s hnorm f hf 1 hfbound
    rw [hW.density_eq] at hdold
    rw [hW.objective_eq] at hcold
    change FiniteCappedSamplingCost.physicalDensity ν A = _ at hdold
    change FiniteCappedSamplingCost.physicalObjective ν Y = _ at hcold
    change (∫ z, f z ∂ν) = _ at hfrow
    change FiniteCappedSamplingCost.physicalDensity _ _ =
      (FiniteCappedSamplingCost.physicalDensity ν A + τ * ∫ z, f z ∂ν) / (1 + τ) ^ 2 at hden
    change FiniteCappedSamplingCost.physicalObjective _ _ =
      (FiniteCappedSamplingCost.physicalObjective ν Y + τ * ∫ z, f z ∂ν) / (1 + τ) ^ 2 at hcost
    rw [hdold, hfrow] at hden
    rw [hcold, hfrow] at hcost
    have hdeneq : FiniteCappedSamplingCost.physicalDensity
        (universalMeasure ν (universalFraction τ hτ))
        (FreshIndependentStar.adjacency A D) = d := by
      rw [hden]
      apply (div_eq_iff (by positivity : (1 + τ) ^ 2 ≠ 0)).mpr
      dsimp only [a, b, b₂, a₁] at hroot
      nlinarith only [hroot]
    have hmax := hcomparison ν hac (universalFraction τ hτ)
    rw [hdeneq, ← hW.optimal, hcost] at hmax
    have hmul := (div_le_iff₀ (by positivity : 0 < (1 + τ) ^ 2)).mp hmax
    dsimp only [C, B, B₂, a₁]
    nlinarith only [hmul]
  have hmass : (∫ z, f z ∂μ) = μ.real D := by
    rw [show f = D.indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator hD, setIntegral_const]
    simp only [smul_eq_mul, mul_one]
  dsimp only [C, a] at hsign
  rw [hmass] at hsign
  linarith
end Erdos1017.CappedModel
end
end
-- IndependentPositiveCoverCompletion
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace Erdos1017.FiniteArity
def completeCrossAdjacency {Ω : Type*} (A : Ω → Ω → Bool) (H : Set Ω)
    [DecidablePred (· ∈ H)] (x y : Ω) : Bool :=
  if (x ∈ H ∧ y ∉ H) ∨ (y ∈ H ∧ x ∉ H) then true else A x y
private theorem pairCharge_le_filter {α : Type*} [Fintype α] [DecidableEq α]
    (Y : α → α → ℝ) (P : α → Prop) [DecidablePred P]
    (hdrop : ∀ i j, ¬(P i ∧ P j) → Y i j ≤ 0) :
    pairCharge Finset.univ Y ≤ pairCharge (Finset.univ.filter P) Y := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  unfold crossSum
  calc
    _ ≤ ∑ i, ∑ j, if P i ∧ P j then Y i j else 0 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : P i ∧ P j
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        exact hdrop i j h
    _ = _ := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : P i <;> simp [hi]
theorem feasibleOrder_complete_cross_of_independent_positive_cover
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hAsym : ∀ x y, A x y = A y x) (hYsym : ∀ x y, Y x y = Y y x)
    (H : Set Ω) [DecidablePred (· ∈ H)]
    (hind : ∀ᵐ p ∂μ.prod μ, p.1 ∈ H → p.2 ∈ H → A p.1 p.2 = false)
    (hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ H → p.2 ∉ H → Y p.1 p.2 ≤ 0)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0)
    (hfull : ∀ n, FeasibleOrder μ A Y n) (n : ℕ) :
    FeasibleOrder μ (completeCrossAdjacency A H) Y n := by
  classical
  have hpairs := ae_all_pairs μ n _ (hind.and (hbody.and hzero))
  have hsub := ae_all_subtuples μ n n
    (fun _ v => TupleClique A v → tupleCharge Y v ≤ 1) (fun r _ => hfull r)
  filter_upwards [hpairs, hsub] with v hp hv hclique
  by_cases hex : ∃ r, v r ∈ H
  · obtain ⟨r, hr⟩ := hex
    have hout {i : Fin n} (hi : i ≠ r) : v i ∉ H := by
      intro hiH
      have ha := hclique i r hi
      have hz := (hp i r hi).1 hiH hr
      simp only [completeCrossAdjacency, hiH, hr, not_true_eq_false,
        and_false, or_self, ite_false, hz, Bool.false_eq_true] at ha
    let P : Fin n → Prop := fun i => i = r ∨ A (v r) (v i) = true
    let T := Finset.univ.filter P
    let e := (T.orderEmbOfFin rfl).toEmbedding
    have he (i : Fin T.card) : P (e i) := by
      exact (Finset.mem_filter.mp (T.orderEmbOfFin_mem rfl i)).2
    have hold : TupleClique A (fun i => v (e i)) := by
      intro i j hij
      change A (v (e i)) (v (e j)) = true
      have heij : e i ≠ e j := fun h => hij (e.injective h)
      by_cases hi : e i = r
      · rw [hi]
        exact (he j).resolve_left (fun h => heij (hi.trans h.symm))
      · by_cases hj : e j = r
        · rw [hj, hAsym]
          exact (he i).resolve_left hi
        · simpa only [completeCrossAdjacency, hout hi, hout hj, false_and,
            or_self, ite_false] using hclique (e i) (e j) heij
    have ht := hv T.card (by simpa using Finset.card_le_univ T) e hold
    rw [tupleCharge_subtuple, Finset.map_orderEmbOfFin_univ T rfl] at ht
    change pairCharge Finset.univ (fun i j => if i = j then 0 else Y (v i) (v j)) ≤ 1
    refine (pairCharge_le_filter _ P ?_).trans ht
    have hrow {i : Fin n} (hi : ¬P i) (j : Fin n) :
        (if i = j then 0 else Y (v i) (v j)) ≤ 0 := by
      by_cases hij : i = j
      · simp only [hij, ite_true, le_refl]
      · rw [ite_eq_right hij]
        have hir : i ≠ r := fun h => hi (Or.inl h)
        by_cases hjr : j = r
        · subst j
          have ha : A (v r) (v i) = false :=
            Bool.eq_false_iff.mpr (fun h => hi (Or.inr h))
          rw [hYsym, (hp r i hir.symm).2.2 ha]
        · exact (hp i j hij).2.1 (hout hir) (hout hjr)
    intro i j hij
    by_cases hi : P i
    · have hj : ¬P j := fun hj => hij ⟨hi, hj⟩
      have h := hrow hj i
      simpa only [eq_comm, hYsym] using h
    · exact hrow hi j
  · have hout (i : Fin n) : v i ∉ H := fun hi => hex ⟨i, hi⟩
    have hold : TupleClique A v := by
      intro i j hij
      simpa only [completeCrossAdjacency, hout i, hout j, false_and,
        or_self, ite_false] using hclique i j hij
    exact hv n le_rfl (Function.Embedding.refl _) hold
end Erdos1017.FiniteArity
end
end
-- ModelIndependentCoverInsertion
section
noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
set_option maxHeartbeats 400000 in
private theorem sign_from_base_moments
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hdhalf : d < 1 / 2) (hgap : benchmark d < c)
    (V : Model Ω μ) (hfull : FullFeasible V) (E : AffineEdit V)
    (hbaseA : ∀ᵐ p ∂μ.prod μ, V.moment CappedColor.adjacency p = W.moment CappedColor.adjacency p)
    (hbaseY : ∀ᵐ p ∂μ.prod μ, V.moment CappedColor.charge p = W.moment CappedColor.charge p) :
    objective (E.model 1) - objective V - m * (density (E.model 1) - density V) ≤ 0 := by
  have hs := hW.strict_gap_structure_of_density_lt_half hdhalf hgap
  have hAop : adjacencyOperator V = adjacencyOperator W := by
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_right ℝ
    intro g
    simp only [adjacencyOperator, KernelOperator.operator_inner]
    apply integral_congr_ae
    filter_upwards [hbaseA] with p hp
    rw [adjacencyKernel, adjacencyKernel, hp]
  have hYop : chargeOperator V = chargeOperator W := by
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_right ℝ
    intro g
    simp only [chargeOperator, KernelOperator.operator_inner]
    apply integral_congr_ae
    filter_upwards [hbaseY] with p hp
    rw [chargeKernel, chargeKernel, hp]
  have hd0 : density V = density W := by
    unfold density
    rw [integral_congr_ae hbaseA]
  have hc0 : objective V = objective W := by
    unfold objective
    rw [integral_congr_ae hbaseY]
  have hopt : objective V = FractionalGraph.densityLimit (density V) := by
    rw [hc0, hd0, hW.density_eq, hW.objective_eq]
    exact hW.optimal
  have hm : Variation.weightFirstVariation (chargeOperator V) =
      m • Variation.weightFirstVariation (adjacencyOperator V) := by
    rw [hYop, hAop]
    exact firstVariation_identity_of_shifted_zero W m
      (shiftedFirstVariation_zero_of_stationary W m _ hW.stationary)
  exact full_affine_edit_sign V hfull hopt E m hm (hAop ▸ hs.regular)
set_option maxHeartbeats 580000 in
private theorem build_cross_line (A G : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hA : Measurable (Function.uncurry A)) (hG : Measurable (Function.uncurry G))
    (hY : Measurable (Function.uncurry Y))
    (hAsym : ∀ x y, A x y = A y x) (hGsym : ∀ x y, G x y = G y x)
    (hYsym : ∀ x y, Y x y = Y y x)
    (hzero : ∀ x y, A x y = false → Y x y = 0)
    (hmem : ∀ x y, Y x y ∈ Icc (-3 : ℝ) 1)
    (hAG : ∀ x y, A x y = true → G x y = true)
    (hcomplete : ∀ n, FiniteArity.FeasibleOrder μ G Y n) :
    ∃ (V : unitInterval → Model Ω μ) (E : AffineEdit (V 0)), E.model = V ∧
      (∀ t, FullFeasible (V t)) ∧
      (∀ p : Ω × Ω, (V 0).moment CappedColor.adjacency p = if A p.1 p.2 = true then 1 else 0) ∧
      (∀ p : Ω × Ω, (V 1).moment CappedColor.adjacency p = if G p.1 p.2 = true then 1 else 0) ∧
      ∀ t (p : Ω × Ω), (V t).moment CappedColor.charge p = Y p.1 p.2 := by
  classical
  let P (t : unitInterval) (p : Ω × Ω) : unitInterval :=
    if A p.1 p.2 = true then 1 else if G p.1 p.2 = true then t else 0
  let Z (p : Ω × Ω) : Icc (-3 : ℝ) 1 :=
    ⟨Y p.1 p.2, hmem p.1 p.2⟩
  have hP (t : unitInterval) : Measurable (P t) :=
    measurable_const.ite (hA (measurableSet_singleton true))
      (measurable_const.ite (hG (measurableSet_singleton true)) measurable_const)
  have hZ : Measurable Z := hY.subtype_mk
  have hPsym (t : unitInterval) : ∀ᵐ p ∂μ.prod μ, P t p.swap = P t p := by
    exact Eventually.of_forall (fun p => by dsimp only [P, Prod.swap]; rw [hAsym, hGsym])
  have hZsym : ∀ᵐ p ∂μ.prod μ, Z p.swap = Z p :=
    Eventually.of_forall (fun p => Subtype.ext (hYsym p.2 p.1))
  let V (t : unitInterval) := ScalarModel.model (P t) Z (hP t) hZ (hPsym t) hZsym
  have hadj (t : unitInterval) (p : Ω × Ω) :
      (V t).moment CappedColor.adjacency p = (P t p : ℝ) :=
    ScalarModel.adjacency_moment (P t) Z (hP t) hZ (hPsym t) hZsym p
  have hcharge (t : unitInterval) (p : Ω × Ω) :
      (V t).moment CappedColor.charge p = Y p.1 p.2 := by
    rw [ScalarModel.charge_moment]
    by_cases ha : A p.1 p.2 = true
    · simp [P, Z, ha]
    · have hz := hzero p.1 p.2 (Bool.eq_false_iff.mpr ha)
      simp [Z, hz]
  have hfull (t : unitInterval) : FullFeasible (V t) := by
    apply ScalarModel.fullFeasible_model (P t) Z (hP t) hZ (hPsym t) hZsym G
    · exact Eventually.of_forall (fun p hp => by
        have ha : A p.1 p.2 ≠ true := fun ha => by rw [hAG _ _ ha] at hp; contradiction
        simp [P, ha, hp])
    · exact fun n _ => hcomplete n
  have hadj0 (p : Ω × Ω) :
      (V 0).moment CappedColor.adjacency p = if A p.1 p.2 = true then 1 else 0 := by
    rw [hadj]
    by_cases ha : A p.1 p.2 = true <;> simp [P, ha]
  have hadj1 (p : Ω × Ω) :
      (V 1).moment CappedColor.adjacency p = if G p.1 p.2 = true then 1 else 0 := by
    rw [hadj]
    by_cases ha : A p.1 p.2 = true
    · simp [P, ha, hAG _ _ ha]
    · by_cases hg : G p.1 p.2 = true <;> simp [P, ha, hg]
  let E : AffineEdit (V 0) := {
    model := V
    feasible := fun r _ t => hfull t r
    adjacency := by
      intro t p
      rw [hadj, hadj0, hadj1]
      by_cases ha : A p.1 p.2 = true
      · simp [P, ha, hAG _ _ ha]
      · by_cases hg : G p.1 p.2 = true <;> simp [P, ha, hg]
    charge := by
      intro t p
      simp only [hcharge, sub_self, mul_zero, add_zero] }
  exact ⟨V, E, rfl, hfull, hadj0, hadj1, hcharge⟩
set_option maxHeartbeats 430000 in
private theorem cross_cover_aux
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hdhalf : d < 1 / 2) (hgap : benchmark d < c) (H : Set Ω) (hH : MeasurableSet H)
    (hind : ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ H → p.2 ∈ H → adjacencyKernel W p.1 p.2 = 0)
    (hcover : ∀ᵐ p ∂μ.prod μ,
      p.1 ∉ H → p.2 ∉ H → chargeKernel W p.1 p.2 ≤ 0)
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hA : Measurable (Function.uncurry A)) (hY : Measurable (Function.uncurry Y))
    (hAsym : ∀ x y, A x y = A y x) (hYsym : ∀ x y, Y x y = Y y x)
    (hAeq : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p = if A p.1 p.2 = true then 1 else 0)
    (hYeq : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = chargeKernel W p.1 p.2)
    (hzero : ∀ x y, A x y = false → Y x y = 0)
    (htests : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (hmem : ∀ x y, Y x y ∈ Icc (-3 : ℝ) 1) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ H → p.2 ∉ H → adjacencyKernel W p.1 p.2 = 1 := by
  classical
  have hs := hW.strict_gap_structure_of_density_lt_half hdhalf hgap
  have hindA : ∀ᵐ p ∂μ.prod μ, p.1 ∈ H → p.2 ∈ H → A p.1 p.2 = false := by
    filter_upwards [hind, hAeq] with p hp he hx hy
    have hz := hp hx hy
    change W.moment CappedColor.adjacency p = 0 at hz
    change W.moment CappedColor.adjacency p = (if A p.1 p.2 = true then 1 else 0) at he
    exact Bool.eq_false_iff.mpr (fun ha => by simp [ha, hz] at he)
  have hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ H → p.2 ∉ H → Y p.1 p.2 ≤ 0 := by
    filter_upwards [hcover, hYeq] with p hp he hx hy
    rw [he]
    exact hp hx hy
  let G := FiniteArity.completeCrossAdjacency A H
  have hG : Measurable (Function.uncurry G) := by
    apply measurable_const.ite _ hA
    exact ((hH.preimage measurable_fst).inter (hH.compl.preimage measurable_snd)).union
      ((hH.preimage measurable_snd).inter (hH.compl.preimage measurable_fst))
  have hGsym (x y : Ω) : G x y = G y x := by
    dsimp only [G, FiniteArity.completeCrossAdjacency]
    rw [hAsym]
    congr 1
    exact propext (by tauto)
  have hAG (x y : Ω) (ha : A x y = true) : G x y = true := by
    dsimp only [G, FiniteArity.completeCrossAdjacency]
    split_ifs <;> simp [ha]
  have hcomplete (n : ℕ) : FiniteArity.FeasibleOrder μ G Y n :=
    FiniteArity.feasibleOrder_complete_cross_of_independent_positive_cover μ A Y hAsym hYsym H
      hindA hbody (Eventually.of_forall (fun p => hzero p.1 p.2)) htests n
  obtain ⟨V, E, hmodel, hfull, hadj0, hadj1, hcharge⟩ :=
    build_cross_line (μ := μ) A G Y hA hG hY hAsym hGsym hYsym hzero
      hmem hAG hcomplete
  have hbaseA : ∀ᵐ p ∂μ.prod μ,
      (V 0).moment CappedColor.adjacency p = W.moment CappedColor.adjacency p := by
    filter_upwards [hAeq] with p hp
    exact (hadj0 p).trans hp.symm
  have hbaseY : ∀ᵐ p ∂μ.prod μ,
      (V 0).moment CappedColor.charge p = W.moment CappedColor.charge p := by
    filter_upwards [hYeq] with p hp
    exact (hcharge 0 p).trans hp
  have hsign := sign_from_base_moments hW hdhalf hgap (V 0) (hfull 0) E hbaseA hbaseY
  have hc1 : objective (V 1) = objective (V 0) := by
    unfold objective
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall (fun p => (hcharge 1 p).trans (hcharge 0 p).symm)
  let K (p : Ω × Ω) : ℝ :=
    (if G p.1 p.2 = true then 1 else 0) - (if A p.1 p.2 = true then 1 else 0)
  have hKmeas : Measurable K :=
    (measurable_const.ite (hG (measurableSet_singleton true)) measurable_const).sub
      (measurable_const.ite (hA (measurableSet_singleton true)) measurable_const)
  have hKbounds (p : Ω × Ω) : K p ∈ Icc (0 : ℝ) 1 := by
    dsimp only [K]
    by_cases ha : A p.1 p.2 = true
    · simp [ha, hAG _ _ ha]
    · by_cases hg : G p.1 p.2 = true <;> simp [ha, hg]
  have hKi : Integrable K (μ.prod μ) := by
    apply Integrable.of_bound hKmeas.aestronglyMeasurable 1
    exact Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hKbounds p).1]
      exact (hKbounds p).2)
  have hden : density (V 1) - density (V 0) = (∫ p, K p ∂μ.prod μ) / 2 := by
    unfold density
    rw [← sub_div, ← integral_sub
      (integrable_bounded_moment (V 1) CappedColor.adjacency
        CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (by
          intro z
          rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem z).1]
          exact (CappedColor.adjacency_mem z).2))
      (integrable_bounded_moment (V 0) CappedColor.adjacency
        CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (by
          intro z
          rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem z).1]
          exact (CappedColor.adjacency_mem z).2))]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall (fun p => by
      change (V 1).moment CappedColor.adjacency p -
        (V 0).moment CappedColor.adjacency p = K p
      rw [hadj1, hadj0])
  rw [hmodel] at hsign
  rw [hc1, sub_self, zero_sub, hden] at hsign
  have hKzero : (∫ p, K p ∂μ.prod μ) = 0 := by
    have hnonneg := integral_nonneg (μ := μ.prod μ) (fun p => (hKbounds p).1)
    nlinarith only [hsign, hnonneg, hs.multiplier_neg]
  have hKae : ∀ᵐ p ∂μ.prod μ, K p = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun p => (hKbounds p).1) hKi).mp hKzero
  filter_upwards [hKae, hAeq] with p hp he hx hy
  have hg : G p.1 p.2 = true := by
    simp [G, FiniteArity.completeCrossAdjacency, hx, hy]
  have ha : A p.1 p.2 = true := by
    by_contra hnot
    simp [K, hg, hnot] at hp
  change W.moment CappedColor.adjacency p = 1
  simpa only [ha, ite_true] using he
set_option maxHeartbeats 430000 in
theorem FullStationaryClass.no_missing_cross_on_independent_positive_cover
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hdhalf : d < 1 / 2) (hgap : benchmark d < c) (H : Set Ω) (hH : MeasurableSet H)
    (hind : ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ H → p.2 ∈ H → adjacencyKernel W p.1 p.2 = 0)
    (hcover : ∀ᵐ p ∂μ.prod μ,
      p.1 ∉ H → p.2 ∉ H → chargeKernel W p.1 p.2 ≤ 0) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ H → p.2 ∉ H → adjacencyKernel W p.1 p.2 = 1 := by
  have hs := (hW.strict_gap_structure_of_density_lt_half hdhalf hgap).strict_support
  exact cross_cover_aux hW hdhalf hgap H hH hind hcover
    (PhysicalRepresentative.adjacency W m) (PhysicalRepresentative.charge W m)
    (PhysicalRepresentative.measurable_adjacency W m) (PhysicalRepresentative.measurable_charge W m)
    (PhysicalRepresentative.adjacency_symm W m) (PhysicalRepresentative.charge_symm W m)
    (PhysicalRepresentative.adjacency_moment_ae_eq W m hs)
    (PhysicalRepresentative.charge_ae_eq W m hs)
    (PhysicalRepresentative.charge_zero_of_nonedge W m)
    (PhysicalRepresentative.full_feasible W hW.full m hs hW.deterministic)
    (PhysicalRepresentative.charge_mem_Icc W m)
end Erdos1017.CappedModel
end
end
-- SelectedPrivateBodyInventory
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
open scoped Classical
theorem rootChargeRow_zero_off_neighborhood (S : SelectedHighLowStructure W m) (u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ z ∂μ, z ∉ S.rootNeighborhood u → S.rootChargeRow u z = 0 := by
  have hcharge := Measure.ae_ae_of_ae_prod (S.ae_root_charge u hW hd hgap)
  have hadj := Measure.ae_ae_of_ae_prod (S.ae_root_adjacency u hW hd hgap)
  obtain ⟨x, hx, hc, ha⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers u.val u.property).2.1.ne'
    ((ae_restrict_of_ae hcharge).and (ae_restrict_of_ae hadj))
  filter_upwards [hc, ha] with z hc ha hz
  have hfalse : PhysicalRepresentative.adjacency W m x z = false :=
    Bool.eq_false_iff.mpr (fun h => hz ((ha hx).mp h))
  exact (hc hx).symm.trans (PhysicalRepresentative.charge_zero_of_nonedge W m x z hfalse)
theorem private_body_missing_inventory (S : SelectedHighLowStructure W m)
    (r u : S.I) (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 =
        if S.ρ p.2 = r.val ∨ S.ρ p.2 = u.val then 0 else 1) :
    let E := {x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val}
    let U := Eᶜ \ S.rootNeighborhood u
    let J := IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m) E
    1 - 2 * d =
      (μ.real {x | S.ρ x = r.val} + μ.real {x | S.ρ x = u.val}) ^ 2 +
        (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ) +
        2 * μ.real {x | S.ρ x = u.val} * μ.real U := by
  classical
  let I := {x | S.ρ x = r.val}
  let P := {x | S.ρ x = u.val}
  let E := I ∪ P
  let U := Eᶜ \ S.rootNeighborhood u
  let A := PhysicalRepresentative.adjacency W m
  let J := IndependentAtomCopy.missingBody A E
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hP : MeasurableSet P := (S.hfibers u.val u.property).1
  have hE : MeasurableSet E := hI.union hP
  have hU : MeasurableSet U := hE.compl.diff (S.measurableSet_rootNeighborhood u)
  have hdis : Disjoint I P := Set.disjoint_left.mpr (fun _ hx hy =>
    hru (Subtype.ext (hx.symm.trans hy)))
  have hrowI : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → (A p.1 p.2 = true ↔ p.2 ∉ E) := by
    filter_upwards [hprivate, PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support] with p hp ha hx
    have he := ha.symm.trans (hp hx)
    change (if A p.1 p.2 = true then (1 : ℝ) else 0) =
      (if p.2 ∈ E then 0 else 1) at he
    by_cases hy : p.2 ∈ E <;> cases hA : A p.1 p.2 <;> simp_all
  have hrowP := S.ae_root_adjacency u hW hd hgap
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have he : ∀ᵐ p ∂μ.prod μ, (J p.1 p.2) ^ 2 =
      1 - (if A p.1 p.2 = true then (1 : ℝ) else 0) -
        E.indicator (fun _ => (1 : ℝ)) p.1 * E.indicator (fun _ => (1 : ℝ)) p.2 -
        P.indicator (fun _ => (1 : ℝ)) p.1 * U.indicator (fun _ => (1 : ℝ)) p.2 -
        U.indicator (fun _ => (1 : ℝ)) p.1 * P.indicator (fun _ => (1 : ℝ)) p.2 := by
    filter_upwards [hrowI, hswap.ae hrowI, hrowP, hswap.ae hrowP]
      with p hi hir hp hpr
    change (p.2 ∈ I → (A p.2 p.1 = true ↔ p.1 ∉ E)) at hir
    change (p.1 ∈ P → (A p.1 p.2 = true ↔ p.2 ∈ S.rootNeighborhood u)) at hp
    change (p.2 ∈ P → (A p.2 p.1 = true ↔ p.1 ∈ S.rootNeighborhood u)) at hpr
    have hsym : A p.2 p.1 = A p.1 p.2 :=
      PhysicalRepresentative.adjacency_symm W m p.2 p.1
    rw [hsym] at hir hpr
    have hPN (x : Ω) (hx : x ∈ P) : x ∉ S.rootNeighborhood u := fun hn => hn.1 hx
    by_cases hx : p.1 ∈ E <;> by_cases hy : p.2 ∈ E
    · have hxU : p.1 ∉ U := fun h => h.1 hx
      have hyU : p.2 ∉ U := fun h => h.1 hy
      have ha : A p.1 p.2 = false := by
        apply Bool.eq_false_iff.mpr
        intro ha
        rcases hx with hx | hx
        · exact ((hi hx).mp ha) hy
        · rcases hy with hy | hy
          · exact ((hir hy).mp ha) (Or.inr hx)
          · exact hPN p.2 hy ((hp hx).mp ha)
      simp [J, IndependentAtomCopy.missingBody, hx, hy, hxU, hyU, ha]
    · have hxU : p.1 ∉ U := fun h => h.1 hx
      have hyP : p.2 ∉ P := fun h => hy (Or.inr h)
      rcases hx with hxi | hxp
      · have hxP : p.1 ∉ P := fun h => Set.disjoint_left.mp hdis hxi h
        have hx : p.1 ∈ E := Or.inl hxi
        have ha := (hi hxi).mpr hy
        simp [J, IndependentAtomCopy.missingBody, hx, hy, hxP, hyP, hxU, ha]
      · have hx : p.1 ∈ E := Or.inr hxp
        by_cases hyn : p.2 ∈ S.rootNeighborhood u
        · have ha := (hp hxp).mpr hyn
          have hyU : p.2 ∉ U := fun h => h.2 hyn
          simp [J, IndependentAtomCopy.missingBody, hx, hy, hxp, hyP, hxU, hyU, ha]
        · have ha : A p.1 p.2 = false :=
            Bool.eq_false_iff.mpr (fun h => hyn ((hp hxp).mp h))
          have hyU : p.2 ∈ U := ⟨hy, hyn⟩
          simp [J, IndependentAtomCopy.missingBody, hx, hy, hxp, hyP, hxU, hyU, ha]
    · have hyU : p.2 ∉ U := fun h => h.1 hy
      have hxP : p.1 ∉ P := fun h => hx (Or.inr h)
      rcases hy with hyi | hyp
      · have hyP : p.2 ∉ P := fun h => Set.disjoint_left.mp hdis hyi h
        have hy : p.2 ∈ E := Or.inl hyi
        have ha := (hir hyi).mpr hx
        simp [J, IndependentAtomCopy.missingBody, hx, hy, hxP, hyP, hyU, ha]
      · have hy : p.2 ∈ E := Or.inr hyp
        by_cases hxn : p.1 ∈ S.rootNeighborhood u
        · have ha := (hpr hyp).mpr hxn
          have hxU : p.1 ∉ U := fun h => h.2 hxn
          simp [J, IndependentAtomCopy.missingBody, hx, hy, hxP, hyp, hxU, hyU, ha]
        · have ha : A p.1 p.2 = false :=
            Bool.eq_false_iff.mpr (fun h => hxn ((hpr hyp).mp h))
          have hxU : p.1 ∈ U := ⟨hx, hxn⟩
          simp [J, IndependentAtomCopy.missingBody, hx, hy, hxP, hyp, hxU, hyU, ha]
    · have hxP : p.1 ∉ P := fun h => hx (Or.inr h)
      have hyP : p.2 ∉ P := fun h => hy (Or.inr h)
      cases ha : A p.1 p.2 <;>
        simp [J, IndependentAtomCopy.missingBody, hx, hy, hxP, hyP, ha]
  have hA := PhysicalRepresentative.measurable_adjacency W m
  have hiA : Integrable (fun p : Ω × Ω => if A p.1 p.2 = true then (1 : ℝ) else 0)
      (μ.prod μ) := Integrable.of_bound
    (Measurable.ite (hA (measurableSet_singleton true)) measurable_const
      measurable_const).aestronglyMeasurable 1
    (Eventually.of_forall (fun p => by split_ifs <;> norm_num))
  have hiE : Integrable (E.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hE
  have hiP : Integrable (P.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hP
  have hiU : Integrable (U.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hU
  have hi1 : Integrable (fun p : Ω × Ω => 1 -
      (if A p.1 p.2 = true then (1 : ℝ) else 0)) (μ.prod μ) :=
    (integrable_const 1).sub hiA
  have hiEE : Integrable (fun p : Ω × Ω => E.indicator (fun _ => (1 : ℝ)) p.1 *
      E.indicator (fun _ => (1 : ℝ)) p.2) (μ.prod μ) := hiE.mul_prod hiE
  have hiPU : Integrable (fun p : Ω × Ω => P.indicator (fun _ => (1 : ℝ)) p.1 *
      U.indicator (fun _ => (1 : ℝ)) p.2) (μ.prod μ) := hiP.mul_prod hiU
  have hiUP : Integrable (fun p : Ω × Ω => U.indicator (fun _ => (1 : ℝ)) p.1 *
      P.indicator (fun _ => (1 : ℝ)) p.2) (μ.prod μ) := hiU.mul_prod hiP
  have hi2 : Integrable (fun p : Ω × Ω =>
      1 - (if A p.1 p.2 = true then (1 : ℝ) else 0) -
        E.indicator (fun _ => (1 : ℝ)) p.1 * E.indicator (fun _ => (1 : ℝ)) p.2)
      (μ.prod μ) := hi1.sub hiEE
  have hi3 : Integrable (fun p : Ω × Ω =>
      1 - (if A p.1 p.2 = true then (1 : ℝ) else 0) -
        E.indicator (fun _ => (1 : ℝ)) p.1 * E.indicator (fun _ => (1 : ℝ)) p.2 -
        P.indicator (fun _ => (1 : ℝ)) p.1 * U.indicator (fun _ => (1 : ℝ)) p.2)
      (μ.prod μ) := hi2.sub hiPU
  have henergy : (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ) =
      1 - (∫ p : Ω × Ω, (if A p.1 p.2 = true then (1 : ℝ) else 0) ∂μ.prod μ) -
        (μ.real E) ^ 2 - 2 * μ.real P * μ.real U := by
    rw [integral_congr_ae he, integral_sub hi3 hiUP,
      integral_sub hi2 hiPU, integral_sub hi1 hiEE, integral_sub (integrable_const 1) hiA,
      integral_const, probReal_univ, smul_eq_mul, mul_one, integral_prod_mul,
      integral_prod_mul, integral_prod_mul, integral_indicator hE,
      integral_indicator hP, integral_indicator hU, setIntegral_const,
      setIntegral_const, setIntegral_const]
    simp only [smul_eq_mul, mul_one]
    ring
  have hdensity := (PhysicalRepresentative.density_eq W m
    (hW.strict_gap_structure hd hgap).strict_support).trans hW.density_eq
  change (∫ p : Ω × Ω, (if A p.1 p.2 = true then (1 : ℝ) else 0) ∂μ.prod μ) / 2 = d
    at hdensity
  have hmass : μ.real E = μ.real I + μ.real P := measureReal_union hdis hP
  change 1 - 2 * d = (μ.real I + μ.real P) ^ 2 +
    (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ) + 2 * μ.real P * μ.real U
  rw [hmass] at henergy
  linarith only [henergy, hdensity]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedPrivateCopyCubic
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.IndependentAtomCopy
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem missing_integral_le_private_body_composed (G : Ω → Ω → Bool)
    (hG : Measurable (Function.uncurry G)) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (I P U : Set Ω)
    (hI : MeasurableSet I) (hP : MeasurableSet P) (hIP : Disjoint I P)
    (hYB : ∀ x y, ‖Y x y‖ ≤ 3) (hY1 : ∀ x y, Y x y ≤ 1)
    (hsym : ∀ x y, Y x y = Y y x) (β : Ω → ℝ) (x y : Ω)
    (hx : x ∉ I ∪ P) (hy : y ∉ I ∪ P)
    (hcommon : ∀ᵐ z ∂μ, z ∈ I → G x z = true)
    (hmissing : ∀ᵐ z ∂μ, z ∈ P → (G x z = false ↔ x ∈ U))
    (hcharge : ∀ᵐ z ∂μ, z ∈ P → Y y z = β y) :
    (∫ z in missingSection G x, Y y z ∂μ) ≤
      KernelOperator.composedKernel (μ := μ) (missingBody G (I ∪ P))
        (positiveBody Y (I ∪ P)) x y +
          μ.real P * (U.indicator (fun _ => (1 : ℝ)) x * β y) := by
  have hE := hI.union hP
  have hms := measurableSet_missingSection G hG x
  have hiY : Integrable (Y y) μ := Integrable.of_bound
    (hY.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 3
    (Eventually.of_forall (hYB y))
  have hiK : Integrable (fun z => missingBody G (I ∪ P) x z *
      positiveBody Y (I ∪ P) z y) μ := Integrable.of_bound
    (((measurable_missingBody G hG (I ∪ P) hE).comp
      (measurable_const.prodMk measurable_id)).mul
      ((measurable_positiveBody Y hY (I ∪ P) hE).comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable 1
    (Eventually.of_forall (fun z => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (missingBody_mem G (I ∪ P) x z).1,
        abs_of_nonneg (positiveBody_mem Y (I ∪ P) hY1 z y).1]
      exact (mul_le_mul (missingBody_mem G (I ∪ P) x z).2
        (positiveBody_mem Y (I ∪ P) hY1 z y).2
        (positiveBody_mem Y (I ∪ P) hY1 z y).1 zero_le_one).trans_eq (mul_one 1)))
  have hiP : Integrable (P.indicator
      (fun _ => U.indicator (fun _ => (1 : ℝ)) x * β y)) μ :=
    (integrable_const _).indicator hP
  have hbound : (missingSection G x).indicator (Y y) ≤ᵐ[μ]
      fun z => missingBody G (I ∪ P) x z * positiveBody Y (I ∪ P) z y +
        P.indicator (fun _ => U.indicator (fun _ => (1 : ℝ)) x * β y) z := by
    filter_upwards [hcommon, hmissing, hcharge] with z hzI hzP hzY
    by_cases hzI' : z ∈ I
    · have hzP' : z ∉ P := fun hp => Set.disjoint_left.mp hIP hzI' hp
      simp [missingSection, missingBody, positiveBody, hzI hzI', hzI', hzP']
    · by_cases hzP' : z ∈ P
      · have hmem := hzP hzP'
        have heq := hzY hzP'
        by_cases hxU : x ∈ U
        · simp [missingSection, missingBody, positiveBody, hzP',
            hmem.mpr hxU, hxU, heq]
        · have hGfalse : G x z ≠ false := fun hg => hxU (hmem.mp hg)
          simp [missingSection, missingBody, positiveBody, hzP', hGfalse, hxU]
      · have hzE : z ∉ I ∪ P := by simp [hzI', hzP']
        by_cases hg : G x z = false
        · simp [missingSection, missingBody, positiveBody, hx, hy, hzE, hg,
            hzP', hsym z y]
        · simp [missingSection, missingBody, hg, hzP']
  have hi := integral_mono_ae (hiY.indicator hms) (hiK.add hiP) hbound
  change (∫ z, (missingSection G x).indicator (Y y) z ∂μ) ≤
    ∫ z, missingBody G (I ∪ P) x z * positiveBody Y (I ∪ P) z y +
      P.indicator (fun _ => U.indicator (fun _ => (1 : ℝ)) x * β y) z ∂μ at hi
  rw [integral_add hiK hiP, integral_indicator hms, integral_indicator hP,
    setIntegral_const, smul_eq_mul] at hi
  exact hi
end Erdos1017.IndependentAtomCopy
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_private_positive_body_row (S : SelectedHighLowStructure W m) (r u : S.I)
    (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 =
        if S.ρ p.2 = r.val ∨ S.ρ p.2 = u.val then 0 else 1) :
    let I := {x | S.ρ x = r.val}
    let P := {x | S.ρ x = u.val}
    let E := I ∪ P
    let U := Eᶜ \ S.rootNeighborhood u
    let β := S.rootChargeRow u
    let K := IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m) E
    let J := IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m) E
    ∀ᵐ p ∂μ.prod μ, μ.real I * (K p.1 p.2) ^ 2 +
      (2 * (c - m * d) + m) * K p.1 p.2 ≤
      K p.1 p.2 * (KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
        KernelOperator.composedKernel (μ := μ) J K p.2 p.1 + μ.real P *
          (U.indicator (fun _ => (1 : ℝ)) p.1 * β p.2 +
            β p.1 * U.indicator (fun _ => (1 : ℝ)) p.2)) := by
  let G := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I := {x | S.ρ x = r.val}
  let P := {x | S.ρ x = u.val}
  let E := I ∪ P
  let U := Eᶜ \ S.rootNeighborhood u
  let β := S.rootChargeRow u
  let K := IndependentAtomCopy.positiveBody Y E
  let J := IndependentAtomCopy.missingBody G E
  have hG := PhysicalRepresentative.measurable_adjacency W m
  have hY := PhysicalRepresentative.measurable_charge W m
  have hI := (S.hfibers r.val r.property).1
  have hP := (S.hfibers u.val u.property).1
  have hIP : Disjoint I P := Set.disjoint_left.mpr (fun _ hx hy =>
    hru (Subtype.ext (hx.symm.trans hy)))
  have hY1 : ∀ x y, Y x y ≤ 1 := fun x y =>
    (PhysicalRepresentative.charge_mem_Icc W m x y).2
  have hphysical : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → (G p.1 p.2 = true ↔ p.2 ∉ E) := by
    filter_upwards [hprivate, PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support] with p hp ha hi
    have heq := ha.symm.trans (hp hi)
    change (if G p.1 p.2 = true then (1 : ℝ) else 0) =
      (if S.ρ p.2 = r.val ∨ S.ρ p.2 = u.val then 0 else 1) at heq
    by_cases he : S.ρ p.2 = r.val ∨ S.ρ p.2 = u.val <;>
      cases hg : G p.1 p.2 <;> simp_all [E, I, P]
  have hreverse :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hphysical
  have hrows : ∀ᵐ x ∂μ, x ∉ E → ∀ᵐ z ∂μ, z ∈ I → G x z = true := by
    filter_upwards [Measure.ae_ae_of_ae_prod hreverse] with x hx hxe
    filter_upwards [hx] with z hz hzi
    change PhysicalRepresentative.adjacency W m x z = true
    rw [PhysicalRepresentative.adjacency_symm W m]
    exact (hz hzi).mpr hxe
  have hpAdj := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.ae_root_adjacency u hW hd hgap)
  have hpCharge :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
      (S.ae_root_charge u hW hd hgap)
  have hmissing : ∀ᵐ x ∂μ, x ∉ E →
      ∀ᵐ z ∂μ, z ∈ P → (G x z = false ↔ x ∈ U) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hpAdj] with x hx hxe
    filter_upwards [hx] with z hz hzp
    have he := hz hzp
    change PhysicalRepresentative.adjacency W m z x = true ↔ x ∈ S.rootNeighborhood u at he
    rw [← PhysicalRepresentative.adjacency_symm W m x z] at he
    constructor
    · intro hg
      refine ⟨hxe, ?_⟩
      intro hn
      have ht := he.mpr hn
      change G x z = true at ht
      rw [hg] at ht
      contradiction
    · intro hu
      exact Bool.eq_false_iff.mpr (fun ht => hu.2 (he.mp ht))
  have hcharge : ∀ᵐ y ∂μ, ∀ᵐ z ∂μ, z ∈ P → Y y z = β y := by
    filter_upwards [Measure.ae_ae_of_ae_prod hpCharge] with y hy
    filter_upwards [hy] with z hz hzp
    change PhysicalRepresentative.charge W m y z = S.rootChargeRow u y
    rw [PhysicalRepresentative.charge_symm W m y z]
    exact hz hzp
  have hflat := S.ae_physical_shifted_stationary hW hd hgap
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  filter_upwards [S.ae_atom_copy_shifted_row_le_stationary r hW hd hgap,
    Measure.quasiMeasurePreserving_fst.ae hrows, Measure.quasiMeasurePreserving_snd.ae hrows,
    Measure.quasiMeasurePreserving_fst.ae hmissing,
    Measure.quasiMeasurePreserving_snd.ae hmissing,
    Measure.quasiMeasurePreserving_fst.ae hcharge, Measure.quasiMeasurePreserving_snd.ae hcharge,
    Measure.quasiMeasurePreserving_fst.ae hflat, Measure.quasiMeasurePreserving_snd.ae hflat]
    with p hp hx hy hmx hmy hcx hcy hfx hfy
  change μ.real I * (K p.1 p.2) ^ 2 + (2 * (c - m * d) + m) * K p.1 p.2 ≤
    K p.1 p.2 * (KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
      KernelOperator.composedKernel (μ := μ) J K p.2 p.1 + μ.real P *
        (U.indicator (fun _ => (1 : ℝ)) p.1 * β p.2 +
          β p.1 * U.indicator (fun _ => (1 : ℝ)) p.2))
  by_cases hpos : 0 < K p.1 p.2
  · have hout : p.1 ∉ E ∧ p.2 ∉ E := by
      by_contra h
      simp [K, IndependentAtomCopy.positiveBody, h] at hpos
    have hKeq : K p.1 p.2 = Y p.1 p.2 := by
      have hmax : 0 < max (Y p.1 p.2) 0 := by
        simpa [K, IndependentAtomCopy.positiveBody, hout] using hpos
      have hypos : 0 < Y p.1 p.2 := by
        simpa only [lt_max_iff, lt_self_iff_false, or_false] using hmax
      simp [K, IndependentAtomCopy.positiveBody, hout, max_eq_left hypos.le]
    have hypos : 0 < Y p.1 p.2 := by rwa [hKeq] at hpos
    have hg : G p.1 p.2 = true := by
      by_contra hn
      have hz := PhysicalRepresentative.charge_zero_of_nonedge W m p.1 p.2
        (Bool.eq_false_iff.mpr hn)
      linarith
    have hcommon : ∀ᵐ z ∂μ, z ∈ I → G p.1 z = true ∧ G p.2 z = true := by
      filter_upwards [hx hout.1, hy hout.2] with z hx hy hi
      exact ⟨hx hi, hy hi⟩
    have he := IndependentAtomCopy.integrated_row_inventory G hG Y hY I hI
      3 (by norm_num) (PhysicalRepresentative.charge_bound W m)
      (PhysicalRepresentative.charge_zero_of_nonedge W m) m p.1 p.2 hcommon
    have hc := hp hg hypos.le
    rw [hfx, hfy] at he
    have h₁ := IndependentAtomCopy.missing_integral_le_private_body_composed G hG Y hY
      I P U hI hP hIP (PhysicalRepresentative.charge_bound W m) hY1
      (PhysicalRepresentative.charge_symm W m) β p.1 p.2 hout.1 hout.2
      (hx hout.1) (hmx hout.1) hcy
    have h₂ := IndependentAtomCopy.missing_integral_le_private_body_composed G hG Y hY
      I P U hI hP hIP (PhysicalRepresentative.charge_bound W m) hY1
      (PhysicalRepresentative.charge_symm W m) β p.2 p.1 hout.2 hout.1
      (hy hout.2) (hmy hout.2) hcx
    have hmass : 0 ≤ μ.real (IndependentAtomCopy.missingSection G p.1 ∩
        IndependentAtomCopy.missingSection G p.2) := measureReal_nonneg
    have hbound : μ.real I * K p.1 p.2 + (2 * (c - m * d) + m) ≤
        KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
          KernelOperator.composedKernel (μ := μ) J K p.2 p.1 + μ.real P *
            (U.indicator (fun _ => (1 : ℝ)) p.1 * β p.2 +
              β p.1 * U.indicator (fun _ => (1 : ℝ)) p.2) := by
      rw [hKeq]
      dsimp only [J, K] at *
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hm.le hmass]
    have h := mul_le_mul_of_nonneg_right hbound hpos.le
    nlinarith
  · have hzero : K p.1 p.2 = 0 := le_antisymm (le_of_not_gt hpos)
      (IndependentAtomCopy.positiveBody_mem Y E hY1 p.1 p.2).1
    rw [hzero]
    simp
theorem private_positive_body_trace (S : SelectedHighLowStructure W m) (r u : S.I)
    (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 =
        if S.ρ p.2 = r.val ∨ S.ρ p.2 = u.val then 0 else 1)
    (hb : μ.real {x | S.ρ x = u.val} ≤ 2 * (c - m * d) + m)
    (hpositive : 0 < ∫ p : Ω × Ω,
      (IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
        ({x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val}) p.1 p.2) ^ 2 ∂μ.prod μ) :
    (μ.real {x | S.ρ x = r.val} + (2 * (c - m * d) + m) -
      μ.real {x | S.ρ x = u.val}) ^ 2 ≤
        2 * (∫ p : Ω × Ω,
          (IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m)
            ({x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val}) p.1 p.2) ^ 2 ∂μ.prod μ) := by
  let G := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I := {x | S.ρ x = r.val}
  let P := {x | S.ρ x = u.val}
  let E := I ∪ P
  let U := Eᶜ \ S.rootNeighborhood u
  let β := S.rootChargeRow u
  let K := IndependentAtomCopy.positiveBody Y E
  let J := IndependentAtomCopy.missingBody G E
  have hE : MeasurableSet E :=
    (S.hfibers r.val r.property).1.union (S.hfibers u.val u.property).1
  have hY1 : ∀ x y, Y x y ≤ 1 := fun x y =>
    (PhysicalRepresentative.charge_mem_Icc W m x y).2
  have hbonus : ∀ᵐ p ∂μ.prod μ,
      U.indicator (fun _ => (1 : ℝ)) p.1 * β p.2 +
        β p.1 * U.indicator (fun _ => (1 : ℝ)) p.2 ≤ 1 := by
    have hz := S.rootChargeRow_zero_off_neighborhood u hW hd hgap
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz,
      Measure.quasiMeasurePreserving_snd.ae hz] with p hx hy
    by_cases hxu : p.1 ∈ U <;> by_cases hyu : p.2 ∈ U
    · simp [hxu, hyu, show β p.1 = 0 from hx hxu.2, show β p.2 = 0 from hy hyu.2]
    · simpa [hxu, hyu] using (S.rootChargeRow_mem_Icc u p.2).2
    · simpa [hxu, hyu] using (S.rootChargeRow_mem_Icc u p.1).2
    · simp [hxu, hyu]
  have hrow : ∀ᵐ p ∂μ.prod μ,
      μ.real I * (K p.1 p.2) ^ 2 +
        ((2 * (c - m * d) + m) - μ.real P) * K p.1 p.2 ≤
      K p.1 p.2 * (KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
        KernelOperator.composedKernel (μ := μ) J K p.2 p.1) := by
    filter_upwards [S.ae_private_positive_body_row r u hru hW hd hgap hprivate, hbonus]
      with p hp hb
    have hK0 := (IndependentAtomCopy.positiveBody_mem Y E hY1 p.1 p.2).1
    have hmul := mul_le_mul_of_nonneg_left hb (measureReal_nonneg (μ := μ) (s := P))
    have hmulK := mul_le_mul_of_nonneg_left hmul hK0
    dsimp only [I, P, E, U, β, K, J, Y, G] at *
    nlinarith
  have horth : (∫ p : Ω × Ω, J p.1 p.2 * K p.1 p.2 ∂μ.prod μ) = 0 := by
    calc
      _ = ∫ _p : Ω × Ω, (0 : ℝ) ∂μ.prod μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun p => IndependentAtomCopy.missingBody_positiveBody_mul
          G Y E (PhysicalRepresentative.charge_zero_of_nonedge W m) p.1 p.2)
      _ = 0 := integral_zero _ _
  have htrace := KernelOperator.copy_row_trace_bound K J
    (IndependentAtomCopy.measurable_positiveBody Y (PhysicalRepresentative.measurable_charge W m)
      E hE)
    (IndependentAtomCopy.measurable_missingBody G (PhysicalRepresentative.measurable_adjacency W m)
      E hE)
    (IndependentAtomCopy.positiveBody_mem Y E hY1)
    (fun x y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (IndependentAtomCopy.missingBody_mem G E x y).1]
      exact (IndependentAtomCopy.missingBody_mem G E x y).2)
    (IndependentAtomCopy.positiveBody_symm Y E (PhysicalRepresentative.charge_symm W m))
    (μ.real I) ((2 * (c - m * d) + m) - μ.real P) (sub_nonneg.mpr hb)
    (add_nonneg measureReal_nonneg (sub_nonneg.mpr hb)) hpositive horth hrow
  convert htrace using 1
  ring
theorem private_positive_body_strict_trace (S : SelectedHighLowStructure W m) (r u : S.I)
    (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 =
        if S.ρ p.2 = r.val ∨ S.ρ p.2 = u.val then 0 else 1)
    (hb : μ.real {x | S.ρ x = u.val} ≤ 2 * (c - m * d) + m)
    (hgamma : 2 * (c - m * d) + m < μ.real {x | S.ρ x = r.val})
    (hpositive : 0 < ∫ p : Ω × Ω,
      (IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
        ({x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val}) p.1 p.2) ^ 2 ∂μ.prod μ) :
    3 * (μ.real {x | S.ρ x = r.val}) ^ 2 +
      2 * μ.real {x | S.ρ x = r.val} * (2 * (c - m * d) + m) +
      (2 * (c - m * d) + m) ^ 2 < 2 * (1 - 2 * d) := by
  have htrace := S.private_positive_body_trace r u hru hW hd hgap hprivate hb hpositive
  have hinventory := S.private_body_missing_inventory r u hru hW hd hgap hprivate
  have hbpos : 0 < μ.real {x | S.ρ x = u.val} :=
    ENNReal.toReal_pos (S.hfibers u.val u.property).2.1.ne' (measure_ne_top μ _)
  have hpos := mul_pos hbpos (sub_pos.mpr hgamma)
  have hτ : 0 ≤ μ.real {x | S.ρ x = u.val} *
      μ.real (({x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val})ᶜ \ S.rootNeighborhood u) :=
    mul_nonneg hbpos.le measureReal_nonneg
  nlinarith [sq_nonneg (μ.real {x | S.ρ x = u.val})]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
