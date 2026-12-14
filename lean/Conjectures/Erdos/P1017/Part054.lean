import Conjectures.Erdos.P1017.Part053

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedE2PrivateSourceCover
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem exists_fiber_of_ae_pair_same
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (U : Set Ω) (hUpos : 0 < μ U)
    (ρ : Ω → ι) (I : Set ι)
    (hpair : ∀ᵐ p ∂(μ.restrict U).prod (μ.restrict U),
      ∃ i ∈ I, ρ p.1 = i ∧ ρ p.2 = i) :
    ∃ i ∈ I, ∀ᵐ x ∂μ.restrict U, ρ x = i := by
  have hsections := Measure.ae_ae_of_ae_prod hpair
  obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hUpos.ne' hsections
  obtain ⟨y, _, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hUpos.ne' hx
  obtain ⟨i, hi, hxi, _⟩ := hy
  refine ⟨i, hi, ?_⟩
  filter_upwards [hx] with z hz
  obtain ⟨j, _, hxj, hzj⟩ := hz
  have hji : j = i := hxj.symm.trans hxi
  exact hzj.trans hji
private theorem integral_source_cover_of_low_subset
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (C A U : Set Ω) (hA : MeasurableSet A)
    (hU : MeasurableSet U) (hAC : A ⊆ C) (hUA : U ⊆ A)
    (hUpos : 0 < μ U) (f : Ω → ℝ) (hf : Integrable f μ)
    (ζ : ℝ)
    (hnonneg : ∀ᵐ x ∂μ.restrict U, 0 ≤ f x)
    (hlow : ∀ x ∈ U, f x < ζ / 2)
    (hrest : ∀ x ∈ C \ U, ζ / 2 ≤ f x)
    (hpair : ∀ᵐ y ∂μ.restrict (C \ A),
      ∀ᵐ x ∂μ.restrict U, ζ ≤ f x + f y) :
    ζ * min (μ.real C / 2) (μ.real C - μ.real A) ≤ ∫ x in C, f x ∂μ := by
  let s := μ.real C
  let σ := μ.real A
  let v := μ.real U
  let a := (∫ x in U, f x ∂μ) / v
  have hv : 0 < v := ENNReal.toReal_pos hUpos.ne' (measure_ne_top μ U)
  have hU_nonneg : 0 ≤ ∫ x in U, f x ∂μ := integral_nonneg_of_ae hnonneg
  have ha0 : 0 ≤ a := div_nonneg hU_nonneg hv.le
  have ha_le : a ≤ ζ / 2 := by
    have hi : (∫ x in U, f x ∂μ) ≤ (∫ x in U, ζ / 2 ∂μ) := by
      apply integral_mono_ae hf.restrict (integrable_const _)
      filter_upwards [ae_restrict_mem hU] with x hx
      exact (hlow x hx).le
    rw [setIntegral_const] at hi
    dsimp only [a]
    exact (div_le_iff₀ hv).mpr (by simpa only [smul_eq_mul, v, mul_comm] using hi)
  have hrest_a : ∀ᵐ x ∂μ.restrict (A \ U), a ≤ f x := by
    filter_upwards [ae_restrict_mem (hA.diff hU)] with x hx
    exact ha_le.trans (hrest x ⟨hAC hx.1, hx.2⟩)
  have hA_low : a * σ ≤ ∫ x in A, f x ∂μ := by
    have hi : (∫ x in A \ U, a ∂μ) ≤ (∫ x in A \ U, f x ∂μ) :=
      integral_mono_ae (integrable_const _) hf.restrict hrest_a
    rw [setIntegral_const, measureReal_sdiff hUA hU,
      setIntegral_sdiff hU hf.restrict hUA] at hi
    simp only [smul_eq_mul] at hi
    have hdiv : (∫ x in U, f x ∂μ) = a * v := by
      dsimp only [a]
      field_simp
    linarith only [hi, hdiv]
  have hpair_mean : ∀ᵐ y ∂μ.restrict (C \ A), ζ - a ≤ f y := by
    filter_upwards [hpair] with y hy
    have hi : (∫ x in U, ζ ∂μ) ≤ (∫ x in U, f x + f y ∂μ) := by
      apply integral_mono_ae (integrable_const _) (hf.restrict.add (integrable_const _))
      exact hy
    rw [setIntegral_const, integral_add hf.restrict (integrable_const _),
      setIntegral_const] at hi
    simp only [smul_eq_mul] at hi
    have hdiv : (∫ x in U, f x ∂μ) = a * v := by
      dsimp only [a]
      field_simp
    dsimp only [v] at hi hdiv
    have hv' : 0 < μ.real U := hv
    nlinarith only [hi, hdiv, hv']
  have houtside : (ζ - a) * (s - σ) ≤ ∫ x in C \ A, f x ∂μ := by
    have hi : (∫ x in C \ A, ζ - a ∂μ) ≤ (∫ x in C \ A, f x ∂μ) :=
      integral_mono_ae (integrable_const _) hf.restrict hpair_mean
    rw [setIntegral_const, measureReal_sdiff hAC hA] at hi
    simp only [smul_eq_mul] at hi
    nlinarith only [hi]
  have hwhole : (∫ x in C, f x ∂μ) =
      (∫ x in A, f x ∂μ) + (∫ x in C \ A, f x ∂μ) := by
    have hi := setIntegral_sdiff hA hf.restrict hAC
    linarith only [hi]
  have hσs : σ ≤ s := measureReal_mono hAC
  have hmin : ζ * min (s / 2) (s - σ) ≤ a * σ + (ζ - a) * (s - σ) := by
    by_cases hsmall : σ ≤ s / 2
    · have hmin' : min (s / 2) (s - σ) = s / 2 := min_eq_left (by linarith)
      rw [hmin']
      nlinarith only [ha0, ha_le, hsmall]
    · have hmin' : min (s / 2) (s - σ) = s - σ := min_eq_right (by linarith)
      rw [hmin']
      nlinarith only [ha0, hsmall]
  rw [hwhole]
  linarith only [hA_low, houtside, hmin]
private theorem tupleCharge_private_three {Ω : Type*} (Y : Ω → Ω → ℝ)
    (x y z : Ω) (hxy : Y x y = Y y x) (hxz : Y x z = Y z x)
    (hyz : Y y z = Y z y) :
    FiniteArity.tupleCharge Y ![x, y, z] = Y x y + Y x z + Y y z := by
  simp [FiniteArity.tupleCharge, FiniteArity.pairCharge,
    FiniteArity.crossSum, Fin.sum_univ_succ, hxy, hxz, hyz]
  ring
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
def twoCenterPrivateDeficit (S : SelectedHighLowStructure W m) (r u : S.I) (x : Ω) : ℝ :=
  S.headPairing r u - r.val x - u.val x
def twoCenterPrivateThreshold (S : SelectedHighLowStructure W m) (r u : S.I) : ℝ :=
  2 * S.headPairing r u - 1 + 3 * m
def twoCenterPrivateLow (S : SelectedHighLowStructure W m) (r u : S.I) : Set Ω :=
  S.twoCenterPrivate r u ∩
    {x | S.twoCenterPrivateDeficit r u x < S.twoCenterPrivateThreshold r u / 2}
theorem ReverseRecovery.measurableSet_twoCenterPrivateLow
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (R : S.ReverseRecovery) (r u : S.I) (hp : R.plateau = {r, u}) :
    MeasurableSet (S.twoCenterPrivateLow r u) := by
  have hdef : Measurable (S.twoCenterPrivateDeficit r u) := by
    unfold twoCenterPrivateDeficit
    fun_prop (disch := infer_instance)
  exact (R.measurableSet_twoCenter_patterns r u hp).1.inter
    (measurableSet_lt hdef measurable_const)
theorem ae_private_cross_adjacency_one (r u : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.twoCenterPrivate r u →
      p.2 ∈ S.twoCenterPrivate r u →
      (∀ k ∈ S.I, S.ρ p.1 = k → S.ρ p.2 ≠ k) →
        adjacencyKernel W p.1 p.2 = 1 := by
  filter_upwards [hW.moment_mem, hW.complementary, S.hcoverage, S.hrelation]
    with p hmem hcomp hcover hrel hx hy hdiff
  have hpositive : 0 < shiftedKernel W m p.1 p.2 := by
    apply lt_of_le_of_ne hmem.1
    intro hzero
    rcases hcover hzero.symm with ⟨k, hk, hpk, hqk⟩ | hZ
    · exact hdiff k hk hpk hqk
    · rcases hrel hZ with h | h
      · exact disjoint_left.mp S.hpartition.2.2.2.2.1 hy.1.1.1 h.2.1
      · exact disjoint_left.mp S.hpartition.2.2.2.2.1 hx.1.1.1 h.2.1
  have hzero := (mul_eq_zero.mp hcomp).resolve_right (ne_of_gt hpositive)
  change 1 - adjacencyKernel W p.1 p.2 = 0 at hzero
  linarith only [hzero]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem ReverseRecovery.ae_private_pair_deficit_cover
    (R : S.ReverseRecovery) (r u : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u}) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.twoCenterPrivate r u →
      p.2 ∈ S.twoCenterPrivate r u →
      (∀ k ∈ S.I, S.ρ p.1 = k → S.ρ p.2 ≠ k) →
        S.twoCenterPrivateThreshold r u ≤
          S.twoCenterPrivateDeficit r u p.1 + S.twoCenterPrivateDeficit r u p.2 := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let Iu : Set Ω := {x | S.ρ x = u.val}
  have hu : u ∈ R.plateau := by rw [hp]; simp
  have hIupos : 0 < μ Iu := (S.hfibers u.val u.property).2.1
  have hs := hW.strict_gap_structure hd hgap
  have hfull := PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic
  have hrows : ∀ᵐ z ∂μ.restrict Iu,
      (adjacencyKernel W z =ᵐ[μ] fun x => if 0 < u.val x then 1 else 0) ∧
      (chargeKernel W z =ᵐ[μ] fun x => u.val x + m * (if 0 < u.val x then 1 else 0)) := by
    simpa only [Iu] using
      ((S.hfibers u.val u.property).2.2.2.rows.mono (fun _ hx => hx.2))
  have hevent : ∀ᵐ p ∂μ.prod μ,
      Y p.1 p.2 = chargeKernel W p.1 p.2 ∧
      adjacencyKernel W p.1 p.2 = (if A p.1 p.2 = true then 1 else 0) := by
    filter_upwards [PhysicalRepresentative.charge_ae_eq W m hs.strict_support,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support]
      with p hpY hpA
    exact ⟨hpY, hpA⟩
  have htest : ∀ᵐ v ∂Measure.pi (fun _ : Fin 3 => μ),
      FiniteArity.TupleClique A v → FiniteArity.tupleCharge Y v ≤ 1 := hfull 3
  have htrip : ∀ᵐ v ∂Measure.pi (fun _ : Fin 3 => μ),
      (FiniteArity.TupleClique A v → FiniteArity.tupleCharge Y v ≤ 1) ∧
      ∀ i j, i ≠ j →
        Y (v i) (v j) = chargeKernel W (v i) (v j) ∧
        adjacencyKernel W (v i) (v j) =
          (if A (v i) (v j) = true then 1 else 0) :=
    htest.and (FiniteArity.ae_all_pairs μ 3 _ hevent)
  have hroot := FiniteArity.ae_root_sections μ 2 _ htrip
  obtain ⟨z, hzIu, hzrows, hzroot⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hIupos.ne'
      (hrows.and (ae_restrict_of_ae hroot))
  have hpairSection : ∀ᵐ p ∂μ.prod μ,
      (FiniteArity.TupleClique A ![z, p.1, p.2] →
        FiniteArity.tupleCharge Y ![z, p.1, p.2] ≤ 1) ∧
      ∀ i j, i ≠ j →
        Y (![z, p.1, p.2] i) (![z, p.1, p.2] j) =
          chargeKernel W (![z, p.1, p.2] i) (![z, p.1, p.2] j) ∧
        adjacencyKernel W (![z, p.1, p.2] i) (![z, p.1, p.2] j) =
          (if A (![z, p.1, p.2] i) (![z, p.1, p.2] j) = true then 1 else 0) := by
    have hmp := MeasurePreserving.symm (MeasurableEquiv.finTwoArrow (α := Ω))
      (measurePreserving_finTwoArrow μ)
    have hvec (p : Ω × Ω) :
        Fin.cons z ((MeasurableEquiv.finTwoArrow (α := Ω)).symm p) =
          ![z, p.1, p.2] := by
      ext i
      fin_cases i <;> rfl
    filter_upwards [hmp.quasiMeasurePreserving.ae hzroot] with p hp
    simpa only [hvec] using hp
  filter_upwards [hpairSection, Measure.quasiMeasurePreserving_fst.ae hzrows.1,
    Measure.quasiMeasurePreserving_snd.ae hzrows.1,
    Measure.quasiMeasurePreserving_fst.ae hzrows.2,
    Measure.quasiMeasurePreserving_snd.ae hzrows.2,
    S.ae_private_cross_adjacency_one r u hW,
    hW.moment_mem,
    Measure.quasiMeasurePreserving_fst.ae R.ae_plateau_not_high,
    Measure.quasiMeasurePreserving_snd.ae R.ae_plateau_not_high]
    with p htr hA₁ hA₂ hY₁ hY₂ hxy hK hn₁ hn₂ hx hy hdiff
  have hxu : 0 < u.val p.1 := by
    have hneq : S.ρ p.1 ≠ u.val := by
      intro heq
      exact hn₁ (mem_iUnion₂.mpr ⟨u, hu, heq⟩) hx.1.1.1
    exact lt_of_not_ge (fun h => hx.2 ⟨hneq, h⟩)
  have hyu : 0 < u.val p.2 := by
    have hneq : S.ρ p.2 ≠ u.val := by
      intro heq
      exact hn₂ (mem_iUnion₂.mpr ⟨u, hu, heq⟩) hy.1.1.1
    exact lt_of_not_ge (fun h => hy.2 ⟨hneq, h⟩)
  have hxyA : A p.1 p.2 = true := by
    have heq : adjacencyKernel W p.1 p.2 =
        (if A p.1 p.2 = true then (1 : ℝ) else 0) := (htr.2 1 2 (by decide)).2
    rw [hxy hx hy hdiff] at heq
    by_contra hn
    have hf : A p.1 p.2 = false := Bool.eq_false_iff.mpr hn
    simp [hf] at heq
  have hzxA : A z p.1 = true := by
    have heq : adjacencyKernel W z p.1 =
        (if A z p.1 = true then (1 : ℝ) else 0) := (htr.2 0 1 (by decide)).2
    rw [hA₁, ite_eq_left hxu] at heq
    by_contra hn
    have hf : A z p.1 = false := Bool.eq_false_iff.mpr hn
    simp [hf] at heq
  have hzyA : A z p.2 = true := by
    have heq : adjacencyKernel W z p.2 =
        (if A z p.2 = true then (1 : ℝ) else 0) := (htr.2 0 2 (by decide)).2
    rw [hA₂, ite_eq_left hyu] at heq
    by_contra hn
    have hf : A z p.2 = false := Bool.eq_false_iff.mpr hn
    simp [hf] at heq
  have hclique : FiniteArity.TupleClique A ![z, p.1, p.2] := by
    have hxzA : A p.1 z = true := by
      simpa [A, PhysicalRepresentative.adjacency_symm] using hzxA
    have hyzA : A p.2 z = true := by
      simpa [A, PhysicalRepresentative.adjacency_symm] using hzyA
    have hyxA : A p.2 p.1 = true := by
      simpa [A, PhysicalRepresentative.adjacency_symm] using hxyA
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp <;>
      first | exact hxyA | exact hyxA | exact hzxA | exact hzyA |
        exact hxzA | exact hyzA | exact False.elim (hij rfl)
  have hbound := htr.1 hclique
  rw [tupleCharge_private_three Y z p.1 p.2
    (PhysicalRepresentative.charge_symm W m z p.1)
    (PhysicalRepresentative.charge_symm W m z p.2)
    (PhysicalRepresentative.charge_symm W m p.1 p.2)] at hbound
  have hYzx : Y z p.1 = u.val p.1 + m := by
    have heq : Y z p.1 = chargeKernel W z p.1 := by
      simpa using (htr.2 0 1 (by decide)).1
    rw [heq, hY₁, ite_eq_left hxu]
    ring
  have hYzy : Y z p.2 = u.val p.2 + m := by
    have heq : Y z p.2 = chargeKernel W z p.2 := by
      simpa using (htr.2 0 2 (by decide)).1
    rw [heq, hY₂, ite_eq_left hyu]
    ring
  have hYxy : Y p.1 p.2 = shiftedKernel W m p.1 p.2 + m := by
    have heq : Y p.1 p.2 = chargeKernel W p.1 p.2 := by
      simpa using (htr.2 1 2 (by decide)).1
    rw [heq]
    change chargeKernel W p.1 p.2 = shiftedKernel W m p.1 p.2 + m
    rw [shiftedKernel, shiftedMoment_eq]
    change chargeKernel W p.1 p.2 =
      chargeKernel W p.1 p.2 - m * adjacencyKernel W p.1 p.2 + m
    rw [hxy hx hy hdiff]
    ring
  dsimp only [twoCenterPrivateThreshold, twoCenterPrivateDeficit]
  have hrx : r.val p.1 ≤ 0 := hx.1.2.2
  have hry : r.val p.2 ≤ 0 := hy.1.2.2
  have hK0 : 0 ≤ shiftedKernel W m p.1 p.2 := hK.1
  linarith only [hbound, hYzx, hYzy, hYxy, hrx, hry, hK0]
theorem ReverseRecovery.ae_private_low_pair_same
    (R : S.ReverseRecovery) (r u : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u}) :
    ∀ᵐ p ∂(μ.restrict (S.twoCenterPrivateLow r u)).prod
      (μ.restrict (S.twoCenterPrivateLow r u)),
      ∃ k ∈ S.I, S.ρ p.1 = k ∧ S.ρ p.2 = k := by
  let U := S.twoCenterPrivateLow r u
  have hU : MeasurableSet U := R.measurableSet_twoCenterPrivateLow r u hp
  have hle : (μ.restrict U).prod (μ.restrict U) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hpair := ae_mono hle (R.ae_private_pair_deficit_cover r u hW hd hgap hp)
  have hmem : ∀ᵐ p ∂(μ.restrict U).prod (μ.restrict U), p.1 ∈ U ∧ p.2 ∈ U :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hU)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hU))
  filter_upwards [hpair, hmem] with p hp hm
  by_contra hnot
  have hdiff : ∀ k ∈ S.I, S.ρ p.1 = k → S.ρ p.2 ≠ k := by
    intro k hk hx hy
    exact hnot ⟨k, hk, hx, hy⟩
  have hbound := hp hm.1.1 hm.2.1 hdiff
  have hlowx : S.twoCenterPrivateDeficit r u p.1 <
      S.twoCenterPrivateThreshold r u / 2 := hm.1.2
  have hlowy : S.twoCenterPrivateDeficit r u p.2 <
      S.twoCenterPrivateThreshold r u / 2 := hm.2.2
  linarith
theorem ReverseRecovery.exists_private_low_fiber
    (R : S.ReverseRecovery) (r u : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u})
    (hpos : 0 < μ (S.twoCenterPrivateLow r u)) :
    ∃ k : S.I, ∀ᵐ x ∂μ.restrict (S.twoCenterPrivateLow r u), S.ρ x = k.val := by
  obtain ⟨k, hk, hfiber⟩ := exists_fiber_of_ae_pair_same
    (S.twoCenterPrivateLow r u) hpos S.ρ S.I
    (R.ae_private_low_pair_same r u hW hd hgap hp)
  exact ⟨⟨k, hk⟩, hfiber⟩
theorem ReverseRecovery.private_source_deficit_integral_ge
    (R : S.ReverseRecovery) (r u : S.I) (hru : r ≠ u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u})
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m)
    (hdegree0 : ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
      (1 / 2 : ℝ) • (S.normalizedHead r + S.normalizedHead u) -
        Lp.const 2 μ (1 : ℝ)⟫ < 0)
    (hζ : 0 ≤ S.twoCenterPrivateThreshold r u) (L : ℝ)
    (hmax : ∀ k : S.I,
      μ.real (S.twoCenterPrivate r u ∩ {x | S.ρ x = k.val}) ≤ L) :
    S.twoCenterPrivateThreshold r u *
      max 0 (min (μ.real (S.twoCenterPrivate r u) / 2)
        (μ.real (S.twoCenterPrivate r u) - L)) ≤
        ∫ x in S.twoCenterPrivate r u, S.twoCenterPrivateDeficit r u x ∂μ := by
  let C := S.twoCenterPrivate r u
  let U := S.twoCenterPrivateLow r u
  let f := S.twoCenterPrivateDeficit r u
  let ζ := S.twoCenterPrivateThreshold r u
  have hC : MeasurableSet C := (R.measurableSet_twoCenter_patterns r u hp).1
  have hU : MeasurableSet U := R.measurableSet_twoCenterPrivateLow r u hp
  have hUC : U ⊆ C := inter_subset_left
  have hf : Integrable f μ := by
    have hr : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
    have hu : Integrable (u.val : Ω → ℝ) μ := (Lp.memLp u.val).integrable (by norm_num)
    exact ((integrable_const _).sub hr).sub hu
  have hnonneg : ∀ᵐ x ∂μ.restrict C, 0 ≤ f x := by
    simpa only [f, C, twoCenterPrivateDeficit] using
      R.ae_private_head_deficit_nonnegative r u hru hW hd hgap hp hintercept hdegree0
  by_cases hUpos : 0 < μ U
  · obtain ⟨k, hk⟩ := R.exists_private_low_fiber r u hW hd hgap hp hUpos
    let A₀ := C ∩ {x | S.ρ x = k.val}
    let A := A₀ ∪ U
    have hA₀ : MeasurableSet A₀ := hC.inter (S.hfibers k.val k.property).1
    have hA : MeasurableSet A := hA₀.union hU
    have hAC : A ⊆ C := union_subset (inter_subset_left) hUC
    have hUA : U ⊆ A := subset_union_right
    have hU_A₀ : ∀ᵐ x ∂μ, x ∈ U → x ∈ A₀ := by
      apply (ae_restrict_iff' hU).mp
      filter_upwards [hk, ae_restrict_mem hU] with x hx hmem
      exact ⟨hmem.1, hx⟩
    have hAeq : A =ᵐ[μ] A₀ := by
      filter_upwards [hU_A₀] with x hx

      constructor
      · intro h
        exact h.elim id (hx)
      · exact Or.inl
    have hAmass : μ.real A = μ.real A₀ :=
      congrArg ENNReal.toReal (measure_congr hAeq)
    have hAmass_le : μ.real A ≤ L := hAmass.trans_le (hmax k)
    have hnonnegU : ∀ᵐ x ∂μ.restrict U, 0 ≤ f x := by
      exact ae_mono (Measure.restrict_mono hUC le_rfl) hnonneg
    have hlow : ∀ x ∈ U, f x < ζ / 2 := fun _ hx => hx.2
    have hrest : ∀ x ∈ C \ U, ζ / 2 ≤ f x := by
      intro x hx
      exact le_of_not_gt (fun h => hx.2 ⟨hx.1, h⟩)
    have hpair : ∀ᵐ y ∂μ.restrict (C \ A),
        ∀ᵐ x ∂μ.restrict U, ζ ≤ f x + f y := by
      have hle : (μ.restrict (C \ A)).prod (μ.restrict U) ≤ μ.prod μ :=
        Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
      have hcover := ae_mono hle (R.ae_private_pair_deficit_cover r u hW hd hgap hp)
      have hmemY : ∀ᵐ p ∂(μ.restrict (C \ A)).prod (μ.restrict U), p.1 ∈ C \ A :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (hC.diff hA))
      have hmemX : ∀ᵐ p ∂(μ.restrict (C \ A)).prod (μ.restrict U), p.2 ∈ U :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hU)
      have htagX : ∀ᵐ p ∂(μ.restrict (C \ A)).prod (μ.restrict U), S.ρ p.2 = k.val :=
        Measure.quasiMeasurePreserving_snd.ae hk
      have hprod : ∀ᵐ p ∂(μ.restrict (C \ A)).prod (μ.restrict U),
          ζ ≤ f p.2 + f p.1 := by
        filter_upwards [hcover, hmemY, hmemX, htagX]
          with p hc hy hx htag
        have hdiff : ∀ j ∈ S.I, S.ρ p.1 = j → S.ρ p.2 ≠ j := by
          intro j hj hjy hjx
          have hjk : j = k.val := hjx.symm.trans htag
          exact hy.2 (Or.inl ⟨hy.1, hjy.trans hjk⟩)
        simpa only [f, ζ, add_comm] using hc hy.1 hx.1 hdiff
      exact Measure.ae_ae_of_ae_prod hprod
    have hbound := integral_source_cover_of_low_subset C A U hA hU hAC hUA
      hUpos f hf ζ hnonnegU hlow hrest hpair
    have hA_le_C : μ.real A ≤ μ.real C := measureReal_mono hAC
    have hmin_nonneg : 0 ≤ min (μ.real C / 2) (μ.real C - μ.real A) :=
      le_min (by positivity) (sub_nonneg.mpr hA_le_C)
    have hmin_mono : min (μ.real C / 2) (μ.real C - L) ≤
        min (μ.real C / 2) (μ.real C - μ.real A) :=
      min_le_min le_rfl (sub_le_sub_left hAmass_le _)
    have hmax_le : max 0 (min (μ.real C / 2) (μ.real C - L)) ≤
        min (μ.real C / 2) (μ.real C - μ.real A) :=
      max_le hmin_nonneg hmin_mono
    exact (mul_le_mul_of_nonneg_left hmax_le hζ).trans hbound
  · have hUzero : μ U = 0 := le_antisymm (le_of_not_gt hUpos) zero_le
    have hnotU : ∀ᵐ x ∂μ, x ∉ U := measure_eq_zero_iff_ae_notMem.mp hUzero
    have hrest : ∀ᵐ x ∂μ.restrict C, ζ / 2 ≤ f x := by
      filter_upwards [ae_restrict_of_ae hnotU, ae_restrict_mem hC]
        with x hx hmem
      exact le_of_not_gt (fun h => hx ⟨hmem, h⟩)
    have hhalf : ζ * (μ.real C / 2) ≤ ∫ x in C, f x ∂μ := by
      have hi : (∫ x in C, ζ / 2 ∂μ) ≤ (∫ x in C, f x ∂μ) :=
        integral_mono_ae (integrable_const _) hf.restrict hrest
      rw [setIntegral_const] at hi
      simp only [smul_eq_mul] at hi
      nlinarith only [hi]
    have htarget : max 0 (min (μ.real C / 2) (μ.real C - L)) ≤ μ.real C / 2 :=
      max_le (by positivity) (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_left htarget hζ).trans hhalf
theorem ReverseRecovery.e2_private_source_deficit_integral_ge
    (R : S.ReverseRecovery) (r u : S.I) (hru : r ≠ u) {d c q : ℝ}
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hp : R.plateau = {r, u})
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m)
    (hζ : 0 ≤ S.twoCenterPrivateThreshold r u) (L : ℝ)
    (hmax : ∀ k : S.I,
      μ.real (S.twoCenterPrivate r u ∩ {x | S.ρ x = k.val}) ≤ L) :
    S.twoCenterPrivateThreshold r u *
      max 0 (min (μ.real (S.twoCenterPrivate r u) / 2)
        (μ.real (S.twoCenterPrivate r u) - L)) ≤
        ∫ x in S.twoCenterPrivate r u, S.twoCenterPrivateDeficit r u x ∂μ := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem hq
  exact R.private_source_deficit_integral_ge r u hru hW hd hgap hp hintercept
    (R.e2_mean_head_degree_inner_neg r u hru hW hq hdq hgap hglobal hp)
    hζ L hmax
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedE2PrivateCapacity
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem inner_eq_integral_mul (f g : Lp ℝ 2 μ) :
    ⟪f, g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by simp only [RCLike.inner_apply, conj_trivial]; ring)
theorem retained_direction_head_pairing_nonnegative
    (r u : S.I) (hru : r ≠ u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u})
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m)
    (hdegree0 : ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
      (1 / 2 : ℝ) • (S.normalizedHead r + S.normalizedHead u) -
        Lp.const 2 μ (1 : ℝ)⟫ < 0) :
    0 ≤ KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m)
      (((1 / 2 : ℝ) • (S.normalizedHead r + S.normalizedHead u) -
        Lp.const 2 μ (1 : ℝ) : Lp ℝ 2 μ) : Ω → ℝ)
      (MissingFlow.direction μ
        (MissingFlow.sourceSlice (S.reverseCompulsorySource R.plateau)ᶜ R.flow)) := by
  let a := S.normalizedHead r
  let b := S.normalizedHead u
  let e := Lp.const 2 μ (1 : ℝ)
  let f : Lp ℝ 2 μ := (1 / 2 : ℝ) • (a + b) - e
  let ν := 2 * (c - m * d)
  let B := schurForm W m
  let q := MissingFlow.sourceSlice (S.reverseCompulsorySource R.plateau)ᶜ R.flow
  let v := MissingFlow.direction μ q
  have hq : Integrable q (μ.prod μ) :=
    MissingFlow.integrable_sourceSlice R.isFullReverseFlow.integrable R.measurableSet_source.compl
  have hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p :=
    MissingFlow.nonnegative_sourceSlice R.isFullReverseFlow.nonnegative _
  have hv : Integrable v μ := MissingFlow.integrable_direction hq
  have hvm : (∫ x, v x ∂μ) = 0 := MissingFlow.integral_direction hq
  have hf : Integrable (f : Ω → ℝ) μ := (Lp.memLp f).integrable (by norm_num)
  have hfa : ⟪e, a⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact KernelOperator.normalizedSetL2_integral _ _ (S.hfibers r.val r.property).2.1
  have hfb : ⟪e, b⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact KernelOperator.normalizedSetL2_integral _ _ (S.hfibers u.val u.property).2.1
  have hee : ⟪e, e⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, KernelOperator.constant_one_norm]
    norm_num
  have hfm : (∫ x, f x ∂μ) = 0 := by
    rw [← KernelOperator.inner_constant_one]
    change ⟪e, f⟫ = 0
    simp only [f, inner_sub_right, real_inner_smul_right, inner_add_right, hfa, hfb, hee]
    ring
  have hκ : 2 * ν ≤ B a b :=
    R.headPairing_ge_two_stationary r u hru hW hd hgap hp hintercept
  have haa : B a a = 0 := S.schurForm_head_self r
  have hbb : B b b = 0 := S.schurForm_head_self u
  have hsym : ∀ x y, B x y = B y x := fun x y => schurForm_symm x y
  have haν : B e a = ν := S.schurForm_constant_head r hW
  have hbν : B e b = ν := S.schurForm_constant_head u hW
  have heν : B e e = ν := schurForm_constant_self hW
  have henergyF : 0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) f := by
    have heq : B f f = B a b / 2 - ν := by
      simp only [f, map_sub, map_add, map_smul, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [haa, hbb, hsym b a, haν, hbν, heν, hsym a e, hsym b e, haν, hbν]
      ring
    have hnonneg : 0 ≤ B f f := by rw [heq]; linarith
    rw [show B f f = KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) f from
      schurForm_eq_kernelPairing f f] at hnonneg
    exact hnonneg
  have henergyV : 0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) v :=
    R.isFullReverseFlow.sourceSlice_energy_nonnegative hW hd hgap R.measurableSet_source.compl
  by_cases hpos : 0 < ∫ p, q p ∂μ.prod μ
  · let g := adjacencyOperator W e
    have hgBound : g ∈ KernelOperator.boundedL2Submodule μ :=
      KernelOperator.operator_range_bounded _ _ _ _ _
    obtain ⟨Cg, _, hgBound⟩ := hgBound
    have hvdeg : (∫ x, g x * v x ∂μ) < 0 :=
      MissingFlow.degree_pairing_neg hq hq0 hpos g (Lp.memLp g).aestronglyMeasurable
        hgBound ((R.isFullReverseFlow.sourceSlice_oriented_support _).mono
          (fun _ hx hne => (hx hne).2))
    have hfdeg : (∫ x, g x * f x ∂μ) < 0 := by
      rw [← inner_eq_integral_mul]
      exact hdegree0
    exact (hW.integrable_degree_cone_reverse_cauchy hd hgap f v hf hv hfm hvm
      henergyF henergyV (mul_pos_of_neg_of_neg hfdeg hvdeg)).1
  · have hz : q =ᵐ[μ.prod μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hq0 hq).mp
        (le_antisymm (le_of_not_gt hpos) (integral_nonneg_of_ae hq0))
    have hvzero : v =ᵐ[μ] 0 := MissingFlow.direction_eq_zero_of_ae_zero hz
    have heq : KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m) f v = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hvzero] with p hp
      change shiftedKernel W m p.1 p.2 * f p.2 * v p.1 = 0
      rw [hp, Pi.zero_apply, mul_zero]
    rw [heq]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem kernelPairing_eq_integral_operator (f : Lp ℝ 2 μ)
    (v : Ω → ℝ) (hv : Integrable v μ) :
    KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m) f v =
      ∫ x, shiftedOperator W m f x * v x ∂μ := by
  have hf : Integrable (f : Ω → ℝ) μ := (Lp.memLp f).integrable (by norm_num)
  rw [KernelOperator.kernelPairing, integral_prod _
    (KernelOperator.integrable_kernel_bilinear (shiftedKernel_measurable W m)
      (shiftedKernel_bound W m) hf hv)]
  apply integral_congr_ae
  filter_upwards [KernelOperator.onL2_coe (shiftedKernel W m)
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m) f] with x hx
  rw [integral_mul_const]
  change KernelOperator.applyKernel (μ := μ) (shiftedKernel W m) f x * v x = _
  exact congrArg (fun z => z * v x) hx.symm
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem original_row_bounded (r : S.I) :
    r.val ∈ KernelOperator.boundedL2Submodule μ := by
  rw [← S.operator_normalizedHead r]
  exact KernelOperator.operator_range_bounded _ _ _ _ _
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem integrable_row_mul (r : S.I) (v : Ω → ℝ) (hv : Integrable v μ) :
    Integrable (fun x => r.val x * v x) μ := by
  obtain ⟨B, _, hB⟩ := original_row_bounded (S := S) r
  exact KernelOperator.integrable_bounded_mul (Lp.memLp r.val).aestronglyMeasurable hB hv
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem weighted_partition_capacity
    (H C O : Set Ω) (hH : MeasurableSet H) (hC : MeasurableSet C)
    (f w : Ω → ℝ) (ζ : ℝ) (hf : Integrable f μ) (hw : Integrable w μ)
    (hfw : Integrable (fun x => f x * w x) μ)
    (hwn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hwmean : (∫ x, w x ∂μ) = 1)
    (hHC : ∀ᵐ x ∂μ, x ∈ C → x ∉ H)
    (hheads : ∀ᵐ x ∂μ, x ∈ H → f x = 0 ∧ w x = 1)
    (hsource : ∀ᵐ x ∂μ, x ∈ C → w x = 1)
    (hother : ∀ᵐ x ∂μ, x ∈ O → ζ ≤ f x)
    (hoff : ∀ᵐ x ∂μ, x ∉ H ∪ C ∪ O → w x = 0) :
    (∫ x in C, f x ∂μ) + ζ * (1 - (μ.real H + μ.real C)) ≤
      ∫ x, f x * w x ∂μ := by
  classical
  have hiH : Integrable (H.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hH
  have hiC : Integrable (C.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hC
  have hwsub := (hw.sub hiH).sub hiC
  have hpoint : ∀ᵐ x ∂μ,
      C.indicator f x + ζ * (w x - H.indicator (fun _ => (1 : ℝ)) x -
        C.indicator (fun _ => (1 : ℝ)) x) ≤ f x * w x := by
    filter_upwards [hwn, hHC, hheads, hsource, hother, hoff]
      with x hn hd hh hc ho hz
    by_cases hxC : x ∈ C
    · have hxH : x ∉ H := hd hxC
      simp only [indicator_of_mem hxC, indicator_of_notMem hxH, hc hxC,
        sub_zero, sub_self, mul_zero, add_zero, mul_one, le_refl]
    · by_cases hxH : x ∈ H
      · obtain ⟨hfzero, hwone⟩ := hh hxH
        simp only [indicator_of_notMem hxC, indicator_of_mem hxH, hfzero,
          hwone, sub_self, mul_zero, zero_mul, zero_add, le_refl]
      · by_cases hxO : x ∈ O
        · simpa only [indicator_of_notMem hxC, indicator_of_notMem hxH,
            sub_zero, zero_add] using mul_le_mul_of_nonneg_right (ho hxO) hn
        · have hnot : x ∉ H ∪ C ∪ O := by
            simpa only [mem_union, not_or] using (And.intro (And.intro hxH hxC) hxO)
          have hzero : w x = 0 := hz hnot
          simp only [indicator_of_notMem hxC, indicator_of_notMem hxH,
            hzero, sub_zero, mul_zero, zero_add, le_refl]
  have hbound := integral_mono_ae ((hf.indicator hC).add (hwsub.const_mul ζ)) hfw hpoint
  rw [integral_add' (hf.indicator hC) (hwsub.const_mul ζ), integral_const_mul,
    integral_sub' (hw.sub hiH) hiC, integral_sub' hw hiH,
    integral_indicator hC, integral_indicator_const (1 : ℝ) hH,
    integral_indicator_const (1 : ℝ) hC, hwmean] at hbound
  simp only [smul_eq_mul, mul_one] at hbound
  convert hbound using 1
  ring
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem integrable_head_deficit_mul (r u : S.I) (κ : ℝ)
    (w : Ω → ℝ) (hw : Integrable w μ) :
    Integrable (fun x => (κ - r.val x - u.val x) * w x) μ := by
  have hi := ((hw.const_mul κ).sub (integrable_row_mul r w hw)).sub
    (integrable_row_mul u w hw)
  apply hi.congr
  exact Eventually.of_forall (fun _ => by simp only [Pi.sub_apply]; ring)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem original_row_integral (r : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    (∫ x, r.val x ∂μ) = 2 * (c - m * d) := by
  have h := S.schurForm_constant_head r hW
  rw [schurForm_symm] at h
  change ⟪shiftedOperator W m (S.normalizedHead r), Lp.const 2 μ (1 : ℝ)⟫ = _ at h
  rwa [S.operator_normalizedHead r, real_inner_comm, KernelOperator.inner_constant_one] at h
theorem retained_deficit_integral_le_original
    (r u : S.I) (hru : r ≠ u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u})
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m)
    (hdegree0 : ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
      (1 / 2 : ℝ) • (S.normalizedHead r + S.normalizedHead u) -
        Lp.const 2 μ (1 : ℝ)⟫ < 0) :
    (∫ x, (S.headPairing r u - r.val x - u.val x) * R.retainedWeight x ∂μ) ≤
      S.headPairing r u - 2 * (2 * (c - m * d)) := by
  let e := Lp.const 2 μ (1 : ℝ)
  let f₀ : Lp ℝ 2 μ := (1 / 2 : ℝ) • (S.normalizedHead r + S.normalizedHead u) - e
  let ν := 2 * (c - m * d)
  let κ := S.headPairing r u
  let q := MissingFlow.sourceSlice (S.reverseCompulsorySource R.plateau)ᶜ R.flow
  let v := MissingFlow.direction μ q
  let f : Ω → ℝ := fun x => κ - r.val x - u.val x
  have hq : Integrable q (μ.prod μ) :=
    MissingFlow.integrable_sourceSlice R.isFullReverseFlow.integrable R.measurableSet_source.compl
  have hv : Integrable v μ := MissingFlow.integrable_direction hq
  have hvm : (∫ x, v x ∂μ) = 0 := MissingFlow.integral_direction hq
  have hstationary := KernelOperator.constant_one_eigenvector_of_stationary
    (shiftedKernel W m) (by positivity) (shiftedKernel_measurable W m)
    (shiftedKernel_bound W m) _ hW.stationary
  change shiftedOperator W m e = ν • e at hstationary
  have hop : shiftedOperator W m f₀ = (1 / 2 : ℝ) • (r.val + u.val) - ν • e := by
    rw [show f₀ = (1 / 2 : ℝ) • (S.normalizedHead r + S.normalizedHead u) - e from rfl,
      map_sub, map_smul, map_add, S.operator_normalizedHead r,
      S.operator_normalizedHead u, hstationary]
  have hcoe : (shiftedOperator W m f₀ : Ω → ℝ) =ᵐ[μ]
      fun x => (r.val x + u.val x) / 2 - ν := by
    rw [hop]
    filter_upwards [Lp.coeFn_sub ((1 / 2 : ℝ) • (r.val + u.val)) (ν • e),
      Lp.coeFn_smul (1 / 2 : ℝ) (r.val + u.val), Lp.coeFn_add r.val u.val,
      Lp.coeFn_smul ν e, Lp.coeFn_const 2 μ (1 : ℝ)] with x ha hb hc hd he
    change e x = 1 at he
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at ha hb hc hd
    rw [ha, hb, hc, hd, he]
    ring
  have hpair := R.retained_direction_head_pairing_nonnegative
    r u hru hW hd hgap hp hintercept hdegree0
  change 0 ≤ KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m) f₀ v at hpair
  have hpairInt := kernelPairing_eq_integral_operator (W := W) (m := m) f₀ v hv
  obtain ⟨B, _, hB⟩ := (show shiftedOperator W m f₀ ∈
      KernelOperator.boundedL2Submodule μ from KernelOperator.operator_range_bounded _ _ _ _ _)
  have hopv : Integrable (fun x => shiftedOperator W m f₀ x * v x) μ :=
    KernelOperator.integrable_bounded_mul (Lp.memLp _).aestronglyMeasurable hB hv
  have hf : Integrable f μ :=
    ((integrable_const κ).sub ((Lp.memLp r.val).integrable (by norm_num))).sub
      ((Lp.memLp u.val).integrable (by norm_num))
  have hfv : Integrable (fun x => f x * v x) μ := integrable_head_deficit_mul r u κ v hv
  have hfv_eq : (∫ x, f x * v x ∂μ) =
      -2 * KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m) f₀ v := by
    have heq : (fun x => f x * v x) =ᵐ[μ]
        fun x => (κ - 2 * ν) * v x - 2 * (shiftedOperator W m f₀ x * v x) := by
      filter_upwards [hcoe] with x hx
      dsimp only [f]
      rw [hx]
      ring
    rw [integral_congr_ae heq,
      integral_sub (hv.const_mul (κ - 2 * ν)) (hopv.const_mul 2),
      integral_const_mul, integral_const_mul, hvm, mul_zero, zero_sub, ← hpairInt]
    ring
  have hweight : R.retainedWeight = fun x => 1 + v x := by
    funext x
    dsimp only [retainedWeight, integrableTiltWeight, v, q]
    ring
  have hweighted : (∫ x, f x * R.retainedWeight x ∂μ) =
      (∫ x, f x ∂μ) + (∫ x, f x * v x ∂μ) := by
    rw [hweight]
    have heq : (fun x => f x * (1 + v x)) = fun x => f x + f x * v x := by
      funext x
      ring
    rw [heq, integral_add hf hfv]
  have htotal : (∫ x, f x ∂μ) = κ - 2 * ν := by
    have hr : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
    have hu : Integrable (u.val : Ω → ℝ) μ := (Lp.memLp u.val).integrable (by norm_num)
    have hfirst := integral_sub ((integrable_const κ).sub hr) hu
    have hsecond := integral_sub (integrable_const κ) hr
    simp only [Pi.sub_apply] at hfirst hsecond
    change (∫ x, κ - r.val x - u.val x ∂μ) = _
    rw [hfirst, hsecond, integral_const, probReal_univ, one_smul,
      original_row_integral r hW, original_row_integral u hW]
    ring
  change (∫ x, f x * R.retainedWeight x ∂μ) ≤ κ - 2 * ν
  rw [hweighted, htotal, hfv_eq]
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedTwoCenterPartialScore
section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
theorem ae_head_deficit_floor_on_plateauOther (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u})
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m) :
    ∀ᵐ x ∂μ.restrict R.plateauOther,
      2 * S.headPairing r u - 1 + 3 * m ≤
        S.headPairing r u - r.val x - u.val x := by
  let κ := S.headPairing r u
  have hs := hW.strict_gap_structure hd hgap
  have hκ : 0 < κ := by
    have hν := hs.stationary_pos
    have hbound := R.headPairing_ge_two_stationary r u hru hW hd hgap hp hintercept
    dsimp only [κ]
    linarith
  let Ir : Set Ω := {x | S.ρ x = r.val}
  let Iu : Set Ω := {x | S.ρ x = u.val}
  let O : Set Ω := R.plateauOther
  have hIr : MeasurableSet Ir := (S.hfibers r.val r.property).1
  have hIu : MeasurableSet Iu := (S.hfibers u.val u.property).1
  have hO : MeasurableSet O := S.hpartition.1.compl.diff R.measurableSet_plateauRegion
  have hIrpos : 0 < μ Ir := (S.hfibers r.val r.property).2.1
  have hIupos : 0 < μ Iu := (S.hfibers u.val u.property).2.1
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n :=
    PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic
  have hphysA := PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support
  have hphysY := PhysicalRepresentative.charge_ae_eq W m hs.strict_support
  obtain ⟨q, _, hq, hblock⟩ := S.exists_original_head_block r u hW
  have hqpos : 0 < q := hq ▸ hκ
  have hru : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir → p.2 ∈ Iu →
      A p.1 p.2 = true ∧ Y p.1 p.2 = κ + m := by
    rw [Measure.prod_restrict] at hblock
    have hraw := (ae_restrict_iff' (hIr.prod hIu)).mp hblock
    filter_upwards [hraw, hphysA, hphysY] with p hb ha hy hr hu
    have hb' := hb ⟨hr, hu⟩
    have hAdj : adjacencyKernel W p.1 p.2 = 1 := by simpa [hqpos] using hb'.2.1
    have hA : A p.1 p.2 = true := by
      by_contra hn
      have hf : A p.1 p.2 = false := Bool.eq_false_iff.mpr hn
      change adjacencyKernel W p.1 p.2 =
        (if A p.1 p.2 = true then (1 : ℝ) else 0) at ha
      rw [hf] at ha
      norm_num at ha
      linarith
    refine ⟨hA, ?_⟩
    change PhysicalRepresentative.charge W m p.1 p.2 = κ + m
    rw [hy]
    simpa [hqpos, κ, hq] using hb'.2.2
  have hrmem : r ∈ R.plateau := by rw [hp]; simp
  have humem : u ∈ R.plateau := by rw [hp]; simp
  have hro : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir → p.2 ∈ O →
      A p.1 p.2 = true ∧ Y p.1 p.2 = r.val p.2 + m := by
    filter_upwards [R.plateau_head_joined_half r hrmem hW hd hgap,
      S.ae_kernel_eq_fiber_row r.val r.property,
      hphysA, hphysY] with p hAdj hrow ha hy hr ho
    have hoH : p.2 ∉ S.H := ho.1
    have hone : S.ρ p.2 ≠ r.val := by
      intro h
      exact ho.2 (by rw [R.plateauRegion_eq_pair r u hp]; exact Or.inl h)
    have hG := hAdj hr hoH hone
    have hA : A p.1 p.2 = true := by
      by_contra hn
      have hf : A p.1 p.2 = false := Bool.eq_false_iff.mpr hn
      change adjacencyKernel W p.1 p.2 =
        (if A p.1 p.2 = true then (1 : ℝ) else 0) at ha
      rw [hf] at ha
      norm_num at ha
      linarith
    refine ⟨hA, ?_⟩
    have hK := hrow hr
    change PhysicalRepresentative.charge W m p.1 p.2 = r.val p.2 + m
    rw [hy]
    rw [shiftedKernel, shiftedMoment_eq] at hK
    change chargeKernel W p.1 p.2 - m * adjacencyKernel W p.1 p.2 =
      r.val p.2 at hK
    rw [hG] at hK
    linarith
  have huo : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Iu → p.2 ∈ O →
      A p.1 p.2 = true ∧ Y p.1 p.2 = u.val p.2 + m := by
    filter_upwards [R.plateau_head_joined_half u humem hW hd hgap,
      S.ae_kernel_eq_fiber_row u.val u.property,
      hphysA, hphysY] with p hAdj hrow ha hy hu ho
    have hoH : p.2 ∉ S.H := ho.1
    have hone : S.ρ p.2 ≠ u.val := by
      intro h
      exact ho.2 (by rw [R.plateauRegion_eq_pair r u hp]; exact Or.inr h)
    have hG := hAdj hu hoH hone
    have hA : A p.1 p.2 = true := by
      by_contra hn
      have hf : A p.1 p.2 = false := Bool.eq_false_iff.mpr hn
      change adjacencyKernel W p.1 p.2 =
        (if A p.1 p.2 = true then (1 : ℝ) else 0) at ha
      rw [hf] at ha
      norm_num at ha
      linarith
    refine ⟨hA, ?_⟩
    have hK := hrow hu
    change PhysicalRepresentative.charge W m p.1 p.2 = u.val p.2 + m
    rw [hy]
    rw [shiftedKernel, shiftedMoment_eq] at hK
    change chargeKernel W p.1 p.2 - m * adjacencyKernel W p.1 p.2 =
      u.val p.2 at hK
    rw [hG] at hK
    linarith
  let E : Set Ω := O ∩ {x | 1 - κ - r.val x - u.val x < 3 * m}
  have hE : MeasurableSet E := hO.inter
    (measurableSet_lt
      ((measurable_const.sub (Lp.stronglyMeasurable r.val).measurable).sub
        (Lp.stronglyMeasurable u.val).measurable) measurable_const)
  have hEzero : μ E = 0 := by
    by_contra hn
    have hEpos : 0 < μ E := lt_of_le_of_ne (zero_le : (0 : ENNReal) ≤ μ E) (Ne.symm hn)
    let P : (Fin 3 → Ω) → Prop := fun w =>
        (FiniteArity.TupleClique A w → FiniteArity.tupleCharge Y w ≤ 1) ∧
        ∀ i j : Fin 3, i ≠ j →
          (w i ∈ Ir → w j ∈ Iu → A (w i) (w j) = true ∧ Y (w i) (w j) = κ + m) ∧
          (w i ∈ Ir → w j ∈ E → A (w i) (w j) = true ∧ Y (w i) (w j) = r.val (w j) + m) ∧
          (w i ∈ Iu → w j ∈ E → A (w i) (w j) = true ∧ Y (w i) (w j) = u.val (w j) + m)
    have htrip : ∀ᵐ w ∂Measure.pi (fun _ : Fin 3 => μ), P w := by
      have he : E ⊆ O := fun _ hx => hx.1
      have hpair := hru.and ((hro.mono fun _ hp hi hj => hp hi (he hj)).and
        (huo.mono fun _ hp hi hj => hp hi (he hj)))
      exact (hfull 3).and (FiniteArity.ae_all_pairs μ 3 _ hpair)
    have hroot := FiniteArity.ae_root_sections μ 2 _ htrip
    obtain ⟨x, hx, hxroot⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hIrpos.ne' (ae_restrict_of_ae hroot)
    have hsection : ∀ᵐ p ∂μ.prod μ, P ![x, p.1, p.2] := by
      have hmp := MeasurePreserving.symm (MeasurableEquiv.finTwoArrow (α := Ω))
        (measurePreserving_finTwoArrow μ)
      have hvec (p : Ω × Ω) :
          Fin.cons x ((MeasurableEquiv.finTwoArrow (α := Ω)).symm p) =
            ![x, p.1, p.2] := by
        ext i
        fin_cases i <;> rfl
      filter_upwards [hmp.quasiMeasurePreserving.ae hxroot] with p hp
      simpa only [hvec] using hp
    have hys := Measure.ae_ae_of_ae_prod hsection
    obtain ⟨y, hy, hysection⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hIupos.ne' (ae_restrict_of_ae hys)
    obtain ⟨z, hz, ht⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hEpos.ne' (ae_restrict_of_ae hysection)
    have hxy := ht.2 0 1 (by decide)
    have hxz := ht.2 0 2 (by decide)
    have hyz := ht.2 1 2 (by decide)
    have hAxy : A x y = true := (hxy.1 hx hy).1
    have hAxz : A x z = true := (hxz.2.1 hx hz).1
    have hAyz : A y z = true := (hyz.2.2 hy hz).1
    have hAyx : A y x = true := (PhysicalRepresentative.adjacency_symm W m x y).symm.trans hAxy
    have hAzx : A z x = true := (PhysicalRepresentative.adjacency_symm W m x z).symm.trans hAxz
    have hAzy : A z y = true := (PhysicalRepresentative.adjacency_symm W m y z).symm.trans hAyz
    have hclique : FiniteArity.TupleClique A ![x, y, z] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp <;>
        first | exact hAxy | exact hAyx | exact hAxz | exact hAyz |
          exact hAzx | exact hAzy | exact False.elim (hij rfl)
    have hbound := ht.1 hclique
    have hcharge : FiniteArity.tupleCharge Y ![x, y, z] =
        Y x y + Y x z + Y y z := by
      simp [FiniteArity.tupleCharge, FiniteArity.pairCharge,
        FiniteArity.crossSum, Fin.sum_univ_succ]
      have hxy : Y x y = Y y x := PhysicalRepresentative.charge_symm W m x y
      have hxz : Y x z = Y z x := PhysicalRepresentative.charge_symm W m x z
      have hyz : Y y z = Y z y := PhysicalRepresentative.charge_symm W m y z
      rw [← hxy, ← hxz, ← hyz]
      ring
    rw [hcharge] at hbound
    have hYxy : Y x y = κ + m := (hxy.1 hx hy).2
    have hYxz : Y x z = r.val z + m := (hxz.2.1 hx hz).2
    have hYyz : Y y z = u.val z + m := (hyz.2.2 hy hz).2
    have hbad := hz.2
    change 1 - κ - r.val z - u.val z < 3 * m at hbad
    linarith
  have hraw : ∀ᵐ x ∂μ, x ∈ O →
      2 * κ - 1 + 3 * m ≤ κ - r.val x - u.val x := by
    have hnot := measure_eq_zero_iff_ae_notMem.mp hEzero
    filter_upwards [hnot] with x hx ho
    have hn : x ∉ E := hx
    have : ¬ 1 - κ - r.val x - u.val x < 3 * m := by
      intro h
      exact hn ⟨ho, h⟩
    linarith
  exact (ae_restrict_iff' hO).mpr hraw
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedE2PrivateCapacityAssembly
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_head_deficit_zero (r u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hp : R.plateau = {r, u}) :
    ∀ᵐ x ∂μ, x ∈ R.plateauRegion →
      S.headPairing r u - r.val x - u.val x = 0 := by
  obtain ⟨q, _, hrq, huq, _⟩ := KernelOperator.exists_whole_row_cross_block
    (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ r.val u.val
    (S.hfibers r.val r.property).2.1 (S.hfibers u.val u.property).2.1
    (S.hfibers r.val r.property).2.2.2 (S.hfibers u.val u.property).2.2.2
    (shiftedKernel_measurable W m) (adjacencyKernel_measurable W)
    (chargeKernel_measurable W)
    ((shiftedMoment_symm W m).mono (fun _ hp => hp.symm)) hW.moment_mem
  have hκ : S.headPairing r u = q := by
    change ⟪shiftedOperator W m (S.normalizedHead r), S.normalizedHead u⟫ = q
    rw [S.operator_normalizedHead r, real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant _
      (S.hfibers u.val u.property).1 (S.hfibers u.val u.property).2.1 r.val q hrq
  have hrr := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp
    (S.root_row_zero_on_fiber r)
  have huu := (ae_restrict_iff' (S.hfibers u.val u.property).1).mp
    (S.root_row_zero_on_fiber u)
  have hrurow := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp huq
  have hurrow := (ae_restrict_iff' (S.hfibers u.val u.property).1).mp hrq
  filter_upwards [hrr, huu, hrurow, hurrow] with x hrr huu hrurow hurrow hx
  rw [R.plateauRegion_eq_pair r u hp] at hx
  rcases hx with hx | hx
  · have hr0 := hrr hx
    have huq := hrurow hx
    rw [hκ, hr0, huq]
    ring
  · have hu0 := huu hx
    have hrq := hurrow hx
    rw [hκ, hrq, hu0]
    ring
theorem entire_source_deficit_capacity (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u})
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m)
    (hdegree0 : ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
      (1 / 2 : ℝ) • (S.normalizedHead r + S.normalizedHead u) -
        Lp.const 2 μ (1 : ℝ)⟫ < 0) :
    (∫ x in S.reverseCompulsorySource R.plateau,
      S.headPairing r u - r.val x - u.val x ∂μ) +
      (2 * S.headPairing r u - 1 + 3 * m) * (1 - 2 * R.height) ≤
        S.headPairing r u - 2 * (2 * (c - m * d)) := by
  let H := R.plateauRegion
  let C := S.reverseCompulsorySource R.plateau
  let O := R.plateauOther
  let f : Ω → ℝ := fun x => S.headPairing r u - r.val x - u.val x
  let w := R.retainedWeight
  let ζ := 2 * S.headPairing r u - 1 + 3 * m
  let q := MissingFlow.sourceSlice Cᶜ R.flow
  let v := MissingFlow.direction μ q
  have hH : MeasurableSet H := R.measurableSet_plateauRegion
  have hC : MeasurableSet C := R.measurableSet_source
  have hO : MeasurableSet O := S.hpartition.1.compl.diff R.measurableSet_plateauRegion
  have hq : Integrable q (μ.prod μ) :=
    MissingFlow.integrable_sourceSlice R.isFullReverseFlow.integrable hC.compl
  have hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p :=
    MissingFlow.nonnegative_sourceSlice R.isFullReverseFlow.nonnegative _
  have hv : Integrable v μ := MissingFlow.integrable_direction hq
  have hvm : (∫ x, v x ∂μ) = 0 := MissingFlow.integral_direction hq
  have hsupply : ∀ᵐ x ∂μ, MissingFlow.supply μ q x ≤ 1 := by
    filter_upwards [R.isFullReverseFlow.sourceSlice_compl_supply C] with x hx
    rw [hx]
    by_cases h : x ∈ S.H \ C
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]; exact zero_le_one
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ w x :=
    integrableTiltWeight_nonnegative v (MissingFlow.direction_ge_neg_one hq0 hsupply)
      1 ⟨by norm_num, le_rfl⟩
  have hw : Integrable w μ := integrableTiltWeight_integrable v hv 1
  have hwmean : (∫ x, w x ∂μ) = 1 := integrableTiltWeight_integral v hv hvm 1
  have hf : Integrable f μ :=
    ((integrable_const _).sub ((Lp.memLp r.val).integrable (by norm_num))).sub
      ((Lp.memLp u.val).integrable (by norm_num))
  have hfw : Integrable (fun x => f x * w x) μ :=
    integrable_head_deficit_mul (S := S) r u (S.headPairing r u) w hw
  have hHC : ∀ᵐ x ∂μ, x ∈ C → x ∉ H := by
    filter_upwards [R.ae_plateau_not_high] with x hx hc hh
    exact hx hh hc.1
  have hheads : ∀ᵐ x ∂μ, x ∈ H → f x = 0 ∧ w x = 1 := by
    filter_upwards [R.ae_head_deficit_zero r u hW hp,
      R.retainedWeight_on_plateau hW] with x hf hw hx
    exact ⟨hf hx, hw hx⟩
  have hsource : ∀ᵐ x ∂μ, x ∈ C → w x = 1 := R.retainedWeight_on_source
  have hother : ∀ᵐ x ∂μ, x ∈ O → ζ ≤ f x :=
    (ae_restrict_iff' hO).mp
      (R.ae_head_deficit_floor_on_plateauOther r u hru hW hd hgap hp hintercept)
  have hoff : ∀ᵐ x ∂μ, x ∉ H ∪ C ∪ O → w x = 0 :=
    R.retainedWeight_zero_off_plateau
  have hpart := weighted_partition_capacity (μ := μ) H C O hH hC f w ζ
    hf hw hfw hnonneg hwmean hHC hheads hsource hother hoff
  have hmass : μ.real H + μ.real C = 2 * R.height := by
    have hdisj : Disjoint {x | S.ρ x = r.val} {x | S.ρ x = u.val} := by
      apply disjoint_left.mpr
      intro x hx hy
      exact hru (Subtype.ext (hx.symm.trans hy))
    have hh : μ.real H =
        μ.real {x | S.ρ x = r.val} + μ.real {x | S.ρ x = u.val} := by
      dsimp only [H]
      rw [R.plateauRegion_eq_pair r u hp]
      apply measureReal_union _ (S.hfibers u.val u.property).1
      exact hdisj
    have hb := R.original_source_balance
    simp only [hp, Finset.card_pair hru, Nat.cast_ofNat, Finset.sum_pair hru] at hb
    have hb' : 2 * R.height =
        μ.real {x | S.ρ x = r.val} + μ.real {x | S.ρ x = u.val} + μ.real C := by
      simpa only [C, hp] using hb
    linarith only [hh, hb']
  have hupper := R.retained_deficit_integral_le_original r u hru hW hd hgap hp
    hintercept hdegree0
  change (∫ x in C, f x ∂μ) + ζ * (1 - 2 * R.height) ≤ _
  rw [← hmass]
  exact hpart.trans hupper
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedE2PrivateSourceBounds
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
private def sourceCoverValue (s L : ℝ) : ℝ := max 0 (min (s / 2) (s - L))
private theorem sourceCoverValue_add_le (s L a : ℝ) (ha : 0 ≤ a) :
    sourceCoverValue (s + a) L ≤ sourceCoverValue s L + a := by
  unfold sourceCoverValue
  have hmin : min ((s + a) / 2) (s + a - L) ≤ min (s / 2) (s - L) + a := by
    calc
      min ((s + a) / 2) (s + a - L) ≤
          min (s / 2 + a) (s - L + a) :=
        min_le_min (by linarith) (by linarith)
      _ = min (s / 2) (s - L) + a := by rw [min_add_add_right]
  calc
    max 0 (min ((s + a) / 2) (s + a - L)) ≤
        max a (min (s / 2) (s - L) + a) :=
      max_le_max ha hmin
    _ = max 0 (min (s / 2) (s - L)) + a := by
      nth_rewrite 1 [← zero_add a]
      rw [max_add_add_right]
private theorem receipt_absorption (t a₁ a₂ α₁ α₂ A Rrad κ ν ζ D₁ D₂ : ℝ)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hζ : 0 ≤ ζ) (hκ : ζ ≤ κ)
    (hcover₁ : ζ * sourceCoverValue (t - a₁ - α₁) A ≤ D₁)
    (hcover₂ : ζ * sourceCoverValue (t - a₂ - α₂) (Rrad - a₂) ≤ D₂)
    (hcapacity : D₁ + D₂ + κ * (α₁ + α₂) + ζ * (1 - 2 * t) ≤ κ - 2 * ν) :
    ζ * (1 - 2 * t + sourceCoverValue (t - a₁) A +
      sourceCoverValue (t - a₂) (Rrad - a₂)) ≤ κ - 2 * ν := by
  have h₁ := sourceCoverValue_add_le (t - a₁ - α₁) A α₁ hα₁
  have h₂ := sourceCoverValue_add_le (t - a₂ - α₂) (Rrad - a₂) α₂ hα₂
  have h₁' : sourceCoverValue (t - a₁) A ≤
      sourceCoverValue (t - a₁ - α₁) A + α₁ := by
    simpa only [sub_add_cancel] using h₁
  have h₂' : sourceCoverValue (t - a₂) (Rrad - a₂) ≤
      sourceCoverValue (t - a₂ - α₂) (Rrad - a₂) + α₂ := by
    simpa only [sub_add_cancel] using h₂
  have hmul₁ := mul_le_mul_of_nonneg_left h₁' hζ
  have hmul₂ := mul_le_mul_of_nonneg_left h₂' hζ
  have hmulκ := mul_le_mul_of_nonneg_right hκ (add_nonneg hα₁ hα₂)
  nlinarith only [hcover₁, hcover₂, hcapacity, hmul₁, hmul₂, hmulκ]
private theorem sourceCoverValue_sum_lower (t a₁ a₂ A Rrad : ℝ)
    (ht : t ≤ 1 / 2) (hhead : 2 * A + t + a₁ ≤ 1)
    (ha₂ : a₂ ≤ Rrad) (hR : Rrad ≤ t) :
    t / 2 + A - Rrad / 2 ≤
      1 - 2 * t + sourceCoverValue (t - a₁) A +
        sourceCoverValue (t - a₂) (Rrad - a₂) := by
  have h₁ : 2 * t + A - 1 ≤ sourceCoverValue (t - a₁) A := by
    unfold sourceCoverValue
    apply le_max_of_le_right
    apply le_min
    · linarith
    · linarith
  have h₂ : (t - Rrad) / 2 ≤ sourceCoverValue (t - a₂) (Rrad - a₂) := by
    unfold sourceCoverValue
    apply le_max_of_le_right
    apply le_min
    · linarith
    · linarith
  linarith
private theorem source_bounds_scalar (t a₁ a₂ α₁ α₂ A Rrad κ ν ζ D₁ D₂ : ℝ)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hζ : 0 ≤ ζ) (hκ : ζ ≤ κ)
    (ht : t ≤ 1 / 2) (hhead : 2 * A + t + a₁ ≤ 1)
    (ha₂ : a₂ ≤ Rrad) (hR : Rrad ≤ t)
    (hcover₁ : ζ * sourceCoverValue (t - a₁ - α₁) A ≤ D₁)
    (hcover₂ : ζ * sourceCoverValue (t - a₂ - α₂) (Rrad - a₂) ≤ D₂)
    (hcapacity : D₁ + D₂ + κ * (α₁ + α₂) + ζ * (1 - 2 * t) ≤ κ - 2 * ν) :
    ζ * (t / 2 + A - Rrad / 2) ≤ κ - 2 * ν := by
  have hsum := sourceCoverValue_sum_lower t a₁ a₂ A Rrad ht hhead ha₂ hR
  have hmul := mul_le_mul_of_nonneg_left hsum hζ
  exact hmul.trans (receipt_absorption t a₁ a₂ α₁ α₂ A Rrad κ ν ζ D₁ D₂
    hα₁ hα₂ hζ hκ hcover₁ hcover₂ hcapacity)
variable {Ω : Type*} [MeasurableSpace Ω] [hBorel : StandardBorelSpace Ω]
  [hEq : MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [hNull : NullSingletonClass μ]
  [hSep : TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem privateDeficit_integrable (r u : S.I) :
    Integrable (S.twoCenterPrivateDeficit r u) μ := by
  have hr : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
  have hu : Integrable (u.val : Ω → ℝ) μ := (Lp.memLp u.val).integrable (by norm_num)
  exact ((integrable_const _).sub hr).sub hu
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem shared_privateDeficit_eq_headPairing (r u : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hp : R.plateau = {r, u}) :
    ∀ᵐ x ∂μ.restrict (S.twoCenterShared r u),
      S.twoCenterPrivateDeficit r u x = S.headPairing r u := by
  filter_upwards [ae_restrict_of_ae (S.ae_whole_row_nonneg r hW),
    ae_restrict_of_ae (S.ae_whole_row_nonneg u hW),
    ae_restrict_mem (R.measurableSet_twoCenter_patterns r u hp).2.2]
    with x hr hu hx
  have hr0 : r.val x = 0 := le_antisymm hx.1.2.2 hr
  have hu0 : u.val x = 0 := le_antisymm hx.2.2 hu
  simp only [twoCenterPrivateDeficit, hr0, hu0, sub_zero]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem entire_source_deficit_integral_eq (r u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hp : R.plateau = {r, u}) :
    (∫ x in S.reverseCompulsorySource R.plateau,
      S.twoCenterPrivateDeficit r u x ∂μ) =
      (∫ x in S.twoCenterPrivate r u, S.twoCenterPrivateDeficit r u x ∂μ) +
      (∫ x in S.twoCenterPrivate u r, S.twoCenterPrivateDeficit r u x ∂μ) +
      S.headPairing r u * μ.real (S.twoCenterShared r u) := by
  let C₁ := S.twoCenterPrivate r u
  let C₂ := S.twoCenterPrivate u r
  let U := S.twoCenterShared r u
  let f := S.twoCenterPrivateDeficit r u
  have hm := R.measurableSet_twoCenter_patterns r u hp
  have hd := S.twoCenter_patterns_disjoint r u
  have hf : Integrable f μ := privateDeficit_integrable r u
  have hpart : S.reverseCompulsorySource R.plateau = (C₁ ∪ C₂) ∪ U := by
    rw [hp, S.twoCenter_source_partition]
  rw [hpart, setIntegral_union (disjoint_union_left.mpr ⟨hd.2.1, hd.2.2⟩)
    hm.2.2 hf.integrableOn hf.integrableOn,
    setIntegral_union hd.1 hm.2.1 hf.integrableOn hf.integrableOn]
  have hU : (∫ x in U, f x ∂μ) = S.headPairing r u * μ.real U := by
    rw [integral_congr_ae (R.shared_privateDeficit_eq_headPairing r u hW hp),
      setIntegral_const, smul_eq_mul]
    ring
  rw [hU]
theorem private_threshold_pos_le_pairing (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u})
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m) :
    0 < S.twoCenterPrivateThreshold r u ∧
      S.twoCenterPrivateThreshold r u ≤ S.headPairing r u := by
  let κ := S.headPairing r u
  let ν := 2 * (c - m * d)
  have hs := hW.strict_gap_structure hd hgap
  have hκ := R.headPairing_ge_two_stationary r u hru hW hd hgap hp hintercept
  have hκpos : 0 < κ := by dsimp only [κ]; linarith [hs.stationary_pos]
  dsimp only [κ, ν] at hκpos hκ
  have hr : r ∈ R.plateau := by rw [hp]; simp
  have hu : u ∈ R.plateau := by rw [hp]; simp
  have hprice := R.currentHeadPrice_le_one hW r u hr hu
  rw [R.current_head_price_eq_original hW r u hr hu,
    S.collapsedPartLabel_fiber, S.collapsedPartLabel_fiber,
    S.original_headPrice_eq_headPairing r u hW] at hprice
  simp only [ite_eq_left hκpos] at hprice
  dsimp only [twoCenterPrivateThreshold]
  constructor
  · linarith only [hκ, hintercept]
  · linarith only [hprice, hs.multiplier_neg]
include hBorel hEq hNull hSep in
theorem e2_private_source_fiber_bounds (i r u : S.I) (hru : r ≠ u)
    (hp : R.plateau = {r, u})
    (hprivate : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∈ S.twoCenterPrivate r u)
    (hmax : ∀ k : S.I, S.originalAtomMass k ≤ S.originalAtomMass i)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    let B := missingMassCapRadius d c m (S.originalAtomMass i)
    (∀ k : S.I, μ.real (S.twoCenterPrivate r u ∩ {x | S.ρ x = k.val}) ≤
      S.originalAtomMass i) ∧
    (∀ k : S.I, μ.real (S.twoCenterPrivate u r ∩ {x | S.ρ x = k.val}) ≤
      B - S.originalAtomMass u) ∧
    S.originalAtomMass u ≤ B ∧ B < S.originalAtomMass i := by
  let B := missingMassCapRadius d c m (S.originalAtomMass i)
  obtain ⟨_, _, hBlt, _, hAu, hcap⟩ :=
    R.private_e2_radius_bounds i r u hru hp hprivate hmax hW hq hdq hgap hglobal
  refine ⟨?_, ?_, hAu, hBlt⟩
  · intro k
    have hm := measureReal_mono (show
      S.twoCenterPrivate r u ∩ {x | S.ρ x = k.val} ⊆
        {x | S.ρ x = k.val} from inter_subset_right)
      (measure_ne_top μ {x | S.ρ x = k.val})
    exact hm.trans (hmax k)
  · intro k
    let C := S.twoCenterPrivate u r ∩ {x | S.ρ x = k.val}
    by_cases hCpos : 0 < μ C
    · have hm := measureReal_mono
        (show C ⊆ {x | S.ρ x = k.val} from inter_subset_right)
        (measure_ne_top μ {x | S.ρ x = k.val})
      have hb := hcap k hCpos
      change μ.real C ≤ S.originalAtomMass k at hm
      change μ.real C ≤ B - S.originalAtomMass u
      linarith
    · have hCzero : μ C = 0 := le_antisymm (le_of_not_gt hCpos) zero_le
      have hreal : μ.real C = 0 := by rw [measureReal_def, hCzero, ENNReal.toReal_zero]
      change μ.real C ≤ B - S.originalAtomMass u
      rw [hreal]
      linarith
theorem private_peak_mass_budget (i r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u})
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m)
    (hprivate : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∈ S.twoCenterPrivate r u) :
    2 * S.originalAtomMass i + R.height + S.originalAtomMass r +
      R.sharedReceipt r u ≤ 1 := by
  have hcard : R.plateau.card = 2 := by rw [hp, Finset.card_pair hru]
  have hell := (R.two_center_parameters hW hd hgap hcard hintercept).2.1
  have hnot : ¬S.IsSaturatedAtomPair i u := by
    intro hpair
    have hz := hpair.high_head_null hW hd hgap hell
    have hhigh := (ae_restrict_iff' (S.hfibers i.val i.property).1).mp hprivate
    have heq : μ ({x | S.ρ x = i.val} ∩ S.H) = μ {x | S.ρ x = i.val} := by
      apply measure_congr
      filter_upwards [hhigh] with x hx
      exact ⟨fun h => h.1, fun h => ⟨h, (hx h).1.1.1⟩⟩
    rw [heq] at hz
    exact (S.hfibers i.val i.property).2.1.ne' hz
  have hslack := S.ae_rootChargeRow_lt_one_of_not_saturated i u
    (R.private_atom_ne_heads i r u hp hprivate).2 hW hd hgap hnot
  have hbound := R.private_atom_mass_bound_of_unsaturated_head i r u hru
    hW hd hgap hp hprivate hslack
  have hbalance := R.twoCenter_head_balance r u hru hp
  dsimp only [originalAtomMass]
  linarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem privateDeficit_comm (r u : S.I) (x : Ω) :
    S.twoCenterPrivateDeficit u r x = S.twoCenterPrivateDeficit r u x := by
  have hκ : S.headPairing u r = S.headPairing r u :=
    schurForm_symm (S.normalizedHead u) (S.normalizedHead r)
  simp only [twoCenterPrivateDeficit, hκ]
  ring
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem privateThreshold_comm (r u : S.I) :
    S.twoCenterPrivateThreshold u r = S.twoCenterPrivateThreshold r u := by
  have hκ : S.headPairing u r = S.headPairing r u :=
    schurForm_symm (S.normalizedHead u) (S.normalizedHead r)
  simp only [twoCenterPrivateThreshold, hκ]
private theorem e2_second_private_cover (r u : S.I) (hru : r ≠ u)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hp : R.plateau = {r, u})
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m)
    (hζ : 0 ≤ S.twoCenterPrivateThreshold r u) (L : ℝ)
    (hmax : ∀ k : S.I,
      μ.real (S.twoCenterPrivate u r ∩ {x | S.ρ x = k.val}) ≤ L) :
    S.twoCenterPrivateThreshold r u *
      sourceCoverValue (μ.real (S.twoCenterPrivate u r)) L ≤
      ∫ x in S.twoCenterPrivate u r, S.twoCenterPrivateDeficit r u x ∂μ := by
  have hp' : R.plateau = {u, r} := by simpa only [Finset.pair_comm] using hp
  have hζ' : 0 ≤ S.twoCenterPrivateThreshold u r := by
    rw [privateThreshold_comm]
    exact hζ
  have h := R.e2_private_source_deficit_integral_ge u r hru.symm
    hW hq hdq hgap hglobal hp' hintercept hζ' L hmax
  rw [privateThreshold_comm] at h
  have hdef : (fun x => S.twoCenterPrivateDeficit u r x) =
      S.twoCenterPrivateDeficit r u := by
    funext x
    exact privateDeficit_comm r u x
  rw [← hdef]
  exact h
private theorem e2_entire_source_cover (i r u : S.I) (hru : r ≠ u)
    (hp : R.plateau = {r, u})
    (hprivate : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∈ S.twoCenterPrivate r u)
    (hmax : ∀ k : S.I, S.originalAtomMass k ≤ S.originalAtomMass i)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    let B := missingMassCapRadius d c m (S.originalAtomMass i)
    S.twoCenterPrivateThreshold r u *
        sourceCoverValue (μ.real (S.twoCenterPrivate r u))
          (S.originalAtomMass i) +
      S.twoCenterPrivateThreshold r u *
        sourceCoverValue (μ.real (S.twoCenterPrivate u r))
          (B - S.originalAtomMass u) +
      S.headPairing r u * μ.real (S.twoCenterShared r u) ≤
        ∫ x in S.reverseCompulsorySource R.plateau,
          S.twoCenterPrivateDeficit r u x ∂μ := by
  let B := missingMassCapRadius d c m (S.originalAtomMass i)
  have hintercept := hW.e2_intercept_guard hq hdq hgap hglobal
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem hq
  have hζ := (R.private_threshold_pos_le_pairing r u hru hW hd hgap hp hintercept).1.le
  obtain ⟨hmax₁, hmax₂, _, _⟩ :=
    R.e2_private_source_fiber_bounds i r u hru hp hprivate hmax
      hW hq hdq hgap hglobal
  have hcover₁ := R.e2_private_source_deficit_integral_ge r u hru
    hW hq hdq hgap hglobal hp hintercept hζ
    (S.originalAtomMass i) hmax₁
  have hcover₂ := R.e2_second_private_cover r u hru hW hq hdq hgap hglobal
    hp hintercept hζ (B - S.originalAtomMass u) hmax₂
  have hsplit := R.entire_source_deficit_integral_eq r u hW hp
  change S.twoCenterPrivateThreshold r u *
      sourceCoverValue (μ.real (S.twoCenterPrivate r u)) (S.originalAtomMass i) +
    S.twoCenterPrivateThreshold r u *
      sourceCoverValue (μ.real (S.twoCenterPrivate u r)) (B - S.originalAtomMass u) +
    S.headPairing r u * μ.real (S.twoCenterShared r u) ≤
      ∫ x in S.reverseCompulsorySource R.plateau,
        S.twoCenterPrivateDeficit r u x ∂μ
  rw [hsplit]
  change S.twoCenterPrivateThreshold r u *
      sourceCoverValue (μ.real (S.twoCenterPrivate r u)) (S.originalAtomMass i) ≤
      ∫ x in S.twoCenterPrivate r u, S.twoCenterPrivateDeficit r u x ∂μ at hcover₁
  linarith [hcover₁, hcover₂]
private theorem e2_private_source_bound_of_capacity (i r u : S.I) (hru : r ≠ u)
    (hp : R.plateau = {r, u})
    (hprivate : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∈ S.twoCenterPrivate r u)
    (hmax : ∀ k : S.I, S.originalAtomMass k ≤ S.originalAtomMass i)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hcapacity :
      (∫ x in S.reverseCompulsorySource R.plateau,
        S.twoCenterPrivateDeficit r u x ∂μ) +
        S.twoCenterPrivateThreshold r u * (1 - 2 * R.height) ≤
          S.headPairing r u - 2 * (2 * (c - m * d))) :
    let B := missingMassCapRadius d c m (S.originalAtomMass i)
    S.twoCenterPrivateThreshold r u *
      (R.height / 2 + S.originalAtomMass i - B / 2) ≤
        S.headPairing r u - 2 * (2 * (c - m * d)) := by
  let B := missingMassCapRadius d c m (S.originalAtomMass i)
  let A := S.originalAtomMass i
  let t := R.height
  let a₁ := S.originalAtomMass r
  let a₂ := S.originalAtomMass u
  let α₁ := R.sharedReceipt r u
  let α₂ := R.sharedReceipt u r
  let κ := S.headPairing r u
  let ν := 2 * (c - m * d)
  let ζ := S.twoCenterPrivateThreshold r u
  let D₁ := ζ * sourceCoverValue (t - a₁ - α₁) A
  let D₂ := ζ * sourceCoverValue (t - a₂ - α₂) (B - a₂)
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem hq
  have hintercept := hW.e2_intercept_guard hq hdq hgap hglobal
  have hparams := R.two_center_parameters hW hd hgap (by rw [hp, Finset.card_pair hru])
    hintercept
  have hreceipts := R.twoCenter_receipt_balances r u hru hp
  have hthreshold := R.private_threshold_pos_le_pairing r u hru hW hd hgap hp hintercept
  have hpeak := R.private_peak_mass_budget i r u hru hW hd hgap hp hintercept hprivate
  obtain ⟨_, _, ha₂B, hBA⟩ := R.e2_private_source_fiber_bounds
    i r u hru hp hprivate hmax hW hq hdq hgap hglobal
  have hthird := R.private_atom_mass_lt_third i r u hru hW hd hgap hp
    hintercept hprivate
  have hBt : B ≤ t := by
    change B < A at hBA
    change A < 1 / 3 at hthird
    have htthird : 1 / 3 < t := hparams.2.2.1
    linarith
  have hsrc := R.e2_entire_source_cover i r u hru hp hprivate hmax
    hW hq hdq hgap hglobal
  have hs₁ : μ.real (S.twoCenterPrivate r u) = t - a₁ - α₁ := by
    have hb := hreceipts.2.2.2.1
    change a₁ + μ.real (S.twoCenterPrivate r u) + α₁ = t at hb
    linarith only [hb]
  have hs₂ : μ.real (S.twoCenterPrivate u r) = t - a₂ - α₂ := by
    have hb := hreceipts.2.2.2.2
    change a₂ + μ.real (S.twoCenterPrivate u r) + α₂ = t at hb
    linarith only [hb]
  have hsum : α₁ + α₂ = μ.real (S.twoCenterShared r u) := hreceipts.2.2.1
  have hD₁ : ζ * sourceCoverValue (t - a₁ - α₁) A ≤ D₁ := le_rfl
  have hD₂ : ζ * sourceCoverValue (t - a₂ - α₂) (B - a₂) ≤ D₂ := le_rfl
  have hcap' : D₁ + D₂ + κ * (α₁ + α₂) + ζ * (1 - 2 * t) ≤ κ - 2 * ν := by
    dsimp only [D₁, D₂, κ, ν, ζ, t, A, B, a₁, a₂, α₁, α₂]
    rw [← hs₁, ← hs₂, hsum]
    linarith only [hsrc, hcapacity]
  exact source_bounds_scalar t a₁ a₂ α₁ α₂ A B κ ν ζ D₁ D₂
    hreceipts.1 hreceipts.2.1 hthreshold.1.le hthreshold.2
    hparams.2.2.2 (by linarith [hpeak, hreceipts.1]) ha₂B hBt
    hD₁ hD₂ hcap'
theorem e2_private_source_scalar_lower_bound (i r u : S.I) (hru : r ≠ u)
    (hp : R.plateau = {r, u})
    (hprivate : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∈ S.twoCenterPrivate r u)
    (hmax : ∀ k : S.I, S.originalAtomMass k ≤ S.originalAtomMass i)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    let B := missingMassCapRadius d c m (S.originalAtomMass i)
    S.twoCenterPrivateThreshold r u *
      (R.height / 2 + S.originalAtomMass i - B / 2) ≤
        S.headPairing r u - 2 * (2 * (c - m * d)) := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem hq
  have hintercept := hW.e2_intercept_guard hq hdq hgap hglobal
  have hdegree0 := R.e2_mean_head_degree_inner_neg r u hru hW hq hdq
    hgap hglobal hp
  have hcapacity := R.entire_source_deficit_capacity r u hru hW hd hgap hp
    hintercept hdegree0
  change (∫ x in S.reverseCompulsorySource R.plateau,
      S.twoCenterPrivateDeficit r u x ∂μ) +
      S.twoCenterPrivateThreshold r u * (1 - 2 * R.height) ≤
        S.headPairing r u - 2 * (2 * (c - m * d)) at hcapacity
  exact R.e2_private_source_bound_of_capacity i r u hru hp hprivate hmax
    hW hq hdq hgap hglobal hcapacity
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- E2PrivateTwoCenterScalar
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.LowerE2Scalar
private def privateD (z : ℝ) : ℝ := z ^ 2 + z - 1
private def privateY (z : ℝ) : ℝ := z * (2 * z - 1) / (8 * privateD z)
private def privateCap (z : ℝ) : ℝ := (3 * z - 2) / (2 * privateD z)
private def privateN (z : ℝ) : ℝ :=
  40 * z - 182 * z ^ 2 + 267 * z ^ 3 - 126 * z ^ 4
private def privateP (z : ℝ) : ℝ :=
  16 - 64 * z + 59 * z ^ 2 + 21 * z ^ 3 - 27 * z ^ 4
private def privateV (z : ℝ) : ℝ := privateN z / (8 * privateP z)
private def privateVderivNumerator (z : ℝ) : ℝ :=
  640 - 5824 * z + 22104 * z ^ 2 - 43920 * z ^ 3 +
    47007 * z ^ 4 - 24696 * z ^ 5 + 4563 * z ^ 6
private theorem privateD_pos {z : ℝ} (hz : z ∈ Icc (2 / 3 : ℝ) (369 / 500)) :
    0 < privateD z := by
  have hzsq : (2 / 3 : ℝ) ^ 2 ≤ z ^ 2 := by
    gcongr
    exact hz.1
  unfold privateD
  nlinarith [hz.1, hzsq]
private theorem privateP_eq (z : ℝ) :
    privateP z = privateD z * (4 - 3 * z) * (9 * z - 4) := by
  unfold privateP privateD
  ring
private theorem privateP_pos {z : ℝ} (hz : z ∈ Icc (2 / 3 : ℝ) (369 / 500)) :
    0 < privateP z := by
  rw [privateP_eq]
  exact mul_pos (mul_pos (privateD_pos hz) (by linarith [hz.2])) (by linarith [hz.1])
private theorem private_bernstein_sum_pos (n : ℕ) (c : Fin (n + 1) → ℝ)
    (hc : ∀ i, (1 / 100 : ℝ) ≤ c i) (x : I) :
    0 < ∑ i, c i * bernstein n i x := by
  have hsum : (∑ i : Fin (n + 1), (1 / 100 : ℝ) * bernstein n i x) ≤
      ∑ i : Fin (n + 1), c i * bernstein n i x :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hc i) bernstein_nonneg)
  rw [← Finset.mul_sum, bernstein.probability, mul_one] at hsum
  exact (by norm_num : (0 : ℝ) < 1 / 100).trans_le hsum
private theorem privateVderivNumerator_pos {z : ℝ}
    (hz : z ∈ Icc (2 / 3 : ℝ) (369 / 500)) :
    0 < privateVderivNumerator z := by
  let x : I := ⟨(z - 2 / 3) / (369 / 500 - 2 / 3), by
    constructor <;> norm_num at * <;> linarith [hz.1, hz.2]⟩
  have hpos := private_bernstein_sum_pos 6
    (fun i => ![16 / 9, 19712 / 10125, 1478873 / 703125,
      694896151 / 312500000, 6401777121641 / 2812500000000,
      311989760066033 / 140625000000000,
      31200365108363203 / 15625000000000000] i)
    (by intro i; fin_cases i <;> norm_num) x
  convert hpos using 1
  norm_num [privateVderivNumerator, Fin.sum_univ_succ, bernstein_apply, Nat.choose, x]
  ring
private theorem privateV_hasDerivAt {z : ℝ}
    (hz : z ∈ Icc (2 / 3 : ℝ) (369 / 500)) :
    HasDerivAt privateV (privateVderivNumerator z / (8 * privateP z ^ 2)) z := by
  have hi := hasDerivAt_id z
  have hN : HasDerivAt privateN
      (40 - 364 * z + 801 * z ^ 2 - 504 * z ^ 3) z := by
    have hN0 := (hi.const_mul 40).sub ((hi.pow 2).const_mul 182)
    have hN1 := hN0.add ((hi.pow 3).const_mul 267)
    have hN2 := hN1.sub ((hi.pow 4).const_mul 126)
    convert hN2 using 1
    · funext x
      dsimp [privateN]
    · simp only [id_eq]
      ring
  have hP : HasDerivAt privateP
      (-64 + 118 * z + 63 * z ^ 2 - 108 * z ^ 3) z := by
    have hP0 := (hasDerivAt_const z (16 : ℝ)).sub (hi.const_mul 64)
    have hP1 := hP0.add ((hi.pow 2).const_mul 59)
    have hP2 := hP1.add ((hi.pow 3).const_mul 21)
    have hP3 := hP2.sub ((hi.pow 4).const_mul 27)
    convert hP3 using 1
    · funext x
      dsimp [privateP]
    · simp only [id_eq]
      ring
  have hPne : 8 * privateP z ≠ 0 :=
    mul_ne_zero (by norm_num) (privateP_pos hz).ne'
  convert hN.div (hP.const_mul 8) hPne using 1
  · rfl
  · dsimp [privateN, privateP, privateVderivNumerator]
    field_simp
    ring
private theorem privateV_strictMonoOn :
    StrictMonoOn privateV (Icc (2 / 3 : ℝ) (369 / 500)) := by
  have hc : ContinuousOn privateV (Icc (2 / 3 : ℝ) (369 / 500)) := by
    intro z hz
    have hPne := (privateP_pos hz).ne'
    apply ContinuousAt.continuousWithinAt
    unfold privateV privateN privateP at *
    fun_prop (disch := positivity)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
  intro z hz
  rw [(privateV_hasDerivAt (interior_subset hz)).deriv]
  exact div_pos (privateVderivNumerator_pos (interior_subset hz))
    (by have hP := privateP_pos (interior_subset hz); positivity : 0 < 8 * privateP z ^ 2)
private theorem privateY_hasDerivAt {z : ℝ}
    (hz : z ∈ Icc (2 / 3 : ℝ) (369 / 500)) :
    HasDerivAt privateY ((z - 1) * (3 * z - 1) / (8 * privateD z ^ 2)) z := by
  have hi := hasDerivAt_id z
  have hD := ((hi.pow 2).add hi).sub (hasDerivAt_const z (1 : ℝ))
  have hN := hi.mul ((hi.const_mul 2).sub (hasDerivAt_const z (1 : ℝ)))
  have hDne : 8 * privateD z ≠ 0 :=
    mul_ne_zero (by norm_num) (privateD_pos hz).ne'
  convert hN.div (hD.const_mul 8) hDne using 1
  · rfl
  · dsimp [privateD, privateY]
    field_simp
    ring
private theorem privateCap_hasDerivAt {z : ℝ}
    (hz : z ∈ Icc (2 / 3 : ℝ) (369 / 500)) :
    HasDerivAt privateCap (-(z - 1) * (3 * z - 1) / (2 * privateD z ^ 2)) z := by
  have hi := hasDerivAt_id z
  have hD := ((hi.pow 2).add hi).sub (hasDerivAt_const z (1 : ℝ))
  have hN := (hi.const_mul 3).sub (hasDerivAt_const z (2 : ℝ))
  have hDne : 2 * privateD z ≠ 0 :=
    mul_ne_zero (by norm_num) (privateD_pos hz).ne'
  convert hN.div (hD.const_mul 2) hDne using 1
  · rfl
  · dsimp [privateD, privateCap]
    field_simp
    ring
private theorem privateY_strictAntiOn :
    StrictAntiOn privateY (Icc (2 / 3 : ℝ) (369 / 500)) := by
  have hc : ContinuousOn privateY (Icc (2 / 3 : ℝ) (369 / 500)) := by
    intro z hz
    have hDne := (privateD_pos hz).ne'
    apply ContinuousAt.continuousWithinAt
    unfold privateY privateD at *
    fun_prop (disch := positivity)
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
  intro z hz
  rw [(privateY_hasDerivAt (interior_subset hz)).deriv]
  apply div_neg_of_neg_of_pos
  · exact mul_neg_of_neg_of_pos (by linarith [(interior_subset hz).2])
      (by linarith [(interior_subset hz).1])
  · have hD := privateD_pos (interior_subset hz)
    positivity
private theorem privateCap_strictMonoOn :
    StrictMonoOn privateCap (Icc (2 / 3 : ℝ) (369 / 500)) := by
  have hc : ContinuousOn privateCap (Icc (2 / 3 : ℝ) (369 / 500)) := by
    intro z hz
    have hDne := (privateD_pos hz).ne'
    apply ContinuousAt.continuousWithinAt
    unfold privateCap privateD at *
    fun_prop (disch := positivity)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
  intro z hz
  rw [(privateCap_hasDerivAt (interior_subset hz)).deriv]
  apply div_pos
  · have hz1 : z - 1 < 0 := by linarith [(interior_subset hz).2]
    have hz2 : 0 < 3 * z - 1 := by linarith [(interior_subset hz).1]
    exact mul_pos (neg_pos.mpr hz1) hz2
  · have hD := privateD_pos (interior_subset hz)
    positivity
private theorem private_radical_gap_of_interval {z l r p v : ℝ}
    (hglobal : z ∈ Icc (2 / 3 : ℝ) (369 / 500))
    (hl : l ∈ Icc (2 / 3 : ℝ) (369 / 500))
    (hr : r ∈ Icc (2 / 3 : ℝ) (369 / 500))
    (hz : z ∈ Icc l r) (hp : 0 ≤ p)
    (hY : p ^ 2 < privateY r / 4)
    (hV : v ^ 2 ≤ privateV l)
    (hcap : privateCap r < p + v) :
    privateCap z < Real.sqrt (privateY z) / 2 + Real.sqrt (privateV z) := by
  have hYle : privateY r ≤ privateY z := by
    rcases hz.2.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (privateY_strictAntiOn hglobal hr hlt).le
  have hVle : privateV l ≤ privateV z := by
    rcases hz.1.eq_or_lt with heq | hlt
    · rw [← heq]
    · exact (privateV_strictMonoOn hl hglobal hlt).le
  have hcaple : privateCap z ≤ privateCap r := by
    rcases hz.2.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (privateCap_strictMonoOn hglobal hr hlt).le
  have hYpos : 0 ≤ privateY z := by nlinarith [sq_nonneg p]
  have hVpos : 0 ≤ privateV z := by nlinarith [sq_nonneg v]
  have hpS : p < Real.sqrt (privateY z) / 2 := by
    have hs := Real.sq_sqrt hYpos
    have hn := Real.sqrt_nonneg (privateY z)
    nlinarith
  have hvS : v ≤ Real.sqrt (privateV z) := by
    have hs := Real.sq_sqrt hVpos
    have hn := Real.sqrt_nonneg (privateV z)
    nlinarith
  linarith
private theorem private_radical_gap {z : ℝ}
    (hz : z ∈ Icc (2 / 3 : ℝ) (147 / 200)) :
    privateCap z < Real.sqrt (privateY z) / 2 + Real.sqrt (privateV z) := by
  have hglobal : z ∈ Icc (2 / 3 : ℝ) (369 / 500) :=
    ⟨hz.1, by linarith [hz.2]⟩
  by_cases hz1 : z ≤ 69 / 100
  · apply private_radical_gap_of_interval hglobal
      (show (2 / 3 : ℝ) ∈ Icc (2 / 3) (369 / 500) by norm_num)
      (show (69 / 100 : ℝ) ∈ Icc (2 / 3) (369 / 500) by norm_num)
      (show z ∈ Icc (2 / 3 : ℝ) (69 / 100) from ⟨hz.1, hz1⟩)
      (show (0 : ℝ) ≤ 11 / 50 by norm_num)
      (show (11 / 50 : ℝ) ^ 2 < privateY (69 / 100) / 4 by
        norm_num [privateY, privateD])
      (show (0 : ℝ) ^ 2 ≤ privateV (2 / 3) by
        norm_num [privateV, privateN, privateP])
      (show privateCap (69 / 100) < (11 / 50 : ℝ) + 0 by
        norm_num [privateCap, privateD])
  by_cases hz2 : z ≤ 18 / 25
  · apply private_radical_gap_of_interval hglobal
      (show (69 / 100 : ℝ) ∈ Icc (2 / 3) (369 / 500) by norm_num)
      (show (18 / 25 : ℝ) ∈ Icc (2 / 3) (369 / 500) by norm_num)
      (show z ∈ Icc (69 / 100 : ℝ) (18 / 25) from
        ⟨(lt_of_not_ge hz1).le, hz2⟩)
      (show (0 : ℝ) ≤ 2037 / 10000 by norm_num)
      (show (2037 / 10000 : ℝ) ^ 2 < privateY (18 / 25) / 4 by
        norm_num [privateY, privateD])
      (show (267 / 2000 : ℝ) ^ 2 ≤ privateV (69 / 100) by
        norm_num [privateV, privateN, privateP])
      (show privateCap (18 / 25) < (2037 / 10000 : ℝ) + 267 / 2000 by
        norm_num [privateCap, privateD])
  by_cases hz3 : z ≤ 73 / 100
  · apply private_radical_gap_of_interval hglobal
      (show (18 / 25 : ℝ) ∈ Icc (2 / 3) (369 / 500) by norm_num)
      (show (73 / 100 : ℝ) ∈ Icc (2 / 3) (369 / 500) by norm_num)
      (show z ∈ Icc (18 / 25 : ℝ) (73 / 100) from
        ⟨(lt_of_not_ge hz2).le, hz3⟩)
      (show (0 : ℝ) ≤ 1997 / 10000 by norm_num)
      (show (1997 / 10000 : ℝ) ^ 2 < privateY (73 / 100) / 4 by
        norm_num [privateY, privateD])
      (show (337 / 2000 : ℝ) ^ 2 ≤ privateV (18 / 25) by
        norm_num [privateV, privateN, privateP])
      (show privateCap (73 / 100) < (1997 / 10000 : ℝ) + 337 / 2000 by
        norm_num [privateCap, privateD])
  · apply private_radical_gap_of_interval hglobal
      (show (73 / 100 : ℝ) ∈ Icc (2 / 3) (369 / 500) by norm_num)
      (show (147 / 200 : ℝ) ∈ Icc (2 / 3) (369 / 500) by norm_num)
      (show z ∈ Icc (73 / 100 : ℝ) (147 / 200) from
        ⟨(lt_of_not_ge hz3).le, hz.2⟩)
      (show (0 : ℝ) ≤ 4951 / 25000 by norm_num)
      (show (4951 / 25000 : ℝ) ^ 2 < privateY (147 / 200) / 4 by
        norm_num [privateY, privateD])
      (show (349 / 2000 : ℝ) ^ 2 ≤ privateV (73 / 100) by
        norm_num [privateV, privateN, privateP])
      (show privateCap (147 / 200) < (4951 / 25000 : ℝ) + 349 / 2000 by
        norm_num [privateCap, privateD])
private theorem private_parameter_identities {q : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5)) :
    let z := (q + 2) / 3
    privateY z = gapFloor q / (2 * (1 - multiplier q)) ∧
      privateCap z = 1 - 2 * gapFloor q / (1 - multiplier q) ∧
      privateV z = gapFloor q * (5 * multiplier q - 2) /
        (4 * multiplier q * (2 - multiplier q)) := by
  let z := (q + 2) / 3
  have hz : z ∈ Icc (2 / 3 : ℝ) (369 / 500) := by
    dsimp [z]
    constructor <;> linarith [hq.1, hq.2]
  have hDexpr : privateD z = denominator q / 9 := by
    dsimp [privateD, denominator, z]
    ring
  have hPexpr : privateP z = denominator q / 9 * (2 - q) * (2 + 3 * q) := by
    rw [privateP_eq, hDexpr]
    dsimp [z]
    ring
  have hNexpr : privateN z = q * (1 + 2 * q) * (6 - 7 * q) * (q + 2) / 9 := by
    dsimp [privateN, z]
    ring
  have hR : denominator q ≠ 0 := (denominator_pos hq.1.le).ne'
  have hq2 : q + 2 ≠ 0 := by linarith [hq.1]
  have hq2' : 2 + q ≠ 0 := by linarith [hq.1]
  have hq0 : q ≠ 0 := hq.1.ne'
  have h2q : 2 - q ≠ 0 := by linarith [hq.2]
  have h3q : 2 + 3 * q ≠ 0 := by linarith [hq.1]
  have hδ : 1 - multiplier q ≠ 0 := by
    unfold multiplier
    apply sub_ne_zero.mpr
    intro heq
    have h := (div_eq_iff hq2').mp heq.symm
    linarith [hq.1]
  have hell : multiplier q ≠ 0 := by
    unfold multiplier
    exact div_ne_zero h2q hq2'
  have htwo : 2 - multiplier q ≠ 0 := by
    unfold multiplier
    apply sub_ne_zero.mpr
    intro heq
    have h := (div_eq_iff hq2').mp heq.symm
    linarith [hq.1]
  dsimp
  constructor
  · rw [show privateY z = z * (2 * z - 1) / (8 * privateD z) from rfl, hDexpr]
    dsimp [gapFloor, multiplier, z]
    field_simp [hq0]
    ring
  constructor
  · rw [show privateCap z = (3 * z - 2) / (2 * privateD z) from rfl, hDexpr]
    dsimp [gapFloor, multiplier, z]
    field_simp [hq0]
    unfold denominator
    ring
  · rw [show privateV z = privateN z / (8 * privateP z) from rfl, hNexpr, hPexpr]
    dsimp [gapFloor, multiplier]
    field_simp
    ring
private theorem private_quadratic_minimum {ell γ A R : ℝ}
    (hell : 0 < ell) (hell2 : ell < 2) (hell5 : 2 < 5 * ell)
    (hγ : 0 < γ) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hidentity : ell * R ^ 2 = (2 - ell) * A ^ 2 - γ) :
    Real.sqrt (γ * (5 * ell - 2) / (4 * ell * (2 - ell))) ≤ A - R / 2 := by
  have hC : 0 < 4 * ell * (2 - ell) := by positivity
  have hrad : 0 ≤ γ * (5 * ell - 2) / (4 * ell * (2 - ell)) := by positivity
  have hAminus : 0 ≤ A - R / 2 := by
    by_contra hn
    have hlt : A < R / 2 := by linarith
    have hsq : A ^ 2 ≤ (R / 2) ^ 2 := by
      nlinarith [hA, hR, sq_nonneg (A + R / 2)]
    have hmul := mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hell2.le)
    have hrest : 0 ≤ (5 * ell - 2) * R ^ 2 := by positivity
    nlinarith [hmul, hrest]
  have hsqidentity :
      4 * ell * (2 - ell) * (A - R / 2) ^ 2 - γ * (5 * ell - 2) =
        ((2 - ell) * A - 2 * ell * R) ^ 2 := by
    have hγeq : γ = (2 - ell) * A ^ 2 - ell * R ^ 2 := by linarith [hidentity]
    rw [hγeq]
    ring
  have hsq : γ * (5 * ell - 2) / (4 * ell * (2 - ell)) ≤ (A - R / 2) ^ 2 := by
    apply (div_le_iff₀ hC).mpr
    nlinarith [sq_nonneg ((2 - ell) * A - 2 * ell * R), hsqidentity]
  have hsqrt := Real.sq_sqrt hrad
  have hsqrtnonneg := Real.sqrt_nonneg (γ * (5 * ell - 2) / (4 * ell * (2 - ell)))
  nlinarith
theorem private_two_center_scalar_contradiction {q γ t A R : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hγ : gapFloor q < γ)
    (ht : 0 ≤ t) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hRidentity : multiplier q * R ^ 2 = (2 - multiplier q) * A ^ 2 - γ)
    (henergy : γ ≤ 2 * (1 - multiplier q) * t ^ 2)
    (hbudget : 1 - 2 * γ / (1 - multiplier q) ≥ t / 2 + A - R / 2) : False := by
  have hq0 : 0 ≤ q := hq.1.le
  have hq2 : 0 < 2 + q := by linarith [hq.1]
  have hell : 0 < multiplier q := by
    unfold multiplier
    exact div_pos (by linarith [hq.2]) hq2
  have helllt : multiplier q < 1 := by
    unfold multiplier
    apply (div_lt_iff₀ hq2).mpr
    linarith [hq.1]
  have hell2 : multiplier q < 2 := by linarith [helllt]
  have helllower : (9 / 11 : ℝ) ≤ multiplier q := by
    unfold multiplier
    apply (le_div_iff₀ hq2).mpr
    linarith [hq.2]
  have hell5 : 2 < 5 * multiplier q := by linarith [helllower]
  have hδ : 0 < 1 - multiplier q := sub_pos.mpr helllt
  have hγpos : 0 < γ := by
    have hgpos : 0 < gapFloor q := by
      unfold gapFloor
      exact div_pos (mul_pos hq.1 (by linarith [hq.1]))
        (mul_pos (by norm_num) (denominator_pos hq0))
    exact hgpos.trans hγ
  have hD2 : 0 < 2 * (1 - multiplier q) := by positivity
  have hD4 : 0 < 4 * multiplier q * (2 - multiplier q) := by positivity
  have htbound : Real.sqrt (γ / (2 * (1 - multiplier q))) ≤ t := by
    have hrad : 0 ≤ γ / (2 * (1 - multiplier q)) := by positivity
    have hsquare : γ / (2 * (1 - multiplier q)) ≤ t ^ 2 := by
      apply (div_le_iff₀ hD2).mpr
      nlinarith [henergy]
    have hs := Real.sq_sqrt hrad
    have hsnonneg := Real.sqrt_nonneg (γ / (2 * (1 - multiplier q)))
    nlinarith
  have hAbound := private_quadratic_minimum hell hell2 hell5 hγpos hA hR hRidentity
  have hXorder : gapFloor q / (2 * (1 - multiplier q)) ≤
      γ / (2 * (1 - multiplier q)) :=
    div_le_div_of_nonneg_right hγ.le hD2.le
  have hVorder : gapFloor q * (5 * multiplier q - 2) /
      (4 * multiplier q * (2 - multiplier q)) ≤
      γ * (5 * multiplier q - 2) /
        (4 * multiplier q * (2 - multiplier q)) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hγ.le (by linarith [hell5])) hD4.le
  have hCapOrder : 1 - 2 * γ / (1 - multiplier q) <
      1 - 2 * gapFloor q / (1 - multiplier q) := by
    have hh := div_lt_div_of_pos_right hγ hδ
    have hγeq : 2 * γ / (1 - multiplier q) =
        2 * (γ / (1 - multiplier q)) := by ring
    have hgeq : 2 * gapFloor q / (1 - multiplier q) =
        2 * (gapFloor q / (1 - multiplier q)) := by ring
    rw [hγeq, hgeq]
    linarith
  let z := (q + 2) / 3
  have hz : z ∈ Icc (2 / 3 : ℝ) (147 / 200) := by
    dsimp [z]
    constructor <;> linarith [hq.1, hq.2]
  obtain ⟨hYid, hCid, hVid⟩ := private_parameter_identities hq
  have hgapz := private_radical_gap hz
  change privateCap z < Real.sqrt (privateY z) / 2 + Real.sqrt (privateV z) at hgapz
  rw [hYid, hCid, hVid] at hgapz
  have hXsqrt := Real.sqrt_le_sqrt hXorder
  have hVsqrt := Real.sqrt_le_sqrt hVorder
  linarith [hgapz, hCapOrder, hXsqrt, hVsqrt, htbound, hAbound, hbudget]
end Erdos1017.LowerE2Scalar
end
end
-- SelectedE2PrivateContradiction
section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
theorem no_e2_private_largest_atom (i r u : S.I) (hru : r ≠ u)
    (hp : R.plateau = {r, u})
    (hprivate : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∈ S.twoCenterPrivate r u)
    (hmax : ∀ k : S.I, S.originalAtomMass k ≤ S.originalAtomMass i)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) : False := by
  let γ := 2 * (c - m * d) + m
  let δ := 1 + m
  let κ := S.headPairing r u
  let ζ := S.twoCenterPrivateThreshold r u
  let A := S.originalAtomMass i
  let B := missingMassCapRadius d c m A
  let t := R.height
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem hq
  obtain ⟨hm, hell, hγfloor⟩ := hW.e2_gamma_floor hq hdq hgap hglobal
  have hδ : 0 < δ := by dsimp [δ]; linarith [hell.2]
  have hintercept := hW.e2_intercept_guard hq hdq hgap hglobal
  have hγquarter : δ / 4 < γ := by
    dsimp [δ, γ]
    linarith
  have hζ := R.private_threshold_pos_le_pairing r u hru hW hd hgap hp hintercept
  have hκlower := R.headPairing_ge_two_stationary r u hru hW hd hgap hp hintercept
  have hκupper : κ ≤ 1 - m := by
    have hr : r ∈ R.plateau := by rw [hp]; simp
    have hu : u ∈ R.plateau := by rw [hp]; simp
    have hprice := R.currentHeadPrice_le_one hW r u hr hu
    rw [R.current_head_price_eq_original hW r u hr hu,
      S.collapsedPartLabel_fiber, S.collapsedPartLabel_fiber,
      S.original_headPrice_eq_headPairing r u hW] at hprice
    have hκpos : 0 < κ := by
      dsimp [κ]
      linarith [hκlower, (hW.strict_gap_structure hd hgap).stationary_pos]
    change 0 < S.headPairing r u at hκpos
    simp only [ite_eq_left hκpos, mul_one] at hprice
    dsimp [κ]
    linarith
  have hradius := R.private_e2_radius_bounds i r u hru hp hprivate hmax
    hW hq hdq hgap hglobal
  have hBnonneg : 0 ≤ B := hradius.1
  have hBidentity : (-m) * B ^ 2 = (2 + m) * A ^ 2 - γ := hradius.2.1
  have hsource := R.e2_private_source_scalar_lower_bound i r u hru hp hprivate hmax
    hW hq hdq hgap hglobal
  have hsource' : ζ * (t / 2 + A - B / 2) ≤ κ - 4 * (c - m * d) := by
    convert hsource using 1; ring
  have henergy : γ ≤ 2 * δ * t ^ 2 := by
    have hcard : R.plateau.card = 2 := by rw [hp, Finset.card_pair hru]
    have hplateau : ∀ k ∈ R.plateau, S.reverseClassMass R.flow k = t :=
      fun k hk => (R.classMass_eq_iff hW k).mpr hk
    have hbudget := R.isFullReverseFlow.plateau_budget hW hd hgap R.plateau t
      (R.classMass_le hW) hplateau
    rw [hcard] at hbudget
    norm_num only [Nat.cast_ofNat] at hbudget
    have hE := R.isFullReverseFlow.energy_nonnegative hW hd hgap
    dsimp [γ, δ, t]
    nlinarith [hbudget.1, hbudget.2]
  have hbudget : t / 2 + A - B / 2 ≤ 1 - 2 * γ / δ := by
    have hζpos : 0 < ζ := hζ.1
    have hnonneg : 0 ≤ 1 - κ - m := by linarith [hκupper]
    have hgap' : 0 < 4 * γ - δ := by linarith [hγquarter]
    have hprod : 0 ≤ (4 * γ - δ) * (1 - κ - m) :=
      mul_nonneg hgap'.le hnonneg
    have halgebra :
        ζ * (δ - 2 * γ) - δ * (κ - 4 * (c - m * d)) =
          (4 * γ - δ) * (1 - κ - m) := by
      dsimp [γ, δ, ζ, κ, twoCenterPrivateThreshold]
      ring
    have hscaled : δ * ζ * (t / 2 + A - B / 2) ≤ ζ * (δ - 2 * γ) := by
      nlinarith [hsource', hprod, halgebra, hδ]
    have hscaled' : ζ * (δ * (t / 2 + A - B / 2)) ≤ ζ * (δ - 2 * γ) := by
      nlinarith [hscaled]
    have hdiv : δ * (t / 2 + A - B / 2) ≤ δ - 2 * γ := by
      nlinarith [hscaled', hζpos]
    calc
      t / 2 + A - B / 2 ≤ (δ - 2 * γ) / δ :=
        (le_div_iff₀ hδ).mpr (by nlinarith [hdiv])
      _ = 1 - 2 * γ / δ := by field_simp
  have hA : 0 ≤ A := (S.originalAtomMass_summable).1 i
  have ht : 0 ≤ t := R.height_pos.le
  have hscalarIdentity : LowerE2Scalar.multiplier q * B ^ 2 =
      (2 - LowerE2Scalar.multiplier q) * A ^ 2 - γ := by
    simpa only [hm, neg_neg, sub_eq_add_neg] using hBidentity
  have hscalarEnergy : γ ≤ 2 * (1 - LowerE2Scalar.multiplier q) * t ^ 2 := by
    simpa only [δ, hm, sub_eq_add_neg] using henergy
  have hscalarBudget : 1 - 2 * γ / (1 - LowerE2Scalar.multiplier q) ≥
      t / 2 + A - B / 2 := by
    simpa only [δ, hm, sub_eq_add_neg] using hbudget
  exact LowerE2Scalar.private_two_center_scalar_contradiction hq
    (by simpa only [γ] using hγfloor) ht hA hBnonneg
    hscalarIdentity hscalarEnergy hscalarBudget
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedE2PrivateExclusion
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
private theorem e2_gapFloor_gt_three_eighths_square {q : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5)) :
    (9 / 32 : ℝ) * (1 - LowerE2Scalar.multiplier q) < LowerE2Scalar.gapFloor q := by
  have hQ := LowerE2Scalar.denominator_pos hq.1.le
  have hQne := hQ.ne'
  have hq2 : 2 + q ≠ 0 := by linarith [hq.1]
  have hid : 16 * LowerE2Scalar.denominator q * (q + 2) *
      (LowerE2Scalar.gapFloor q - (9 / 32 : ℝ) * (1 - LowerE2Scalar.multiplier q)) =
      q * (7 * q ^ 2 - 23 * q + 7) := by
    unfold LowerE2Scalar.gapFloor LowerE2Scalar.multiplier
    field_simp
    unfold LowerE2Scalar.denominator
    ring
  have hpoly : 0 < 7 * q ^ 2 - 23 * q + 7 := by nlinarith [sq_nonneg q, hq.2]
  have hpos := mul_pos hq.1 hpoly
  rw [← hid] at hpos
  have hden : 0 < 16 * LowerE2Scalar.denominator q * (q + 2) := by
    exact mul_pos (mul_pos (by norm_num) hQ) (by linarith [hq.1])
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hden).mp hpos)
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
theorem e2_height_gt_three_eighths
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hcard : R.plateau.card = 2) : 3 / 8 < R.height := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem hq
  obtain ⟨hm, hell, hgamma⟩ := hW.e2_gamma_floor hq hdq hgap hglobal
  have hb := R.isFullReverseFlow.plateau_budget hW hd hgap R.plateau R.height
    (R.classMass_le hW) (fun v hv => (R.classMass_eq_iff hW v).mpr hv)
  rw [hcard] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have henergy := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have hpaid : 2 * (c - m * d) + m ≤ 2 * (1 + m) * R.height ^ 2 := by
    nlinarith only [hb.1, hb.2, henergy]
  have hfloor := e2_gapFloor_gt_three_eighths_square hq
  rw [← neg_eq_iff_eq_neg.mpr hm] at hfloor
  by_contra hn
  have ht : R.height ≤ 3 / 8 := le_of_not_gt hn
  have hsq : R.height ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by nlinarith [R.height_pos]
  have hscaled := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ 2 * (1 + m) by linarith [hell.2])
  nlinarith [hpaid, hgamma, hfloor, hscaled]
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
private theorem exists_e2_peak_quarter_or_universal
    (S : SelectedHighLowStructure W m)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    0 < forwardPeakGap d c m ∧ ∃ i : S.I,
      0 < S.originalAtomMass i ∧
      ((∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H) ∨
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.N)) ∧
      S.IsCommonForwardPeak d c i ∧
      (∀ k : S.I, k ≠ i → S.originalAtomMass k < S.originalAtomMass i) ∧
      (2 * (c - m * d) + m + (-m) * (∑' k, (S.originalAtomMass k) ^ 2) ≤
        2 * (S.originalAtomMass i) ^ 2) ∧
      ((∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
        (PhysicalRepresentative.adjacency W m p.1 p.2 = true ↔ S.ρ p.2 ≠ i.val)) ∨
        1 / 4 < S.originalAtomMass i) := by
  by_cases hlow : q < 2 / 15
  · obtain ⟨hΔ, i, hA, hside, hpeak, hlargest, hreserve, _, hcaseSplit⟩ :=
      S.exists_original_e2_peak_quarter_or_universal hW ⟨hq.1, hlow⟩ hdq hgap hglobal
    exact ⟨hΔ, i, hA, hside, hpeak, hlargest, hreserve, hcaseSplit⟩
  · have hqhigh : q ∈ Icc (2 / 15 : ℝ) (1 / 5) := ⟨le_of_not_gt hlow, hq.2⟩
    obtain ⟨hΔ, i, hA, hside, hpeak, hlargest, hreserve, _, _⟩ :=
      S.exists_original_forward_quarter_peak hW hqhigh hdq hgap hglobal
    exact ⟨hΔ, i, by linarith, hside, hpeak, hlargest, hreserve, Or.inr hA⟩
theorem exists_original_universal_e2_two_center_peak
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hcard : R.plateau.card = 2) :
    0 < forwardPeakGap d c m ∧ ∃ i : S.I,
      0 < S.originalAtomMass i ∧ S.IsCommonForwardPeak d c i ∧
      (∀ k : S.I, k ≠ i → S.originalAtomMass k < S.originalAtomMass i) ∧
      (2 * (c - m * d) + m + (-m) * (∑' k, (S.originalAtomMass k) ^ 2) ≤
        2 * (S.originalAtomMass i) ^ 2) ∧
      ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
        (PhysicalRepresentative.adjacency W m p.1 p.2 = true ↔ S.ρ p.2 ≠ i.val) := by
  obtain ⟨hΔ, i, hA, hside, hpeak, hlargest, hreserve, hcaseSplit⟩ :=
    exists_e2_peak_quarter_or_universal S hW hq hdq hgap hglobal
  refine ⟨hΔ, i, hA, hpeak, hlargest, hreserve, ?_⟩
  rcases hcaseSplit with huniversal | hquarter
  · exact huniversal
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem hq
  obtain ⟨r, u, hru, hp⟩ := Finset.card_eq_two.mp hcard
  have hheight := R.e2_height_gt_three_eighths hW hq hdq hgap hglobal hcard
  have hlarge : 1 - 2 * R.height < S.originalAtomMass i := by linarith
  have hmax (k : S.I) : S.originalAtomMass k ≤ S.originalAtomMass i := by
    by_cases hki : k = i
    · rw [hki]
    · exact (hlargest k hki).le
  have huniversalHead (hi : i ∈ R.plateau) :
      ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
        (PhysicalRepresentative.adjacency W m p.1 p.2 = true ↔ S.ρ p.2 ≠ i.val) := by
    have hneutral : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.N := by
      rcases hside with hhigh | hneutral
      · have hnotHigh := R.plateau_eligible i hi
        obtain ⟨x, _, hh, hn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
          (S.hfibers i.val i.property).2.1.ne' (hhigh.and hnotHigh)
        exact False.elim (hn hh)
      · exact hneutral
    exact S.neutral_atom_physical_adjacency i hW hd hgap hneutral
  rcases R.original_atom_twoCenter_location i r u hru hW hp hlarge with
    hr | hu | hprivateFirst | hprivateSecond | hshared
  · obtain ⟨x, hx, hrx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers i.val i.property).2.1.ne' hr
    have hir : i = r := Subtype.ext (hx.symm.trans hrx)
    apply huniversalHead
    rw [hir, hp]
    simp
  · obtain ⟨x, hx, hux⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers i.val i.property).2.1.ne' hu
    have hiu : i = u := Subtype.ext (hx.symm.trans hux)
    apply huniversalHead
    rw [hiu, hp]
    simp
  · exact False.elim (R.no_e2_private_largest_atom i r u hru hp hprivateFirst hmax
      hW hq hdq hgap hglobal)
  · have hp' : R.plateau = {u, r} := by simpa only [Finset.pair_comm] using hp
    exact False.elim (R.no_e2_private_largest_atom i u r hru.symm hp' hprivateSecond hmax
      hW hq hdq hgap hglobal)
  · have hintercept := hW.e2_intercept_guard hq hdq hgap hglobal
    have hm := (hW.e2_gamma_floor hq hdq hgap hglobal).1
    have hmult := E2PrivateCurvature.multiplier_ge_nine_elevenths ⟨hq.1.le, hq.2⟩
    have hslope : (1 / 2 : ℝ) < -m := by rw [hm]; linarith
    have hsharedBound := R.twoCenter_shared_mass_lt r u hru hW hd hgap hp hintercept hslope
    have hsub := (ae_restrict_iff' (S.hfibers i.val i.property).1).mp hshared
    have hmass : S.originalAtomMass i ≤ μ.real (S.twoCenterShared r u) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
    exact False.elim (by linarith [hsharedBound.1, hsharedBound.2])
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- UpperE2ParameterGuards
section
noncomputable section
namespace Erdos1017.UpperE2Parameter
open LowerE2Scalar
theorem missingMass_mem {q : ℝ} (hq : q ∈ Set.Icc (1 / 5 : ℝ) (213 / 1000)) :
    missingMass q ∈ Set.Ioc (23 / 100 : ℝ) (3509 / 14884) := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hR := denominator_pos hq0
  have h2 : q ^ 2 ≤ (213 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hq0 hq.2 2
  have h3 : (1 / 5 : ℝ) ^ 3 ≤ q ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hq.1 3
  have h3' : q ^ 3 ≤ (213 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ hq0 hq.2 3
  have h4 : (1 / 5 : ℝ) ^ 4 ≤ q ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hq.1 4
  constructor
  · have hid : (missingMass q - 23 / 100) * (800 * denominator q ^ 2) =
        216 - 576 * q - 2484 * q ^ 2 + 3024 * q ^ 3 + 1116 * q ^ 4 := by
      unfold missingMass
      field_simp
      simp only [denominator]
      ring
    have hpoly : 0 < 216 - 576 * q - 2484 * q ^ 2 + 3024 * q ^ 3 + 1116 * q ^ 4 := by
      norm_num at h2 h3 h4
      linarith [hq.2]
    rw [← hid] at hpoly
    exact sub_pos.mp ((mul_pos_iff_of_pos_right (by positivity)).mp hpoly)
  · have hid : (3509 / 14884 - missingMass q) * (29768 * denominator q ^ 2) =
        (5 * q - 1) * (7866 + 15498 * q - 23679 * q ^ 2 - 8271 * q ^ 3) := by
      unfold missingMass
      field_simp
      simp only [denominator]
      ring
    have hpoly : 0 ≤ 7866 + 15498 * q - 23679 * q ^ 2 - 8271 * q ^ 3 := by
      norm_num at h2 h3'
      linarith
    have hprod := mul_nonneg (show 0 ≤ 5 * q - 1 by linarith [hq.1]) hpoly
    rw [← hid] at hprod
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (by positivity)).mp hprod)
theorem multiplier_mem {q : ℝ} (hq : q ∈ Set.Icc (1 / 5 : ℝ) (213 / 1000)) :
    multiplier q ∈ Set.Ioc (4 / 5 : ℝ) (9 / 11) := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hden : 0 < 2 + q := by linarith
  unfold multiplier
  constructor
  · apply (lt_div_iff₀ hden).mpr
    linarith [hq.2]
  · apply (div_le_iff₀ hden).mpr
    linarith [hq.1]
theorem gapFloor_ge {q : ℝ} (hq : q ∈ Set.Icc (1 / 5 : ℝ) (213 / 1000)) :
    (7 / 122 : ℝ) ≤ gapFloor q := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hR := denominator_pos hq0
  have hid : (gapFloor q - 7 / 122) * (122 * denominator q) =
      (5 * q - 1) * (23 * q + 7) := by
    unfold gapFloor
    field_simp
    simp only [denominator]
    ring
  have hprod := mul_nonneg (show 0 ≤ 5 * q - 1 by linarith [hq.1])
    (show 0 ≤ 23 * q + 7 by linarith)
  rw [← hid] at hprod
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (by positivity)).mp hprod)
theorem gapFloor_div_multiplier_ge {q : ℝ}
    (hq : q ∈ Set.Icc (1 / 5 : ℝ) (213 / 1000)) :
    (77 / 1098 : ℝ) ≤ gapFloor q / multiplier q := by
  have hell := multiplier_mem hq
  have hfloor := gapFloor_ge hq
  apply (le_div_iff₀ (show 0 < multiplier q by linarith [hell.1])).mpr
  linarith [hell.2]
theorem gapFloor_ge_correlated {q : ℝ}
    (hq : q ∈ Set.Icc (1 / 5 : ℝ) (213 / 1000)) :
    16477 / 67100 - (23 / 100) * multiplier q ≤ gapFloor q := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hR := denominator_pos hq0
  have hq2 : 2 + q ≠ 0 := by linarith
  have h2 : (1 / 5 : ℝ) ^ 2 ≤ q ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hq.1 2
  have hid : (gapFloor q + (23 / 100) * multiplier q - 16477 / 67100) *
      (67100 * denominator q * (q + 2)) =
      (5 * q - 1) * (2088 - 10134 * q + 7038 * q ^ 2) := by
    unfold gapFloor multiplier
    field_simp
    simp only [denominator]
    ring
  have hpoly : 0 ≤ 2088 - 10134 * q + 7038 * q ^ 2 := by
    norm_num at h2
    linarith [hq.2]
  have hprod := mul_nonneg (show 0 ≤ 5 * q - 1 by linarith [hq.1]) hpoly
  rw [← hid] at hprod
  have hnonneg := (mul_nonneg_iff_of_pos_right (by positivity)).mp hprod
  linarith
theorem twoHeadValue_gt {q : ℝ} (hq : q ∈ Set.Icc (1 / 5 : ℝ) (213 / 1000)) :
    (123 / 1000 : ℝ) < Benchmark.twoHeadValue ((q + 2) / 3) := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hR := denominator_pos hq0
  have hq2 : 2 + q ≠ 0 := by linarith
  have h2 : q ^ 2 ≤ (213 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hq0 hq.2 2
  have h3 : (1 / 5 : ℝ) ^ 3 ≤ q ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hq.1 3
  have h4 : q ^ 4 ≤ (213 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ hq0 hq.2 4
  have hvalue : Benchmark.twoHeadValue ((q + 2) / 3) =
      (gapFloor q + multiplier q * missingMass q) / 2 := by
    linarith [gapFloor_eq_twoHeadValue hq0]
  have hid : (Benchmark.twoHeadValue ((q + 2) / 3) - 123 / 1000) *
      (16000 * denominator q ^ 2) =
      2032 - 7552 * q - 13368 * q ^ 2 + 28448 * q ^ 3 - 6968 * q ^ 4 := by
    rw [hvalue]
    unfold gapFloor multiplier missingMass
    field_simp
    simp only [denominator]
    ring
  have hpoly : 0 < 2032 - 7552 * q - 13368 * q ^ 2 + 28448 * q ^ 3 - 6968 * q ^ 4 := by
    norm_num at h2 h3 h4
    linarith [hq.2]
  rw [← hid] at hpoly
  exact sub_pos.mp ((mul_pos_iff_of_pos_right (by positivity)).mp hpoly)
end Erdos1017.UpperE2Parameter
end
end
-- SelectedUpperE2PeakThird
section
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators
namespace Erdos1017.LowerE2Scalar
private theorem upper_third_gap {q : ℝ}
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000)) :
    (4 - 3 * multiplier q) / 27 < gapFloor q := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hR := denominator_pos hq0
  have hq2 : q + 2 ≠ 0 := by linarith
  have hid : (gapFloor q - (4 - 3 * multiplier q) / 27) *
      (54 * denominator q * (q + 2)) =
      40 * q ^ 3 + 33 * q ^ 2 + 12 * q - 4 := by
    unfold gapFloor multiplier
    field_simp
    unfold denominator
    ring
  have h2 : (1 / 5 : ℝ) ^ 2 ≤ q ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hq.1 2
  have h3 : (1 / 5 : ℝ) ^ 3 ≤ q ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hq.1 3
  have hpoly : 0 < 40 * q ^ 3 + 33 * q ^ 2 + 12 * q - 4 := by
    nlinarith [h2, h3, hq.1]
  rw [← hid] at hpoly
  have hden : 0 < 54 * denominator q * (q + 2) := by positivity
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hden).mp hpoly)
private theorem upper_D_le_third {ell A : ℝ}
    (hell : ell ∈ Ioc (4 / 5 : ℝ) (9 / 11))
    (hA : A ∈ Icc (1 / 4 : ℝ) (1 / 3)) :
    (-1 + 8 * A - (7 + 6 * ell) * A ^ 2) / 6 ≤
      (4 - 3 * ell) / 27 := by
  have hcoef : 0 ≤ 7 + 6 * ell := by linarith [hell.1]
  have hsum : A + 1 / 3 ≤ (2 / 3 : ℝ) := by linarith [hA.2]
  have hprod := mul_le_mul_of_nonneg_left hsum hcoef
  have hbracket : 0 ≤ 8 - (7 + 6 * ell) * (A + 1 / 3) := by
    nlinarith [hprod, hell.2]
  have hnonneg := mul_nonneg (sub_nonneg.mpr hA.2) hbracket
  nlinarith [hnonneg]
end Erdos1017.LowerE2Scalar
namespace Erdos1017.CappedModel
private theorem upper_gamma_floor {q d c m : ℝ}
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hm : m = -LowerE2Scalar.multiplier q)
    (hgap : benchmark d < c) :
    LowerE2Scalar.gapFloor q < 2 * (c - m * d) + m := by
  have hid := LowerE2Scalar.gapFloor_eq_twoHeadValue (show 0 ≤ q by linarith [hq.1])
  rw [hvalue] at hgap
  rw [hm, hdq]
  nlinarith [hid, hgap]
end Erdos1017.CappedModel
namespace Erdos1017.LowerE2Scalar
private theorem upper_D_of_sharp_budget {A ell σ C γ E : ℝ}
    (hA : 0 < A) (hell : 4 / 5 < ell) (hσ : 0 ≤ σ) (hE : 0 ≤ E)
    (hC : C ≤ A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12 + σ / 3)
    (hbudget : γ + E = 2 * C - ell * (A ^ 2 + σ)) :
    γ ≤ (-1 + 8 * A - (7 + 6 * ell) * A ^ 2) / 6 := by
  have hA0 : A ≠ 0 := ne_of_gt hA
  have hid : 2 * (A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12) -
      ell * A ^ 2 = (-1 + 8 * A - (7 + 6 * ell) * A ^ 2) / 6 := by
    field_simp
    ring
  have hσterm : (2 / 3 - ell) * σ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hσ
  nlinarith [hid, hC, hbudget, hE, hσterm]
end Erdos1017.LowerE2Scalar
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem exists_original_upper_e2_peak_gt_third
    (S : SelectedHighLowStructure W m)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    0 < forwardPeakGap d c m ∧ ∃ i : S.I,
      1 / 3 < S.originalAtomMass i ∧
      ((∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.H) ∨
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.N)) ∧
      (∀ (v : Ω × Ω → ℝ), S.IsFullForwardFlow v →
        0 < S.forwardClassMass v i ∧
        ForwardPeak.massPeak (S.forwardClassMass v) = S.forwardClassMass v i ∧
        ForwardPeak.IsSeparatedPeak (S.forwardClassMass v) (forwardPeakGap d c m) i) ∧
      (∀ k : S.I, k ≠ i → S.originalAtomMass k < S.originalAtomMass i) ∧
      (2 * (c - m * d) + m + (-m) * (∑' k, (S.originalAtomMass k) ^ 2) ≤
        2 * (S.originalAtomMass i) ^ 2) ∧
      ((∑' k : {k : S.I // k ≠ i}, (S.originalAtomMass k.val) ^ 2) <
        (S.originalAtomMass i) ^ 2) := by
  have hmass := UpperE2Parameter.missingMass_mem hq
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    constructor <;> linarith [hmass.1, hmass.2]
  have hs := hW.strict_gap_structure hd hgap
  have hderivW : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) (density W) := by
    rw [hW.density_eq]
    exact hderiv
  have hm : m = -LowerE2Scalar.multiplier q :=
    full_stationary_multiplier_eq_benchmark_deriv W hW.full hglobal hderivW
      m _ hW.stationary hs.nonconstant_degree
  have hneg : -m = LowerE2Scalar.multiplier q := by rw [hm]; ring
  have hell := UpperE2Parameter.multiplier_mem hq
  have hellm : -m < 1 := by rw [hm]; linarith [hell.2]
  have hγfloor := upper_gamma_floor hq hdq hvalue hm hgap
  obtain ⟨hΔ, i, hA, hside, hpeak, hlargest, hreserve, hmajority, henv⟩ :=
    S.exists_original_forward_selector_envelope hW hd hgap hellm
  let A := S.originalAtomMass i
  have hAqu : 1 / 4 < A := by
    by_contra hn
    have hAquarter : A ∈ Icc (0 : ℝ) (1 / 4) := ⟨hA.le, le_of_not_gt hn⟩
    have henvbound := ForwardPeak.selectorEnvelope_le_quarter
      (ell := -m) (A := A)
      ⟨by rw [hm]; linarith [hell.1], by rw [hm]; linarith [hell.2]⟩ hAquarter
    have hgapquarter := LowerE2Scalar.quarter_gap_pos (q := q) (by linarith [hq.1])
    rw [hneg] at henv henvbound
    change 2 * (c - m * d) + m ≤
      ForwardPeak.selectorEnvelope (LowerE2Scalar.multiplier q) A at henv
    nlinarith [hγfloor, henv, henvbound, hgapquarter]
  have hAthird : 1 / 3 < A := by
    by_contra hn
    have hAinterval : A ∈ Icc (1 / 4 : ℝ) (1 / 3) :=
      ⟨hAqu.le, le_of_not_gt hn⟩
    have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∉ S.L := by
      rcases hside with hH | hN
      · exact hH.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
      · exact hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
    obtain ⟨v, hv, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
    have hret := hv.classMass_eq_original_of_avoids_nonlow i hnonlow havoid
    have hmax (k : S.I) : S.forwardClassMass v k ≤ S.forwardClassMass v i := by
      by_cases hki : k = i
      · rw [hki]
      · have hsep := (hpeak v hv).2.2 k hki
        linarith
    obtain ⟨_, hσraw, _, _, hmiddle, _⟩ :=
      hv.endpoint_sharp_selector_bounds hW hd hgap i (hpeak v hv).1 hmax
    let σ := 1 - 2 * density hv.endpoint - A ^ 2
    rw [hret] at hσraw hmiddle
    have hσ : 0 ≤ σ := by
      change 0 ≤ σ at hσraw
      exact hσraw
    have hT : (1 - A) / A ∈ Icc (2 : ℝ) 3 := by
      constructor
      · apply (le_div_iff₀ hA).mpr
        nlinarith [hAinterval.2]
      · apply (div_le_iff₀ hA).mpr
        nlinarith [hAinterval.1]
    have hC : objective hv.endpoint ≤
        A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12 + σ / 3 := by
      change (1 - A) / A ∈ Icc (2 : ℝ) 3 →
        objective hv.endpoint ≤
          A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12 + σ / 3
        at hmiddle
      exact hmiddle hT
    let γ := 2 * (c - m * d) + m
    let E := KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
      (MissingFlow.direction μ v)
    let ell := LowerE2Scalar.multiplier q
    have hE : 0 ≤ E := hv.energy_nonnegative hW hd hgap
    have hbudget : γ + E = 2 * objective hv.endpoint - ell * (A ^ 2 + σ) := by
      have hb := hv.endpoint_budget hW
      have hmul := congrArg (fun z : ℝ => z * (1 - 2 * density hv.endpoint)) hm
      dsimp [γ, E, ell, A, σ]
      nlinarith [hb, hmul]
    have hD := LowerE2Scalar.upper_D_of_sharp_budget hA hell.1 hσ hE hC hbudget
    have hDthird := LowerE2Scalar.upper_D_le_third hell hAinterval
    have hgapthird := LowerE2Scalar.upper_third_gap hq
    dsimp [γ, ell, A] at hD hDthird
    nlinarith [hγfloor, hD, hDthird, hgapthird]
  exact ⟨hΔ, i, hAthird, hside, hpeak, hlargest, hreserve, hmajority⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
