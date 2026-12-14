import Conjectures.Erdos.P1017.Part074

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedCuspPositiveSource
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
namespace ReverseRecovery
theorem cusp_plateau_singleton (R : S.ReverseRecovery) (k : ℕ) (hk : 4 ≤ k)
    (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    ∃ r : S.I, R.plateau = {r} := by
  obtain ⟨hd, hslope, _, _, _⟩ := hW.cusp_contact_parameters k (by omega) hdk hgap hglobal
  have hL := Benchmark.split_cusp_lower_slope_ge_eleven_tenths k hk
  have hm : 1 < -m := by linarith [hslope.1]
  have hcard := R.card_lt_two_div_neg_multiplier hW hd hgap
  have hmul := (lt_div_iff₀ (by linarith : 0 < -m)).mp hcard
  have hnatpos := R.plateau_nonempty.card_pos
  have hreal : (R.plateau.card : ℝ) < 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) R.plateau.card]
  have hnat : R.plateau.card < 2 := by exact_mod_cast hreal
  exact Finset.card_eq_one.mp (by omega)
private theorem height_le_reciprocal_of_zero_source (R : S.ReverseRecovery)
    (r : S.I) (hr : R.plateau = {r}) (k : ℕ) (hk : 4 ≤ k)
    (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hzero : (∫ p in (S.reverseCompulsorySource R.plateau) ×ˢ
      (S.reverseCompulsorySource R.plateau), adjacencyKernel W p.1 p.2 ∂μ.prod μ) = 0) :
    R.height ≤ 1 / (k : ℝ) := by
  let P := {x | S.ρ x = r.val}
  let C := S.reverseCompulsorySource R.plateau
  have hP : MeasurableSet P := (S.hfibers r.val r.property).1
  have hC : MeasurableSet C := R.measurableSet_source
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hSource : C = S.reverseCompulsorySource {r} := by dsimp [C]; rw [hr]
  rw [← hSource] at hg
  have hi : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using KernelOperator.integrable_kernel_bilinear
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hCC : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ C → adjacencyKernel W p.1 p.2 = 0 := by
    have he := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall (fun p : Ω × Ω => (adjacency_moment_mem W p).1))
      hi.integrableOn).mp hzero
    exact ((ae_restrict_iff' (hC.prod hC)).mp he).mono (fun _ hp hx hy => hp ⟨hx, hy⟩)
  have hind : ∀ᵐ p ∂(μ.restrict (P ∪ C)).prod (μ.restrict (P ∪ C)),
      adjacencyKernel W p.1 p.2 = 0 := by
    rw [Measure.prod_restrict]
    apply (ae_restrict_iff' ((hP.union hC).prod (hP.union hC))).mpr
    filter_upwards [hg.zero_II, hg.zero_IC, hCC,
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.zero_IC,
      adjacencyKernel_symm W] with p hPP hPC hCC hCP hs hp
    rcases hp.1 with hx | hx <;> rcases hp.2 with hy | hy
    · exact hPP hx hy
    · exact hPC hx hy
    · exact hs.trans (hCP hy hx)
    · exact hCC hx hy
  have hsquare := independent_set_mass_sq_le_missing_density W (P ∪ C) (hP.union hC) hind
  rw [measureReal_union hg.disjoint_IC hC, hW.density_eq, hdk] at hsquare
  have hheight := R.singleton_height_eq_mass_add_source r hr
  rw [← hSource] at hheight
  change R.height = μ.real P + μ.real C at hheight
  rw [← hheight] at hsquare
  have hrecip : 0 ≤ 1 / (k : ℝ) := by positivity
  have he : 1 - 2 * ((1 - 1 / (k : ℝ) ^ 2) / 2) = (1 / (k : ℝ)) ^ 2 := by
    rw [one_div_pow]
    ring
  rw [he] at hsquare
  have hsq : R.height ^ 2 ≤ (1 / (k : ℝ)) ^ 2 := hsquare
  exact (sq_le_sq₀ R.height_pos.le hrecip).mp hsq
theorem cusp_source_edge_integral_pos (R : S.ReverseRecovery) (k : ℕ) (hk : 4 ≤ k)
    (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    0 < ∫ p in (S.reverseCompulsorySource R.plateau) ×ˢ (S.reverseCompulsorySource R.plateau),
      adjacencyKernel W p.1 p.2 ∂μ.prod μ := by
  obtain ⟨hd, hslope, _, _, _⟩ := hW.cusp_contact_parameters k (by omega) hdk hgap hglobal
  obtain ⟨r, hr⟩ := R.cusp_plateau_singleton k hk hdk hW hgap hglobal
  have hnonneg : 0 ≤ ∫ p in (S.reverseCompulsorySource R.plateau) ×ˢ
      (S.reverseCompulsorySource R.plateau), adjacencyKernel W p.1 p.2 ∂μ.prod μ :=
    integral_nonneg (fun p => (adjacency_moment_mem W p).1)
  by_contra hpos
  have hzero := le_antisymm (le_of_not_gt hpos) hnonneg
  have hcap := R.height_le_reciprocal_of_zero_source r hr k hk hdk hW hd hgap hzero
  let ν := missingFlowEndpointLaw μ R.flow
  let := R.isFullReverseFlow.endpoint_probability
  let : NullSingletonClass ν := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  have hmass : MultipartiteClassMasses.classMass ν S.collapsedPartLabel r = R.height :=
    (R.classMass_eq_iff hW r).mpr (by rw [hr]; exact Finset.mem_singleton_self r)
  have hcost := MultipartiteClassMasses.objective_le_cusp_cap R.isFullReverseFlow.endpoint
    (R.isFullReverseFlow.endpoint_fullFeasible hW.full) S.collapsedPartLabel S.measurable_collapsedPartLabel
    (by
      filter_upwards [R.isFullReverseFlow.endpoint_collapsed_support hW hd hgap] with p hp
      split_ifs at hp ⊢ <;> exact hp)
    r (hmass ▸ R.height_pos) (by
      intro j
      rw [hmass]
      exact R.classMass_le hW j) k hk (hmass ▸ hcap)
  have hbudget := R.isFullReverseFlow.endpoint_budget hW
  have henergy := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have hdrop := R.isFullReverseFlow.endpoint_density_lt hW hd hgap
  have hvalue : benchmark d = ((k : ℝ) - 1) / (k : ℝ) ^ 3 := by
    have hband : d ∈ Ioo (1 / 2 - Benchmark.epsilonStar) (1 / 2) := by
      rw [hdk]
      exact Benchmark.split_cusp_mem_band k (by omega)
    have hsqrt : Real.sqrt (1 - 2 * d) = 1 / (k : ℝ) := by
      rw [hdk]
      have he : 1 - 2 * ((1 - 1 / (k : ℝ) ^ 2) / 2) = (1 / (k : ℝ)) ^ 2 := by ring
      rw [he, Real.sqrt_sq (by positivity)]
    rw [(Benchmark.benchmark_split_eventually hband).eq_of_nhds, hsqrt]
    exact Benchmark.splitValue_reciprocal k (by omega)
  have hcredit := mul_pos (sub_pos.mpr hslope.1) (sub_pos.mpr hdrop)
  rw [hvalue] at hgap
  rw [hdk] at hbudget hdrop hcredit
  nlinarith
theorem cusp_positive_source_reduction (R : S.ReverseRecovery) (k : ℕ) (hk : 4 ≤ k)
    (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    ∃ r : S.I, R.plateau = {r} ∧ 0 < μ.real (S.reverseCompulsorySource R.plateau) ∧
      0 < ∫ p in (S.reverseCompulsorySource R.plateau) ×ˢ (S.reverseCompulsorySource R.plateau),
        adjacencyKernel W p.1 p.2 ∂μ.prod μ := by
  obtain ⟨r, hr⟩ := R.cusp_plateau_singleton k hk hdk hW hgap hglobal
  have he := R.cusp_source_edge_integral_pos k hk hdk hW hgap hglobal
  have hmass : 0 < μ.real (S.reverseCompulsorySource R.plateau) := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro hz
    have hnull : μ.prod μ ((S.reverseCompulsorySource R.plateau) ×ˢ
        (S.reverseCompulsorySource R.plateau)) = 0 := by
      rw [Measure.prod_prod, hz, zero_mul]
    have hi : (∫ p in (S.reverseCompulsorySource R.plateau) ×ˢ
        (S.reverseCompulsorySource R.plateau), adjacencyKernel W p.1 p.2 ∂μ.prod μ) = 0 := by
      rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
    linarith
  exact ⟨r, hr, hmass, he⟩
end ReverseRecovery
theorem exists_cusp_positive_source_recovery (S : SelectedHighLowStructure W m)
    (k : ℕ) (hk : 4 ≤ k) (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2)
    (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    ∃ (R : S.ReverseRecovery) (r : S.I), R.plateau = {r} ∧
      0 < μ.real (S.reverseCompulsorySource R.plateau) ∧
      0 < ∫ p in (S.reverseCompulsorySource R.plateau) ×ˢ (S.reverseCompulsorySource R.plateau),
        adjacencyKernel W p.1 p.2 ∂μ.prod μ := by
  have hd := (hW.cusp_contact_parameters k (by omega) hdk hgap hglobal).1
  obtain ⟨R⟩ := S.exists_reverseRecovery hW hd hgap
  obtain ⟨r, hr, hmass, he⟩ := R.cusp_positive_source_reduction k hk hdk hW hgap hglobal
  exact ⟨R, r, hr, hmass, he⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- JoinedCellCollapse
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.JoinedCellCollapse
open MultipartiteDustAtomization
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
def adjacency (A : Ω → Ω → Bool) (J : Set Ω) (x y : Ω) : Bool :=
  if x ∈ J ∧ y ∈ J then false else A x y
theorem measurable_adjacency (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (J : Set Ω) (hJ : MeasurableSet J) :
    Measurable (Function.uncurry (adjacency A J)) :=
  Measurable.ite ((hJ.preimage measurable_fst).inter (hJ.preimage measurable_snd))
    measurable_const hA
omit [MeasurableSpace Ω] [IsProbabilityMeasure ν] in
theorem adjacency_symm (A : Ω → Ω → Bool) (J : Set Ω)
    (hsym : ∀ x y, A x y = A y x) (x y : Ω) :
    adjacency A J x y = adjacency A J y x := by
  simp only [adjacency, and_comm, hsym x y]
omit [MeasurableSpace Ω] [IsProbabilityMeasure ν] in
theorem clique_at_most_one {n : ℕ} (A : Ω → Ω → Bool) (J : Set Ω)
    (v : Fin n → Ω) (hv : FiniteArity.TupleClique (adjacency A J) v)
    (i j : Fin n) (hij : i ≠ j) (hi : v i ∈ J) : v j ∉ J := by
  intro hj
  have h := hv i j hij
  simp only [adjacency, hi, hj, and_self, ↓reduceIte, Bool.false_eq_true] at h
omit [MeasurableSpace Ω] [IsProbabilityMeasure ν] in
private theorem clique_dummy {n : ℕ} (A : Ω → Ω → Bool) (J : Set Ω)
    (v : Fin n → Ω) (hv : FiniteArity.TupleClique (adjacency A J) v) :
    FiniteArity.TupleClique
      (MultipartiteDustAtomization.adjacency
        (atomizedLabels (fun _ : Ω => (none : Option Unit)) J)) v := by
  intro i j hij
  by_cases hi : v i ∈ J
  · exact adjacency_atomized_cross _ J hi (clique_at_most_one A J v hv i j hij hi)
  · by_cases hj : v j ∈ J
    · rw [MultipartiteDustAtomization.adjacency_symm]
      exact adjacency_atomized_cross _ J hj hi
    · rw [adjacency_outside _ J hi hj]
      simp [MultipartiteDustAtomization.adjacency]
set_option maxHeartbeats 650000 in
theorem feasibleOrder (A : Ω → Ω → Bool) (J : Set Ω) (hJ : MeasurableSet J)
    (hJpos : 0 < ν J)
    (hjoin : ∀ᵐ p ∂ν.prod ν, p.1 ∈ J → p.2 ∉ J →
      A p.1 p.2 = true ∧ A p.2 p.1 = true)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) (hbound : ∀ p, Y p ∈ Icc (-3 : ℝ) 1)
    (hsym : ∀ x y, Y (x, y) = Y (y, x)) (n : ℕ)
    (htest : FiniteArity.FeasibleOrder ν A (fun x y => Y (x, y)) n) :
    FiniteArity.FeasibleOrder ν (adjacency A J)
      (fun x y => atomizedCharge (ν := ν) J Y (x, y)) n := by
  classical
  let σ := ProbabilityTheory.cond ν J
  have : IsProbabilityMeasure σ := cond_isProbabilityMeasure hJpos.ne'
  have hmem : ∀ᵐ z ∂σ, z ∈ J :=
    (show σ ≪ ν.restrict J from Measure.smul_absolutelyContinuous).ae_le (ae_restrict_mem hJ)
  have hsections : ∀ᵐ y ∂ν, ∀ᵐ z ∂σ, z ∈ J → y ∉ J →
      A z y = true ∧ A y z = true := by
    have hac : σ.prod ν ≪ ν.prod ν :=
      cond_absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
    have hs := (Measure.measurePreserving_swap (μ := ν) (ν := σ)).quasiMeasurePreserving.ae
      (hac.ae_le hjoin)
    exact Measure.ae_ae_of_ae_prod hs
  cases n with
  | zero =>
    exact Eventually.of_forall (fun v _ => by
      rw [FiniteArity.tupleCharge_small (by omega)]
      norm_num)
  | succ n =>
    have hresample : ∀ᵐ v ∂Measure.pi (fun _ : Fin (n + 1) => ν),
        ∀ i : Fin (n + 1), ∀ᵐ z ∂σ,
          FiniteArity.TupleClique A (Function.update v i z) →
            FiniteArity.tupleCharge (fun x y => Y (x, y)) (Function.update v i z) ≤ 1 := by
      apply ae_all_iff.mpr
      intro i
      exact IndependentCoordinateResampling.ae_update_pi (ν := ν) (n := n)
        σ (show σ ≪ ν from cond_absolutelyContinuous) i
        (fun w : Fin (n + 1) → Ω => FiniteArity.TupleClique A w →
          FiniteArity.tupleCharge (fun x y => Y (x, y)) w ≤ 1) htest
    have hrows : ∀ᵐ v ∂Measure.pi (fun _ : Fin (n + 1) => ν),
        ∀ j : Fin (n + 1), ∀ᵐ z ∂σ, z ∈ J → v j ∉ J →
          A z (v j) = true ∧ A (v j) z = true := by
      apply ae_all_iff.mpr
      intro j
      exact (measurePreserving_eval (fun _ : Fin (n + 1) => ν) j).quasiMeasurePreserving.ae hsections
    filter_upwards [htest, hresample, hrows] with v ht hr hrow hc
    by_cases hhas : ∃ i, v i ∈ J
    · obtain ⟨i, hi⟩ := hhas
      have havg := tupleCharge_average (fun _ : Ω => (none : Option Unit)) J hJpos Y hY
        hbound hsym v (clique_dummy A J v hc) i hi
      have hall : ∀ᵐ z ∂σ, ∀ j : Fin (n + 1), z ∈ J → v j ∉ J →
          A z (v j) = true ∧ A (v j) z = true := ae_all_iff.mpr hrow
      have hle : ∀ᵐ z ∂σ, FiniteArity.tupleCharge (fun x y => Y (x, y))
          (Function.update v i z) ≤ 1 := by
        filter_upwards [hr i, hmem, hall] with z hz hzin hj
        apply hz
        intro a b hab
        by_cases ha : a = i
        · subst a
          have hb : b ≠ i := Ne.symm hab
          rw [Function.update_self, Function.update_of_ne hb]
          exact (hj b hzin (clique_at_most_one A J v hc i b hab hi)).1
        · by_cases hb : b = i
          · subst b
            rw [Function.update_of_ne ha, Function.update_self]
            exact (hj a hzin (clique_at_most_one A J v hc i a (Ne.symm ha) hi)).2
          · rw [Function.update_of_ne ha, Function.update_of_ne hb]
            have hout := clique_at_most_one A J v hc i a (Ne.symm ha) hi
            simpa only [adjacency, hout, false_and, ↓reduceIte] using hc a b hab
      have h := integral_mono_ae havg.1 (integrable_const (1 : ℝ)) hle
      rw [havg.2] at h
      simpa using h
    · have hout : ∀ i, v i ∉ J := fun i hi => hhas ⟨i, hi⟩
      have heq : FiniteArity.tupleCharge
          (fun x y => atomizedCharge (ν := ν) J Y (x, y)) v =
          FiniteArity.tupleCharge (fun x y => Y (x, y)) v := by
        unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        by_cases hab : a = b
        · simp only [hab, ↓reduceIte]
        · simp only [hab, ↓reduceIte, atomizedCharge_outside J Y (hout a) (hout b)]
      rw [heq]
      apply ht
      intro a b hab
      simpa only [adjacency, hout a, false_and, ↓reduceIte] using hc a b hab
def probability (A : Ω → Ω → Bool) (J : Set Ω) (p : Ω × Ω) : unitInterval :=
  if adjacency A J p.1 p.2 = true then 1 else 0
theorem measurable_probability (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (J : Set Ω) (hJ : MeasurableSet J) :
    Measurable (probability A J) :=
  Measurable.ite ((measurable_adjacency A hA J hJ) (measurableSet_singleton true))
    measurable_const measurable_const
def model (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (hAsym : ∀ x y, A x y = A y x) (J : Set Ω) (hJ : MeasurableSet J)
    (hJpos : 0 < ν J) (Y : Ω × Ω → ℝ) (hY : Measurable Y)
    (hbound : ∀ p, Y p ∈ Icc (-3 : ℝ) 1) (hsym : ∀ x y, Y (x, y) = Y (y, x)) :
    Model Ω ν :=
  ScalarModel.model (probability A J) (DustAtomization.charge J hJpos Y hY hbound)
    (measurable_probability A hA J hJ) (DustAtomization.measurable_charge J hJ hJpos Y hY hbound)
    (Eventually.of_forall (fun p => by
      simp only [probability, Prod.swap, adjacency_symm A J hAsym p.2 p.1]))
    (Eventually.of_forall (DustAtomization.charge_symm J hJpos Y hY hbound hsym))
section ScalarModel
variable (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
  (hAsym : ∀ x y, A x y = A y x) (J : Set Ω) (hJ : MeasurableSet J)
  (hJpos : 0 < ν J) (Y : Ω × Ω → ℝ) (hY : Measurable Y)
  (hbound : ∀ p, Y p ∈ Icc (-3 : ℝ) 1) (hsym : ∀ x y, Y (x, y) = Y (y, x))
theorem adjacency_moment (p : Ω × Ω) :
    (model A hA hAsym J hJ hJpos Y hY hbound hsym).moment CappedColor.adjacency p =
      if adjacency A J p.1 p.2 = true then 1 else 0 := by
  rw [model, CappedModel.ScalarModel.adjacency_moment]
  simp only [probability]
  split_ifs <;> rfl
theorem charge_moment_ae
    (hjoin : ∀ᵐ p ∂ν.prod ν, p.1 ∈ J → p.2 ∉ J →
      A p.1 p.2 = true ∧ A p.2 p.1 = true)
    (hzero : ∀ p, A p.1 p.2 = false → Y p = 0) :
    ∀ᵐ p ∂ν.prod ν,
      (model A hA hAsym J hJ hJpos Y hY hbound hsym).moment CappedColor.charge p =
        atomizedCharge (ν := ν) J Y p := by
  have hswap := (Measure.measurePreserving_swap (μ := ν) (ν := ν)).quasiMeasurePreserving.ae hjoin
  filter_upwards [hjoin, hswap] with p hp hps
  rw [model, CappedModel.ScalarModel.charge_moment]
  change (probability A J p : ℝ) * atomizedCharge (ν := ν) J Y p = _
  by_cases hx : p.1 ∈ J
  · by_cases hy : p.2 ∈ J
    · simp only [atomizedCharge, hx, hy, ↓reduceIte, mul_zero]
    · have ha := (hp hx hy).1
      simp [probability, adjacency, hx, hy, ha]
  · by_cases hy : p.2 ∈ J
    · have ha : A p.1 p.2 = true := (hps hy hx).2
      simp [probability, adjacency, hx, ha]
    · by_cases ha : A p.1 p.2 = true
      · simp [probability, adjacency, hx, ha]
      · have hz := hzero p (Bool.eq_false_iff.mpr ha)
        simp only [atomizedCharge, hx, hy, ↓reduceIte, hz, mul_zero]
theorem fullFeasible_model
    (hjoin : ∀ᵐ p ∂ν.prod ν, p.1 ∈ J → p.2 ∉ J →
      A p.1 p.2 = true ∧ A p.2 p.1 = true)
    (htests : ∀ n, FiniteArity.FeasibleOrder ν A (fun x y => Y (x, y)) n) :
    FullFeasible (model A hA hAsym J hJ hJpos Y hY hbound hsym) := by
  apply CappedModel.ScalarModel.fullFeasible_model
    (probability A J) (DustAtomization.charge J hJpos Y hY hbound)
    (measurable_probability A hA J hJ) (DustAtomization.measurable_charge J hJ hJpos Y hY hbound)
    (Eventually.of_forall (fun p => by
      simp only [probability, Prod.swap, adjacency_symm A J hAsym p.2 p.1]))
    (Eventually.of_forall (DustAtomization.charge_symm J hJpos Y hY hbound hsym))
    (adjacency A J)
  · exact Eventually.of_forall (fun p hp => by simp [probability, hp])
  · intro n _
    exact feasibleOrder A J hJ hJpos hjoin Y hY hbound hsym n (htests n)
theorem objective_model
    (hjoin : ∀ᵐ p ∂ν.prod ν, p.1 ∈ J → p.2 ∉ J →
      A p.1 p.2 = true ∧ A p.2 p.1 = true)
    (hzero : ∀ p, A p.1 p.2 = false → Y p = 0) :
    objective (model A hA hAsym J hJ hJpos Y hY hbound hsym) =
      (∫ p, Y p ∂ν.prod ν) / 2 - (∫ p in J ×ˢ J, Y p ∂ν.prod ν) / 2 := by
  unfold objective
  rw [integral_congr_ae (charge_moment_ae A hA hAsym J hJ hJpos Y hY hbound hsym hjoin hzero),
    integral_atomizedCharge J hJ hJpos Y hY hbound hsym]
  ring
theorem density_model (W : Model Ω ν)
    (hAdj : ∀ᵐ p ∂ν.prod ν, W.moment CappedColor.adjacency p =
      if A p.1 p.2 = true then 1 else 0) :
    density (model A hA hAsym J hJ hJpos Y hY hbound hsym) =
      density W - (∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂ν.prod ν) / 2 := by
  let f : Ω × Ω → ℝ := fun p => if A p.1 p.2 = true then 1 else 0
  have hf : Integrable f (ν.prod ν) :=
    Integrable.of_bound
      (Measurable.ite (hA (measurableSet_singleton true)) measurable_const
        measurable_const).aestronglyMeasurable 1 (Eventually.of_forall (fun p => by
          dsimp [f]
          split_ifs <;> norm_num))
  have heq : (fun p => (model A hA hAsym J hJ hJpos Y hY hbound hsym).moment
      CappedColor.adjacency p) = fun p => f p - (J ×ˢ J).indicator f p := by
    funext p
    rw [adjacency_moment]
    by_cases hx : p.1 ∈ J <;> by_cases hy : p.2 ∈ J <;>
      simp [adjacency, hx, hy, f]
  unfold density
  rw [heq, integral_sub hf (hf.indicator (hJ.prod hJ)), integral_indicator (hJ.prod hJ)]
  have hwhole := integral_congr_ae hAdj
  have hinternal := integral_congr_ae (ae_restrict_of_ae hAdj :
    (fun p => W.moment CappedColor.adjacency p) =ᵐ[(ν.prod ν).restrict (J ×ˢ J)] f)
  rw [← hwhole, ← hinternal]
  simp only [adjacencyKernel]
  change ((_ : ℝ) - _) / 2 = _ / 2 - _ / 2
  ring
end ScalarModel
theorem exists_model (W : Model Ω ν) (hW : FullFeasible W)
    (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (hAsym : ∀ x y, A x y = A y x)
    (hAdj : ∀ᵐ p ∂ν.prod ν, W.moment CappedColor.adjacency p =
      if A p.1 p.2 = true then 1 else 0)
    (J : Set Ω) (hJ : MeasurableSet J) (hJpos : 0 < ν J)
    (hjoin : ∀ᵐ p ∂ν.prod ν, p.1 ∈ J → p.2 ∉ J →
      A p.1 p.2 = true ∧ A p.2 p.1 = true) :
    ∃ V : Model Ω ν, FullFeasible V ∧
      (∀ p, V.moment CappedColor.adjacency p = if adjacency A J p.1 p.2 = true then 1 else 0) ∧
      (∀ᵐ p ∂ν.prod ν, V.moment CappedColor.charge p =
        atomizedCharge (ν := ν) J (fun p => chargeKernel W p.1 p.2) p) ∧
      density V = density W - (∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂ν.prod ν) / 2 ∧
      objective V = objective W - (∫ p in J ×ˢ J, chargeKernel W p.1 p.2 ∂ν.prod ν) / 2 := by
  obtain ⟨Y, hY, hsym, hbound, hzero, hcharge, htests⟩ :=
    BinaryRepresentative.exists_scalar_representative W hW (Function.uncurry A) hA hAsym hAdj
  let V := model A hA hAsym J hJ hJpos Y hY hbound hsym
  have hwhole : (∫ p, Y p ∂ν.prod ν) / 2 = objective W := by
    unfold objective
    congr 1
    exact integral_congr_ae hcharge
  have hinternal : (∫ p in J ×ˢ J, Y p ∂ν.prod ν) =
      ∫ p in J ×ˢ J, chargeKernel W p.1 p.2 ∂ν.prod ν :=
    integral_congr_ae (ae_restrict_of_ae hcharge)
  refine ⟨V, fullFeasible_model A hA hAsym J hJ hJpos Y hY hbound hsym hjoin htests,
    adjacency_moment A hA hAsym J hJ hJpos Y hY hbound hsym, ?_,
    density_model A hA hAsym J hJ hJpos Y hY hbound hsym W hAdj, ?_⟩
  · filter_upwards [charge_moment_ae A hA hAsym J hJ hJpos Y hY hbound hsym hjoin hzero,
      atomizedCharge_congr_ae J hJpos Y (fun p => chargeKernel W p.1 p.2) hcharge]
      with p hp hq
    exact hp.trans hq
  · rw [objective_model A hA hAsym J hJ hJpos Y hY hbound hsym hjoin hzero, hwhole, hinternal]
end Erdos1017.CappedModel.JoinedCellCollapse
end
end
-- WholeSourceChild
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.WholeSourceChild
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
def weight (P I J : Set Ω) (r a z : ℝ) (x : Ω) : ℝ :=
  if x ∈ P then 0 else if x ∈ I then r / a else if x ∈ J then r / z else 1
theorem measurable_weight (P I J : Set Ω) (hP : MeasurableSet P)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (r a z : ℝ) :
    Measurable (weight P I J r a z) :=
  Measurable.ite hP measurable_const
    (Measurable.ite hI measurable_const (Measurable.ite hJ measurable_const measurable_const))
theorem integrable_weight (P I J : Set Ω) (hP : MeasurableSet P)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (r a z : ℝ) :
    Integrable (weight P I J r a z) ν := by
  apply Integrable.of_bound (measurable_weight P I J hP hI hJ r a z).aestronglyMeasurable
    (|r / a| + |r / z| + 1)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs]
  unfold weight
  split_ifs
  · simp only [abs_zero]
    positivity
  · linarith [abs_nonneg (r / z)]
  · linarith [abs_nonneg (r / a)]
  · simp only [abs_one]
    linarith [abs_nonneg (r / a), abs_nonneg (r / z)]
omit [MeasurableSpace Ω] [IsProbabilityMeasure ν] in
theorem weight_nonnegative (P I J : Set Ω) {r a z : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hz : 0 ≤ z) (x : Ω) :
    0 ≤ weight P I J r a z x := by
  unfold weight
  split_ifs
  · exact le_rfl
  · exact div_nonneg hr ha
  · exact div_nonneg hr hz
  · norm_num
omit [MeasurableSpace Ω] [IsProbabilityMeasure ν] in
theorem weight_eq_indicators (P I J : Set Ω) (hPI : Disjoint P I)
    (hPJ : Disjoint P J) (hIJ : Disjoint I J) (r a z : ℝ) (x : Ω) :
    weight P I J r a z x = 1 - P.indicator (fun _ => (1 : ℝ)) x +
      (r / a - 1) * I.indicator (fun _ => (1 : ℝ)) x +
      (r / z - 1) * J.indicator (fun _ => (1 : ℝ)) x := by
  by_cases hp : x ∈ P
  · have hi : x ∉ I := fun hx => Set.disjoint_left.mp hPI hp hx
    have hj : x ∉ J := fun hx => Set.disjoint_left.mp hPJ hp hx
    simp [weight, hp, hi, hj]
  · by_cases hi : x ∈ I
    · have hj : x ∉ J := fun hx => Set.disjoint_left.mp hIJ hi hx
      simp [weight, hp, hi, hj]
    · by_cases hj : x ∈ J <;> simp [weight, hp, hi, hj]
set_option maxHeartbeats 650000 in
theorem integral_weight (P I J : Set Ω) (hP : MeasurableSet P)
    (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hPI : Disjoint P I) (hPJ : Disjoint P J) (hIJ : Disjoint I J)
    (ha : 0 < ν.real I) (hz : 0 < ν.real J) :
    (∫ x, weight P I J ((ν.real P + ν.real I + ν.real J) / 2) (ν.real I) (ν.real J) x ∂ν) = 1 := by
  simp_rw [weight_eq_indicators P I J hPI hPJ hIJ]
  rw [integral_add, integral_add, integral_sub]
  · rw [integral_const_mul, integral_const_mul,
      integral_indicator hP, integral_indicator hI, integral_indicator hJ]
    simp only [integral_const, probReal_univ, measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
    field_simp [ha.ne', hz.ne']
    ring
  · exact integrable_const (μ := ν) (1 : ℝ)
  · exact (integrable_const (μ := ν) (1 : ℝ)).indicator hP
  · exact ((integrable_const (μ := ν) (1 : ℝ)).sub ((integrable_const (μ := ν) (1 : ℝ)).indicator hP))
  · exact ((integrable_const (μ := ν) (1 : ℝ)).indicator hI).const_mul (((ν.real P + ν.real I + ν.real J) / 2) / ν.real I - 1)
  · exact ((integrable_const (μ := ν) (1 : ℝ)).sub ((integrable_const (μ := ν) (1 : ℝ)).indicator hP)).add
      (((integrable_const (μ := ν) (1 : ℝ)).indicator hI).const_mul (((ν.real P + ν.real I + ν.real J) / 2) / ν.real I - 1))
  · exact ((integrable_const (μ := ν) (1 : ℝ)).indicator hJ).const_mul (((ν.real P + ν.real I + ν.real J) / 2) / ν.real J - 1)
theorem weighted_real_set (P I J : Set Ω) (hP : MeasurableSet P)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) {r a z : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (C : Set Ω) (hC : MeasurableSet C) (k : ℝ)
    (hk : ∀ x ∈ C, weight P I J r a z x = k) :
    (weightedMeasure (μ := ν) (weight P I J r a z)).real C = k * ν.real C := by
  rw [weightedMeasure_real_set _ (integrable_weight P I J hP hI hJ r a z)
    (Eventually.of_forall (weight_nonnegative P I J hr ha hz)) C hC]
  calc
    _ = ∫ _ in C, k ∂ν := integral_congr_ae ((ae_restrict_mem hC).mono hk)
    _ = k * ν.real C := by rw [setIntegral_const, smul_eq_mul, mul_comm]
def halfMass (ν : Measure Ω) (P I J : Set Ω) : ℝ :=
  (ν.real P + ν.real I + ν.real J) / 2
def law (ν : Measure Ω) (P I J : Set Ω) : Measure Ω :=
  weightedMeasure (μ := ν) (weight P I J (halfMass ν P I J) (ν.real I) (ν.real J))
omit [IsProbabilityMeasure ν] in
theorem halfMass_pos (P I J : Set Ω) (ha : 0 < ν.real I) (hz : 0 < ν.real J) :
    0 < halfMass ν P I J := by
  unfold halfMass
  linarith [measureReal_nonneg (μ := ν) (s := P)]
theorem law_probability (P I J : Set Ω) (hP : MeasurableSet P)
    (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hPI : Disjoint P I) (hPJ : Disjoint P J) (hIJ : Disjoint I J)
    (ha : 0 < ν.real I) (hz : 0 < ν.real J) : IsProbabilityMeasure (law ν P I J) :=
  weightedMeasure_probability (integrable_weight P I J hP hI hJ _ _ _)
    (Eventually.of_forall (weight_nonnegative P I J (halfMass_pos P I J ha hz).le ha.le hz.le))
    (integral_weight P I J hP hI hJ hPI hPJ hIJ ha hz)
theorem law_head_mass (P I J : Set Ω) (hP : MeasurableSet P)
    (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (ha : 0 < ν.real I) (hz : 0 < ν.real J) : (law ν P I J).real P = 0 := by
  rw [law, weighted_real_set P I J hP hI hJ (halfMass_pos P I J ha hz).le ha.le hz.le
    P hP 0 (fun x hx => by simp only [weight, hx, ↓reduceIte]), zero_mul]
theorem law_peak_mass (P I J : Set Ω) (hP : MeasurableSet P)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (hPI : Disjoint P I)
    (ha : 0 < ν.real I) (hz : 0 < ν.real J) :
    (law ν P I J).real I = halfMass ν P I J := by
  rw [law, weighted_real_set P I J hP hI hJ (halfMass_pos P I J ha hz).le ha.le hz.le
    I hI (halfMass ν P I J / ν.real I) (fun x hx => by
      have hp : x ∉ P := fun hp => Set.disjoint_left.mp hPI hp hx
      simp only [weight, hp, hx, ↓reduceIte]), div_mul_cancel₀ _ ha.ne']
theorem law_source_mass (P I J : Set Ω) (hP : MeasurableSet P)
    (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hPJ : Disjoint P J) (hIJ : Disjoint I J)
    (ha : 0 < ν.real I) (hz : 0 < ν.real J) :
    (law ν P I J).real J = halfMass ν P I J := by
  rw [law, weighted_real_set P I J hP hI hJ (halfMass_pos P I J ha hz).le ha.le hz.le
    J hJ (halfMass ν P I J / ν.real J) (fun x hx => by
      have hp : x ∉ P := fun hp => Set.disjoint_left.mp hPJ hp hx
      have hi : x ∉ I := fun hi => Set.disjoint_left.mp hIJ hi hx
      simp only [weight, hp, hi, hx, ↓reduceIte]), div_mul_cancel₀ _ hz.ne']
theorem law_outside_mass (P I J : Set Ω) (hP : MeasurableSet P)
    (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (ha : 0 < ν.real I) (hz : 0 < ν.real J)
    (C : Set Ω) (hC : MeasurableSet C) (hCP : Disjoint C P)
    (hCI : Disjoint C I) (hCJ : Disjoint C J) : (law ν P I J).real C = ν.real C := by
  rw [law, weighted_real_set P I J hP hI hJ (halfMass_pos P I J ha hz).le ha.le hz.le
    C hC 1 (fun x hx => by
      have hp : x ∉ P := fun hp => Set.disjoint_left.mp hCP hx hp
      have hi : x ∉ I := fun hi => Set.disjoint_left.mp hCI hx hi
      have hj : x ∉ J := fun hj => Set.disjoint_left.mp hCJ hx hj
      simp only [weight, hp, hi, hj, ↓reduceIte]), one_mul]
theorem exists_child (W : Model Ω ν) (hW : FullFeasible W)
    (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (hAsym : ∀ x y, A x y = A y x)
    (hAdj : ∀ᵐ p ∂ν.prod ν, W.moment CappedColor.adjacency p =
      if A p.1 p.2 = true then 1 else 0)
    (P I J : Set Ω) (hP : MeasurableSet P) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hPI : Disjoint P I) (hPJ : Disjoint P J) (hIJ : Disjoint I J)
    (ha : 0 < ν.real I) (hz : 0 < ν.real J)
    (hjoin : ∀ᵐ p ∂ν.prod ν, p.1 ∈ J → p.2 ∉ J → p.2 ∉ P →
      A p.1 p.2 = true ∧ A p.2 p.1 = true) :
    ∃ V : Model Ω (law ν P I J), FullFeasible V ∧
      (∀ p, V.moment CappedColor.adjacency p =
        if JoinedCellCollapse.adjacency A J p.1 p.2 = true then 1 else 0) ∧
      (∀ᵐ p ∂(law ν P I J).prod (law ν P I J), V.moment CappedColor.charge p =
        MultipartiteDustAtomization.atomizedCharge (ν := law ν P I J) J
          (fun p => chargeKernel W p.1 p.2) p) ∧
      objective V = KernelOperator.kernelEnergy (μ := ν) (chargeKernel W)
        (weight P I J (halfMass ν P I J) (ν.real I) (ν.real J)) / 2 -
          (∫ p in J ×ˢ J, chargeKernel W p.1 p.2 ∂(law ν P I J).prod (law ν P I J)) / 2 := by
  let w := weight P I J (halfMass ν P I J) (ν.real I) (ν.real J)
  have hw : Integrable w ν := integrable_weight P I J hP hI hJ _ _ _
  have hw0 : ∀ᵐ x ∂ν, 0 ≤ w x :=
    Eventually.of_forall (weight_nonnegative P I J (halfMass_pos P I J ha hz).le ha.le hz.le)
  have hw1 : (∫ x, w x ∂ν) = 1 := integral_weight P I J hP hI hJ hPI hPJ hIJ ha hz
  let ν' := law ν P I J
  have : IsProbabilityMeasure ν' := law_probability P I J hP hI hJ hPI hPJ hIJ ha hz
  have hac : ν' ≪ ν := withDensity_absolutelyContinuous _ _
  have hac2 := hac.prod hac
  have hPnull : ν' P = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top ν' P)).mp
    exact law_head_mass P I J hP hI hJ ha hz
  have hoffP : ∀ᵐ x ∂ν', x ∉ P := by
    rw [ae_iff]
    have he : {x | ¬x ∉ P} = P := by ext x; simp
    rw [he]
    exact hPnull
  have hjoin' : ∀ᵐ p ∂ν'.prod ν', p.1 ∈ J → p.2 ∉ J →
      A p.1 p.2 = true ∧ A p.2 p.1 = true := by
    filter_upwards [hac2.ae_le hjoin, Measure.quasiMeasurePreserving_snd.ae hoffP]
      with p hp hnot h₁ h₂
    exact hp h₁ h₂ hnot
  have hJpos : 0 < ν' J := by
    have hr : 0 < ν'.real J := by
      rw [law_source_mass P I J hP hI hJ hPJ hIJ ha hz]
      exact halfMass_pos P I J ha hz
    exact (ENNReal.toReal_pos_iff.mp hr).1
  have : IsProbabilityMeasure (weightedMeasure (μ := ν) w) := weightedMeasure_probability hw hw0 hw1
  let U := integrableReweight W w hw hw0 hw1
  obtain ⟨V, hV, hVA, hVY, _, hVc⟩ := JoinedCellCollapse.exists_model U
    (fullFeasible_integrableReweight W hW w hw hw0 hw1) A hA hAsym
    (hac2.ae_le hAdj) J hJ hJpos hjoin'
  refine ⟨V, hV, hVA, hVY, ?_⟩
  change objective V = KernelOperator.kernelEnergy (μ := ν) (chargeKernel W) w / 2 -
    (∫ p in J ×ˢ J, chargeKernel U p.1 p.2 ∂(weightedMeasure (μ := ν) w).prod
      (weightedMeasure (μ := ν) w)) / 2
  rw [hVc, objective_integrableReweight W w hw hw0 hw1]
section MultipartiteSupport
variable {ι : Type*} [Countable ι]
local instance childOptionMeasurable : MeasurableSpace (Option ι) := ⊤
local instance childNewOptionMeasurable : MeasurableSpace (Option (Bool ⊕ ι)) := ⊤
def labels (q : Ω → Option ι) (I J : Set Ω) (x : Ω) : Option (Bool ⊕ ι) :=
  if x ∈ I then some (.inl true) else if x ∈ J then some (.inl false) else (q x).map Sum.inr
theorem measurable_labels (q : Ω → Option ι) (hq : Measurable q)
    (I J : Set Ω) (hI : MeasurableSet I) (hJ : MeasurableSet J) :
    Measurable (labels q I J) :=
  Measurable.ite hI measurable_const (Measurable.ite hJ measurable_const
    ((measurable_of_countable (Option.map Sum.inr)).comp hq))
omit [Countable ι] [MeasurableSpace Ω] [IsProbabilityMeasure ν] in
theorem labels_peak_fiber (q : Ω → Option ι) (I J : Set Ω) :
    labels q I J ⁻¹' {some (.inl true)} = I := by
  ext x
  by_cases hi : x ∈ I <;> by_cases hj : x ∈ J <;> cases hq : q x <;>
    simp [labels, hi, hj, hq]
omit [Countable ι] [MeasurableSpace Ω] [IsProbabilityMeasure ν] in
theorem labels_source_fiber (q : Ω → Option ι) (I J : Set Ω) (hIJ : Disjoint I J) :
    labels q I J ⁻¹' {some (.inl false)} = J := by
  ext x
  by_cases hi : x ∈ I
  · have hj : x ∉ J := fun hj => Set.disjoint_left.mp hIJ hi hj
    simp [labels, hi, hj]
  · by_cases hj : x ∈ J <;> cases hq : q x <;> simp [labels, hi, hj, hq]
omit [Countable ι] [MeasurableSpace Ω] [IsProbabilityMeasure ν] in
theorem labels_outside_fiber (q : Ω → Option ι) (I J : Set Ω) (i : ι) :
    labels q I J ⁻¹' {some (.inr i)} = (q ⁻¹' {some i}) \ (I ∪ J) := by
  ext x
  by_cases hi : x ∈ I <;> by_cases hj : x ∈ J <;> cases hq : q x <;>
    simp [labels, hi, hj, hq]
def outsideClass (q : Ω → Option ι) (P I J : Set Ω) (i : ι) : Set Ω :=
  (q ⁻¹' {some i}) \ (P ∪ I ∪ J)
theorem measurable_outsideClass (q : Ω → Option ι) (hq : Measurable q)
    (P I J : Set Ω) (hP : MeasurableSet P) (hI : MeasurableSet I)
    (hJ : MeasurableSet J) (i : ι) : MeasurableSet (outsideClass q P I J i) :=
  (hq (measurableSet_singleton (some i))).diff ((hP.union hI).union hJ)
theorem law_outside_class_mass (q : Ω → Option ι) (hq : Measurable q)
    (P I J : Set Ω) (hP : MeasurableSet P) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hPI : Disjoint P I) (hPJ : Disjoint P J) (hIJ : Disjoint I J)
    (ha : 0 < ν.real I) (hz : 0 < ν.real J) (i : ι) :
    MultipartiteClassMasses.classMass (law ν P I J) (labels q I J) (.inr i) =
      ν.real (outsideClass q P I J i) := by
  let := law_probability P I J hP hI hJ hPI hPJ hIJ ha hz
  rw [MultipartiteClassMasses.classMass, labels_outside_fiber]
  have he : ((q ⁻¹' {some i}) \ (I ∪ J)) \ P = outsideClass q P I J i := by
    ext x
    simp only [outsideClass, Set.mem_sdiff, mem_union]
    tauto
  rw [← measureReal_sdiff_null (s₁ := (q ⁻¹' {some i}) \ (I ∪ J))
    (law_head_mass P I J hP hI hJ ha hz), he]
  apply law_outside_mass P I J hP hI hJ ha hz _
    (measurable_outsideClass q hq P I J hP hI hJ i)
  all_goals
    apply Set.disjoint_left.mpr
    intro x hx hy
    simp only [outsideClass, Set.mem_sdiff, mem_union] at hx
    tauto
theorem outside_square_summable (q : Ω → Option ι) (hq : Measurable q)
    (P I J : Set Ω) : Summable (fun i => (ν.real (outsideClass q P I J i)) ^ 2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => ?_) (MultipartiteClassMasses.classMass_sq_summable (μ := ν) q hq)
  apply pow_le_pow_left₀ ENNReal.toReal_nonneg
  exact measureReal_mono sdiff_subset
def outsideSquares (ν : Measure Ω) (q : Ω → Option ι) (P I J : Set Ω) : ℝ :=
  ∑' i, (ν.real (outsideClass q P I J i)) ^ 2
omit [Countable ι] [MeasurableSpace Ω] [IsProbabilityMeasure ν] in
def outsideAdjacency (q : Ω → Option ι) (I J : Set Ω) (x y : Ω) : Bool :=
  if x ∈ I ∧ y ∈ I then false else
    if x ∈ I ∨ y ∈ I ∨ x ∈ J ∨ y ∈ J then true else
      MultipartiteDustAtomization.adjacency q x y
omit [Countable ι] [MeasurableSpace Ω] [IsProbabilityMeasure ν] in
theorem collapsed_adjacency_labels (A : Ω → Ω → Bool) (q : Ω → Option ι)
    (I J : Set Ω) (hIJ : Disjoint I J) (x y : Ω)
    (hA : (x ∉ J ∨ y ∉ J) → A x y = outsideAdjacency q I J x y) :
    JoinedCellCollapse.adjacency A J x y =
      MultipartiteDustAtomization.adjacency (labels q I J) x y := by
  have hdisj (z : Ω) : ¬(z ∈ I ∧ z ∈ J) := fun hz => Set.disjoint_left.mp hIJ hz.1 hz.2
  by_cases hi : x ∈ I <;> by_cases hj : x ∈ J <;>
    by_cases hiy : y ∈ I <;> by_cases hjy : y ∈ J
  all_goals try exact False.elim (hdisj x ⟨hi, hj⟩)
  all_goals try exact False.elim (hdisj y ⟨hiy, hjy⟩)
  all_goals try simp only [JoinedCellCollapse.adjacency, hj, hjy, and_self, ↓reduceIte,
    MultipartiteDustAtomization.adjacency, labels, hi, hiy]
  all_goals try rw [hA (by tauto)]
  all_goals cases hqx : q x <;> cases hqy : q y <;>
    simp [outsideAdjacency, MultipartiteDustAtomization.adjacency, hi, hj, hiy, hjy,
      hqx, hqy]
variable [StandardBorelSpace Ω] [NullSingletonClass ν]
theorem objective_le_max_square
    (A : Ω → Ω → Bool) (q : Ω → Option ι) (hq : Measurable q)
    (P I J : Set Ω) (hP : MeasurableSet P) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hPI : Disjoint P I) (hPJ : Disjoint P J) (hIJ : Disjoint I J)
    (ha : 0 < ν.real I) (hz : 0 < ν.real J)
    (hblock : ∀ᵐ p ∂ν.prod ν, p.1 ∉ P → p.2 ∉ P → (p.1 ∉ J ∨ p.2 ∉ J) →
      A p.1 p.2 = outsideAdjacency q I J p.1 p.2)
    (V : Model Ω (law ν P I J)) (hV : FullFeasible V)
    (hVA : ∀ p, V.moment CappedColor.adjacency p =
      if JoinedCellCollapse.adjacency A J p.1 p.2 = true then 1 else 0) :
    objective V ≤ max ((halfMass ν P I J) ^ 2) (outsideSquares ν q P I J) := by
  let ν' := law ν P I J
  let := law_probability P I J hP hI hJ hPI hPJ hIJ ha hz
  let : NullSingletonClass ν' := by
    change NullSingletonClass (ν.withDensity _)
    infer_instance
  have hac : ν' ≪ ν := withDensity_absolutelyContinuous _ _
  have hoffP : ∀ᵐ x ∂ν', x ∉ P := by
    rw [ae_iff]
    have he : {x | ¬x ∉ P} = P := by ext x; simp
    rw [he]
    exact (measureReal_eq_zero_iff (measure_ne_top ν' P)).mp
      (law_head_mass P I J hP hI hJ ha hz)
  have hs : ∀ᵐ p ∂ν'.prod ν', V.moment CappedColor.adjacency p =
      if labels q I J p.1 ≠ labels q I J p.2 ∨ labels q I J p.1 = none then 1 else 0 := by
    filter_upwards [(hac.prod hac).ae_le hblock,
      Measure.quasiMeasurePreserving_fst.ae hoffP,
      Measure.quasiMeasurePreserving_snd.ae hoffP] with p hp hx hy
    rw [hVA p, collapsed_adjacency_labels A q I J hIJ p.1 p.2 (hp hx hy)]
    simp only [MultipartiteDustAtomization.adjacency]
    by_cases h : labels q I J p.1 ≠ labels q I J p.2 ∨ labels q I J p.1 = none <;> simp [h]
  let M := max ((halfMass ν P I J) ^ 2) (outsideSquares ν q P I J)
  have hM : 0 ≤ M := (sq_nonneg _).trans (le_max_left _ _)
  have hheads : halfMass ν P I J ≤ Real.sqrt M := by
    apply (sq_le_sq₀ (halfMass_pos P I J ha hz).le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hM]
    exact le_max_left _ _
  have hclasses : ∀ i, MultipartiteClassMasses.classMass ν' (labels q I J) i ≤ Real.sqrt M := by
    intro i
    cases i with
    | inl b =>
      cases b
      · simp only [MultipartiteClassMasses.classMass, labels_source_fiber q I J hIJ]
        change (law ν P I J).real J ≤ _
        rw [law_source_mass P I J hP hI hJ hPJ hIJ ha hz]
        exact hheads
      · simp only [MultipartiteClassMasses.classMass, labels_peak_fiber q I J]
        change (law ν P I J).real I ≤ _
        rw [law_peak_mass P I J hP hI hJ hPI ha hz]
        exact hheads
    | inr i =>
      rw [law_outside_class_mass q hq P I J hP hI hJ hPI hPJ hIJ ha hz i]
      apply (sq_le_sq₀ ENNReal.toReal_nonneg (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hM]
      exact ((outside_square_summable q hq P I J).le_tsum i (fun _ _ => sq_nonneg _)).trans
        (le_max_right _ _)
  have h := MultipartiteClassMasses.objective_le_class_bound_sq V hV (labels q I J)
    (measurable_labels q hq I J hI hJ) (by
      filter_upwards [hs] with p hp
      split_ifs at hp ⊢ <;> exact hp) (Real.sqrt M) hclasses
  rwa [Real.sq_sqrt hM] at h
theorem exists_child_with_cost (W : Model Ω ν) (hW : FullFeasible W)
    (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (hAsym : ∀ x y, A x y = A y x)
    (hAdj : ∀ᵐ p ∂ν.prod ν, W.moment CappedColor.adjacency p =
      if A p.1 p.2 = true then 1 else 0)
    (q : Ω → Option ι) (hq : Measurable q)
    (P I J : Set Ω) (hP : MeasurableSet P) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hPI : Disjoint P I) (hPJ : Disjoint P J) (hIJ : Disjoint I J)
    (ha : 0 < ν.real I) (hz : 0 < ν.real J)
    (hjoin : ∀ᵐ p ∂ν.prod ν, p.1 ∈ J → p.2 ∉ J → p.2 ∉ P →
      A p.1 p.2 = true ∧ A p.2 p.1 = true)
    (hblock : ∀ᵐ p ∂ν.prod ν, p.1 ∉ P → p.2 ∉ P → (p.1 ∉ J ∨ p.2 ∉ J) →
      A p.1 p.2 = outsideAdjacency q I J p.1 p.2) :
    ∃ V : Model Ω (law ν P I J), FullFeasible V ∧
      (∀ p, V.moment CappedColor.adjacency p =
        if JoinedCellCollapse.adjacency A J p.1 p.2 = true then 1 else 0) ∧
      objective V = KernelOperator.kernelEnergy (μ := ν) (chargeKernel W)
        (weight P I J (halfMass ν P I J) (ν.real I) (ν.real J)) / 2 -
          (∫ p in J ×ˢ J, chargeKernel W p.1 p.2 ∂(law ν P I J).prod (law ν P I J)) / 2 ∧
      objective V ≤ max ((halfMass ν P I J) ^ 2) (outsideSquares ν q P I J) := by
  obtain ⟨V, hV, hVA, _, hVc⟩ := exists_child W hW A hA hAsym hAdj P I J hP hI hJ
    hPI hPJ hIJ ha hz hjoin
  exact ⟨V, hV, hVA, hVc, objective_le_max_square A q hq P I J hP hI hJ hPI hPJ hIJ ha hz
    hblock V hV hVA⟩
end MultipartiteSupport
end Erdos1017.CappedModel.WholeSourceChild
end
end
-- SelectedCuspSourceChild
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
def cuspSource (R : S.ReverseRecovery) : Set Ω := S.reverseCompulsorySource R.plateau
def cuspSourcePeak (R : S.ReverseRecovery) (i : S.I) : Set Ω :=
  R.cuspSource ∩ {x | S.ρ x = i.val}
def cuspSourceRemainder (R : S.ReverseRecovery) (i : S.I) : Set Ω :=
  R.cuspSource \ {x | S.ρ x = i.val}
def cuspPartialFlow (R : S.ReverseRecovery) : Ω × Ω → ℝ :=
  MissingFlow.sourceSlice R.cuspSourceᶜ R.flow
def cuspPartialLaw (R : S.ReverseRecovery) : Measure Ω :=
  missingFlowEndpointLaw μ R.cuspPartialFlow
def cuspPartialModel (R : S.ReverseRecovery) : Model Ω R.cuspPartialLaw :=
  R.isFullReverseFlow.retainedEndpoint R.measurableSet_source
def cuspDensityDrop (R : S.ReverseRecovery) (d : ℝ) : ℝ := d - density R.cuspPartialModel
theorem measurableSet_cuspSource (R : S.ReverseRecovery) : MeasurableSet R.cuspSource :=
  R.measurableSet_source
theorem measurableSet_cuspSourcePeak (R : S.ReverseRecovery) (i : S.I) :
    MeasurableSet (R.cuspSourcePeak i) :=
  R.measurableSet_source.inter (S.hfibers i.val i.property).1
theorem measurableSet_cuspSourceRemainder (R : S.ReverseRecovery) (i : S.I) :
    MeasurableSet (R.cuspSourceRemainder i) :=
  R.measurableSet_source.diff (S.hfibers i.val i.property).1
theorem cuspPartialLaw_probability (R : S.ReverseRecovery) : IsProbabilityMeasure R.cuspPartialLaw :=
  R.isFullReverseFlow.retainedEndpoint_probability R.measurableSet_source
theorem cuspPartialLaw_ac (R : S.ReverseRecovery) : R.cuspPartialLaw ≪ μ :=
  withDensity_absolutelyContinuous _ _
theorem cuspPartialModel_fullFeasible (R : S.ReverseRecovery) (hW : FullFeasible W) :
    FullFeasible R.cuspPartialModel :=
  R.isFullReverseFlow.retainedEndpoint_fullFeasible R.measurableSet_source hW
theorem cuspPartialModel_moment (R : S.ReverseRecovery) (f : CappedColor → ℝ) (p : Ω × Ω) :
    R.cuspPartialModel.moment f p = W.moment f p := rfl
private theorem cuspPartialLaw_restrict_of_weight_one (R : S.ReverseRecovery)
    (C : Set Ω) (hC : MeasurableSet C)
    (hw : ∀ᵐ x ∂μ, x ∈ C → R.retainedWeight x = 1) :
    R.cuspPartialLaw.restrict C = μ.restrict C := by
  change (μ.withDensity (fun x => ENNReal.ofReal (R.retainedWeight x))).restrict C = _
  rw [restrict_withDensity hC]
  calc
    _ = (μ.restrict C).withDensity (fun _ => 1) := by
      apply withDensity_congr_ae
      apply (ae_restrict_iff' hC).mpr
      filter_upwards [hw] with x hx hmem
      rw [hx hmem]
      norm_num
    _ = _ := withDensity_one
theorem cuspPartialLaw_restrict_source (R : S.ReverseRecovery) :
    R.cuspPartialLaw.restrict R.cuspSource = μ.restrict R.cuspSource :=
  R.cuspPartialLaw_restrict_of_weight_one _ R.measurableSet_source R.retainedWeight_on_source
theorem cuspPartialLaw_restrict_peak (R : S.ReverseRecovery) (i : S.I) :
    R.cuspPartialLaw.restrict (R.cuspSourcePeak i) = μ.restrict (R.cuspSourcePeak i) := by
  have hs : R.cuspSourcePeak i ⊆ R.cuspSource := inter_subset_left
  calc
    _ = (R.cuspPartialLaw.restrict R.cuspSource).restrict (R.cuspSourcePeak i) :=
      (Measure.restrict_restrict_of_subset hs).symm
    _ = (μ.restrict R.cuspSource).restrict (R.cuspSourcePeak i) := by
      rw [R.cuspPartialLaw_restrict_source]
    _ = _ := Measure.restrict_restrict_of_subset hs
theorem cuspPartialLaw_restrict_remainder (R : S.ReverseRecovery) (i : S.I) :
    R.cuspPartialLaw.restrict (R.cuspSourceRemainder i) = μ.restrict (R.cuspSourceRemainder i) := by
  have hs : R.cuspSourceRemainder i ⊆ R.cuspSource := sdiff_subset
  calc
    _ = (R.cuspPartialLaw.restrict R.cuspSource).restrict (R.cuspSourceRemainder i) :=
      (Measure.restrict_restrict_of_subset hs).symm
    _ = (μ.restrict R.cuspSource).restrict (R.cuspSourceRemainder i) := by
      rw [R.cuspPartialLaw_restrict_source]
    _ = _ := Measure.restrict_restrict_of_subset hs
theorem cuspSourcePeak_restrict_eq_original (R : S.ReverseRecovery) (i : S.I)
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    μ.restrict (R.cuspSourcePeak i) = μ.restrict {x | S.ρ x = i.val} := by
  apply Measure.restrict_congr_set
  have hi := (ae_restrict_iff' (S.hfibers i.val i.property).1).mp hinside
  filter_upwards [hi] with x hx

  change (x ∈ R.cuspSource ∧ S.ρ x = i.val) ↔ S.ρ x = i.val
  exact ⟨fun h => h.2, fun h => ⟨hx h, h⟩⟩
theorem cuspPartialLaw_restrict_original_peak (R : S.ReverseRecovery) (i : S.I)
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    R.cuspPartialLaw.restrict (R.cuspSourcePeak i) = μ.restrict {x | S.ρ x = i.val} := by
  rw [R.cuspPartialLaw_restrict_peak i, R.cuspSourcePeak_restrict_eq_original i hinside]
theorem cuspPartialLaw_mass_source (R : S.ReverseRecovery) :
    R.cuspPartialLaw.real R.cuspSource = μ.real R.cuspSource := by
  simpa only [measureReal_restrict_apply_univ] using
    congrArg (fun ν : Measure Ω => ν.real univ) R.cuspPartialLaw_restrict_source
theorem cuspPartialLaw_mass_remainder (R : S.ReverseRecovery) (i : S.I) :
    R.cuspPartialLaw.real (R.cuspSourceRemainder i) = μ.real (R.cuspSourceRemainder i) := by
  simpa only [measureReal_restrict_apply_univ] using
    congrArg (fun ν : Measure Ω => ν.real univ) (R.cuspPartialLaw_restrict_remainder i)
theorem cuspSourcePeak_mass_original (R : S.ReverseRecovery) (i : S.I)
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    μ.real (R.cuspSourcePeak i) = S.originalAtomMass i := by
  simpa only [measureReal_restrict_apply_univ, originalAtomMass] using
    congrArg (fun ν : Measure Ω => ν.real univ) (R.cuspSourcePeak_restrict_eq_original i hinside)
theorem cuspPartialLaw_mass_peak (R : S.ReverseRecovery) (i : S.I)
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    R.cuspPartialLaw.real (R.cuspSourcePeak i) = S.originalAtomMass i := by
  simpa only [measureReal_restrict_apply_univ, originalAtomMass] using
    congrArg (fun ν : Measure Ω => ν.real univ) (R.cuspPartialLaw_restrict_original_peak i hinside)
theorem cuspSource_mass_decomposition (R : S.ReverseRecovery) (i : S.I) :
    μ.real (R.cuspSourcePeak i) + μ.real (R.cuspSourceRemainder i) = μ.real R.cuspSource :=
  measureReal_inter_add_sdiff (S.hfibers i.val i.property).1
theorem cuspSource_disjoint_peak_remainder (R : S.ReverseRecovery) (i : S.I) :
    Disjoint (R.cuspSourcePeak i) (R.cuspSourceRemainder i) :=
  disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
theorem cuspSourceRemainder_mass_pos (R : S.ReverseRecovery) (i : S.I)
    (hsourceEdge : 0 < ∫ p in R.cuspSource ×ˢ R.cuspSource,
      adjacencyKernel W p.1 p.2 ∂μ.prod μ) :
    0 < μ.real (R.cuspSourceRemainder i) := by
  by_contra hpos
  have hz : μ (R.cuspSourceRemainder i) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    exact le_antisymm (le_of_not_gt hpos) ENNReal.toReal_nonneg
  have hs : ∀ᵐ x ∂μ, x ∈ R.cuspSource → S.ρ x = i.val := by
    rw [ae_iff]
    have he : {x | ¬(x ∈ R.cuspSource → S.ρ x = i.val)} = R.cuspSourceRemainder i := by
      ext x
      simp only [cuspSourceRemainder, Set.mem_sdiff, mem_ofPred_eq]
      tauto
    rw [he]
    exact hz
  have hi := singleton_zero_II (S := S) i
  have hzero : (∫ p in R.cuspSource ×ˢ R.cuspSource,
      adjacencyKernel W p.1 p.2 ∂μ.prod μ) = 0 := by
    apply integral_eq_zero_of_ae
    apply (ae_restrict_iff' (R.measurableSet_source.prod R.measurableSet_source)).mpr
    filter_upwards [hi, Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_snd.ae hs] with p hp hx hy hmem
    exact hp (hx hmem.1) (hy hmem.2)
  linarith
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem cuspPartialLaw_restrict_head (R : S.ReverseRecovery) (r : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hr : R.plateau = {r}) :
    R.cuspPartialLaw.restrict {x | S.ρ x = r.val} = μ.restrict {x | S.ρ x = r.val} :=
  R.cuspPartialLaw_restrict_of_weight_one _ (S.hfibers r.val r.property).1
    (R.retainedWeight_on_singleton_atom r hW hr)
theorem cuspPartialLaw_mass_head (R : S.ReverseRecovery) (r : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hr : R.plateau = {r}) :
    R.cuspPartialLaw.real {x | S.ρ x = r.val} = S.originalAtomMass r := by
  simpa only [measureReal_restrict_apply_univ, originalAtomMass] using
    congrArg (fun ν : Measure Ω => ν.real univ) (R.cuspPartialLaw_restrict_head r hW hr)
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem cuspDensityDrop_nonnegative (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) : 0 ≤ R.cuspDensityDrop d :=
  sub_nonneg.mpr (R.isFullReverseFlow.retainedEndpoint_density_le hW hd hgap R.measurableSet_source)
def cuspRemainderMissing (R : S.ReverseRecovery) (i : S.I) : ℝ :=
  ∫ p in (R.cuspSourceRemainder i) ×ˢ (R.cuspSourceRemainder i),
    1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
def cuspOutsideSquares (R : S.ReverseRecovery) (r i : S.I) : ℝ :=
  WholeSourceChild.outsideSquares R.cuspPartialLaw S.collapsedPartLabel
    {x | S.ρ x = r.val} (R.cuspSourcePeak i) (R.cuspSourceRemainder i)
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem cuspPartialLaw_ae_partition (R : S.ReverseRecovery) (r : S.I)
    (hr : R.plateau = {r}) :
    ∀ᵐ x ∂R.cuspPartialLaw, x ∈ {x | S.ρ x = r.val} ∪ R.cuspSource ∪
      singletonOther (S := S) r := by
  have hzero : ∀ᵐ x ∂μ, x ∉ {x | S.ρ x = r.val} ∪ R.cuspSource ∪
      singletonOther (S := S) r → R.retainedWeight x = 0 := by
    simpa only [cuspSource, hr] using R.retainedWeight_zero_off_singleton r hr
  have hmeas := ((S.hfibers r.val r.property).1.union R.measurableSet_source).union
    (S.hpartition.1.compl.diff (S.hfibers r.val r.property).1)
  have hac : R.cuspPartialLaw ≪ μ.restrict
      ({x | S.ρ x = r.val} ∪ R.cuspSource ∪ singletonOther (S := S) r) :=
    weightedMeasure_ac_restrict_of_ae_zero R.retainedWeight _ hmeas hzero
  exact hac.ae_le (ae_restrict_mem hmeas)
private theorem original_half_support (_R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (b : Bool) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.half b → p.2 ∈ S.half b →
      adjacencyKernel W p.1 p.2 =
        if S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨ S.collapsedPartLabel p.1 = none
        then 1 else 0 := by
  have hs := S.ae_collapsed_half_support hW hd hgap b
  rw [Measure.prod_restrict] at hs
  exact ((ae_restrict_iff' ((S.measurableSet_half b).prod (S.measurableSet_half b))).mp hs).mono
    (fun _ hp hx hy => hp ⟨hx, hy⟩)
theorem cuspPartialLaw_source_outside_support (R : S.ReverseRecovery) (r : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) :
    ∀ᵐ p ∂R.cuspPartialLaw.prod R.cuspPartialLaw,
      (p.1 ∈ R.cuspSource ∧ p.2 ∈ R.cuspSource ∨
        p.1 ∈ singletonOther (S := S) r ∧ p.2 ∈ singletonOther (S := S) r) →
      adjacencyKernel W p.1 p.2 =
        if S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨ S.collapsedPartLabel p.1 = none
        then 1 else 0 := by
  let := R.cuspPartialLaw_probability
  have hac := R.cuspPartialLaw_ac.prod R.cuspPartialLaw_ac
  filter_upwards [hac.ae_le (R.original_half_support hW hd hgap true),
    hac.ae_le (R.original_half_support hW hd hgap false)] with p hh hl hp
  rcases hp with hp | hp
  · exact hh (Or.inl hp.1.1) (Or.inl hp.2.1)
  · have hnotH (x : Ω) (hx : x ∉ S.H) : x ∈ S.L ∪ S.N := by
      have hu : x ∈ S.H ∪ S.L ∪ S.N := by rw [S.hpartition.2.2.2.1]; exact mem_univ x
      rcases hu with (hH | hL) | hN
      · exact False.elim (hx hH)
      · exact Or.inl hL
      · exact Or.inr hN
    exact hl (hnotH p.1 hp.1.1) (hnotH p.2 hp.2.1)
set_option maxHeartbeats 1000000 in
theorem cuspPartialLaw_child_graph (R : S.ReverseRecovery) (r i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r}) :
    (∀ᵐ p ∂R.cuspPartialLaw.prod R.cuspPartialLaw,
      R.cuspPartialModel.moment CappedColor.adjacency p =
        if PhysicalRepresentative.adjacency W m p.1 p.2 = true then 1 else 0) ∧
    (∀ᵐ p ∂R.cuspPartialLaw.prod R.cuspPartialLaw,
      p.1 ∈ R.cuspSourceRemainder i → p.2 ∉ R.cuspSourceRemainder i → S.ρ p.2 ≠ r.val →
        PhysicalRepresentative.adjacency W m p.1 p.2 = true ∧
          PhysicalRepresentative.adjacency W m p.2 p.1 = true) ∧
    (∀ᵐ p ∂R.cuspPartialLaw.prod R.cuspPartialLaw,
      S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
        (p.1 ∉ R.cuspSourceRemainder i ∨ p.2 ∉ R.cuspSourceRemainder i) →
        PhysicalRepresentative.adjacency W m p.1 p.2 =
          WholeSourceChild.outsideAdjacency S.collapsedPartLabel (R.cuspSourcePeak i)
            (R.cuspSourceRemainder i) p.1 p.2) ∧
    (∀ᵐ p ∂R.cuspPartialLaw.prod R.cuspPartialLaw,
      (S.ρ p.1 = r.val → S.ρ p.2 = r.val → PhysicalRepresentative.adjacency W m p.1 p.2 = false) ∧
      (S.ρ p.1 = r.val → p.2 ∈ R.cuspSourcePeak i ∪ R.cuspSourceRemainder i →
        PhysicalRepresentative.adjacency W m p.1 p.2 = false)) := by
  let := R.cuspPartialLaw_probability
  have hac := R.cuspPartialLaw_ac.prod R.cuspPartialLaw_ac
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hSource : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  rw [← hSource] at hg
  have hrep := hac.ae_le (PhysicalRepresentative.adjacency_moment_ae_eq W m
    (hW.strict_gap_structure hd hgap).strict_support)
  have hbinary : ∀ᵐ p ∂R.cuspPartialLaw.prod R.cuspPartialLaw,
      R.cuspPartialModel.moment CappedColor.adjacency p =
        if PhysicalRepresentative.adjacency W m p.1 p.2 = true then 1 else 0 := by
    filter_upwards [hrep] with p hp
    rw [R.cuspPartialModel_moment]
    exact hp
  have hsoReverse : ∀ᵐ p ∂R.cuspPartialLaw.prod R.cuspPartialLaw,
      p.1 ∈ singletonOther (S := S) r → p.2 ∈ R.cuspSource →
        adjacencyKernel W p.1 p.2 = 1 := by
    filter_upwards [hac.ae_le (adjacencyKernel_symm W),
      hac.ae_le (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.joined_CO)]
      with p hs hp hx hy
    exact hs.trans (hp hy hx)
  refine ⟨hbinary, ?_, ?_, ?_⟩
  all_goals
    filter_upwards [hsoReverse, hbinary, hac.ae_le hg.zero_II, hac.ae_le hg.zero_IC,
      hac.ae_le hg.joined_CO, R.cuspPartialLaw_source_outside_support r hW hd hgap,
      Measure.quasiMeasurePreserving_fst.ae (R.cuspPartialLaw_ae_partition r hr),
      Measure.quasiMeasurePreserving_snd.ae (R.cuspPartialLaw_ae_partition r hr)]
      with p hsoRev hbin hpp hps hso hhalf hxpart hypart
    have htrue (hv : adjacencyKernel W p.1 p.2 = 1) :
        PhysicalRepresentative.adjacency W m p.1 p.2 = true := by
      by_contra hn
      rw [ite_eq_right hn] at hbin
      change adjacencyKernel W p.1 p.2 = 0 at hbin
      linarith
    have hfalse (hv : adjacencyKernel W p.1 p.2 = 0) :
        PhysicalRepresentative.adjacency W m p.1 p.2 = false := by
      cases he : PhysicalRepresentative.adjacency W m p.1 p.2
      · rfl
      · rw [he] at hbin
        simp only [ite_true] at hbin
        change adjacencyKernel W p.1 p.2 = 1 at hbin
        linarith
    have hIlabel (x : Ω) (hx : x ∈ R.cuspSourcePeak i) : S.collapsedPartLabel x = some i := by
      have hf : x ∈ S.collapsedPartLabel ⁻¹' {some i} := by
        rw [S.collapsedPartLabel_fiber]
        exact hx.2
      exact hf
    have hJlabel (x : Ω) (hx : x ∈ R.cuspSourceRemainder i) : S.collapsedPartLabel x ≠ some i := by
      intro he
      apply hx.2
      have hf : x ∈ S.collapsedPartLabel ⁻¹' {some i} := he
      rwa [S.collapsedPartLabel_fiber] at hf
    have hIJ (hx : p.1 ∈ R.cuspSourcePeak i) (hy : p.2 ∈ R.cuspSourceRemainder i) :
        adjacencyKernel W p.1 p.2 = 1 := by
      have hh := hhalf (Or.inl ⟨hx.1, hy.1⟩)
      have hn : S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 := by
        rw [hIlabel p.1 hx]
        exact Ne.symm (hJlabel p.2 hy)
      split_ifs at hh with h
      · exact hh
      · exact False.elim (h (Or.inl hn))
    have hJI (hx : p.1 ∈ R.cuspSourceRemainder i) (hy : p.2 ∈ R.cuspSourcePeak i) :
        adjacencyKernel W p.1 p.2 = 1 := by
      have hh := hhalf (Or.inl ⟨hx.1, hy.1⟩)
      have hn : S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 := by
        rw [hIlabel p.2 hy]
        exact hJlabel p.1 hx
      split_ifs at hh with h
      · exact hh
      · exact False.elim (h (Or.inl hn))
    have hII (hx : p.1 ∈ R.cuspSourcePeak i) (hy : p.2 ∈ R.cuspSourcePeak i) :
        adjacencyKernel W p.1 p.2 = 0 := by
      have hh := hhalf (Or.inl ⟨hx.1, hy.1⟩)
      simpa only [hIlabel p.1 hx, hIlabel p.2 hy, ne_eq, not_true_eq_false,
        reduceCtorEq, false_or, ↓reduceIte] using hh
    have hsplit (x : Ω) (hx : x ∈ R.cuspSource) :
        x ∈ R.cuspSourcePeak i ∨ x ∈ R.cuspSourceRemainder i := by
      by_cases hi : S.ρ x = i.val
      · exact Or.inl ⟨hx, hi⟩
      · exact Or.inr ⟨hx, hi⟩
    have hout (x : Ω)
        (hpart : x ∈ {x | S.ρ x = r.val} ∪ R.cuspSource ∪ singletonOther (S := S) r)
        (hnP : S.ρ x ≠ r.val) (hnI : x ∉ R.cuspSourcePeak i)
        (hnJ : x ∉ R.cuspSourceRemainder i) : x ∈ singletonOther (S := S) r := by
      rcases hpart with (hp | hs) | ho
      · exact False.elim (hnP hp)
      · exact False.elim ((hsplit x hs).elim hnI hnJ)
      · exact ho
  · intro hx hy hnP
    have hv : adjacencyKernel W p.1 p.2 = 1 := by
      by_cases hI : p.2 ∈ R.cuspSourcePeak i
      · exact hJI hx hI
      · exact hso hx.1 (hout p.2 hypart hnP hI hy)
    exact ⟨htrue hv, (PhysicalRepresentative.adjacency_symm W m p.2 p.1).trans (htrue hv)⟩
  · intro hxP hyP hnotJJ
    unfold WholeSourceChild.outsideAdjacency
    by_cases hxI : p.1 ∈ R.cuspSourcePeak i
    · by_cases hyI : p.2 ∈ R.cuspSourcePeak i
      · simp only [hxI, hyI, and_self, ↓reduceIte]
        exact hfalse (hII hxI hyI)
      · have hv : adjacencyKernel W p.1 p.2 = 1 := by
          by_cases hyJ : p.2 ∈ R.cuspSourceRemainder i
          · exact hIJ hxI hyJ
          · exact hso hxI.1 (hout p.2 hypart hyP hyI hyJ)
        simp only [hyI, and_false, ↓reduceIte, hxI, true_or]
        exact htrue hv
    · by_cases hyI : p.2 ∈ R.cuspSourcePeak i
      · have hv : adjacencyKernel W p.1 p.2 = 1 := by
          by_cases hxJ : p.1 ∈ R.cuspSourceRemainder i
          · exact hJI hxJ hyI
          · exact hsoRev (hout p.1 hxpart hxP hxI hxJ) hyI.1
        simp only [hxI, false_and, ↓reduceIte, hyI, true_or, false_or]
        exact htrue hv
      · by_cases hxJ : p.1 ∈ R.cuspSourceRemainder i
        · have hyJ : p.2 ∉ R.cuspSourceRemainder i := hnotJJ.elim
            (fun hx => False.elim (hx hxJ)) id
          have hv := hso hxJ.1 (hout p.2 hypart hyP hyI hyJ)
          simp only [hxI, hyI, false_and, ↓reduceIte, hxJ, true_or, false_or]
          exact htrue hv
        · by_cases hyJ : p.2 ∈ R.cuspSourceRemainder i
          · have hv := hsoRev (hout p.1 hxpart hxP hxI hxJ) hyJ.1
            simp only [hxI, hyI, hxJ, hyJ, false_and, ↓reduceIte, false_or]
            exact htrue hv
          · have hh := hhalf (Or.inr ⟨hout p.1 hxpart hxP hxI hxJ, hout p.2 hypart hyP hyI hyJ⟩)
            simp only [hxI, hyI, hxJ, hyJ, false_and, false_or, ↓reduceIte]
            have he := hbin.symm.trans hh
            cases hA : PhysicalRepresentative.adjacency W m p.1 p.2 <;>
              by_cases hq : S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨
                S.collapsedPartLabel p.1 = none <;>
              simp [MultipartiteDustAtomization.adjacency, hA, hq] at he ⊢
  · constructor
    · intro hx hy
      exact hfalse (hpp hx hy)
    · intro hx hy
      exact hfalse (hps hx (hy.elim And.left And.left))
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem cuspPartialLaw_halfMass (R : S.ReverseRecovery) (r i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    WholeSourceChild.halfMass R.cuspPartialLaw {x | S.ρ x = r.val}
      (R.cuspSourcePeak i) (R.cuspSourceRemainder i) = R.height / 2 := by
  unfold WholeSourceChild.halfMass
  rw [R.cuspPartialLaw_mass_head r hW hr, R.cuspPartialLaw_mass_peak i hinside,
    R.cuspPartialLaw_mass_remainder i]
  have hsum := R.cuspSource_mass_decomposition i
  rw [R.cuspSourcePeak_mass_original i hinside] at hsum
  have hheight := R.singleton_height_eq_mass_add_source r hr
  change R.height = S.originalAtomMass r + μ.real (S.reverseCompulsorySource {r}) at hheight
  have hSource : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  rw [← hSource] at hheight
  linarith
theorem exists_cusp_source_child (R : S.ReverseRecovery) (r i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource)
    (hsourceEdge : 0 < ∫ p in R.cuspSource ×ˢ R.cuspSource,
      adjacencyKernel W p.1 p.2 ∂μ.prod μ) :
    ∃ child : Model Ω (WholeSourceChild.law R.cuspPartialLaw {x | S.ρ x = r.val}
        (R.cuspSourcePeak i) (R.cuspSourceRemainder i)),
      FullFeasible child ∧
      objective child ≤ max (R.height ^ 2 / 4) (R.cuspOutsideSquares r i) ∧
      objective child = KernelOperator.kernelEnergy (μ := R.cuspPartialLaw) (chargeKernel W)
        (WholeSourceChild.weight {x | S.ρ x = r.val} (R.cuspSourcePeak i) (R.cuspSourceRemainder i)
          (R.height / 2) (S.originalAtomMass i) (μ.real (R.cuspSourceRemainder i))) / 2 -
        (∫ p in (R.cuspSourceRemainder i) ×ˢ (R.cuspSourceRemainder i),
          chargeKernel W p.1 p.2 ∂(WholeSourceChild.law R.cuspPartialLaw {x | S.ρ x = r.val}
            (R.cuspSourcePeak i) (R.cuspSourceRemainder i)).prod
              (WholeSourceChild.law R.cuspPartialLaw {x | S.ρ x = r.val}
                (R.cuspSourcePeak i) (R.cuspSourceRemainder i))) / 2 := by
  let := R.cuspPartialLaw_probability
  let : NullSingletonClass R.cuspPartialLaw := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  have hg := R.cuspPartialLaw_child_graph r i hW hd hgap hr
  have hPS : Disjoint {x | S.ρ x = r.val} R.cuspSource := by
    rw [cuspSource, hr]
    exact S.disjoint_singleton_fiber_source r
  have hPI : Disjoint {x | S.ρ x = r.val} (R.cuspSourcePeak i) := hPS.mono_right inter_subset_left
  have hPJ : Disjoint {x | S.ρ x = r.val} (R.cuspSourceRemainder i) := hPS.mono_right sdiff_subset
  have ha : 0 < R.cuspPartialLaw.real (R.cuspSourcePeak i) := by
    rw [R.cuspPartialLaw_mass_peak i hinside, originalAtomMass]
    exact ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne' (measure_ne_top _ _)
  have hz : 0 < R.cuspPartialLaw.real (R.cuspSourceRemainder i) := by
    rw [R.cuspPartialLaw_mass_remainder i]
    exact R.cuspSourceRemainder_mass_pos i hsourceEdge
  obtain ⟨child, hchild, _, hvalue, hcost⟩ := WholeSourceChild.exists_child_with_cost
    R.cuspPartialModel (R.cuspPartialModel_fullFeasible hW.full)
    (PhysicalRepresentative.adjacency W m) (PhysicalRepresentative.measurable_adjacency W m)
    (PhysicalRepresentative.adjacency_symm W m) hg.1 S.collapsedPartLabel
    S.measurable_collapsedPartLabel {x | S.ρ x = r.val} (R.cuspSourcePeak i) (R.cuspSourceRemainder i)
    (S.hfibers r.val r.property).1 (R.measurableSet_cuspSourcePeak i)
    (R.measurableSet_cuspSourceRemainder i) hPI hPJ (R.cuspSource_disjoint_peak_remainder i)
    ha hz hg.2.1 hg.2.2.1
  rw [R.cuspPartialLaw_halfMass r i hW hr hinside] at hcost hvalue
  rw [R.cuspPartialLaw_mass_peak i hinside, R.cuspPartialLaw_mass_remainder i] at hvalue
  refine ⟨child, hchild, ?_, hvalue⟩
  have hpow : (R.height / 2) ^ 2 = R.height ^ 2 / 4 := by ring
  simpa only [hpow, cuspOutsideSquares] using hcost
omit [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem energy_three {ν : Measure Ω} [IsProbabilityMeasure ν]
    (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (ν.prod ν))
    (hB : ∀ᵐ p ∂ν.prod ν, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂ν.prod ν, K p.1 p.2 = K p.2 p.1)
    (f g h : Ω → ℝ) (hf : Integrable f ν) (hg : Integrable g ν) (hh : Integrable h ν) :
    KernelOperator.kernelEnergy (μ := ν) K (fun x => f x + g x + h x) =
      KernelOperator.kernelEnergy (μ := ν) K f + KernelOperator.kernelEnergy (μ := ν) K g +
        KernelOperator.kernelEnergy (μ := ν) K h +
        2 * KernelOperator.kernelPairing (μ := ν) K f g +
        2 * KernelOperator.kernelPairing (μ := ν) K f h +
        2 * KernelOperator.kernelPairing (μ := ν) K g h := by
  have hadd (a b : Ω → ℝ) (ha : Integrable a ν) (hb : Integrable b ν) :=
    KernelOperator.kernelEnergy_sub_mul K hK hB hsym a b ha hb (-1)
  have hfg := hadd f g hf hg
  have hall := hadd (fun x => f x + g x) h (hf.add hg) hh
  simp only [neg_mul, one_mul, sub_neg_eq_add, neg_sq, one_pow] at hfg hall
  have hpair : KernelOperator.kernelPairing (μ := ν) K (fun x => f x + g x) h =
      KernelOperator.kernelPairing (μ := ν) K f h + KernelOperator.kernelPairing (μ := ν) K g h := by
    have he : (fun p : Ω × Ω => K p.1 p.2 * (f p.2 + g p.2) * h p.1) =
        fun p => K p.1 p.2 * f p.2 * h p.1 + K p.1 p.2 * g p.2 * h p.1 := by
      funext p
      ring
    rw [KernelOperator.kernelPairing, he,
      integral_add (KernelOperator.integrable_kernel_bilinear hK hB hf hh)
        (KernelOperator.integrable_kernel_bilinear hK hB hg hh)]
    rfl
  rw [hall, hfg, hpair]
  ring
omit [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem restricted_missing_squares {ν : Measure Ω} [IsProbabilityMeasure ν]
    {κ : Type*} [Countable κ] (q : Ω → Option κ)
    (hq : @Measurable Ω (Option κ) _ ⊤ q) (C : Set Ω) (hC : MeasurableSet C)
    (G : Ω → Ω → ℝ)
    (hG : ∀ᵐ p ∂ν.prod ν, p.1 ∈ C → p.2 ∈ C → G p.1 p.2 =
      if q p.1 ≠ q p.2 ∨ q p.1 = none then 1 else 0) :
    (∫ p in C ×ˢ C, 1 - G p.1 p.2 ∂ν.prod ν) =
      ∑' i, (ν.real ((q ⁻¹' {some i}) ∩ C)) ^ 2 := by
  let : MeasurableSpace (Option κ) := ⊤
  let Z := MultipartiteClassMasses.independentPairs q
  let D := (C ×ˢ C) ∩ Z
  have hZ := MultipartiteClassMasses.independentPairs_measurable q hq
  have hD : MeasurableSet D := (hC.prod hC).inter hZ
  have heq : (C ×ˢ C).indicator (fun p => 1 - G p.1 p.2) =ᵐ[ν.prod ν]
      D.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hG] with p hp
    by_cases hc : p ∈ C ×ˢ C
    · rw [indicator_of_mem hc, hp hc.1 hc.2]
      by_cases hz : p ∈ Z
      · have hn := (MultipartiteClassMasses.mem_independentPairs_iff q p).mp hz
        have hd : p ∈ D := ⟨hc, hz⟩
        simp only [hn, ↓reduceIte, sub_zero, indicator_of_mem hd]
      · have hn : q p.1 ≠ q p.2 ∨ q p.1 = none := by
          by_contra hn
          exact hz ((MultipartiteClassMasses.mem_independentPairs_iff q p).mpr hn)
        have hd : p ∉ D := fun h => hz h.2
        simp only [hn, ↓reduceIte, sub_self, indicator_of_notMem hd]
    · have hd : p ∉ D := fun h => hc h.1
      rw [indicator_of_notMem hc, indicator_of_notMem hd]
  have hDu : D = ⋃ i : κ, ((q ⁻¹' {some i}) ∩ C) ×ˢ ((q ⁻¹' {some i}) ∩ C) := by
    ext p
    simp only [D, Z, MultipartiteClassMasses.independentPairs, mem_inter_iff, mem_prod,
      mem_iUnion, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx, hy⟩, i, hxi, hyi⟩
      exact ⟨i, ⟨hxi, hx⟩, ⟨hyi, hy⟩⟩
    · rintro ⟨i, ⟨hxi, hx⟩, ⟨hyi, hy⟩⟩
      exact ⟨⟨hx, hy⟩, i, hxi, hyi⟩
  rw [← integral_indicator (hC.prod hC), integral_congr_ae heq,
    integral_indicator hD, setIntegral_const, smul_eq_mul, mul_one]
  have hd : Pairwise (fun i j : κ => Disjoint
      (((q ⁻¹' {some i}) ∩ C) ×ˢ ((q ⁻¹' {some i}) ∩ C))
      (((q ⁻¹' {some j}) ∩ C) ×ˢ ((q ⁻¹' {some j}) ∩ C))) := by
    intro i j hij
    exact disjoint_left.mpr (fun p hp hq => hij (Option.some_injective _ (hp.1.1.symm.trans hq.1.1)))
  have hm (i : κ) : MeasurableSet (((q ⁻¹' {some i}) ∩ C) ×ˢ ((q ⁻¹' {some i}) ∩ C)) :=
    ((hq (measurableSet_singleton (some i))).inter hC).prod
      ((hq (measurableSet_singleton (some i))).inter hC)
  rw [measureReal_def, hDu, measure_iUnion hd hm, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  apply tsum_congr
  intro i
  rw [← measureReal_def, measureReal_prod_prod]
  ring
omit [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem missing_partition {ν : Measure Ω} [IsProbabilityMeasure ν]
    (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (ν.prod ν))
    (hB : ∀ᵐ p ∂ν.prod ν, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂ν.prod ν, K p.1 p.2 = K p.2 p.1)
    (P C O : Set Ω) (hP : MeasurableSet P) (hC : MeasurableSet C) (hO : MeasurableSet O)
    (hPC : Disjoint P C) (hPO : Disjoint P O) (hCO : Disjoint C O)
    (hcover : ∀ᵐ x ∂ν, x ∈ P ∪ C ∪ O)
    (hPP : ∀ᵐ p ∂ν.prod ν, p.1 ∈ P → p.2 ∈ P → K p.1 p.2 = 1)
    (hCP : ∀ᵐ p ∂ν.prod ν, p.1 ∈ C → p.2 ∈ P → K p.1 p.2 = 1)
    (hOP : ∀ᵐ p ∂ν.prod ν, p.1 ∈ O → p.2 ∈ P → K p.1 p.2 = 0)
    (hOC : ∀ᵐ p ∂ν.prod ν, p.1 ∈ O → p.2 ∈ C → K p.1 p.2 = 0) :
    KernelOperator.kernelEnergy (μ := ν) K (fun _ => 1) =
      (ν.real P) ^ 2 + 2 * ν.real P * ν.real C +
        KernelOperator.kernelEnergy (μ := ν) K (C.indicator (fun _ => 1)) +
        KernelOperator.kernelEnergy (μ := ν) K (O.indicator (fun _ => 1)) := by
  let p := P.indicator (fun _ => (1 : ℝ))
  let c := C.indicator (fun _ => (1 : ℝ))
  let o := O.indicator (fun _ => (1 : ℝ))
  have hp : Integrable p ν := (integrable_const 1).indicator hP
  have hc : Integrable c ν := (integrable_const 1).indicator hC
  have ho : Integrable o ν := (integrable_const 1).indicator hO
  have he : (fun _ : Ω => (1 : ℝ)) =ᵐ[ν] fun x => p x + c x + o x := by
    filter_upwards [hcover] with x hx
    by_cases hxP : x ∈ P
    · have hxC : x ∉ C := fun h => disjoint_left.mp hPC hxP h
      have hxO : x ∉ O := fun h => disjoint_left.mp hPO hxP h
      simp only [p, c, o, indicator_of_mem hxP, indicator_of_notMem hxC,
        indicator_of_notMem hxO, add_zero]
    · by_cases hxC : x ∈ C
      · have hxO : x ∉ O := fun h => disjoint_left.mp hCO hxC h
        simp only [p, c, o, indicator_of_notMem hxP, indicator_of_mem hxC,
          indicator_of_notMem hxO, zero_add, add_zero]
      · have hxO : x ∈ O := hx.elim (fun h => False.elim (h.elim hxP hxC)) id
        simp only [p, c, o, indicator_of_notMem hxP, indicator_of_notMem hxC,
          indicator_of_mem hxO, zero_add]
  have henergy : KernelOperator.kernelEnergy (μ := ν) K (fun _ => 1) =
      KernelOperator.kernelEnergy (μ := ν) K (fun x => p x + c x + o x) := by
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae he] with x hx hy
    rw [← hx, ← hy]
  have hsupp (A : Set Ω) : ∀ᵐ x ∂ν, x ∉ A → A.indicator (fun _ => (1 : ℝ)) x = 0 :=
    Eventually.of_forall (fun _ hx => indicator_of_notMem hx _)
  have hpp := MissingFlow.OneCenter.pairing_eq_const_of_supported K p p P P 1 (hsupp P) (hsupp P) hPP
  have hpc := MissingFlow.OneCenter.pairing_eq_const_of_supported K p c P C 1 (hsupp P) (hsupp C) hCP
  have hpo := MissingFlow.OneCenter.pairing_eq_const_of_supported K p o P O 0 (hsupp P) (hsupp O) hOP
  have hco := MissingFlow.OneCenter.pairing_eq_const_of_supported K c o C O 0 (hsupp C) (hsupp O) hOC
  have hi (A : Set Ω) (hA : MeasurableSet A) : (∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂ν) = ν.real A := by
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  have hpint : (∫ x, p x ∂ν) = ν.real P := hi P hP
  have hcint : (∫ x, c x ∂ν) = ν.real C := hi C hC
  simp only [one_mul, zero_mul, hpint, hcint] at hpp hpc hpo hco
  change KernelOperator.kernelEnergy (μ := ν) K p = _ at hpp
  rw [henergy, energy_three K hK hB hsym p c o hp hc ho, hpp, hpc, hpo, hco]
  dsimp only [c, o]
  ring
theorem cuspPartialLaw_missing_density (R : S.ReverseRecovery) (r i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    1 - 2 * density R.cuspPartialModel =
      (S.originalAtomMass r) ^ 2 + 2 * S.originalAtomMass r * μ.real R.cuspSource +
        (S.originalAtomMass i) ^ 2 + R.cuspRemainderMissing i + R.cuspOutsideSquares r i := by
  let ν := R.cuspPartialLaw
  let := R.cuspPartialLaw_probability
  let : Countable S.I := S.hI.to_subtype
  let P := {x | S.ρ x = r.val}
  let I := R.cuspSourcePeak i
  let J := R.cuspSourceRemainder i
  let C := R.cuspSource
  let O := singletonOther (S := S) r
  let K := fun x y => 1 - adjacencyKernel W x y
  have hP : MeasurableSet P := (S.hfibers r.val r.property).1
  have hI : MeasurableSet I := R.measurableSet_cuspSourcePeak i
  have hJ : MeasurableSet J := R.measurableSet_cuspSourceRemainder i
  have hC : MeasurableSet C := R.measurableSet_source
  have hO : MeasurableSet O := S.hpartition.1.compl.diff hP
  have hac := R.cuspPartialLaw_ac.prod R.cuspPartialLaw_ac
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hSource : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  rw [← hSource] at hg
  have hGsym : ∀ᵐ p ∂ν.prod ν, adjacencyKernel W p.1 p.2 = adjacencyKernel W p.2 p.1 :=
    hac.ae_le (adjacencyKernel_symm W)
  have hK : AEStronglyMeasurable (Function.uncurry K) (ν.prod ν) :=
    aestronglyMeasurable_const.sub ((adjacencyKernel_measurable W).mono_ac hac)
  have hB : ∀ᵐ p ∂ν.prod ν, ‖K p.1 p.2‖ ≤ 1 := Eventually.of_forall (fun p => by
    have ha := adjacency_moment_mem W p
    change ‖1 - W.moment CappedColor.adjacency p‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha.2)]
    linarith [ha.1])
  have hsym : ∀ᵐ p ∂ν.prod ν, K p.1 p.2 = K p.2 p.1 :=
    hGsym.mono (fun _ hp => by dsimp [K]; rw [hp])
  have hPP : ∀ᵐ p ∂ν.prod ν, p.1 ∈ P → p.2 ∈ P → K p.1 p.2 = 1 := by
    filter_upwards [hac.ae_le hg.zero_II] with p hp hx hy
    dsimp [K]
    rw [hp hx hy, sub_zero]
  have hCP : ∀ᵐ p ∂ν.prod ν, p.1 ∈ C → p.2 ∈ P → K p.1 p.2 = 1 := by
    filter_upwards [hGsym,
      hac.ae_le (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.zero_IC)]
      with p hs hp hx hy
    have hz : adjacencyKernel W p.2 p.1 = 0 := hp hy hx
    dsimp [K]
    rw [hs, hz, sub_zero]
  have hOP : ∀ᵐ p ∂ν.prod ν, p.1 ∈ O → p.2 ∈ P → K p.1 p.2 = 0 := by
    filter_upwards [hGsym,
      hac.ae_le (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.joined_IO)]
      with p hs hp hx hy
    have hz : adjacencyKernel W p.2 p.1 = 1 := hp hy hx
    dsimp [K]
    rw [hs, hz, sub_self]
  have hOC : ∀ᵐ p ∂ν.prod ν, p.1 ∈ O → p.2 ∈ C → K p.1 p.2 = 0 := by
    filter_upwards [hGsym,
      hac.ae_le (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.joined_CO)]
      with p hs hp hx hy
    have hz : adjacencyKernel W p.2 p.1 = 1 := hp hy hx
    dsimp [K]
    rw [hs, hz, sub_self]
  have htotal := missing_partition K hK hB hsym P C O hP hC hO hg.disjoint_IC hg.disjoint_IO
    hg.disjoint_CO (R.cuspPartialLaw_ae_partition r hr) hPP hCP hOP hOC
  have hII : ∀ᵐ p ∂ν.prod ν, p.1 ∈ I → p.2 ∈ I → K p.1 p.2 = 1 := by
    filter_upwards [hac.ae_le (singleton_zero_II (S := S) i)] with p hp hx hy
    dsimp [K]
    rw [hp hx.2 hy.2, sub_zero]
  have hgraph := R.cuspPartialLaw_child_graph r i hW hd hgap hr
  have hJI : ∀ᵐ p ∂ν.prod ν, p.1 ∈ J → p.2 ∈ I → K p.1 p.2 = 0 := by
    filter_upwards [hgraph.1, hgraph.2.1] with p hb hp hx hy
    have hnJ : p.2 ∉ J := fun hj => disjoint_left.mp (R.cuspSource_disjoint_peak_remainder i) hy hj
    have hnP : S.ρ p.2 ≠ r.val := fun h => disjoint_left.mp hg.disjoint_IC h hy.1
    have hA := (hp hx hnJ hnP).1
    rw [ite_eq_left hA] at hb
    change adjacencyKernel W p.1 p.2 = 1 at hb
    dsimp [K]
    rw [hb, sub_self]
  let fi := I.indicator (fun _ => (1 : ℝ))
  let fj := J.indicator (fun _ => (1 : ℝ))
  have hii := MissingFlow.OneCenter.pairing_eq_const_of_supported K fi fi I I 1
    (Eventually.of_forall (fun _ hx => indicator_of_notMem hx _))
    (Eventually.of_forall (fun _ hx => indicator_of_notMem hx _)) hII
  have hij := MissingFlow.OneCenter.pairing_eq_const_of_supported K fi fj I J 0
    (Eventually.of_forall (fun _ hx => indicator_of_notMem hx _))
    (Eventually.of_forall (fun _ hx => indicator_of_notMem hx _)) hJI
  have hintI : (∫ x, fi x ∂ν) = ν.real I := by
    rw [show fi = I.indicator (fun _ => 1) from rfl, integral_indicator hI,
      setIntegral_const, smul_eq_mul, mul_one]
  simp only [one_mul, zero_mul, hintI] at hii hij
  change KernelOperator.kernelEnergy (μ := ν) K fi = _ at hii
  have hsum : C.indicator (fun _ => (1 : ℝ)) = fun x => fi x + fj x := by
    funext x
    by_cases hc : x ∈ R.cuspSource <;> by_cases hi : S.ρ x = i.val <;>
      simp [C, I, J, fi, fj, cuspSourcePeak, cuspSourceRemainder, hc, hi]
  have hEC : KernelOperator.kernelEnergy (μ := ν) K (C.indicator (fun _ => 1)) =
      (ν.real I) ^ 2 + R.cuspRemainderMissing i := by
    have he := KernelOperator.kernelEnergy_sub_mul K hK hB hsym fi fj
      ((integrable_const 1).indicator hI) ((integrable_const 1).indicator hJ) (-1)
    simp only [neg_mul, one_mul, sub_neg_eq_add, neg_sq, one_pow] at he
    rw [hsum, he, hii, hij, MissingFlow.OneCenter.energy_indicator K hJ]
    have hJJ : (∫ p in J ×ˢ J, K p.1 p.2 ∂ν.prod ν) = R.cuspRemainderMissing i := by
      rw [← Measure.prod_restrict, R.cuspPartialLaw_restrict_remainder i,
        Measure.prod_restrict]
      rfl
    rw [hJJ]
    ring
  have hEO : KernelOperator.kernelEnergy (μ := ν) K (O.indicator (fun _ => 1)) =
      R.cuspOutsideSquares r i := by
    rw [MissingFlow.OneCenter.energy_indicator K hO]
    have hs : ∀ᵐ p ∂ν.prod ν, p.1 ∈ O → p.2 ∈ O → adjacencyKernel W p.1 p.2 =
        if S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨ S.collapsedPartLabel p.1 = none
        then 1 else 0 :=
      (R.cuspPartialLaw_source_outside_support r hW hd hgap).mono (fun _ hp hx hy => hp (Or.inr ⟨hx, hy⟩))
    rw [restricted_missing_squares (ν := ν) S.collapsedPartLabel S.measurable_collapsedPartLabel O hO
      (adjacencyKernel W) (by
        filter_upwards [hs] with p hp hx hy
        have he := hp hx hy
        split_ifs at he ⊢ <;> exact he)]
    apply tsum_congr
    intro j
    congr 1
    apply measureReal_congr
    filter_upwards [R.cuspPartialLaw_ae_partition r hr] with x hx

    change (S.collapsedPartLabel x = some j ∧ x ∈ O) ↔
      (S.collapsedPartLabel x = some j ∧ x ∉ P ∪ I ∪ J)
    constructor
    · rintro ⟨hq, ho⟩
      refine ⟨hq, ?_⟩
      rintro ((hp | hi) | hj)
      · exact disjoint_left.mp hg.disjoint_IO hp ho
      · exact disjoint_left.mp hg.disjoint_CO hi.1 ho
      · exact disjoint_left.mp hg.disjoint_CO hj.1 ho
    · rintro ⟨hq, hn⟩
      refine ⟨hq, ?_⟩
      rcases hx with (hp | hc) | ho
      · exact False.elim (hn (Or.inl (Or.inl hp)))
      · by_cases hi : S.ρ x = i.val
        · exact False.elim (hn (Or.inl (Or.inr ⟨hc, hi⟩)))
        · exact False.elim (hn (Or.inr ⟨hc, hi⟩))
      · exact ho
  have hE : KernelOperator.kernelEnergy (μ := ν) K (fun _ => 1) = 1 - 2 * density R.cuspPartialModel := by
    unfold KernelOperator.kernelEnergy density
    simp only [mul_one]
    change (∫ p : Ω × Ω, 1 - adjacencyKernel W p.1 p.2 ∂ν.prod ν) = _
    have hiG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (ν.prod ν) := by
      simpa only [mul_one] using
        KernelOperator.integrable_kernel_bilinear ((adjacencyKernel_measurable W).mono_ac hac)
          (hac.ae_le (adjacencyKernel_bound W)) (integrable_const 1) (integrable_const 1)
    rw [integral_sub (integrable_const 1) hiG]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    change _ = 1 - 2 * ((∫ p, W.moment CappedColor.adjacency p ∂ν.prod ν) / 2)
    simp only [adjacencyKernel]
    ring
  rw [hE, hEC, hEO, R.cuspPartialLaw_mass_head r hW hr, R.cuspPartialLaw_mass_source,
    R.cuspPartialLaw_mass_peak i hinside] at htotal
  linarith
theorem cusp_source_hole_identity (R : S.ReverseRecovery) (r i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    (-m) * R.cuspDensityDrop d - (-m) * ((S.originalAtomMass i) ^ 2 + R.cuspRemainderMissing i +
      (S.originalAtomMass r) ^ 2 + 2 * S.originalAtomMass r * μ.real R.cuspSource) / 2 =
      (-m) * (R.cuspOutsideSquares r i - (1 - 2 * d)) / 2 := by
  have h := R.cuspPartialLaw_missing_density r i hW hd hgap hr hinside
  unfold cuspDensityDrop
  linear_combination (-m / 2) * h
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- CuspWholeSourceChildAccounting
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.WholeSourceChild
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
private theorem pairing_add_mul_left (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (ν.prod ν))
    (hB : ∀ᵐ p ∂ν.prod ν, ‖K p.1 p.2‖ ≤ B)
    (f g h : Ω → ℝ) (hf : Integrable f ν) (hg : Integrable g ν) (hh : Integrable h ν)
    (t : ℝ) : kernelPairing (μ := ν) K (fun x => f x + t * g x) h =
      kernelPairing (μ := ν) K f h + t * kernelPairing (μ := ν) K g h := by
  have he : (fun p : Ω × Ω => K p.1 p.2 * (f p.2 + t * g p.2) * h p.1) =
      (fun p => K p.1 p.2 * f p.2 * h p.1 + t * (K p.1 p.2 * g p.2 * h p.1)) := by
    funext p
    ring
  rw [kernelPairing, he, integral_add (integrable_kernel_bilinear hK hB hf hh)
    ((integrable_kernel_bilinear hK hB hg hh).const_mul t), integral_const_mul]
  rfl
private theorem energy_add_mul (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (ν.prod ν))
    (hB : ∀ᵐ p ∂ν.prod ν, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂ν.prod ν, K p.1 p.2 = K p.2 p.1)
    (f g : Ω → ℝ) (hf : Integrable f ν) (hg : Integrable g ν) (t : ℝ) :
    kernelEnergy (μ := ν) K (fun x => f x + t * g x) =
      kernelEnergy (μ := ν) K f + 2 * t * kernelPairing (μ := ν) K f g +
        t ^ 2 * kernelEnergy (μ := ν) K g := by
  simpa only [neg_mul, sub_neg_eq_add, neg_sq, mul_neg] using
    kernelEnergy_sub_mul K hK hB hsym f g hf hg (-t)
def rowIntegral (ν : Measure Ω) (K : Ω → Ω → ℝ) (C : Set Ω) : ℝ :=
  ∫ x in C, ∫ y, K x y ∂ν ∂ν
def crossIntegral (ν : Measure Ω) (K : Ω → Ω → ℝ) (C D : Set Ω) : ℝ :=
  ∫ p in C ×ˢ D, K p.1 p.2 ∂ν.prod ν
omit [IsProbabilityMeasure ν] in
theorem pairing_indicator (K : Ω → Ω → ℝ) (C D : Set Ω)
    (hC : MeasurableSet C) (hD : MeasurableSet D) :
    kernelPairing (μ := ν) K (D.indicator (fun _ => 1)) (C.indicator (fun _ => 1)) =
      crossIntegral ν K C D := by
  have he : (fun p : Ω × Ω => K p.1 p.2 * D.indicator (fun _ => 1) p.2 *
      C.indicator (fun _ => 1) p.1) = (C ×ˢ D).indicator (fun p => K p.1 p.2) := by
    funext p
    by_cases hx : p.1 ∈ C <;> by_cases hy : p.2 ∈ D <;> simp [hx, hy]
  rw [kernelPairing, he, integral_indicator (hC.prod hD)]
  rfl
theorem pairing_one_indicator (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (ν.prod ν))
    (hB : ∀ᵐ p ∂ν.prod ν, ‖K p.1 p.2‖ ≤ B) (C : Set Ω) (hC : MeasurableSet C) :
    kernelPairing (μ := ν) K (fun _ => 1) (C.indicator (fun _ => 1)) = rowIntegral ν K C := by
  rw [kernelPairing_one_eq_row K hK hB _ ((integrable_const 1).indicator hC)]
  rw [rowIntegral, ← integral_indicator hC]
  exact integral_congr_ae (Eventually.of_forall (fun x => by
    by_cases hx : x ∈ C <;> simp [hx]))
theorem energy_weight (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (ν.prod ν))
    (hB : ∀ᵐ p ∂ν.prod ν, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂ν.prod ν, K p.1 p.2 = K p.2 p.1)
    (P I J : Set Ω) (hP : MeasurableSet P) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hPI : Disjoint P I) (hPJ : Disjoint P J) (hIJ : Disjoint I J)
    (hPP : ∀ᵐ p ∂ν.prod ν, p.1 ∈ P → p.2 ∈ P → K p.1 p.2 = 0)
    (hII : ∀ᵐ p ∂ν.prod ν, p.1 ∈ I → p.2 ∈ I → K p.1 p.2 = 0)
    (hPK : ∀ᵐ p ∂ν.prod ν, p.1 ∈ P → p.2 ∈ I ∪ J → K p.1 p.2 = 0)
    (r a z : ℝ) :
    kernelEnergy (μ := ν) K (weight P I J r a z) / 2 =
      kernelEnergy (μ := ν) K (fun _ => 1) / 2 - rowIntegral ν K P +
        (r / a - 1) * rowIntegral ν K I + (r / z - 1) * rowIntegral ν K J +
        (r / a - 1) * (r / z - 1) * crossIntegral ν K J I +
        (r / z - 1) ^ 2 * crossIntegral ν K J J / 2 := by
  let p := P.indicator (fun _ => (1 : ℝ))
  let i := I.indicator (fun _ => (1 : ℝ))
  let j := J.indicator (fun _ => (1 : ℝ))
  have hp : Integrable p ν := (integrable_const 1).indicator hP
  have hi : Integrable i ν := (integrable_const 1).indicator hI
  have hj : Integrable j ν := (integrable_const 1).indicator hJ
  have hsupp (C : Set Ω) : ∀ᵐ x ∂ν, x ∉ C → C.indicator (fun _ => (1 : ℝ)) x = 0 :=
    Eventually.of_forall (fun _ hx => indicator_of_notMem hx _)
  have hpp := MissingFlow.OneCenter.pairing_eq_const_of_supported K p p P P 0
    (hsupp P) (hsupp P) hPP
  have hii := MissingFlow.OneCenter.pairing_eq_const_of_supported K i i I I 0
    (hsupp I) (hsupp I) hII
  have hpi := MissingFlow.OneCenter.pairing_eq_const_of_supported K i p I P 0
    (hsupp I) (hsupp P) (hPK.mono (fun x hx h₁ h₂ => hx h₁ (Or.inl h₂)))
  have hpj := MissingFlow.OneCenter.pairing_eq_const_of_supported K j p J P 0
    (hsupp J) (hsupp P) (hPK.mono (fun x hx h₁ h₂ => hx h₁ (Or.inr h₂)))
  simp only [zero_mul] at hpp hii hpi hpj
  have hip : kernelPairing (μ := ν) K p i = 0 :=
    (kernelPairing_symm K hsym p i).trans hpi
  have hjp : kernelPairing (μ := ν) K p j = 0 :=
    (kernelPairing_symm K hsym p j).trans hpj
  let α := r / a - 1
  let β := r / z - 1
  let f := fun x => 1 + (-1) * p x
  let g := fun x => f x + α * i x
  have hf : Integrable f ν := (integrable_const 1).add (hp.const_mul (-1))
  have hg : Integrable g ν := hf.add (hi.const_mul α)
  have hw : weight P I J r a z = fun x => g x + β * j x := by
    funext x
    rw [weight_eq_indicators P I J hPI hPJ hIJ]
    dsimp [g, f, p, i, j, α, β]
    ring
  have hfE := energy_add_mul K hK hB hsym (fun _ => 1) p (integrable_const 1) hp (-1)
  have hgE := energy_add_mul K hK hB hsym f i hf hi α
  have hwE := energy_add_mul K hK hB hsym g j hg hj β
  have hfi := pairing_add_mul_left K hK hB (fun _ => 1) p i (integrable_const 1) hp hi (-1)
  have hfj := pairing_add_mul_left K hK hB (fun _ => 1) p j (integrable_const 1) hp hj (-1)
  have hgj := pairing_add_mul_left K hK hB f i j hf hi hj α
  change kernelEnergy (μ := ν) K p = 0 at hpp
  change kernelEnergy (μ := ν) K i = 0 at hii
  rw [hw, hwE, hgE, hfE, hgj, hfi, hfj, hpp, hii, hip, hjp,
    pairing_one_indicator K hK hB P hP, pairing_one_indicator K hK hB I hI,
    pairing_one_indicator K hK hB J hJ, pairing_indicator K J I hJ hI]
  rw [MissingFlow.OneCenter.energy_indicator K hJ]
  dsimp [α, β, crossIntegral]
  ring
theorem internal_under_law (K : Ω → Ω → ℝ)
    (P I J : Set Ω) (hP : MeasurableSet P) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hPJ : Disjoint P J) (hIJ : Disjoint I J)
    (ha : 0 < ν.real I) (hz : 0 < ν.real J) :
    (∫ p in J ×ˢ J, K p.1 p.2 ∂(law ν P I J).prod (law ν P I J)) =
      (halfMass ν P I J / ν.real J) ^ 2 * crossIntegral ν K J J := by
  let w := weight P I J (halfMass ν P I J) (ν.real I) (ν.real J)
  let j := J.indicator (fun _ => (1 : ℝ))
  have hw0 : ∀ᵐ x ∂ν, 0 ≤ w x :=
    Eventually.of_forall (weight_nonnegative P I J (halfMass_pos P I J ha hz).le ha.le hz.le)
  have he : (fun x => w x * j x) = fun x => (halfMass ν P I J / ν.real J) * j x := by
    funext x
    by_cases hx : x ∈ J
    · have hp : x ∉ P := fun hp => Set.disjoint_left.mp hPJ hp hx
      have hi : x ∉ I := fun hi => Set.disjoint_left.mp hIJ hi hx
      simp only [w, j, weight, hp, hi, hx, ↓reduceIte, indicator_of_mem hx, mul_one]
    · simp only [j, indicator_of_notMem hx, mul_zero]
  rw [← MissingFlow.OneCenter.energy_indicator K hJ]
  change kernelPairing (μ := weightedMeasure (μ := ν) w) K j j = _
  rw [kernelPairing_weightedMeasure w
    (integrable_weight P I J hP hI hJ _ _ _).aestronglyMeasurable.aemeasurable hw0 K j j, he]
  unfold kernelPairing
  have hf : (fun p : Ω × Ω => K p.1 p.2 *
      ((halfMass ν P I J / ν.real J) * j p.2) *
      ((halfMass ν P I J / ν.real J) * j p.1)) =
      fun p => (halfMass ν P I J / ν.real J) ^ 2 * (K p.1 p.2 * j p.2 * j p.1) := by
    funext p
    ring
  rw [hf, integral_const_mul]
  change (halfMass ν P I J / ν.real J) ^ 2 * kernelEnergy (μ := ν) K
    (J.indicator (fun _ => 1)) = _
  rw [MissingFlow.OneCenter.energy_indicator K hJ]
  rfl
def physicalChildValue (ν : Measure Ω) (K : Ω → Ω → ℝ) (P I J : Set Ω) : ℝ :=
  kernelEnergy (μ := ν) K (weight P I J (halfMass ν P I J) (ν.real I) (ν.real J)) / 2 -
    (∫ p in J ×ˢ J, K p.1 p.2 ∂(law ν P I J).prod (law ν P I J)) / 2
theorem physicalChildValue_expansion (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (ν.prod ν))
    (hB : ∀ᵐ p ∂ν.prod ν, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂ν.prod ν, K p.1 p.2 = K p.2 p.1)
    (P I J : Set Ω) (hP : MeasurableSet P) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hPI : Disjoint P I) (hPJ : Disjoint P J) (hIJ : Disjoint I J)
    (ha : 0 < ν.real I) (hz : 0 < ν.real J)
    (hPP : ∀ᵐ p ∂ν.prod ν, p.1 ∈ P → p.2 ∈ P → K p.1 p.2 = 0)
    (hII : ∀ᵐ p ∂ν.prod ν, p.1 ∈ I → p.2 ∈ I → K p.1 p.2 = 0)
    (hPK : ∀ᵐ p ∂ν.prod ν, p.1 ∈ P → p.2 ∈ I ∪ J → K p.1 p.2 = 0) :
    physicalChildValue ν K P I J =
      kernelEnergy (μ := ν) K (fun _ => 1) / 2 - rowIntegral ν K P +
        (halfMass ν P I J / ν.real I - 1) * rowIntegral ν K I +
        (halfMass ν P I J / ν.real J - 1) * rowIntegral ν K J +
        (halfMass ν P I J / ν.real I - 1) *
          (halfMass ν P I J / ν.real J - 1) * crossIntegral ν K J I -
        (ν.real I + ν.real P) * crossIntegral ν K J J / (2 * ν.real J) := by
  rw [physicalChildValue, energy_weight K hK hB hsym P I J hP hI hJ hPI hPJ hIJ
    hPP hII hPK, internal_under_law K P I J hP hI hJ hPJ hIJ ha hz]
  unfold halfMass
  field_simp [hz.ne']
  ring
theorem cusp_score_of_rows (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (ν.prod ν))
    (hB : ∀ᵐ p ∂ν.prod ν, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂ν.prod ν, K p.1 p.2 = K p.2 p.1)
    (P I J : Set Ω) (hP : MeasurableSet P) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hPI : Disjoint P I) (hPJ : Disjoint P J) (hIJ : Disjoint I J)
    (ha : 0 < ν.real I) (hz : 0 < ν.real J)
    (hPP : ∀ᵐ p ∂ν.prod ν, p.1 ∈ P → p.2 ∈ P → K p.1 p.2 = 0)
    (hII : ∀ᵐ p ∂ν.prod ν, p.1 ∈ I → p.2 ∈ I → K p.1 p.2 = 0)
    (hPK : ∀ᵐ p ∂ν.prod ν, p.1 ∈ P → p.2 ∈ I ∪ J → K p.1 p.2 = 0)
    (a0 e ell gamma phi cI CJ Phi FJ qJ QO V Delta : ℝ)
    (hcurrent : kernelEnergy (μ := ν) K (fun _ => 1) / 2 =
      (1 - a0) * a0 ^ 2 + e + ell * Delta + V / 2)
    (hrowP : rowIntegral ν K P = ν.real P *
      (gamma + ell * (ν.real P + ν.real I + ν.real J) + phi))
    (hrowI : rowIntegral ν K I = ν.real I *
      (gamma + ell * (ν.real P + ν.real I) + phi - cI))
    (hrowJ : rowIntegral ν K J = ν.real J * (gamma + ell * ν.real P + phi) + ell * qJ - CJ)
    (hcross : crossIntegral ν K J I = ν.real I * (Phi - ell * ν.real J))
    (hinternal : crossIntegral ν K J J = FJ - ell * ((ν.real J) ^ 2 - qJ))
    (hhole : ell * Delta - ell * ((ν.real I) ^ 2 + qJ + (ν.real P) ^ 2 +
      2 * ν.real P * (ν.real I + ν.real J)) / 2 = ell * (QO - a0 ^ 2) / 2) :
    physicalChildValue ν K P I J - (halfMass ν P I J) ^ 2 =
      e + (2 - 2 * a0 - ell) * a0 ^ 2 / 2 + ell * QO / 2 + V / 2 +
        (ell - 1) * (ν.real P + ν.real I + ν.real J) ^ 2 / 4 -
        (halfMass ν P I J - ν.real I) * cI -
        ((halfMass ν P I J - ν.real J) / ν.real J) * CJ +
        ((halfMass ν P I J - ν.real I) * (halfMass ν P I J - ν.real J) / ν.real J) * Phi -
        (ν.real I + ν.real P) * FJ / (2 * ν.real J) := by
  rw [physicalChildValue_expansion K hK hB hsym P I J hP hI hJ hPI hPJ hIJ ha hz
    hPP hII hPK, hcurrent, hrowP, hrowI, hrowJ, hcross, hinternal]
  have hD : ell * Delta = ell * ((ν.real I) ^ 2 + qJ + (ν.real P) ^ 2 +
      2 * ν.real P * (ν.real I + ν.real J)) / 2 + ell * (QO - a0 ^ 2) / 2 := by
    linarith
  rw [hD]
  unfold halfMass
  field_simp [ha.ne', hz.ne']
  ring
variable {ι : Type*} [Countable ι] [StandardBorelSpace Ω] [NullSingletonClass ν]
local instance accountingOptionMeasurable : MeasurableSpace (Option ι) := ⊤
theorem exists_child_with_cusp_score (W : Model Ω ν) (hW : FullFeasible W)
    (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (hAsym : ∀ x y, A x y = A y x)
    (hAdj : ∀ᵐ p ∂ν.prod ν, W.moment CappedColor.adjacency p =
      if A p.1 p.2 = true then 1 else 0)
    (q : Ω → Option ι) (hq : Measurable q)
    (P I J : Set Ω) (hP : MeasurableSet P) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hPI : Disjoint P I) (hPJ : Disjoint P J) (hIJ : Disjoint I J)
    (ha : 0 < ν.real I) (hz : 0 < ν.real J)
    (hjoin : ∀ᵐ p ∂ν.prod ν, p.1 ∈ J → p.2 ∉ J → p.2 ∉ P →
      A p.1 p.2 = true ∧ A p.2 p.1 = true)
    (hblock : ∀ᵐ p ∂ν.prod ν, p.1 ∉ P → p.2 ∉ P → (p.1 ∉ J ∨ p.2 ∉ J) →
      A p.1 p.2 = outsideAdjacency q I J p.1 p.2)
    (hPP : ∀ᵐ p ∂ν.prod ν, p.1 ∈ P → p.2 ∈ P → A p.1 p.2 = false)
    (hPK : ∀ᵐ p ∂ν.prod ν, p.1 ∈ P → p.2 ∈ I ∪ J → A p.1 p.2 = false)
    (a0 e ell gamma phi cI CJ Phi FJ qJ V Delta : ℝ)
    (hcurrent : objective W = (1 - a0) * a0 ^ 2 + e + ell * Delta + V / 2)
    (hrowP : rowIntegral ν (chargeKernel W) P = ν.real P *
      (gamma + ell * (ν.real P + ν.real I + ν.real J) + phi))
    (hrowI : rowIntegral ν (chargeKernel W) I = ν.real I *
      (gamma + ell * (ν.real P + ν.real I) + phi - cI))
    (hrowJ : rowIntegral ν (chargeKernel W) J =
      ν.real J * (gamma + ell * ν.real P + phi) + ell * qJ - CJ)
    (hcross : crossIntegral ν (chargeKernel W) J I = ν.real I * (Phi - ell * ν.real J))
    (hinternal : crossIntegral ν (chargeKernel W) J J = FJ - ell * ((ν.real J) ^ 2 - qJ))
    (hhole : ell * Delta - ell * ((ν.real I) ^ 2 + qJ + (ν.real P) ^ 2 +
      2 * ν.real P * (ν.real I + ν.real J)) / 2 =
        ell * (outsideSquares ν q P I J - a0 ^ 2) / 2) :
    ∃ child : Model Ω (law ν P I J), FullFeasible child ∧
      objective child ≤ max ((halfMass ν P I J) ^ 2) (outsideSquares ν q P I J) ∧
      objective child - (halfMass ν P I J) ^ 2 =
        e + (2 - 2 * a0 - ell) * a0 ^ 2 / 2 + ell * outsideSquares ν q P I J / 2 + V / 2 +
          (ell - 1) * (ν.real P + ν.real I + ν.real J) ^ 2 / 4 -
          (halfMass ν P I J - ν.real I) * cI -
          ((halfMass ν P I J - ν.real J) / ν.real J) * CJ +
          ((halfMass ν P I J - ν.real I) * (halfMass ν P I J - ν.real J) / ν.real J) * Phi -
          (ν.real I + ν.real P) * FJ / (2 * ν.real J) := by
  have hzero : ∀ᵐ p ∂ν.prod ν, A p.1 p.2 = false → chargeKernel W p.1 p.2 = 0 := by
    filter_upwards [hAdj] with p hp hfalse
    have hlow := neg_three_adjacency_moment_le_charge W p
    have hhigh := charge_moment_le_adjacency W p
    rw [hfalse] at hp
    simp only [Bool.false_eq_true, ↓reduceIte] at hp
    rw [hp] at hlow hhigh
    change W.moment CappedColor.charge p = 0
    linarith
  have hPP' : ∀ᵐ p ∂ν.prod ν, p.1 ∈ P → p.2 ∈ P → chargeKernel W p.1 p.2 = 0 := by
    filter_upwards [hPP, hzero] with p hp hz hx hy
    exact hz (hp hx hy)
  have hPK' : ∀ᵐ p ∂ν.prod ν, p.1 ∈ P → p.2 ∈ I ∪ J → chargeKernel W p.1 p.2 = 0 := by
    filter_upwards [hPK, hzero] with p hp hz hx hy
    exact hz (hp hx hy)
  have hII' : ∀ᵐ p ∂ν.prod ν, p.1 ∈ I → p.2 ∈ I → chargeKernel W p.1 p.2 = 0 := by
    filter_upwards [hblock, hzero] with p hp hz hx hy
    have hxP : p.1 ∉ P := fun hxP => Set.disjoint_left.mp hPI hxP hx
    have hyP : p.2 ∉ P := fun hyP => Set.disjoint_left.mp hPI hyP hy
    have hxJ : p.1 ∉ J := fun hxJ => Set.disjoint_left.mp hIJ hx hxJ
    apply hz
    rw [hp hxP hyP (Or.inl hxJ)]
    simp only [outsideAdjacency, hx, hy, and_self, ↓reduceIte]
  obtain ⟨child, hchild, _, hvalue, hcost⟩ := exists_child_with_cost W hW A hA hAsym hAdj
    q hq P I J hP hI hJ hPI hPJ hIJ ha hz hjoin hblock
  refine ⟨child, hchild, hcost, ?_⟩
  have hvalue' : objective child = physicalChildValue ν (chargeKernel W) P I J := hvalue
  rw [hvalue']
  apply cusp_score_of_rows (chargeKernel W) (chargeKernel_measurable W) (chargeKernel_bound W)
    (chargeKernel_symm W) P I J hP hI hJ hPI hPJ hIJ ha hz hPP' hII' hPK'
    a0 e ell gamma phi cI CJ Phi FJ qJ (outsideSquares ν q P I J) V Delta
  · simpa only [kernelEnergy_one, chargeKernel, objective] using hcurrent
  · exact hrowP
  · exact hrowI
  · exact hrowJ
  · exact hcross
  · exact hinternal
  · exact hhole
end Erdos1017.CappedModel.WholeSourceChild
end
end
-- SelectedCuspAdjacencyRows
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open WholeSourceChild KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
private theorem row_of_missing_block {ν : Measure Ω} [IsProbabilityMeasure ν]
    (G : Ω → Ω → ℝ) (hG : AEStronglyMeasurable (Function.uncurry G) (ν.prod ν))
    (hbound : ∀ᵐ p ∂ν.prod ν, ‖G p.1 p.2‖ ≤ 1)
    (C P D : Set Ω) (hC : MeasurableSet C) (hP : MeasurableSet P) (hD : MeasurableSet D)
    (he : ∀ᵐ p ∂ν.prod ν, p.1 ∈ C → G p.1 p.2 =
      1 - P.indicator (fun _ => 1) p.2 - D.indicator (fun _ => 1) p.2 * (1 - G p.1 p.2)) :
    rowIntegral ν G C = ν.real C * (1 - ν.real P) -
      crossIntegral ν (fun x y => 1 - G x y) C D := by
  let f := C.indicator (fun _ => (1 : ℝ))
  let g := P.indicator (fun _ => (1 : ℝ))
  let h := D.indicator (fun _ => (1 : ℝ))
  have hf : Integrable f ν := (integrable_const 1).indicator hC
  have hg : Integrable g ν := (integrable_const 1).indicator hP
  have hh : Integrable h ν := (integrable_const 1).indicator hD
  have hb : ∀ᵐ p ∂ν.prod ν, ‖1 - G p.1 p.2‖ ≤ 2 := by
    filter_upwards [hbound] with p hp
    calc
      ‖1 - G p.1 p.2‖ ≤ ‖(1 : ℝ)‖ + ‖G p.1 p.2‖ := norm_sub_le _ _
      _ ≤ 2 := by norm_num at *; linarith
  have heq : (fun p : Ω × Ω => G p.1 p.2 * 1 * f p.1) =ᵐ[ν.prod ν]
      fun p => f p.1 * 1 - f p.1 * g p.2 - (1 - G p.1 p.2) * h p.2 * f p.1 := by
    filter_upwards [he] with p hp
    by_cases hc : p.1 ∈ C
    · have hv := hp hc
      dsimp [f, g, h]
      rw [indicator_of_mem hc]
      linear_combination hv
    · simp only [f, indicator_of_notMem hc, mul_zero, zero_mul, sub_self]
  have hi : Integrable (fun p : Ω × Ω => (1 - G p.1 p.2) * h p.2 * f p.1) (ν.prod ν) :=
    integrable_kernel_bilinear (K := fun x y => 1 - G x y)
      (aestronglyMeasurable_const.sub hG) hb hh hf
  have hs₁ : (∫ p : Ω × Ω, f p.1 * 1 - f p.1 * g p.2 -
      (1 - G p.1 p.2) * h p.2 * f p.1 ∂ν.prod ν) =
      (∫ p : Ω × Ω, f p.1 * 1 - f p.1 * g p.2 ∂ν.prod ν) -
        ∫ p : Ω × Ω, (1 - G p.1 p.2) * h p.2 * f p.1 ∂ν.prod ν :=
    integral_sub ((hf.mul_prod (integrable_const 1)).sub (hf.mul_prod hg)) hi
  have hs₂ : (∫ p : Ω × Ω, f p.1 * 1 - f p.1 * g p.2 ∂ν.prod ν) =
      (∫ p : Ω × Ω, f p.1 * 1 ∂ν.prod ν) - ∫ p : Ω × Ω, f p.1 * g p.2 ∂ν.prod ν :=
    integral_sub (hf.mul_prod (integrable_const 1)) (hf.mul_prod hg)
  have hs₃ : (∫ p : Ω × Ω, f p.1 * 1 ∂ν.prod ν) =
      (∫ x, f x ∂ν) * ∫ _ : Ω, (1 : ℝ) ∂ν := integral_prod_mul f (fun _ : Ω => (1 : ℝ))
  rw [← pairing_one_indicator G hG hbound C hC, kernelPairing,
    integral_congr_ae heq, hs₁, hs₂, hs₃, integral_prod_mul]
  have hint (T : Set Ω) (hT : MeasurableSet T) :
      (∫ x, T.indicator (fun _ => (1 : ℝ)) x ∂ν) = ν.real T := by
    rw [integral_indicator hT, setIntegral_const, smul_eq_mul, mul_one]
  change (∫ x, f x ∂ν) * (∫ _ : Ω, (1 : ℝ) ∂ν) - (∫ x, f x ∂ν) * (∫ x, g x ∂ν) -
    kernelPairing (μ := ν) (fun x y => 1 - G x y) h f = _
  rw [show (∫ x, f x ∂ν) = ν.real C from hint C hC,
    show (∫ x, g x ∂ν) = ν.real P from hint P hP,
    pairing_indicator _ C D hC hD]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  ring
private theorem row_of_missing_set {ν : Measure Ω} [IsProbabilityMeasure ν]
    (G : Ω → Ω → ℝ) (hG : AEStronglyMeasurable (Function.uncurry G) (ν.prod ν))
    (hbound : ∀ᵐ p ∂ν.prod ν, ‖G p.1 p.2‖ ≤ 1)
    (C P : Set Ω) (hC : MeasurableSet C) (hP : MeasurableSet P)
    (he : ∀ᵐ p ∂ν.prod ν, p.1 ∈ C → G p.1 p.2 = 1 - P.indicator (fun _ => 1) p.2) :
    rowIntegral ν G C = ν.real C * (1 - ν.real P) := by
  have h := row_of_missing_block G hG hbound C P ∅ hC hP MeasurableSet.empty
    (he.mono (fun p hp hx => by simpa only [indicator_empty, Pi.zero_apply, zero_mul, sub_zero] using hp hx))
  simpa only [crossIntegral, prod_empty, Measure.restrict_empty, integral_zero_measure, sub_zero] using h
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
private theorem adjacency_rows_event (R : S.ReverseRecovery) (r i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r}) :
    ∀ᵐ p ∂R.cuspPartialLaw.prod R.cuspPartialLaw,
      (S.ρ p.1 = r.val → adjacencyKernel W p.1 p.2 =
        1 - ({x | S.ρ x = r.val} ∪ R.cuspSource).indicator (fun _ => 1) p.2) ∧
      (p.1 ∈ R.cuspSourcePeak i → adjacencyKernel W p.1 p.2 =
        1 - ({x | S.ρ x = r.val} ∪ R.cuspSourcePeak i).indicator (fun _ => 1) p.2) ∧
      (p.1 ∈ R.cuspSourceRemainder i → adjacencyKernel W p.1 p.2 =
        1 - {x | S.ρ x = r.val}.indicator (fun _ => 1) p.2 -
          (R.cuspSourceRemainder i).indicator (fun _ => 1) p.2 * (1 - adjacencyKernel W p.1 p.2)) := by
  let := R.cuspPartialLaw_probability
  have hac := R.cuspPartialLaw_ac.prod R.cuspPartialLaw_ac
  have hg := R.cuspPartialLaw_child_graph r i hW hd hgap hr
  have ho := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hSource : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  rw [← hSource] at ho
  filter_upwards [hg.1, hg.2.1, hg.2.2.1, hac.ae_le ho.zero_II,
    hac.ae_le ho.zero_IC, hac.ae_le ho.joined_IO,
    hac.ae_le (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ho.zero_IC),
    hac.ae_le (adjacencyKernel_symm W),
    Measure.quasiMeasurePreserving_snd.ae (R.cuspPartialLaw_ae_partition r hr)]
    with p hb hj hblock hPP hPS hPO hSP hsym hpart
  have hPnotS (x : Ω) (hx : S.ρ x = r.val) : x ∉ R.cuspSource :=
    fun hs => disjoint_left.mp ho.disjoint_IC hx hs
  have hSnotP (x : Ω) (hx : x ∈ R.cuspSource) : S.ρ x ≠ r.val :=
    fun hp => hPnotS x hp hx
  have hvalue (v : Bool) (hv : PhysicalRepresentative.adjacency W m p.1 p.2 = v) :
      adjacencyKernel W p.1 p.2 = if v = true then 1 else 0 := by
    change adjacencyKernel W p.1 p.2 = _ at hb
    rw [hv] at hb
    exact hb
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    by_cases hy : p.2 ∈ {x | S.ρ x = r.val} ∪ R.cuspSource
    · rw [indicator_of_mem hy]
      rcases hy with hy | hy
      · rw [hPP hx hy]; norm_num
      · rw [hPS hx hy]; norm_num
    · rw [indicator_of_notMem hy]
      have hO : p.2 ∈ singletonOther (S := S) r := hpart.elim (fun h => False.elim (hy h)) id
      rw [hPO hx hO]; norm_num
  · intro hx
    by_cases hyP : S.ρ p.2 = r.val
    · rw [indicator_of_mem (show p.2 ∈ {x | S.ρ x = r.val} ∪ R.cuspSourcePeak i from Or.inl hyP)]
      rw [hsym.trans (hSP hyP hx.1)]; norm_num
    · have hnJ : p.1 ∉ R.cuspSourceRemainder i :=
        fun h => disjoint_left.mp (R.cuspSource_disjoint_peak_remainder i) hx h
      have hA := hblock (hSnotP _ hx.1) hyP (Or.inl hnJ)
      by_cases hyI : p.2 ∈ R.cuspSourcePeak i
      · have hv : PhysicalRepresentative.adjacency W m p.1 p.2 = false := by
          simpa only [WholeSourceChild.outsideAdjacency, hx, hyI, and_self, ↓reduceIte] using hA
        rw [hvalue false hv, indicator_of_mem (show p.2 ∈ {x | S.ρ x = r.val} ∪ R.cuspSourcePeak i from Or.inr hyI)]
        norm_num
      · have hv : PhysicalRepresentative.adjacency W m p.1 p.2 = true := by
          simpa only [WholeSourceChild.outsideAdjacency, hx, hyI, and_false, ↓reduceIte, true_or] using hA
        rw [hvalue true hv, indicator_of_notMem (show p.2 ∉ {x | S.ρ x = r.val} ∪ R.cuspSourcePeak i from
          fun h => h.elim hyP hyI)]
        norm_num
  · intro hx
    by_cases hyP : S.ρ p.2 = r.val
    · have hnJ : p.2 ∉ R.cuspSourceRemainder i := fun h => hSnotP _ h.1 hyP
      have hz : adjacencyKernel W p.1 p.2 = 0 := hsym.trans (hSP hyP hx.1)
      rw [indicator_of_mem (show p.2 ∈ {x | S.ρ x = r.val} from hyP), indicator_of_notMem hnJ, hz]
      norm_num
    · rw [indicator_of_notMem (show p.2 ∉ {x | S.ρ x = r.val} from hyP)]
      by_cases hyJ : p.2 ∈ R.cuspSourceRemainder i
      · rw [indicator_of_mem hyJ]
        ring
      · rw [indicator_of_notMem hyJ, hvalue true (hj hx hyJ hyP).1]
        norm_num
theorem cuspPartial_adjacency_cross_remainder_peak (R : S.ReverseRecovery) (r i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    crossIntegral R.cuspPartialLaw (adjacencyKernel W)
      (R.cuspSourceRemainder i) (R.cuspSourcePeak i) =
        S.originalAtomMass i * μ.real (R.cuspSourceRemainder i) := by
  let := R.cuspPartialLaw_probability
  have hg := R.cuspPartialLaw_child_graph r i hW hd hgap hr
  have hgeom := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hj : ∀ᵐ p ∂R.cuspPartialLaw.prod R.cuspPartialLaw,
      p.1 ∈ R.cuspSourceRemainder i → p.2 ∈ R.cuspSourcePeak i → adjacencyKernel W p.1 p.2 = 1 := by
    filter_upwards [hg.1, hg.2.1] with p hb hp hx hy
    have hnJ : p.2 ∉ R.cuspSourceRemainder i :=
      fun h => disjoint_left.mp (R.cuspSource_disjoint_peak_remainder i) hy h
    have hnP : S.ρ p.2 ≠ r.val := by
      intro he
      apply disjoint_left.mp hgeom.disjoint_IC he
      simpa only [cuspSource, hr] using hy.1
    have he := (hp hx hnJ hnP).1
    rw [ite_eq_left he] at hb
    exact hb
  rw [crossIntegral]
  have he : (∫ p in (R.cuspSourceRemainder i) ×ˢ (R.cuspSourcePeak i),
      adjacencyKernel W p.1 p.2 ∂R.cuspPartialLaw.prod R.cuspPartialLaw) =
      ∫ _p in (R.cuspSourceRemainder i) ×ˢ (R.cuspSourcePeak i), (1 : ℝ)
        ∂R.cuspPartialLaw.prod R.cuspPartialLaw := by
    apply integral_congr_ae
    apply (ae_restrict_iff' ((R.measurableSet_cuspSourceRemainder i).prod
      (R.measurableSet_cuspSourcePeak i))).mpr
    exact hj.mono (fun _ hp hx => hp hx.1 hx.2)
  rw [he, setIntegral_const, smul_eq_mul, mul_one, measureReal_prod_prod,
    R.cuspPartialLaw_mass_remainder i, R.cuspPartialLaw_mass_peak i hinside]
  ring
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem cuspPartial_adjacency_cross_remainder_remainder (R : S.ReverseRecovery) (i : S.I) :
    crossIntegral R.cuspPartialLaw (adjacencyKernel W)
      (R.cuspSourceRemainder i) (R.cuspSourceRemainder i) =
        (μ.real (R.cuspSourceRemainder i)) ^ 2 - R.cuspRemainderMissing i := by
  let := R.cuspPartialLaw_probability
  let J := R.cuspSourceRemainder i
  have hac := R.cuspPartialLaw_ac.prod R.cuspPartialLaw_ac
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2)
      (R.cuspPartialLaw.prod R.cuspPartialLaw) := by
    simpa only [mul_one] using integrable_kernel_bilinear
      ((adjacencyKernel_measurable W).mono_ac hac) (hac.ae_le (adjacencyKernel_bound W))
      (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hq : R.cuspRemainderMissing i = ∫ p in J ×ˢ J, 1 - adjacencyKernel W p.1 p.2
      ∂R.cuspPartialLaw.prod R.cuspPartialLaw := by
    rw [← Measure.prod_restrict, R.cuspPartialLaw_restrict_remainder i, Measure.prod_restrict]
    rfl
  rw [hq, integral_sub (integrable_const 1).integrableOn hG.integrableOn,
    setIntegral_const, smul_eq_mul, mul_one, measureReal_prod_prod,
    R.cuspPartialLaw_mass_remainder i]
  unfold crossIntegral
  dsimp only [J]
  ring
theorem cuspPartial_adjacency_row_head (R : S.ReverseRecovery) (r : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r}) :
    rowIntegral R.cuspPartialLaw (adjacencyKernel W) {x | S.ρ x = r.val} =
      S.originalAtomMass r * (1 - (S.originalAtomMass r + μ.real R.cuspSource)) := by
  let := R.cuspPartialLaw_probability
  have hac := R.cuspPartialLaw_ac.prod R.cuspPartialLaw_ac
  have he := R.adjacency_rows_event r r hW hd hgap hr
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hdis : Disjoint {x | S.ρ x = r.val} R.cuspSource := by
    simpa only [cuspSource, hr] using hg.disjoint_IC
  rw [row_of_missing_set (adjacencyKernel W) ((adjacencyKernel_measurable W).mono_ac hac)
    (hac.ae_le (adjacencyKernel_bound W)) _ _ (S.hfibers r.val r.property).1
    ((S.hfibers r.val r.property).1.union R.measurableSet_source)
    (he.mono (fun _ hp => hp.1))]
  change R.cuspPartialLaw.real {x | S.ρ x = r.val} *
    (1 - R.cuspPartialLaw.real ({x | S.ρ x = r.val} ∪ R.cuspSource)) = _
  rw [measureReal_union hdis R.measurableSet_source,
    R.cuspPartialLaw_mass_head r hW hr, R.cuspPartialLaw_mass_source]
theorem cuspPartial_adjacency_row_peak (R : S.ReverseRecovery) (r i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    rowIntegral R.cuspPartialLaw (adjacencyKernel W) (R.cuspSourcePeak i) =
      S.originalAtomMass i * (1 - S.originalAtomMass r - S.originalAtomMass i) := by
  let := R.cuspPartialLaw_probability
  have hac := R.cuspPartialLaw_ac.prod R.cuspPartialLaw_ac
  have he := R.adjacency_rows_event r i hW hd hgap hr
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hdis : Disjoint {x | S.ρ x = r.val} (R.cuspSourcePeak i) := by
    have hPS : Disjoint {x | S.ρ x = r.val} R.cuspSource := by
      simpa only [cuspSource, hr] using hg.disjoint_IC
    exact hPS.mono_right inter_subset_left
  rw [row_of_missing_set (adjacencyKernel W) ((adjacencyKernel_measurable W).mono_ac hac)
    (hac.ae_le (adjacencyKernel_bound W)) _ _ (R.measurableSet_cuspSourcePeak i)
    ((S.hfibers r.val r.property).1.union (R.measurableSet_cuspSourcePeak i))
    (he.mono (fun _ hp => hp.2.1)), measureReal_union hdis (R.measurableSet_cuspSourcePeak i),
    R.cuspPartialLaw_mass_head r hW hr, R.cuspPartialLaw_mass_peak i hinside]
  ring
theorem cuspPartial_adjacency_row_remainder (R : S.ReverseRecovery) (r i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r}) :
    rowIntegral R.cuspPartialLaw (adjacencyKernel W) (R.cuspSourceRemainder i) =
      μ.real (R.cuspSourceRemainder i) * (1 - S.originalAtomMass r) - R.cuspRemainderMissing i := by
  let := R.cuspPartialLaw_probability
  have hac := R.cuspPartialLaw_ac.prod R.cuspPartialLaw_ac
  have he := R.adjacency_rows_event r i hW hd hgap hr
  have hq : crossIntegral R.cuspPartialLaw (fun x y => 1 - adjacencyKernel W x y)
      (R.cuspSourceRemainder i) (R.cuspSourceRemainder i) = R.cuspRemainderMissing i := by
    rw [crossIntegral, ← Measure.prod_restrict, R.cuspPartialLaw_restrict_remainder i,
      Measure.prod_restrict]
    rfl
  rw [row_of_missing_block (adjacencyKernel W) ((adjacencyKernel_measurable W).mono_ac hac)
    (hac.ae_le (adjacencyKernel_bound W)) _ _ _ (R.measurableSet_cuspSourceRemainder i)
    (S.hfibers r.val r.property).1 (R.measurableSet_cuspSourceRemainder i)
    (he.mono (fun _ hp => hp.2.2)), hq, R.cuspPartialLaw_mass_head r hW hr,
    R.cuspPartialLaw_mass_remainder i]
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- BenchmarkCuspRecoveryEnvelope
section
noncomputable section
namespace Erdos1017.Benchmark
theorem splitValue_le_reciprocal_mass_cap (k : ℕ) (hk : 2 ≤ k) {x : ℝ}
    (hx : 1 / (k : ℝ) ≤ x) : splitValue x ≤ (1 - 1 / (k : ℝ)) * x ^ 2 := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  let j := splitIndex x
  have hj : 1 ≤ j := le_max_left _ _
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hcount : j ≤ k - 1 := by
    apply max_le (by omega)
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    apply (div_le_iff₀ hx0).mpr
    have hp := (div_le_iff₀ hk0).mp hx
    nlinarith
  have hrecip : 1 / (k : ℝ) ≤ 1 / ((j : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show j + 1 ≤ k by omega)
  have he : (1 - 1 / ((j : ℝ) + 1)) * x ^ 2 - splitPolynomial j x =
      (((j : ℝ) + 1) * x - 1) ^ 2 / ((j : ℝ) * ((j : ℝ) + 1)) := by
    unfold splitPolynomial
    field_simp
    ring
  have hpoly : splitPolynomial j x ≤ (1 - 1 / ((j : ℝ) + 1)) * x ^ 2 := by
    rw [← sub_nonneg, he]
    positivity
  have hvalue : splitValue x = splitPolynomial j x := by
    rw [splitValue, ite_eq_right hx0.ne']
    rfl
  rw [hvalue]
  exact hpoly.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x))
end Erdos1017.Benchmark
end
end
