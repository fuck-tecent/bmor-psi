import Conjectures.Erdos.P1017.Part059

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedUpperE2PrivateSaturatedBill
section
noncomputable section
open MeasureTheory Set
open scoped Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem bill_tupleCharge_three {Ω : Type*} (Y : Ω → Ω → ℝ)
    (x y z : Ω) (hsym : ∀ a b, Y a b = Y b a) :
    FiniteArity.tupleCharge Y ![x, y, z] = Y x y + Y x z + Y y z := by
  simp [FiniteArity.tupleCharge, FiniteArity.pairCharge,
    FiniteArity.crossSum, Fin.sum_univ_succ, hsym y x, hsym z x, hsym z y]
  ring
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem bill_wholeRowDegree_eq_rootNeighborhood
    (S : SelectedHighLowStructure W m) (r : S.I) :
    wholeRowDegree r.val = μ.real (S.rootNeighborhood r) := by
  have hN := S.measurableSet_rootNeighborhood r
  have heq : (fun x => if 0 < (r.val : Ω → ℝ) x then (1 : ℝ) else 0) =ᵐ[μ]
      (S.rootNeighborhood r).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [S.ae_rootNeighborhood_iff r] with x hx
    by_cases hr : 0 < (r.val : Ω → ℝ) x
    · simp [hr, (hx.mpr hr)]
    · simp [hr, (not_iff_not.mpr hx).mpr hr]
  rw [wholeRowDegree, integral_congr_ae heq]
  exact integral_indicator_one hN
private theorem bill_ae_private_second_root_off_first
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    ∀ᵐ y ∂μ.restrict {x | S.ρ x = i.val}, y ∉ S.rootNeighborhood p := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have hpair : ∀ᵐ q ∂μ.prod μ, q.1 ∈ P → q.2 ∈ I →
      q.2 ∉ S.rootNeighborhood p := by
    filter_upwards [hswap.ae hprivate, adjacencyKernel_symm W,
      PhysicalRepresentative.adjacency_moment_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support,
      S.ae_root_adjacency p hW hd hgap] with q hpriv hsym hphys hroot hp hi hn
    have hzero := hpriv hi
    change adjacencyKernel W q.2 q.1 =
      (if S.ρ q.1 = i.val ∨ S.ρ q.1 = p.val then 0 else 1) at hzero
    have hp' : S.ρ q.1 = p.val := hp
    simp only [hp', or_true, ite_true] at hzero
    have hz : adjacencyKernel W q.1 q.2 = 0 := hsym.trans hzero
    have hfalse : PhysicalRepresentative.adjacency W m q.1 q.2 = false := by
      cases he : PhysicalRepresentative.adjacency W m q.1 q.2
      · rfl
      · have hphys' := hphys
        simp only [he, ↓reduceIte] at hphys'
        change adjacencyKernel W q.1 q.2 = 1 at hphys'
        exact False.elim (by linarith only [hz, hphys'])
    have htrue := (hroot hp).mpr hn
    rw [hfalse] at htrue
    cases htrue
  obtain ⟨x, hx, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers p.val p.property).2.1.ne'
    ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair)).and
      (ae_restrict_mem (S.hfibers p.val p.property).1))
  filter_upwards [ae_restrict_of_ae hgood.1,
    ae_restrict_mem (S.hfibers i.val i.property).1] with y hy hi
  exact hy hgood.2 hi
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem bill_ae_whole_row_zero_off_root
    (S : SelectedHighLowStructure W m) (r : S.I)
    (T : Set Ω)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hoff : ∀ᵐ x ∂μ.restrict T, x ∉ S.rootNeighborhood r) :
    ∀ᵐ x ∂μ.restrict T, (r.val : Ω → ℝ) x = 0 := by
  filter_upwards [hoff, ae_restrict_of_ae (S.ae_rootNeighborhood_iff r),
    ae_restrict_of_ae (S.ae_whole_row_nonneg r hW)] with x hx hiff hnonneg
  exact le_antisymm (le_of_not_gt (fun h => hx (hiff.mpr h))) hnonneg
private theorem bill_ae_private_second_row_zero_first
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, (p.val : Ω → ℝ) x = 0 :=
  S.bill_ae_whole_row_zero_off_root p _ hW
    (S.bill_ae_private_second_root_off_first i p hW hd hgap hprivate)
private theorem bill_private_wholeRowDegrees
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    let I := {x | S.ρ x = i.val}
    let P := {x | S.ρ x = p.val}
    let E := I ∪ P
    let K := Eᶜ \ S.rootNeighborhood p
    wholeRowDegree i.val = 1 - μ.real I - μ.real P ∧
      wholeRowDegree p.val = 1 - μ.real I - μ.real P - μ.real K := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let E := I ∪ P
  let N := S.rootNeighborhood p
  let K := Eᶜ \ N
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hE : MeasurableSet E := hI.union hP
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood p
  have hK : MeasurableSet K := hE.compl.diff hN
  have hdis : Disjoint I P := disjoint_left.mpr (fun _ hi hp =>
    hip (Subtype.ext (hi.symm.trans hp)))
  have hNi : S.rootNeighborhood i =ᵐ[μ] Eᶜ :=
    (S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate).mono
      (fun _ hx => (by simpa only [E, I, P, mem_compl_iff, mem_union,
        mem_ofPred_eq, not_or] using hx))
  have hNpI := S.bill_ae_private_second_root_off_first i p hW hd hgap hprivate
  have hNpE : ∀ᵐ x ∂μ, x ∈ N → x ∉ E := by
    filter_upwards [(ae_restrict_iff' hI).mp hNpI] with x hx hn he
    rcases he with hi | hp
    · exact hx hi hn
    · exact Set.disjoint_left.mp (S.rootNeighborhood_disjoint p) hp hn
  have hclip : N =ᵐ[μ] Eᶜ ∩ N := by
    filter_upwards [hNpE] with x hx
    exact ⟨(fun hn => ⟨hx hn, hn⟩), And.right⟩
  have hunion : Eᶜ = (Eᶜ ∩ N) ∪ K := by
    ext x
    simp only [K, mem_compl_iff, mem_union, mem_inter_iff, Set.mem_sdiff]
    tauto
  have hdis' : Disjoint (Eᶜ ∩ N) K := disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
  have hEreal : μ.real Eᶜ = 1 - μ.real I - μ.real P := by
    rw [measureReal_compl hE, probReal_univ, measureReal_union hdis hP]
    ring
  have hNreal : μ.real N = 1 - μ.real I - μ.real P - μ.real K := by
    have hpart : μ.real Eᶜ = μ.real (Eᶜ ∩ N) + μ.real K := by
      calc
        μ.real Eᶜ = μ.real ((Eᶜ ∩ N) ∪ K) := congrArg μ.real hunion
        _ = μ.real (Eᶜ ∩ N) + μ.real K :=
          measureReal_union hdis' hK (measure_ne_top μ _) (measure_ne_top μ _)
    rw [← measureReal_congr hclip] at hpart
    linarith [hEreal]
  constructor
  · rw [S.bill_wholeRowDegree_eq_rootNeighborhood i, measureReal_congr hNi]
    exact hEreal
  · rw [S.bill_wholeRowDegree_eq_rootNeighborhood p]
    exact hNreal
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem bill_adjacency_inner_normalizedHead
    (S : SelectedHighLowStructure W m) (r : S.I) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), S.normalizedHead r⟫ =
      wholeRowDegree r.val := by
  rw [real_inner_comm]
  exact KernelOperator.normalizedSetL2_inner_of_constant _ _
    (S.hfibers r.val r.property).2.1 _ _
    (wholeRowFiber_degree W m S.ρ r.val (S.hfibers r.val r.property).2.2.2)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem bill_adjacency_inner_one {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ =
      2 * d := by
  rw [← weighted_adjacency_eq, weightedPairIntegral_one]
  have hdW := hW.density_eq
  unfold density at hdW
  change (∫ q, adjacencyKernel W q.1 q.2 ∂μ.prod μ) / 2 = d at hdW
  linarith
private theorem sat_gap_and_degree
    (S : SelectedHighLowStructure W m) (p q : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (hpq : S.IsSaturatedAtomPair p q) :
    0 < 1 - m - 2 * (2 * (c - m * d)) ∧
      0 < 4 * d - wholeRowDegree p.val - wholeRowDegree q.val := by
  constructor
  · exact hpq.gap_pos hW hd hgap hell
  · linarith [hpq.degree_sum_lt_four_density_of_multiplier_lt_one hW hd hgap hell]
private theorem private_high_ne_sat_head
    (S : SelectedHighLowStructure W m) (i p q : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (hpq : S.IsSaturatedAtomPair p q)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H) : i ≠ q := by
  intro hiq
  subst q
  have hnull := hpq.symm.high_head_null hW hd hgap hell
  have hI := S.hfibers i.val i.property
  have hnotH : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.H := by
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hnull),
      ae_restrict_mem hI.1] with x hx hi hH
    exact hx ⟨hi, hH⟩
  obtain ⟨x, _, hh, hn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    hI.2.1.ne' (hhigh.and hnotH)
  exact hn hh
theorem private_saturated_other_degree_le
    (S : SelectedHighLowStructure W m) (i p q : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (hpq : S.IsSaturatedAtomPair p q)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ t ∂μ.prod μ, S.ρ t.1 = i.val →
      adjacencyKernel W t.1 t.2 =
        if S.ρ t.2 = i.val ∨ S.ρ t.2 = p.val then 0 else 1) :
    2 * μ.real {x | S.ρ x = i.val} + μ.real {x | S.ρ x = p.val} ≤
      wholeRowDegree q.val := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let Q := {x | S.ρ x = q.val}
  have hiq := S.private_high_ne_sat_head i p q hW hd hgap hell hpq hhigh
  have hQ := S.hfibers q.val q.property
  have hmneg := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hQN : ∀ᵐ x ∂μ.restrict Q, x ∈ S.rootNeighborhood p := by
    filter_upwards [hpq.row_on_other, ae_restrict_mem hQ.1] with x hx hqx
    refine ⟨?_, ?_⟩
    · intro hxp
      exact hpq.1 (Subtype.ext (hxp.symm.trans hqx))
    · rw [hx]
      linarith
  have hQV : ∀ x ∈ Q, x ∈ (I ∪ P)ᶜ := by
    intro x hxQ
    simp only [mem_compl_iff, mem_union, not_or]
    constructor
    · intro hxI
      exact hiq (Subtype.ext (hxI.symm.trans hxQ))
    · intro hxP
      exact hpq.1 (Subtype.ext (hxP.symm.trans hxQ))
  have hdegree := S.ae_private_neighbor_degree_ge i p hip hW hd hgap hell hhigh hprivate
  have hdegreeQ := wholeRowFiber_degree W m S.ρ q.val hQ.2.2.2
  have hop : ∀ᵐ x ∂μ,
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x =
        ∫ z, adjacencyKernel W x z ∂μ := by
    filter_upwards [KernelOperator.onL2_coe (adjacencyKernel W)
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      (Lp.const 2 μ (1 : ℝ))] with x hx
    change KernelOperator.onL2 (adjacencyKernel W)
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      (Lp.const 2 μ (1 : ℝ)) x = _
    rw [hx, KernelOperator.applyKernel]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with z _hz
    simp
  obtain ⟨x, hx, ⟨hN, hdg⟩, ⟨hwhole, heq⟩⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    hQ.2.1.ne' ((hQN.and (ae_restrict_of_ae hdegree)).and
      (hdegreeQ.and (ae_restrict_of_ae hop)))
  have hxV : x ∈ (I ∪ P)ᶜ := hQV x hx
  have hb := hdg ⟨hxV, hN⟩
  rw [← heq, hwhole] at hb
  exact hb
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem bill_saturated_headPairing
    (S : SelectedHighLowStructure W m) (p q : S.I)
    (hpq : S.IsSaturatedAtomPair p q) :
    S.headPairing p q = 1 - m := by
  change ⟪shiftedOperator W m (S.normalizedHead p), S.normalizedHead q⟫ = _
  rw [S.operator_normalizedHead p, real_inner_comm]
  exact KernelOperator.normalizedSetL2_inner_of_constant _ _
    (S.hfibers q.val q.property).2.1 p.val (1 - m) hpq.row_on_other
private theorem bill_private_headPairing_zero
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ t ∂μ.prod μ, S.ρ t.1 = i.val →
      adjacencyKernel W t.1 t.2 =
        if S.ρ t.2 = i.val ∨ S.ρ t.2 = p.val then 0 else 1) :
    S.headPairing p i = 0 := by
  change ⟪shiftedOperator W m (S.normalizedHead p), S.normalizedHead i⟫ = _
  rw [S.operator_normalizedHead p, real_inner_comm]
  exact KernelOperator.normalizedSetL2_inner_of_constant _ _
    (S.hfibers i.val i.property).2.1 p.val 0
    (S.bill_ae_private_second_row_zero_first i p hW hd hgap hprivate)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem bill_ae_whole_row_le
    (S : SelectedHighLowStructure W m) (r : S.I)
    (hm : m ≤ 1) :
    ∀ᵐ x ∂μ, r.val x ≤ 1 - m := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  have hpair : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir → r.val p.2 ≤ 1 - m := by
    filter_upwards [S.ae_kernel_eq_fiber_row r.val r.property]
      with p hp hIr
    exact (hp hIr) ▸ shiftedKernel_le_one_sub hm p
  obtain ⟨x, hx, hsection⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair))
  exact hsection.mono (fun _ hy => hy hx)
private theorem bill_ae_saturated_neighbor_cap
    (S : SelectedHighLowStructure W m) (p q : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpq : S.IsSaturatedAtomPair p q) :
    ∀ᵐ z ∂μ.restrict (S.rootNeighborhood p),
      p.val z + q.val z + (if z ∈ S.rootNeighborhood q then 1 + m else 0) ≤
        1 - m := by
  have hm : m ≤ 1 := le_of_lt (lt_trans
    (hW.strict_gap_structure hd hgap).multiplier_neg (by norm_num))
  filter_upwards [ae_restrict_of_ae (hpq.ae_common_neighbor_score_le hW hd hgap),
    ae_restrict_of_ae (S.bill_ae_whole_row_le p hm),
    ae_restrict_of_ae (S.ae_whole_row_nonneg q hW),
    ae_restrict_of_ae (S.ae_rootNeighborhood_iff p),
    ae_restrict_of_ae (S.ae_rootNeighborhood_iff q),
    ae_restrict_mem (S.measurableSet_rootNeighborhood p)]
    with z hcommon hp hq hpiff hqiff hz
  by_cases hzq : z ∈ S.rootNeighborhood q
  · have hpz := hpiff.mp hz
    have hqz := hqiff.mp hzq
    simp only [hzq, ↓reduceIte]
    linarith [hcommon hpz hqz]
  · have hqzero : q.val z = 0 :=
      le_antisymm (le_of_not_gt (fun h => hzq (hqiff.mpr h))) hq
    simp only [hzq, ↓reduceIte, add_zero, hqzero]
    exact hp
theorem private_saturated_tangent_le
    (S : SelectedHighLowStructure W m) (i p q : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (hpq : S.IsSaturatedAtomPair p q)
    (hprivate : ∀ᵐ t ∂μ.prod μ, S.ρ t.1 = i.val →
      adjacencyKernel W t.1 t.2 =
        if S.ρ t.2 = i.val ∨ S.ρ t.2 = p.val then 0 else 1)
    (hk : 0 < μ (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p)) :
    let k := μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p)
    let η := 1 - m - S.headPairing i q
    let Δ := 1 - m - 2 * (2 * (c - m * d))
    let v := 4 * d - wholeRowDegree p.val - wholeRowDegree q.val
    Δ * k ≤ η * v := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let K := (I ∪ P)ᶜ \ S.rootNeighborhood p
  let A := μ.real I
  let k := μ.real K
  let a := S.normalizedHead i
  let b := S.normalizedHead p
  let h := S.normalizedHead q
  let e := Lp.const 2 μ (1 : ℝ)
  let g := adjacencyOperator W e
  let B := schurForm W m
  let ν := 2 * (c - m * d)
  let η := 1 - m - S.headPairing i q
  let Δ := 1 - m - 2 * ν
  let v := 4 * d - wholeRowDegree p.val - wholeRowDegree q.val
  let wI := A • (b - a)
  let s := b + h - (2 : ℝ) • e
  have hdeg := S.bill_private_wholeRowDegrees i p hip hW hd hgap hprivate
  have hA : 0 < A := ENNReal.toReal_pos
    (S.hfibers i.val i.property).2.1.ne' (measure_ne_top μ I)
  have hv : 0 < v := by
    dsimp [v]
    exact (S.sat_gap_and_degree p q hW hd hgap hell hpq).2
  have hs : s = S.saturatedDirection p q := rfl
  have hss : B s s = 2 * Δ := by
    change ⟪shiftedOperator W m s, s⟫ = _
    rw [hs]
    simpa only [Δ, ν] using hpq.shifted_energy hW
  have hba : B b a = 0 := S.bill_private_headPairing_zero i p hW hd hgap hprivate
  have hab : B a b = 0 := (schurForm_symm a b).trans hba
  have haa : B a a = 0 := S.schurForm_head_self i
  have hbb : B b b = 0 := S.schurForm_head_self p
  have hbh : B b h = 1 - m := S.bill_saturated_headPairing p q hpq
  have hah : B a h = S.headPairing i q := rfl
  have hbe : B b e = ν := (schurForm_symm b e).trans (S.schurForm_constant_head p hW)
  have hae : B a e = ν := (schurForm_symm a e).trans (S.schurForm_constant_head i hW)
  have hwIwI : B wI wI = 0 := by
    simp only [wI, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      smul_eq_mul]
    rw [hbb, hba, hab, haa]
    ring
  have hwIs : B wI s = A * η := by
    simp only [wI, s, map_smul, map_sub, map_add, LinearMap.smul_apply,
      LinearMap.sub_apply, smul_eq_mul]
    rw [hbb, hbh, hbe, hab, hah, hae]
    dsimp [η]
    ring
  have hgi : ⟪g, a⟫ = wholeRowDegree i.val := S.bill_adjacency_inner_normalizedHead i
  have hgp : ⟪g, b⟫ = wholeRowDegree p.val := S.bill_adjacency_inner_normalizedHead p
  have hgq : ⟪g, h⟫ = wholeRowDegree q.val := S.bill_adjacency_inner_normalizedHead q
  have hge : ⟪g, e⟫ = 2 * d := bill_adjacency_inner_one hW
  have hDI : ⟪g, a - b⟫ = k := by
    rw [inner_sub_right, hgi, hgp]
    rcases hdeg with ⟨hdi, hdp⟩
    dsimp [I, P, K, A, k] at hdi hdp ⊢
    linarith
  have hgs : ⟪g, s⟫ = -v := by
    simp only [s, inner_sub_right, inner_add_right, real_inner_smul_right]
    rw [hgp, hgq, hge]
    dsimp [v]
    ring
  have hgwI : ⟪g, wI⟫ = -(A * k) := by
    simp only [wI, real_inner_smul_right, inner_sub_right]
    rw [hgi, hgp]
    rw [inner_sub_right, hgi, hgp] at hDI
    calc
      A * (wholeRowDegree p.val - wholeRowDegree i.val) =
          -(A * (wholeRowDegree i.val - wholeRowDegree p.val)) := by ring
      _ = -(A * k) := by rw [hDI]
  have hea : ⟪e, a⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact KernelOperator.normalizedSetL2_integral _ _ (S.hfibers i.val i.property).2.1
  have heb : ⟪e, b⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact KernelOperator.normalizedSetL2_integral _ _ (S.hfibers p.val p.property).2.1
  have hes : ⟪e, s⟫ = 0 := by
    rw [hs, KernelOperator.inner_constant_one]
    exact S.saturatedDirection_integral p q
  have hewI : ⟪e, wI⟫ = 0 := by
    simp only [wI, real_inner_smul_right, inner_sub_right, heb, hea]
    ring
  have hkreal : 0 < k := ENNReal.toReal_pos hk.ne' (measure_ne_top μ K)
  let coef := A * k / v
  let tdir := wI - coef • s
  have hcoefpos : 0 < coef := div_pos (mul_pos hA hkreal) hv
  have hcoefv : coef * v = A * k := by
    dsimp [coef]
    field_simp [ne_of_gt hv]
  have htmean : (∫ x, tdir x ∂μ) = 0 := by
    rw [← KernelOperator.inner_constant_one]
    change ⟪e, tdir⟫ = 0
    simp only [tdir, inner_sub_right, real_inner_smul_right, hewI, hes, mul_zero, sub_zero]
  have htbound : tdir ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).sub_mem
      ((KernelOperator.boundedL2Submodule μ).smul_mem A
        ((KernelOperator.boundedL2Submodule μ).sub_mem
          (KernelOperator.normalizedSetL2_bounded _ _)
          (KernelOperator.normalizedSetL2_bounded _ _)))
      ((KernelOperator.boundedL2Submodule μ).smul_mem coef
        (S.saturatedDirection_bounded p q))
  have htdegree : ⟪g, tdir⟫ = 0 := by
    simp only [tdir, inner_sub_right, real_inner_smul_right, hgwI, hgs]
    linear_combination hcoefv
  have hQ : B tdir tdir ≤ 0 :=
    hW.bounded_tangent_nonpositive (hW.strict_gap_structure hd hgap).regular
      tdir htbound htmean htdegree
  have hswI : B s wI = A * η := (schurForm_symm s wI).trans hwIs
  have hQexp : B tdir tdir = 2 * coef * (coef * Δ - A * η) := by
    simp only [tdir, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [hwIwI, hwIs, hswI, hss]
    ring
  have hscalar : coef * Δ ≤ A * η := by
    rw [hQexp] at hQ
    nlinarith only [hQ, hcoefpos]
  have hresult : Δ * k ≤ η * v := by
    have hm : Δ * (A * k) ≤ A * (η * v) := by
      calc
        Δ * (A * k) = (coef * Δ) * v := by rw [← hcoefv]; ring
        _ ≤ (A * η) * v := mul_le_mul_of_nonneg_right hscalar hv.le
        _ = A * (η * v) := by ring
    have hm' : A * (Δ * k) ≤ A * (η * v) := by nlinarith only [hm]
    exact (mul_le_mul_iff_of_pos_left hA).mp hm'
  exact hresult
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem bill_generic_row_upper
    (P Np Nq : Set Ω) (hP : MeasurableSet P) (hNp : MeasurableSet Np)
    (hNq : MeasurableSet Nq) (hdis : Disjoint P Np)
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (α δ ν : ℝ)
    (hrowf : ∫ z, f z ∂μ = ν) (hrowg : ∫ z, g z ∂μ = ν)
    (hfsupport : ∀ᵐ z ∂μ, z ∉ Np → f z = 0)
    (hgP : ∀ᵐ z ∂μ.restrict P, g z = α)
    (hcap : ∀ᵐ z ∂μ.restrict Np,
      f z + g z + Nq.indicator (fun _ => δ) z ≤ α) :
    let H := (P ∪ Np)ᶜ
    α * μ.real H - (∫ z in H, g z ∂μ) ≤
      α - 2 * ν - δ * μ.real (Np ∩ Nq) := by
  let H := (P ∪ Np)ᶜ
  have hH : MeasurableSet H := (hP.union hNp).compl
  have hC : MeasurableSet (Np ∩ Nq) := hNp.inter hNq
  have hFoff : (∫ z in Npᶜ, f z ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae hfsupport, ae_restrict_mem hNp.compl]
      with z hz hnot
    exact hz hnot
  have hFN : (∫ z in Np, f z ∂μ) = ν := by
    have hpart := integral_add_compl hNp hf
    rw [hFoff, add_zero, hrowf] at hpart
    exact hpart
  have hGP : (∫ z in P, g z ∂μ) = α * μ.real P := by
    rw [integral_congr_ae hgP, setIntegral_const, smul_eq_mul]
    ring
  have hGH : (∫ z in H, g z ∂μ) = ν - α * μ.real P - (∫ z in Np, g z ∂μ) := by
    have hpart := integral_add_compl (hP.union hNp) hg
    have hunion : (∫ z in P ∪ Np, g z ∂μ) =
        (∫ z in P, g z ∂μ) + (∫ z in Np, g z ∂μ) :=
      setIntegral_union hdis hNp hg.integrableOn hg.integrableOn
    rw [hunion, hGP, hrowg] at hpart
    dsimp [H]
    linarith only [hpart]
  have hCint : (∫ z in Np, Nq.indicator (fun _ => δ) z ∂μ) =
      δ * μ.real (Np ∩ Nq) := by
    rw [setIntegral_indicator hNq, setIntegral_const, smul_eq_mul]
    ring
  have hJ : Integrable (Nq.indicator (fun _ => δ)) μ :=
    (integrable_const δ).indicator hNq
  have hbound := integral_mono_ae ((hf.add hg).add hJ).integrableOn
    (integrable_const α).integrableOn hcap
  rw [integral_add' (hf.add hg).integrableOn hJ.integrableOn,
    integral_add' hf.integrableOn hg.integrableOn,
    hCint, setIntegral_const, smul_eq_mul, hFN] at hbound
  dsimp only at *
  rw [hGH]
  have hmass : μ.real H = 1 - μ.real P - μ.real Np := by
    rw [measureReal_compl (hP.union hNp), probReal_univ,
      measureReal_union hdis hNp]
    ring
  rw [hmass]
  linarith only [hbound]
private theorem bill_saturated_row_upper
    (S : SelectedHighLowStructure W m) (p q : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpq : S.IsSaturatedAtomPair p q) :
    let P := {x | S.ρ x = p.val}
    let Np := S.rootNeighborhood p
    let Nq := S.rootNeighborhood q
    let H := (P ∪ Np)ᶜ
    (1 - m) * μ.real H - (∫ z in H, (q.val : Ω → ℝ) z ∂μ) ≤
      (1 - m) - 2 * (2 * (c - m * d)) -
        (1 + m) * μ.real (Np ∩ Nq) := by
  let P := {x | S.ρ x = p.val}
  let Np := S.rootNeighborhood p
  let Nq := S.rootNeighborhood q
  have hP := (S.hfibers p.val p.property).1
  have hNp := S.measurableSet_rootNeighborhood p
  have hNq := S.measurableSet_rootNeighborhood q
  have hf : Integrable (p.val : Ω → ℝ) μ := (Lp.memLp p.val).integrable (by norm_num)
  have hg : Integrable (q.val : Ω → ℝ) μ := (Lp.memLp q.val).integrable (by norm_num)
  have hfsupport : ∀ᵐ z ∂μ, z ∉ Np → (p.val : Ω → ℝ) z = 0 := by
    have hz := S.bill_ae_whole_row_zero_off_root p Npᶜ hW (ae_restrict_mem hNp.compl)
    exact (ae_restrict_iff' hNp.compl).mp hz
  have hgP : ∀ᵐ z ∂μ.restrict P, (q.val : Ω → ℝ) z = 1 - m :=
    hpq.symm.row_on_other
  have hcap := S.bill_ae_saturated_neighbor_cap p q hW hd hgap hpq
  exact bill_generic_row_upper P Np Nq hP hNp hNq
    (S.rootNeighborhood_disjoint p) _ _ hf hg _ _ _
    (S.row_integral_of_stationary p hW)
    (S.row_integral_of_stationary q hW) hfsupport hgP hcap
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem bill_generic_mass_partition
    (P Np Nq : Set Ω) (hP : MeasurableSet P) (hNp : MeasurableSet Np)
    (hNq : MeasurableSet Nq)
    (hPq : ∀ᵐ z ∂μ.restrict P, z ∈ Nq) :
    let H := (P ∪ Np)ᶜ
    μ.real (Np ∩ Nq) + 1 = μ.real Np + μ.real Nq + μ.real (H \ Nq) := by
  let H := (P ∪ Np)ᶜ
  have hPq' := (ae_restrict_iff' hP).mp hPq
  have heq : (H \ Nq) =ᵐ[μ] (Np ∪ Nq)ᶜ := by
    filter_upwards [hPq'] with z hz
    exact (by
      dsimp [H]
      simp only [mem_sdiff, mem_compl_iff, mem_union]
      tauto)
  have hmass : μ.real (H \ Nq) = 1 - μ.real (Np ∪ Nq) := by
    rw [measureReal_congr heq, measureReal_compl (hNp.union hNq), probReal_univ]
  have hunion := measureReal_union_add_inter (s := Np) hNq
    (measure_ne_top μ Np) (measure_ne_top μ Nq)
  dsimp only
  linarith only [hmass, hunion]
private theorem bill_saturated_upper_with_hole
    (S : SelectedHighLowStructure W m) (p q : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpq : S.IsSaturatedAtomPair p q) :
    let P := {x | S.ρ x = p.val}
    let Np := S.rootNeighborhood p
    let Nq := S.rootNeighborhood q
    let H := (P ∪ Np)ᶜ
    let u := μ.real (H \ Nq)
    let v := 4 * d - wholeRowDegree p.val - wholeRowDegree q.val
    let K0 := 2 * c - (1 - 2 * d)
    (1 - m) * μ.real H - (∫ z in H, (q.val : Ω → ℝ) z ∂μ) +
      2 * K0 + (1 + m) * u ≤ (1 + m) * v := by
  let P := {x | S.ρ x = p.val}
  let Np := S.rootNeighborhood p
  let Nq := S.rootNeighborhood q
  let H := (P ∪ Np)ᶜ
  let u := μ.real (H \ Nq)
  let v := 4 * d - wholeRowDegree p.val - wholeRowDegree q.val
  let K0 := 2 * c - (1 - 2 * d)
  have hmneg := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hP := (S.hfibers p.val p.property).1
  have hPq : ∀ᵐ z ∂μ.restrict P, z ∈ Nq := by
    filter_upwards [hpq.symm.row_on_other,
      ae_restrict_of_ae (S.ae_rootNeighborhood_iff q)] with z hrow hiff
    exact hiff.mpr (by rw [hrow]; linarith)
  have hmass := bill_generic_mass_partition P Np Nq hP
    (S.measurableSet_rootNeighborhood p) (S.measurableSet_rootNeighborhood q) hPq
  have hupper := S.bill_saturated_row_upper p q hW hd hgap hpq
  have hdegP := S.bill_wholeRowDegree_eq_rootNeighborhood p
  have hdegQ := S.bill_wholeRowDegree_eq_rootNeighborhood q
  dsimp only [P, Np, Nq, H, u, v, K0] at hmass hupper ⊢
  rw [hdegP, hdegQ]
  have hmassmul := congrArg (fun t : ℝ => (1 + m) * t) hmass
  nlinarith only [hupper, hmassmul]
private theorem bill_ae_any_root_triangle (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.rootNeighborhood r → p.2 ∈ S.rootNeighborhood r →
      PhysicalRepresentative.adjacency W m p.1 p.2 = true →
      S.rootChargeRow r p.1 + S.rootChargeRow r p.2 +
        PhysicalRepresentative.charge W m p.1 p.2 ≤ 1 := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hs := hW.strict_gap_structure hd hgap
  have htest := PhysicalRepresentative.full_feasible W hW.full m hs.strict_support
    hW.deterministic 3
  have hroot : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      (A p.1 p.2 = true ↔ p.2 ∈ S.rootNeighborhood r) ∧ Y p.1 p.2 = S.rootChargeRow r p.2 := by
    filter_upwards [S.ae_root_adjacency r hW hd hgap,
      S.ae_root_charge r hW hd hgap] with p ha hy hx
    exact ⟨ha hx, hy hx⟩
  have hsections := FiniteArity.ae_root_sections μ 2 _ htest
  obtain ⟨x, hx, hrow, hsection⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne'
    ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hroot)).and
      (ae_restrict_of_ae hsections))
  have hpairTest : ∀ᵐ p ∂μ.prod μ, FiniteArity.TupleClique A ![x, p.1, p.2] →
      FiniteArity.tupleCharge Y ![x, p.1, p.2] ≤ 1 := by
    have hmp := MeasurePreserving.symm (MeasurableEquiv.finTwoArrow (α := Ω))
      (measurePreserving_finTwoArrow μ)
    have hvec (p : Ω × Ω) :
        Fin.cons x ((MeasurableEquiv.finTwoArrow (α := Ω)).symm p) = ![x, p.1, p.2] := by
      ext i
      fin_cases i <;> rfl
    filter_upwards [hmp.quasiMeasurePreserving.ae hsection] with p hp
    simpa only [hvec] using hp
  filter_upwards [hpairTest, Measure.quasiMeasurePreserving_fst.ae hrow,
    Measure.quasiMeasurePreserving_snd.ae hrow] with p ht hy hz hp1 hp2 hpA
  have hxy := (hy hx).1.mpr hp1
  have hxz := (hz hx).1.mpr hp2
  have hyx : A p.1 x = true := by simpa [A, PhysicalRepresentative.adjacency_symm] using hxy
  have hzx : A p.2 x = true := by simpa [A, PhysicalRepresentative.adjacency_symm] using hxz
  have hzy : A p.2 p.1 = true := by simpa [A, PhysicalRepresentative.adjacency_symm] using hpA
  have hclique : FiniteArity.TupleClique A ![x, p.1, p.2] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at * <;>
      first | exact hxy | exact hxz | exact hyx | exact hpA | exact hzx | exact hzy
  have hbound := ht hclique
  rw [bill_tupleCharge_three Y x p.1 p.2 (PhysicalRepresentative.charge_symm W m),
    (hy hx).2, (hz hx).2] at hbound
  exact hbound
private theorem bill_ae_rootChargeRow_eq_shifted_row_plus
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ y ∂μ, S.rootChargeRow r y = r.val y + m * (if 0 < r.val y then 1 else 0) := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  have hIrpos : 0 < μ Ir := (S.hfibers r.val r.property).2.1
  have hrows : ∀ᵐ x ∂μ.restrict Ir,
      chargeKernel W x =ᵐ[μ]
        fun y => r.val y + m * (if 0 < r.val y then 1 else 0) :=
    (S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.2.2)
  have hs := hW.strict_gap_structure hd hgap
  have hpair : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir →
      PhysicalRepresentative.charge W m p.1 p.2 = S.rootChargeRow r p.2 ∧
      PhysicalRepresentative.charge W m p.1 p.2 = chargeKernel W p.1 p.2 := by
    filter_upwards [S.ae_root_charge r hW hd hgap,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hroot hp hIr
    exact ⟨hroot hIr, hp⟩
  have hsections := Measure.ae_ae_of_ae_prod hpair
  obtain ⟨x, hxIr, hxrows, hxsection⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hIrpos.ne'
      (hrows.and (ae_restrict_of_ae hsections))
  filter_upwards [hxrows, hxsection] with y hy hp
  exact (hp hxIr).1.symm.trans ((hp hxIr).2.trans hy)
private theorem bill_ae_IQK_triangle_bound
    (S : SelectedHighLowStructure W m) (i p q : S.I) (hiq : i ≠ q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpq : S.IsSaturatedAtomPair p q)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    ∀ᵐ z ∂μ.restrict
      ((({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
        S.rootNeighborhood p) ∩ S.rootNeighborhood q),
      (q.val : Ω → ℝ) z ≤ (1 - m - S.headPairing i q) - 2 * m - (i.val : Ω → ℝ) z := by
  let I := {x | S.ρ x = i.val}
  let Q := {x | S.ρ x = q.val}
  let K := ({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p
  let Z := K ∩ S.rootNeighborhood q
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hQ : MeasurableSet Q := (S.hfibers q.val q.property).1
  have hZ : MeasurableSet Z :=
    (((S.hfibers i.val i.property).1.union (S.hfibers p.val p.property).1).compl.diff
      (S.measurableSet_rootNeighborhood p)).inter (S.measurableSet_rootNeighborhood q)
  have hNiQ : ∀ᵐ y ∂μ.restrict Q, y ∈ S.rootNeighborhood i := by
    filter_upwards [ae_restrict_of_ae (S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate),
      ae_restrict_mem hQ] with y hy hqy
    apply hy.mpr
    exact ⟨(fun he => hiq (Subtype.ext (he.symm.trans hqy))),
      fun he => hpq.1 (Subtype.ext (he.symm.trans hqy))⟩
  have hiQ : (i.val : Ω → ℝ) =ᵐ[μ.restrict Q] (fun _ => S.headPairing i q) := by
    obtain ⟨a, _, hia, _, _⟩ := KernelOperator.exists_whole_row_cross_block
      (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ i.val q.val
      (S.hfibers i.val i.property).2.1 (S.hfibers q.val q.property).2.1
      (S.hfibers i.val i.property).2.2.2 (S.hfibers q.val q.property).2.2.2
      (shiftedKernel_measurable W m) (adjacencyKernel_measurable W) (chargeKernel_measurable W)
      ((shiftedMoment_symm W m).mono (fun _ hp => hp.symm)) hW.moment_mem
    have hhead : S.headPairing i q = a := by
      change ⟪shiftedOperator W m (S.normalizedHead i), S.normalizedHead q⟫ = a
      rw [S.operator_normalizedHead i, real_inner_comm]
      exact KernelOperator.normalizedSetL2_inner_of_constant Q hQ
        (S.hfibers q.val q.property).2.1 i.val a hia
    exact hia.mono (fun _ h => h.trans hhead.symm)
  have hYiQ : ∀ᵐ y ∂μ.restrict Q, S.rootChargeRow i y = S.headPairing i q + m := by
    filter_upwards [hNiQ, hiQ, ae_restrict_of_ae
      (S.bill_ae_rootChargeRow_eq_shifted_row_plus i hW hd hgap)] with y hn hM hY
    rw [hY, ite_eq_left hn.2, hM]
    ring
  have htest := S.bill_ae_any_root_triangle i hW hd hgap
  obtain ⟨y, hyQ, hytest, hyadj, hycharge, hyNi, hyvalue⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (S.hfibers q.val q.property).2.1.ne'
      ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod htest)).and
        ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod (S.ae_root_adjacency q hW hd hgap))).and
          ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod (S.ae_root_charge q hW hd hgap))).and
            (hNiQ.and hYiQ))))
  filter_upwards [ae_restrict_of_ae hytest, ae_restrict_of_ae hyadj,
    ae_restrict_of_ae hycharge,
    ae_restrict_of_ae (S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate),
    ae_restrict_of_ae (S.bill_ae_rootChargeRow_eq_shifted_row_plus i hW hd hgap),
    ae_restrict_of_ae (S.bill_ae_rootChargeRow_eq_shifted_row_plus q hW hd hgap),
    ae_restrict_mem hZ] with z ht ha hY hn hYi hYq hz
  have hzNi : z ∈ S.rootNeighborhood i := hn.mpr (by
    have hzV := hz.1.1
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or] at hzV
    exact hzV)
  have hadj := (ha hyQ).mpr hz.2
  have hbound := ht hyNi hzNi hadj
  rw [hyvalue, hY hyQ, hYi, hYq, ite_eq_left hzNi.2, ite_eq_left hz.2.2] at hbound
  linarith only [hbound]
private theorem bill_private_hole_partition
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    let I := {x | S.ρ x = i.val}
    let P := {x | S.ρ x = p.val}
    let K := (I ∪ P)ᶜ \ S.rootNeighborhood p
    let H := (P ∪ S.rootNeighborhood p)ᶜ
    H =ᵐ[μ] I ∪ K := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let Np := S.rootNeighborhood p
  let K := (I ∪ P)ᶜ \ Np
  let H := (P ∪ Np)ᶜ
  have hI := (S.hfibers i.val i.property).1
  have hIoff := S.bill_ae_private_second_root_off_first i p hW hd hgap hprivate
  have hIoff' := (ae_restrict_iff' hI).mp hIoff
  filter_upwards [hIoff'] with x hx
  exact (by
    simp only [mem_compl_iff, mem_union, mem_sdiff]
    have hnotboth : S.ρ x = i.val → S.ρ x ≠ p.val := by
      intro hi hp
      exact hip (Subtype.ext (hi.symm.trans hp))
    tauto)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem bill_q_row_on_I
    (S : SelectedHighLowStructure W m) (i q : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    (q.val : Ω → ℝ) =ᵐ[μ.restrict {x | S.ρ x = i.val}]
      (fun _ => S.headPairing i q) := by
  let I := {x | S.ρ x = i.val}
  let Q := {x | S.ρ x = q.val}
  have hQ : MeasurableSet Q := (S.hfibers q.val q.property).1
  obtain ⟨a, _, hia, hqa, _⟩ := KernelOperator.exists_whole_row_cross_block
    (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ i.val q.val
    (S.hfibers i.val i.property).2.1 (S.hfibers q.val q.property).2.1
    (S.hfibers i.val i.property).2.2.2 (S.hfibers q.val q.property).2.2.2
    (shiftedKernel_measurable W m) (adjacencyKernel_measurable W) (chargeKernel_measurable W)
    ((shiftedMoment_symm W m).mono (fun _ hp => hp.symm)) hW.moment_mem
  have hhead : S.headPairing i q = a := by
    change ⟪shiftedOperator W m (S.normalizedHead i), S.normalizedHead q⟫ = a
    rw [S.operator_normalizedHead i, real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant Q hQ
      (S.hfibers q.val q.property).2.1 i.val a hia
  exact hqa.mono (fun _ h => h.trans hhead.symm)
private theorem bill_ae_private_hole_lower
    (S : SelectedHighLowStructure W m) (i p q : S.I) (hiq : i ≠ q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpq : S.IsSaturatedAtomPair p q)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    let K := (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p)
    let Nq := S.rootNeighborhood q
    let η := 1 - m - S.headPairing i q
    let δ := 1 + m
    let correction := max (δ - η) 0
    ∀ᵐ z ∂μ.restrict K,
      (1 - m) - q.val z ≥ i.val z + δ - η -
        correction * (if z ∈ Nq then 0 else 1) := by
  let K := (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p)
  let Nq := S.rootNeighborhood q
  let η := 1 - m - S.headPairing i q
  let δ := 1 + m
  let correction := max (δ - η) 0
  have hK : MeasurableSet K :=
    ((S.hfibers i.val i.property).1.union (S.hfibers p.val p.property).1).compl.diff
      (S.measurableSet_rootNeighborhood p)
  have hNq := S.measurableSet_rootNeighborhood q
  have hZ : MeasurableSet (K ∩ Nq) := hK.inter hNq
  have htriangle := S.bill_ae_IQK_triangle_bound i p q hiq hW hd hgap hpq hprivate
  have htriangle' := (ae_restrict_iff' hZ).mp htriangle
  have hm : m ≤ 1 := le_of_lt (lt_trans
    (hW.strict_gap_structure hd hgap).multiplier_neg (by norm_num))
  have hcorrection : δ - η ≤ correction := le_max_left _ _
  filter_upwards [ae_restrict_of_ae htriangle',
    ae_restrict_of_ae (S.ae_rootNeighborhood_iff q),
    ae_restrict_of_ae (S.ae_whole_row_nonneg q hW),
    ae_restrict_of_ae (S.bill_ae_whole_row_le i hm),
    ae_restrict_mem hK] with z ht hiff hnonneg hi hKz
  change (1 - m) - q.val z ≥ i.val z + δ - η -
    correction * (if z ∈ Nq then 0 else 1)
  by_cases hz : z ∈ Nq
  · have hbound := ht ⟨hKz, hz⟩
    simp only [hz, ↓reduceIte, mul_zero, sub_zero]
    dsimp [η, δ] at hbound ⊢
    linarith only [hbound]
  · have hqzero : (q.val : Ω → ℝ) z = 0 :=
      le_antisymm (le_of_not_gt (fun h => hz (hiff.mpr h))) hnonneg
    simp only [hz, ↓reduceIte, mul_one]
    rw [hqzero]
    linarith only [hi, hcorrection]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem bill_generic_hole_lower
    (I K H Nq : Set Ω) (hK : MeasurableSet K)
    (hNq : MeasurableSet Nq) (hdis : Disjoint I K)
    (hH : H =ᵐ[μ] I ∪ K) (hKsub : K ⊆ H)
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (α δ η correction : ℝ) (hcorr : 0 ≤ correction)
    (hgI : ∀ᵐ z ∂μ.restrict I, g z = α - η)
    (hKlower : ∀ᵐ z ∂μ.restrict K,
      α - g z ≥ f z + δ - η -
        (Nqᶜ).indicator (fun _ => correction) z) :
    (∫ z in K, f z ∂μ) + δ * μ.real K +
      (μ.real I - μ.real K) * η -
        correction * μ.real (H \ Nq) ≤
      α * μ.real H - (∫ z in H, g z ∂μ) := by
  have hHmass : μ.real H = μ.real I + μ.real K := by
    rw [measureReal_congr hH, measureReal_union hdis hK]
  have hHintegral : (∫ z in H, g z ∂μ) =
      (∫ z in I, g z ∂μ) + (∫ z in K, g z ∂μ) := by
    rw [Measure.restrict_congr_set hH]
    exact setIntegral_union hdis hK hg.integrableOn hg.integrableOn
  have hIintegral : (∫ z in I, g z ∂μ) = (α - η) * μ.real I := by
    rw [integral_congr_ae hgI, setIntegral_const, smul_eq_mul]
    ring
  have hOffIntegral :
      (∫ z in K, (Nqᶜ).indicator (fun _ => correction) z ∂μ) =
        correction * μ.real (K \ Nq) := by
    rw [setIntegral_indicator hNq.compl, setIntegral_const, smul_eq_mul]
    simp only [sdiff_eq]
    ring
  have hJ : Integrable ((Nqᶜ).indicator (fun _ => correction)) μ :=
    (integrable_const correction).indicator hNq.compl
  have hbound := integral_mono_ae
    ((hf.add (integrable_const δ)).sub (integrable_const η) |>.sub hJ).integrableOn
    ((integrable_const α).sub hg).integrableOn hKlower
  rw [integral_sub' ((hf.add (integrable_const δ)).sub (integrable_const η)).integrableOn
      hJ.integrableOn,
    integral_sub' (hf.add (integrable_const δ)).integrableOn
      (integrable_const η).integrableOn,
    integral_add' hf.integrableOn (integrable_const δ).integrableOn,
    integral_sub' (integrable_const α).integrableOn hg.integrableOn,
    hOffIntegral, setIntegral_const, setIntegral_const, setIntegral_const] at hbound
  simp only [smul_eq_mul] at hbound
  have hsub : μ.real (K \ Nq) ≤ μ.real (H \ Nq) :=
    measureReal_mono (sdiff_subset_sdiff_left hKsub)
  rw [hHmass, hHintegral, hIintegral]
  nlinarith only [hbound, hsub, hcorr]
private theorem bill_saturated_lower_with_hole
    (S : SelectedHighLowStructure W m) (i p q : S.I) (hip : i ≠ p) (hiq : i ≠ q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpq : S.IsSaturatedAtomPair p q)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    let I := {x | S.ρ x = i.val}
    let P := {x | S.ρ x = p.val}
    let K := (I ∪ P)ᶜ \ S.rootNeighborhood p
    let H := (P ∪ S.rootNeighborhood p)ᶜ
    let Nq := S.rootNeighborhood q
    let A := μ.real I
    let k := μ.real K
    let η := 1 - m - S.headPairing i q
    let δ := 1 + m
    let correction := max (δ - η) 0
    let u := μ.real (H \ Nq)
    (∫ z in K, (i.val : Ω → ℝ) z ∂μ) + δ * k +
      (A - k) * η - correction * u ≤
      (1 - m) * μ.real H - (∫ z in H, (q.val : Ω → ℝ) z ∂μ) := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let K := (I ∪ P)ᶜ \ S.rootNeighborhood p
  let H := (P ∪ S.rootNeighborhood p)ᶜ
  let Nq := S.rootNeighborhood q
  let A := μ.real I
  let k := μ.real K
  let η := 1 - m - S.headPairing i q
  let δ := 1 + m
  let correction := max (δ - η) 0
  let u := μ.real (H \ Nq)
  have hK : MeasurableSet K :=
    ((S.hfibers i.val i.property).1.union (S.hfibers p.val p.property).1).compl.diff
      (S.measurableSet_rootNeighborhood p)
  have hdis : Disjoint I K := disjoint_left.mpr (fun _ hi hk => hk.1 (Or.inl hi))
  have hKsub : K ⊆ H := by
    intro x hx
    have hxIP := hx.1
    have hxP : x ∉ P := fun hp => hxIP (Or.inr hp)
    exact fun h => h.elim hxP hx.2
  have hH := S.bill_private_hole_partition i p hip hW hd hgap hprivate
  have hi : Integrable (i.val : Ω → ℝ) μ := (Lp.memLp i.val).integrable (by norm_num)
  have hq : Integrable (q.val : Ω → ℝ) μ := (Lp.memLp q.val).integrable (by norm_num)
  have hcorr : 0 ≤ correction := le_max_right _ _
  have hqI : ∀ᵐ z ∂μ.restrict I, q.val z = 1 - m - η :=
    (S.bill_q_row_on_I i q hW).mono (fun z hz => by
      calc
        q.val z = S.headPairing i q := hz
        _ = 1 - m - η := by dsimp [η]; ring)
  have hklower : ∀ᵐ z ∂μ.restrict K,
      (1 - m) - q.val z ≥ i.val z + δ - η -
        (Nqᶜ).indicator (fun _ => correction) z := by
    filter_upwards [S.bill_ae_private_hole_lower i p q hiq hW hd hgap hpq hprivate]
      with z hz
    have hz' := hz
    change (1 - m) - q.val z ≥ i.val z + δ - η -
      correction * (if z ∈ Nq then 0 else 1) at hz'
    by_cases hNz : z ∈ Nq
    · simpa only [indicator_of_notMem (show z ∉ Nqᶜ from fun h => h hNz),
        hNz, ↓reduceIte, mul_zero] using hz'
    · simpa only [indicator_of_mem (show z ∈ Nqᶜ from hNz),
        hNz, ↓reduceIte, mul_one] using hz'
  exact bill_generic_hole_lower I K H Nq hK (S.measurableSet_rootNeighborhood q)
    hdis hH hKsub _ _ hi hq (1 - m) δ η correction hcorr hqI hklower
theorem private_saturated_whole_hole_bill
    (S : SelectedHighLowStructure W m) (i p q : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (hpq : S.IsSaturatedAtomPair p q)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    let I := {x | S.ρ x = i.val}
    let P := {x | S.ρ x = p.val}
    let K := (I ∪ P)ᶜ \ S.rootNeighborhood p
    let H := (P ∪ S.rootNeighborhood p)ᶜ
    let Nq := S.rootNeighborhood q
    let A := μ.real I
    let k := μ.real K
    let η := 1 - m - S.headPairing i q
    let δ := 1 + m
    let u := μ.real (H \ Nq)
    let v := 4 * d - wholeRowDegree p.val - wholeRowDegree q.val
    let K0 := 2 * c - (1 - 2 * d)
    (∫ z in K, (i.val : Ω → ℝ) z ∂μ) + δ * k + (A - k) * η +
      min δ η * u + 2 * K0 ≤ δ * v := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let K := (I ∪ P)ᶜ \ S.rootNeighborhood p
  let H := (P ∪ S.rootNeighborhood p)ᶜ
  let Nq := S.rootNeighborhood q
  let A := μ.real I
  let k := μ.real K
  let η := 1 - m - S.headPairing i q
  let δ := 1 + m
  let u := μ.real (H \ Nq)
  let v := 4 * d - wholeRowDegree p.val - wholeRowDegree q.val
  let K0 := 2 * c - (1 - 2 * d)
  have hiq := S.private_high_ne_sat_head i p q hW hd hgap hell hpq hhigh
  have hlower := S.bill_saturated_lower_with_hole i p q hip hiq hW hd hgap hpq hprivate
  have hupper := S.bill_saturated_upper_with_hole p q hW hd hgap hpq
  have hmin : δ - max (δ - η) 0 = min δ η := by
    rcases le_total δ η with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      ring
  have hminmul := congrArg (fun x : ℝ => x * u) hmin
  dsimp only [I, P, K, H, Nq, A, k, η, δ, u, v, K0] at hlower hupper ⊢
  nlinarith only [hlower, hupper, hminmul]
private theorem bill_private_eta_pos
    (S : SelectedHighLowStructure W m) (i p q : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (hpq : S.IsSaturatedAtomPair p q)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    0 < 1 - m - S.headPairing i q := by
  let I := {x | S.ρ x = i.val}
  let Q := {x | S.ρ x = q.val}
  have hiq := S.private_high_ne_sat_head i p q hW hd hgap hell hpq hhigh
  have hQ := (S.hfibers q.val q.property).1
  have hnot : ¬S.IsSaturatedAtomPair i q := by
    intro hpair
    have hnull := hpair.high_head_null hW hd hgap hell
    have hhigh' := (ae_restrict_iff' (S.hfibers i.val i.property).1).mp hhigh
    have heq : μ (I ∩ S.H) = μ I := by
      apply measure_congr
      filter_upwards [hhigh'] with x hx
      exact ⟨fun h => h.1, fun h => ⟨h, hx h⟩⟩
    rw [heq] at hnull
    exact (S.hfibers i.val i.property).2.1.ne' hnull
  have hstrict := S.ae_rootChargeRow_lt_one_of_not_saturated i q hiq hW hd hgap hnot
  have hNiQ : ∀ᵐ y ∂μ.restrict Q, y ∈ S.rootNeighborhood i := by
    filter_upwards [ae_restrict_of_ae (S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate),
      ae_restrict_mem hQ] with y hy hqy
    apply hy.mpr
    exact ⟨(fun he => hiq (Subtype.ext (he.symm.trans hqy))),
      fun he => hpq.1 (Subtype.ext (he.symm.trans hqy))⟩
  have hrowQ : (i.val : Ω → ℝ) =ᵐ[μ.restrict Q]
      (fun _ => S.headPairing i q) := by
    have h := S.bill_q_row_on_I q i hW
    have hsym : S.headPairing q i = S.headPairing i q :=
      schurForm_symm (S.normalizedHead q) (S.normalizedHead i)
    exact h.mono (fun _ hz => hz.trans hsym)
  have hcharge : ∀ᵐ y ∂μ.restrict Q,
      S.rootChargeRow i y = S.headPairing i q + m := by
    filter_upwards [hNiQ, hrowQ, ae_restrict_of_ae
      (S.bill_ae_rootChargeRow_eq_shifted_row_plus i hW hd hgap)]
      with y hN hrow hY
    rw [hY, ite_eq_left hN.2, hrow]
    ring
  obtain ⟨y, _, hlt, heq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers q.val q.property).2.1.ne' (hstrict.and hcharge)
  rw [heq] at hlt
  linarith
private theorem bill_stationary_row_le_degree
    (S : SelectedHighLowStructure W m) (p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    2 * (c - m * d) ≤ (1 - m) * wholeRowDegree p.val := by
  let Np := S.rootNeighborhood p
  have hNp := S.measurableSet_rootNeighborhood p
  have hf : Integrable (p.val : Ω → ℝ) μ := (Lp.memLp p.val).integrable (by norm_num)
  have hoff := S.bill_ae_whole_row_zero_off_root p Npᶜ hW (ae_restrict_mem hNp.compl)
  have hoffint : (∫ z in Npᶜ, (p.val : Ω → ℝ) z ∂μ) = 0 :=
    integral_eq_zero_of_ae hoff
  have hN : (∫ z in Np, (p.val : Ω → ℝ) z ∂μ) = 2 * (c - m * d) := by
    have hpart := integral_add_compl hNp hf
    rw [hoffint, add_zero, S.row_integral_of_stationary p hW] at hpart
    exact hpart
  have hm : m ≤ 1 := le_of_lt (lt_trans
    (hW.strict_gap_structure hd hgap).multiplier_neg (by norm_num))
  have hbound : (∫ z in Np, (p.val : Ω → ℝ) z ∂μ) ≤
      (∫ z in Np, (1 - m : ℝ) ∂μ) :=
    integral_mono_ae hf.integrableOn (integrable_const (1 - m)).integrableOn
      (ae_restrict_of_ae (S.bill_ae_whole_row_le p hm))
  rw [hN, setIntegral_const, smul_eq_mul] at hbound
  rw [S.bill_wholeRowDegree_eq_rootNeighborhood p]
  nlinarith only [hbound]
theorem private_saturated_bill_geometry
    (S : SelectedHighLowStructure W m) (i p q : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (hpq : S.IsSaturatedAtomPair p q)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    let I := {x | S.ρ x = i.val}
    let P := {x | S.ρ x = p.val}
    let K := (I ∪ P)ᶜ \ S.rootNeighborhood p
    let A := μ.real I
    let b := μ.real P
    let k := μ.real K
    let η := 1 - m - S.headPairing i q
    let Δ := 1 - m - 2 * (2 * (c - m * d))
    let v := 4 * d - wholeRowDegree p.val - wholeRowDegree q.val
    0 < η ∧ 0 < Δ ∧ 0 < v ∧
      2 * A + b ≤ wholeRowDegree q.val ∧
      wholeRowDegree p.val = 1 - A - b - k ∧
      2 * (c - m * d) ≤ (1 - m) * wholeRowDegree p.val := by
  have hgapdeg := S.sat_gap_and_degree p q hW hd hgap hell hpq
  have hhinge := S.private_saturated_other_degree_le i p q hip hW hd hgap
    hell hpq hhigh hprivate
  have hdegrees := S.bill_private_wholeRowDegrees i p hip hW hd hgap hprivate
  exact ⟨S.bill_private_eta_pos i p q hW hd hgap hell hpq hhigh hprivate,
    hgapdeg.1, hgapdeg.2, hhinge, hdegrees.2,
    S.bill_stationary_row_le_degree p hW hd hgap⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUpperE2PrivateExclusion
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.UpperE2PrivateScalar
private theorem reduced_saturated_bill {A k E δ η Δ u v V0 K0 : ℝ}
    (hAk : k ≤ A) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hu : 0 ≤ u)
    (hw : 0 < V0 + k) (hvw : v ≤ V0 + k)
    (hE : k < E)
    (hbill : E + δ * k + (A - k) * η + min δ η * u + 2 * K0 ≤ δ * v)
    (htangent : Δ * k ≤ η * v) :
    k + 2 * K0 + ((A - k) * k / (V0 + k)) * Δ < δ * V0 := by
  have hmin : 0 ≤ min δ η * u := mul_nonneg (le_min hδ hη) hu
  have hηv := mul_le_mul_of_nonneg_left hvw hη
  have hηw : Δ * k / (V0 + k) ≤ η :=
    (div_le_iff₀ hw).mpr (htangent.trans hηv)
  have hmul := mul_le_mul_of_nonneg_left hηw (sub_nonneg.mpr hAk)
  have hδv := mul_le_mul_of_nonneg_left hvw hδ
  have heq : (A - k) * (Δ * k / (V0 + k)) =
      ((A - k) * k / (V0 + k)) * Δ := by ring
  rw [heq] at hmul
  nlinarith only [hE, hbill, hmin, hmul, hδv]
private theorem private_hole_lt_first_mass
    (A b k m ν gP : ℝ)
    (hA : 1 / 3 < A) (hb : 0 ≤ b)
    (hell : 1 / 2 < -m) (hν : 0 < ν + m)
    (hbound : ν ≤ (1 - m) * gP)
    (hgP : gP = 1 - A - b - k) :
    1 / 3 < gP ∧ k < A := by
  have hm : m < -(1 / 2 : ℝ) := by linarith
  have hν' : -m < ν := by linarith
  have hden : 0 < 1 - m := by linarith
  have hgPpos : 0 < gP := by nlinarith
  have hthird : 1 / 3 < gP := by
    nlinarith [mul_nonneg (show 0 ≤ -m - (1 / 2 : ℝ) by linarith)
      (show 0 ≤ gP by linarith)]
  constructor
  · exact hthird
  · linarith
end Erdos1017.UpperE2PrivateScalar
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
private theorem private_common_peak_gt_third_high
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    1 / 3 < μ.real {x | S.ρ x = i.val} ∧
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H) := by
  obtain ⟨hΔ, j, hA, hside, hj, _, _, _⟩ :=
    S.exists_original_upper_e2_peak_gt_third hW hq hdq hvalue hderiv hgap hglobal
  have heq : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  subst j
  have hmass : S.originalAtomMass i = μ.real {x | S.ρ x = i.val} := by
    rfl
  rw [hmass] at hA
  refine ⟨hA, ?_⟩
  rcases hside with hH | hN
  · exact hH
  · have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
      have hmass := UpperE2Parameter.missingMass_mem hq
      rw [hdq]
      constructor <;> linarith [hmass.1, hmass.2]
    let I := {x | S.ρ x = i.val}
    let P := {x | S.ρ x = p.val}
    have hI : MeasurableSet I := (S.hfibers i.val i.property).1
    have hP : MeasurableSet P := (S.hfibers p.val p.property).1
    have hprob : 0 < (μ.restrict I).prod (μ.restrict P) Set.univ := by
      rw [← Set.univ_prod_univ, Measure.prod_prod]
      have hi : 0 < μ I := (S.hfibers i.val i.property).2.1
      have hp : 0 < μ P := (S.hfibers p.val p.property).2.1
      simpa only [Measure.restrict_apply_univ, show (⊥ : ENNReal) = 0 from rfl] using
        (mul_ne_zero hi.ne' hp.ne').bot_lt
    have hneutral := S.neutral_atom_adjacency i hW hd hgap hN
    have hboth : ∀ᵐ z ∂(μ.restrict I).prod (μ.restrict P), False := by
      filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
          hprivate,
        ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
          hneutral,
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hP)] with z hp hn hi hj
      have hzero := hp hi
      have hone := hn hi
      have hpi : S.ρ z.2 = p.val := hj
      have hneq : S.ρ z.2 ≠ i.val := by
        intro he
        exact hip (Subtype.ext (he.symm.trans hpi))
      simp only [hpi, or_true, ite_true] at hzero
      simp only [hneq, ite_false] at hone
      exact zero_ne_one (hzero.symm.trans hone)
    have hzero : (μ.restrict I).prod (μ.restrict P) Set.univ = 0 := by
      simpa only [ae_iff, not_false_eq_true, ofPred_true] using hboth
    exact False.elim ((ne_of_gt hprob) hzero)
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
private theorem upper_e2_private_large_high_false
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = i.val}) : False := by
  have hh := UpperE2Parameter.missingMass_mem hq
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    constructor <;> linarith [hh.1, hh.2]
  have hs := hW.strict_gap_structure hd hgap
  have hderivW : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) (density W) := by
    rw [hW.density_eq]
    exact hderiv
  have hm : m = -LowerE2Scalar.multiplier q :=
    full_stationary_multiplier_eq_benchmark_deriv W hW.full hglobal hderivW
      m _ hW.stationary hs.nonconstant_degree
  have hellq := UpperE2Parameter.multiplier_mem hq
  have hell : -m ∈ Ioo (1 / 2 : ℝ) 1 := by
    constructor <;> linarith [hm, hellq.1, hellq.2]
  let I := {x | S.ρ x = i.val}
  let Pset := {x | S.ρ x = p.val}
  let K := (I ∪ Pset)ᶜ \ S.rootNeighborhood p
  let A := μ.real I
  let b := μ.real Pset
  let k := μ.real K
  let h := LowerE2Scalar.missingMass q
  let ell := LowerE2Scalar.multiplier q
  let ν := 2 * (c - m * d)
  let γ := ν + m
  let E := ∫ x in K, (i.val : Ω → ℝ) x ∂μ
  have hmissing : 1 - 2 * d = h := by dsimp [h]; linarith [hdq]
  have hγeq : γ = 2 * c - ell * h := by
    dsimp [γ, ν, ell, h]
    rw [hm, hdq]
    ring
  have hc : Benchmark.twoHeadValue ((q + 2) / 3) < c := by
    rw [← hvalue]
    exact hgap
  have hνeq : γ + ell = ν := by dsimp [γ, ell]; linarith only [hm]
  have hb : 0 ≤ b := measureReal_nonneg
  have hbpos : 0 < b := ENNReal.toReal_pos (S.hfibers p.val p.property).2.1.ne'
    (measure_ne_top μ Pset)
  have hk : 0 < μ K := S.private_hole_measure_pos i p hip hW hd hgap hprivate
  have hkreal : 0 < k := ENNReal.toReal_pos hk.ne' (measure_ne_top μ K)
  have hmargin := S.upper_e2_private_triangle_margin i p hip hW hq hdq hvalue hderiv
    hgap hglobal hprivate hA
  obtain ⟨P⟩ := S.exists_private_physical_primal i p hip hW hd hgap hprivate
  have hE : k < E := P.private_hole_exposure_gt_mass hW hd hgap hpeak hhigh
    hprivate hA hell hmargin.1
  have hcov0 := S.private_covariance_of_private_hole i p hip hW hd hgap hhigh
    hprivate hmargin.2 hk hE
  have hcov : (A + b + k - h) ^ 2 < 2 * (γ + ell) * k * (A + k) := by
    change (A + b + k - (1 - 2 * d)) ^ 2 < 2 * ν * k * (A + k) at hcov0
    rw [hmissing] at hcov0
    simpa only [hνeq] using hcov0
  have hinventory := S.private_body_missing_inventory i p hip hW hd hgap hprivate
  let J := IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m) (I ∪ Pset)
  have hinv : 1 - 2 * d = (A + b) ^ 2 +
      (∫ z : Ω × Ω, (J z.1 z.2) ^ 2 ∂μ.prod μ) + 2 * b * k := hinventory
  have hbody : (A + b) ^ 2 ≤ h := by
    have he : 0 ≤ ∫ z : Ω × Ω, (J z.1 z.2) ^ 2 ∂μ.prod μ :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hbk := mul_nonneg hb hkreal.le
    nlinarith only [hinv, he, hbk, hmissing]
  by_cases hsat : ∃ u : S.I, S.IsSaturatedAtomPair p u
  · obtain ⟨u, hpu⟩ := hsat
    let η := 1 - m - S.headPairing i u
    let Δ := 1 - m - 2 * ν
    let v := 4 * d - wholeRowDegree p.val - wholeRowDegree u.val
    let U := (Pset ∪ S.rootNeighborhood p)ᶜ \ S.rootNeighborhood u
    have hgeom : 0 < η ∧ 0 < Δ ∧ 0 < v ∧
        2 * A + b ≤ wholeRowDegree u.val ∧
        wholeRowDegree p.val = 1 - A - b - k ∧
        ν ≤ (1 - m) * wholeRowDegree p.val :=
      S.private_saturated_bill_geometry i p u hip hW hd hgap hell.2 hpu hhigh hprivate
    obtain ⟨hη, hΔ, hv, hgU, hgP, hrow⟩ := hgeom
    have hAk : k < A := (UpperE2PrivateScalar.private_hole_lt_first_mass
      A b k m ν (wholeRowDegree p.val) hA hb hell.1 hs.gamma_pos hrow hgP).2
    have hvbound : v ≤ 1 - 2 * h - A + k ∧ 0 < 1 - 2 * h - A + k := by
      have hupper : v ≤ 1 - 2 * h - A + k := by
        dsimp [v]
        linarith only [hmissing, hgP, hgU]
      exact ⟨hupper, hv.trans_le hupper⟩
    have hbill : E + (1 + m) * k + (A - k) * η +
        min (1 + m) η * μ.real U + 2 * (2 * c - h) ≤ (1 + m) * v := by
      have hb0 := S.private_saturated_whole_hole_bill i p u hip hW hd hgap
        hell.2 hpu hhigh hprivate
      change E + (1 + m) * k + (A - k) * η + min (1 + m) η * μ.real U +
        2 * (2 * c - (1 - 2 * d)) ≤ (1 + m) * v at hb0
      rw [hmissing] at hb0
      exact hb0
    have htangent : Δ * k ≤ η * v :=
      S.private_saturated_tangent_le i p u hip hW hd hgap hell.2 hpu hprivate hk
    have hδ : 0 < 1 + m := by linarith [hell.2]
    have hred : k + 2 * (2 * c - h) +
        ((A - k) * k / (1 - 2 * h - A + k)) * Δ <
      (1 + m) * (1 - 2 * h - A) :=
      UpperE2PrivateScalar.reduced_saturated_bill hAk.le hδ.le hη.le measureReal_nonneg
        hvbound.2 hvbound.1 hE hbill htangent
    have hΔeq : 1 - ell - 2 * γ = Δ := by
      dsimp [ell, γ, Δ]
      linarith only [hm]
    have hδeq : 1 - ell = 1 + m := by dsimp [ell]; linarith only [hm]
    have hred' : k + 2 * (2 * c - h) +
        ((A - k) * k / (1 - 2 * h - A + k)) * (1 - ell - 2 * γ) <
      (1 - ell) * (1 - 2 * h - A) := by
      rw [hΔeq, hδeq]
      exact hred
    have hΔ' : 0 < 1 - ell - 2 * γ := by rw [hΔeq]; exact hΔ
    exact UpperE2PrivateScalar.saturated_false hq hA hbpos hkreal hAk hγeq hc
      hΔ' hvbound.2 hred' hcov
  · have hunsat : ∀ u : S.I, p ≠ u → ¬S.IsSaturatedAtomPair p u := by
      intro u _ hpu
      exact hsat ⟨u, hpu⟩
    have hdemand := P.objective_le_half_private_quota hW hd hgap hpeak hhigh hprivate
      hA hell hmargin.1 hunsat
    change 2 * c ≤ (A + b) * (1 - A - b) - b * k at hdemand
    by_cases hbg : b ≤ γ
    · have htrace : 2 * (A + b) ^ 2 + (A + γ - b) ^ 2 + 4 * b * k ≤ 2 * h := by
        have ht := S.private_body_strong_trace i p hip hW hd hgap hprivate hbg
        change 2 * (A + b) ^ 2 + (A + γ - b) ^ 2 + 4 * b * k ≤ 2 * (1 - 2 * d) at ht
        rw [hmissing] at ht
        exact ht
      exact UpperE2PrivateScalar.unsaturated_small_b_false hq hA hb hkreal.le hγeq hc
        hbody hbg htrace hdemand
    · exact UpperE2PrivateScalar.unsaturated_large_b_false hq hA (lt_of_not_ge hbg)
        hkreal hγeq hc hbody hdemand hcov
theorem no_upper_e2_private_common_peak
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) : False := by
  have hlarge := S.private_common_peak_gt_third_high i p hip hW hq hdq hvalue hderiv
    hgap hglobal hpeak hprivate
  exact S.upper_e2_private_large_high_false i p hip hW hq hdq hvalue hderiv hgap hglobal
    hpeak hlarge.2 hprivate hlarge.1
theorem exists_original_upper_e2_peak_no_private_hole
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
      1 / 3 < S.originalAtomMass i ∧ S.IsCommonForwardPeak d c i ∧
      ((∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H) ∨
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.N)) ∧
      (∀ j : S.I, j ≠ i → S.originalAtomMass j < S.originalAtomMass i) ∧
      (2 * (c - m * d) + m + (-m) * (∑' j, (S.originalAtomMass j) ^ 2) ≤
        2 * (S.originalAtomMass i) ^ 2) ∧
      ((∑' j : {j : S.I // j ≠ i}, (S.originalAtomMass j.val) ^ 2) <
        (S.originalAtomMass i) ^ 2) ∧
      ∀ p : S.I, i ≠ p → ¬(∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
        adjacencyKernel W z.1 z.2 =
          if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) := by
  obtain ⟨hΔ, i, hA, hside, hpeak, hlargest, hreserve, hmajority⟩ :=
    S.exists_original_upper_e2_peak_gt_third hW hq hdq hvalue hderiv hgap hglobal
  refine ⟨hΔ, i, hA, hpeak, hside, hlargest, hreserve, hmajority, ?_⟩
  intro p hip hprivate
  exact S.no_upper_e2_private_common_peak i p hip hW hq hdq hvalue hderiv hgap hglobal
    hpeak hprivate
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUpperE2OneCenterGeometry
section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ} {S : SelectedHighLowStructure W m}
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
    (hgap : benchmark d < c) (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (r : S.I) (hr : R.plateau = {r}) : 1 / 3 < R.height := by
  have hc : 1 / 9 < c :=
    (show (1 / 9 : ℝ) < benchmark d by
      rw [hvalue]
      have h := UpperE2Parameter.twoHeadValue_gt hq
      linarith).trans hgap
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
    (hgap : benchmark d < c) (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) (r : S.I) :
    1 / 3 < μ.real (S.rootNeighborhood r) := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  obtain ⟨hm, _, hgamma⟩ :=
    hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  have hell := UpperE2Parameter.multiplier_mem hq
  have hfloor := LowerE2Scalar.contact_gapFloor_pos (q := q) (by linarith [hq.1])
  have hrow := singleton_stationary_row_le_neighborhood (S := S) hW hd hgap r
  have hn : 0 ≤ μ.real (S.rootNeighborhood r) := measureReal_nonneg
  by_contra h
  have hnle : μ.real (S.rootNeighborhood r) ≤ 1 / 3 := le_of_not_gt h
  have hprod := mul_nonneg (show 0 ≤ 1 - m by linarith [hm, hell.1])
    (show 0 ≤ 1 / 3 - μ.real (S.rootNeighborhood r) by linarith)
  nlinarith [hm, hell.1, hfloor, hgamma]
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
    (hgap : benchmark d < c) (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) (r : S.I) (hr : R.plateau = {r}) :
    μ.real ((({x | S.ρ x = r.val} ∪ S.reverseCompulsorySource {r}) ∪
      S.rootNeighborhood r)ᶜ) < 1 / 3 := by
  have hm := R.singleton_mass_partition r hr
  have ht := R.singleton_height_gt_third hW hd hgap hq hvalue r hr
  have hn := singleton_neighborhood_mass_gt_third (S := S) hW hd hgap hq hdq hvalue
    hderiv hglobal r
  rw [measureReal_compl ((S.hfibers r.val r.property).1.union
    (R.singleton_measurableSet_source r hr) |>.union (S.measurableSet_rootNeighborhood r)),
    probReal_univ, hm]
  linarith
private theorem singleton_peak_source_or_neighborhood
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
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
    have hsmall := R.singleton_outside_mass_lt_third hW hd hgap hq hdq hvalue hderiv hglobal
      r hr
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
private theorem singleton_peak_geometry
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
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
  obtain ⟨hΔ, i, hA, _, hi, _, _, _⟩ :=
    S.exists_original_upper_e2_peak_gt_third hW hq hdq hvalue hderiv hgap hglobal
  have heq : i = k := (hi S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  subst i
  change 1 / 3 < μ.real {x | S.ρ x = k.val} at hA
  have hkr := R.singleton_peak_ne_head hW p hp hsource k hpeak
  have hloc := R.singleton_peak_source_or_neighborhood hW hd hgap hq hdq hvalue hderiv
    hglobal p k hp hkr hA
  refine ⟨p, hp, hkr, ?_⟩
  rcases hloc with hsrc | hjoin
  · exact Or.inl (R.singleton_source_fiber_private_row k p hW hd hgap hp hsrc)
  · right
    have hpair : S.IsSaturatedAtomPair k p := by
      by_contra hnot
      have hmass := singleton_joined_unsaturated_mass (S := S) hW hd hgap k p hkr hjoin hnot
      have ht := R.singleton_height_gt_third hW hd hgap hq hvalue p hp
      have hpartition := R.singleton_height_add_neighborhood_le_one p hp
      linarith
    obtain ⟨hΔ', j, _, hside, hj, _, _, _⟩ :=
      S.exists_original_atomic_square_reserve hW hd hgap
    have heq' : j = k := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
      (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ'
    subst j
    have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hell := (hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal).2.1.2
    have hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.N := by
      rcases hside with hH | hN
      · have hz := hpair.high_head_null hW hd hgap hell
        have hraw := (ae_restrict_iff' (S.hfibers k.val k.property).1).mp hH
        have heq : μ ({x | S.ρ x = k.val} ∩ S.H) = μ {x | S.ρ x = k.val} := by
          apply measure_congr
          filter_upwards [hraw] with x hx
          exact ⟨fun h => h.1, fun h => ⟨h, hx h⟩⟩
        rw [heq] at hz
        exact False.elim ((S.hfibers k.val k.property).2.1.ne' hz)
      · exact hN
    exact ⟨hpair, S.neutral_atom_adjacency k hW hd hgap hN⟩
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem exists_upper_e2_one_center_universal_sat_peak
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hcard : R.plateau.card = 1)
    (hsource : 0 < μ (S.reverseCompulsorySource R.plateau)) :
    ∃ k p : S.I, R.plateau = {p} ∧ k ≠ p ∧
      S.IsCommonForwardPeak d c k ∧ 1 / 3 < S.originalAtomMass k ∧
      S.IsSaturatedAtomPair k p ∧
      (∀ᵐ z ∂μ.prod μ, S.ρ z.1 = k.val →
        adjacencyKernel W z.1 z.2 = if S.ρ z.2 = k.val then 0 else 1) ∧
      S.originalAtomMass k < R.height := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    have hm := UpperE2Parameter.missingMass_mem hq
    constructor <;> linarith [hm.1, hm.2]
  obtain ⟨_, k, hA, _, hpeak, _, _, _⟩ :=
    S.exists_original_upper_e2_peak_gt_third hW hq hdq hvalue hderiv hgap hglobal
  obtain ⟨p, hp, hkp, hcase⟩ :=
    R.singleton_peak_geometry hW hd hgap hq hdq hvalue hderiv hglobal hcard hsource k hpeak
  have huniv : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = k.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = k.val then 0 else 1 := by
    rcases hcase with hprivate | ⟨_, huniv⟩
    · exact False.elim (S.no_upper_e2_private_common_peak k p hkp hW hq hdq hvalue
        hderiv hgap hglobal hpeak hprivate)
    · exact huniv
  have hpair : S.IsSaturatedAtomPair k p := by
    rcases hcase with hprivate | ⟨hpair, _⟩
    · exact False.elim (S.no_upper_e2_private_common_peak k p hkp hW hq hdq hvalue
        hderiv hgap hglobal hpeak hprivate)
    · exact hpair
  have hneutral := S.universal_atom_neutral k hW hd hgap huniv
  have hmarg := R.reverse_marginals_zero_on_neutral k hneutral
  have he := MissingFlow.endpoint_real_set_eq_original R.flow R.isFullReverseFlow.integrable
    R.isFullReverseFlow.nonnegative R.isFullReverseFlow.supply_le_one
    {x | S.ρ x = k.val} (S.hfibers k.val k.property).1
    (hmarg.mono (fun _ h hx => (h hx).1))
    (hmarg.mono (fun _ h hx => (h hx).2))
  have hmass : S.reverseClassMass R.flow k = S.originalAtomMass k := by
    rw [reverseClassMass, S.collapsedPartLabel_fiber k, he]
    rfl
  have hne : S.reverseClassMass R.flow k ≠ R.height := by
    intro h
    have hk := (R.classMass_eq_iff hW k).mp h
    rw [hp] at hk
    exact hkp (Finset.mem_singleton.mp hk)
  have hlt : S.originalAtomMass k < R.height := by
    rw [← hmass]
    exact lt_of_le_of_ne (R.classMass_le hW k) hne
  exact ⟨k, p, hp, hkp, hpeak, hA, hpair, huniv, hlt⟩
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedUpperE2UniversalNegative
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem ReverseRecovery.universal_atom_mass_lt_singleton_height
    (R : S.ReverseRecovery) (r p : S.I) (hrp : r ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hr : R.plateau = {p})
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    S.originalAtomMass r < R.height := by
  have hmarg := R.reverse_marginals_zero_on_neutral r hN
  have he := MissingFlow.endpoint_real_set_eq_original R.flow R.isFullReverseFlow.integrable
    R.isFullReverseFlow.nonnegative R.isFullReverseFlow.supply_le_one
    {x | S.ρ x = r.val} (S.hfibers r.val r.property).1
    (hmarg.mono (fun _ h hx => (h hx).1)) (hmarg.mono (fun _ h hx => (h hx).2))
  have hmass : S.reverseClassMass R.flow r = S.originalAtomMass r := by
    rw [reverseClassMass, S.collapsedPartLabel_fiber r, he]
    rfl
  have hne : S.reverseClassMass R.flow r ≠ R.height := by
    intro h
    have hrmem := (R.classMass_eq_iff hW r).mp h
    rw [hr] at hrmem
    exact hrp (Finset.mem_singleton.mp hrmem)
  rw [← hmass]
  exact lt_of_le_of_ne (R.classMass_le hW r) hne
theorem ReverseRecovery.universal_partner_source_mass_margin
    (R : S.ReverseRecovery) (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hr : R.plateau = {p})
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    0 ≤ μ.real (S.universalPartnerHoleRegion r p) - μ.real (S.reverseCompulsorySource {p}) ∧
      μ.real (S.universalPartnerCommonRegion r p) +
          (μ.real (S.universalPartnerHoleRegion r p) - μ.real (S.reverseCompulsorySource {p})) <
        1 - 2 * S.originalAtomMass r := by
  have hheight := R.universal_atom_mass_lt_singleton_height r p hpair.1 hW hr hN
  have hsource := R.singleton_height_eq_mass_add_source p hr
  change R.height = S.originalAtomMass p + μ.real (S.reverseCompulsorySource {p}) at hsource
  have hpartition := S.universalPartner_regions_mass r p hpair.1
  have hmono := ENNReal.toReal_mono
    (measure_ne_top μ (S.universalPartnerHoleRegion r p))
    (measure_mono_ae (S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell))
  exact ⟨sub_nonneg.mpr hmono, by linarith⟩
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem universal_partner_common_row_integral
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    (∫ x in S.universalPartnerCommonRegion r p, p.val x ∂μ) =
      2 * (c - m * d) - (1 - m) * S.originalAtomMass r := by
  let I := {x | S.ρ x = r.val}
  let J := {x | S.ρ x = p.val}
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hJ : MeasurableSet J := (S.hfibers p.val p.property).1
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hU : MeasurableSet U := S.measurableSet_universalPartnerCommonRegion r p
  have hIJ : Disjoint I J := disjoint_left.mpr
    (fun _ hx hy => hpair.1 (Subtype.ext (hx.symm.trans hy)))
  have hIJH : Disjoint (I ∪ J) H := disjoint_left.mpr (fun _ hx hy => hy (Or.inl hx))
  have hIJHU : Disjoint (I ∪ J ∪ H) U := disjoint_left.mpr (fun _ hx hy => hy hx)
  have hwhole : I ∪ J ∪ H ∪ U = univ := S.universalPartner_regions_partition r p
  have hp : Integrable (p.val : Ω → ℝ) μ := (Lp.memLp p.val).integrable (by norm_num)
  have hpart : (∫ x, p.val x ∂μ) = (∫ x in I, p.val x ∂μ) +
      (∫ x in J, p.val x ∂μ) + (∫ x in H, p.val x ∂μ) +
      ∫ x in U, p.val x ∂μ := by
    rw [← setIntegral_univ (f := (p.val : Ω → ℝ)), ← hwhole,
      setIntegral_union hIJHU hU hp.integrableOn hp.integrableOn,
      setIntegral_union hIJH hH hp.integrableOn hp.integrableOn,
      setIntegral_union hIJ hJ hp.integrableOn hp.integrableOn]
  have hhead : (∫ x in I, p.val x ∂μ) = (1 - m) * S.originalAtomMass r := by
    rw [integral_congr_ae hpair.symm.row_on_other, setIntegral_const, smul_eq_mul]
    change S.originalAtomMass r * (1 - m) = _
    ring
  have hself : (∫ x in J, p.val x ∂μ) = 0 := by
    rw [integral_congr_ae (S.root_row_zero_on_fiber p)]
    simp
  have hhole : (∫ x in H, p.val x ∂μ) = 0 :=
    integral_eq_zero_of_ae (S.ae_partner_row_zero_on_universalHole r p hW)
  rw [S.row_integral_of_stationary p hW, hhead, hself, hhole] at hpart
  linarith only [hpart]
theorem ReverseRecovery.universal_upperE2_bad_region_pos
    (R : S.ReverseRecovery) (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hr : R.plateau = {p})
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r) (hAhi : S.originalAtomMass r < 2 / 5)
    (hell : -m ∈ Ioo (4 / 5 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    0 < μ (S.universalUpperE2BadRegion r p d c) := by
  by_contra hn
  have hnull : μ (S.universalUpperE2BadRegion r p d c) = 0 :=
    le_antisymm (le_of_not_gt hn) zero_le
  have hnot := measure_eq_zero_iff_ae_notMem.mp hnull
  let A := S.originalAtomMass r
  let gamma := 2 * (c - m * d) + m
  let theta := 3 * gamma / A - (1 + m)
  let U := S.universalPartnerCommonRegion r p
  let ell := -m
  let RP := 2 * (c - m * d) - (1 - m) * A
  have hA0 : 0 < A := by dsimp only [A]; linarith only [hA]
  have hdelta : 0 < 1 + m := by linarith only [hell.2]
  have hu := (R.universal_partner_source_mass_margin r p hpair hW hd hgap hell.2 hr hN).2
  have hk := (R.universal_partner_source_mass_margin r p hpair hW hd hgap hell.2 hr hN).1
  have hu' : μ.real U < 1 - 2 * A := by
    change μ.real U + _ < 1 - 2 * A at hu
    linarith only [hu, hk]
  have hbound : ∀ᵐ x ∂μ.restrict U, p.val x ≤ ell - theta := by
    filter_upwards [ae_restrict_of_ae hnot,
      ae_restrict_of_ae (S.ae_universalRootDeficit_eq_shifted_row p hW hd hgap),
      S.ae_partner_row_pos_on_universalCommon r p,
      ae_restrict_of_ae (S.ae_universal_saturated_common_score_nonpos r p hpair hW hd hgap hN),
      ae_restrict_mem (S.measurableSet_universalPartnerCommonRegion r p)]
      with x hx hp hpos hscore hxU
    have hxr : S.ρ x ≠ r.val := fun h => hxU (Or.inl (Or.inl h))
    have hxp : S.ρ x ≠ p.val := fun h => hxU (Or.inl (Or.inr h))
    have htheta : theta ≤ S.rootChargeRow r x := by
      apply le_of_not_gt
      intro h
      apply hx
      constructor
      · change ¬(S.ρ x = r.val ∨ S.ρ x = p.val)
        rintro (hr | hp)
        · exact hxr hr
        · exact hxp hp
      · exact h
    have hs := hscore hxr (S.common_region_mem_rootNeighborhood r p hxU)
    rw [ite_eq_left hpos] at hp
    change 1 - S.rootChargeRow p x = _ at hp
    dsimp only [ell]
    linarith only [htheta, hs, hp]
  have hint := integral_mono_ae
    ((Lp.memLp p.val).integrable (by norm_num)).integrableOn
    (integrable_const (ell - theta)) hbound
  rw [S.universal_partner_common_row_integral r p hpair hW,
    setIntegral_const, smul_eq_mul] at hint
  change RP ≤ μ.real U * (ell - theta) at hint
  have hgamma : 0 < gamma := by
    have := mul_pos hA0 hdelta
    dsimp only [A, gamma] at *
    linarith only [this, hmargin]
  have hRP : 0 < RP := by
    have hprod := mul_pos (show 0 < 2 / 5 - A by exact sub_pos.mpr hAhi)
      (show 0 < 1 - m by linarith only [hell.1])
    dsimp only [RP, gamma, A] at *
    nlinarith only [hprod, hell.1, hgamma]
  have hcoef : 0 < ell - theta := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (measureReal_nonneg (μ := μ) (s := U))
      (le_of_not_gt h)
    linarith only [hint, hRP, this]
  have hupper := mul_le_mul_of_nonneg_left hu'.le hcoef.le
  have htheta : A * theta = 3 * gamma - A * (1 + m) := by
    dsimp only [theta]
    field_simp [hA0.ne']
  have hpositive := add_pos
    (mul_pos (show 0 < 3 * gamma - 2 * A * (1 + m) by exact sub_pos.mpr hmargin)
      (show 0 < 3 - 5 * A by linarith only [hAhi]))
    (mul_pos (mul_pos hdelta hA0) (show 0 < 3 - 7 * A by linarith only [hAhi]))
  have hidentity : 3 * A * (RP - (ell - theta) * (1 - 2 * A)) =
      (3 * gamma - 2 * A * (1 + m)) * (3 - 5 * A) +
        (1 + m) * A * (3 - 7 * A) := by
    dsimp only [RP, ell, gamma] at *
    have h := congrArg (fun x : ℝ => 3 * (1 - 2 * A) * x) htheta
    nlinarith only [h]
  have hscaled := mul_le_mul_of_nonneg_left
    (le_trans hint (by simpa only [mul_comm] using hupper))
    (mul_pos (by norm_num : (0 : ℝ) < 3) hA0).le
  rw [← hidentity] at hpositive
  linarith only [hscaled, hpositive]
theorem UniversalPhysicalPrimal.universal_upperE2_negative_region_pos
    (S : SelectedHighLowStructure W m) (R : S.ReverseRecovery) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c : ℝ}
    (P : S.UniversalPhysicalPrimal r c) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hr : R.plateau = {p})
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r) (hAhi : S.originalAtomMass r < 2 / 5)
    (hell : -m ∈ Ioo (4 / 5 : ℝ) 1)
    (hfloor : 7 / 122 < 2 * (c - m * d) + m)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    0 < μ (S.universalNegativeRegion r p) := by
  by_contra hn
  have hnull : μ (S.universalNegativeRegion r p) = 0 :=
    le_antisymm (le_of_not_gt hn) zero_le
  have hnot := measure_eq_zero_iff_ae_notMem.mp hnull
  let U := S.universalPartnerCommonRegion r p
  let B := S.universalUpperE2BadRegion r p d c
  let A := S.originalAtomMass r
  let gamma := 2 * (c - m * d) + m
  let ell := -m
  let delta := 1 + m
  have hdelta : 0 < delta := by dsimp only [delta]; linarith only [hell.2]
  have hell0 : 0 < ell := by dsimp only [ell]; linarith only [hell.1]
  have hbeta : ∀ᵐ x ∂μ, x ∈ U → 0 ≤ S.rootChargeRow r x := by
    filter_upwards [hnot] with x hx hxU
    exact le_of_not_gt (fun h => hx ⟨hxU, h⟩)
  have hbad := R.universal_upperE2_bad_region_pos r p hpair hW hd hgap hr hN
    hA hAhi hell hmargin
  have hu := R.universal_partner_source_mass_margin r p hpair hW hd hgap hell.2 hr hN
  have hu' : μ.real U < 1 - 2 * A := by
    have h := hu.2
    change μ.real U + _ < 1 - 2 * A at h
    linarith only [h, hu.1]
  have hell' : -m ∈ Ioo (1 / 2 : ℝ) 1 :=
    ⟨by linarith only [hell.1], hell.2⟩
  have hAhalf : S.originalAtomMass r ≤ 1 / 2 := by linarith only [hAhi]
  have hrow := (ae_restrict_iff' (S.measurableSet_universalUpperE2BadRegion r p d c)).mp
    (P.ae_empty_sat_corner_bad_row S r p hpair hW hd hgap hN hA hAhalf hell' hmargin)
  have hsubset := P.ae_universalUpperE2Bad_subset_common S r p hpair hW hd hgap hN
    hA hAhalf hell' hmargin
  have hGint : Integrable (fun q : Ω × Ω => adjacencyKernel W q.1 q.2) (μ.prod μ) :=
    Integrable.of_bound (adjacencyKernel_measurable W) 1 (adjacencyKernel_bound W)
  obtain ⟨x, hx, hrx, hb, hs, hg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hbad.ne'
    (ae_restrict_of_ae (hrow.and (hbeta.and (hsubset.and hGint.prod_right_ae))))
  have hxU : x ∈ U := hs hx
  have hmissing : 0 ≤ 1 - ∫ z, adjacencyKernel W x z ∂μ := by
    have h := integral_mono_ae hg (integrable_const (1 : ℝ))
      (Eventually.of_forall (fun z => (adjacency_moment_mem W (x, z)).2))
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_nonneg] using h
  have hproduct := mul_nonpos_of_nonneg_of_nonpos (hb hxU)
    (show 2 * A + μ.real U - 1 ≤ 0 by linarith only [hu'])
  have hraw := hrx hx
  have hcap : 3 * gamma ≤ delta * (1 - μ.real U) := by
    have hraw' : gamma + ell * (1 - ∫ z, adjacencyKernel W x z ∂μ) ≤
        S.rootChargeRow r x * (2 * A + μ.real U - 1) +
          1 - m - 4 * (c - m * d) - delta * μ.real U := by
      dsimp only [gamma, ell, A, U, delta]
      nlinarith only [hraw]
    have hm := mul_nonneg hell0.le hmissing
    dsimp only [gamma, delta, ell] at *
    linarith only [hraw', hproduct, hm]
  have hUbound : ∀ᵐ x ∂μ.restrict U, p.val x ≤ ell := by
    filter_upwards [ae_restrict_of_ae hbeta,
      ae_restrict_of_ae (S.ae_universalRootDeficit_eq_shifted_row p hW hd hgap),
      S.ae_partner_row_pos_on_universalCommon r p,
      ae_restrict_of_ae (S.ae_universal_saturated_common_score_nonpos r p hpair hW hd hgap hN),
      ae_restrict_mem (S.measurableSet_universalPartnerCommonRegion r p)]
      with y hb hy hp hscore hyU
    have hyr : S.ρ y ≠ r.val := fun h => hyU (Or.inl (Or.inl h))
    have hs := hscore hyr (S.common_region_mem_rootNeighborhood r p hyU)
    rw [ite_eq_left hp] at hy
    change 1 - S.rootChargeRow p y = _ at hy
    dsimp only [ell]
    linarith only [hy, hs, hb hyU]
  have hint := integral_mono_ae
    ((Lp.memLp p.val).integrable (by norm_num)).integrableOn
    (integrable_const ell) hUbound
  rw [S.universal_partner_common_row_integral r p hpair hW,
    setIntegral_const, smul_eq_mul] at hint
  have hstationary := mul_le_mul_of_nonneg_left hint hdelta.le
  have hcapscaled := mul_le_mul_of_nonneg_left hcap hell0.le
  have hpaid : gamma * (1 + 2 * ell) ≤ (1 - ell ^ 2) * A := by
    dsimp only [delta, ell, gamma, A] at *
    nlinarith only [hstationary, hcapscaled]
  have hfloorprod := mul_pos (show 0 < gamma - 7 / 122 by exact sub_pos.mpr hfloor)
    (show 0 < 1 + 2 * ell by linarith only [hell0])
  have hlow : (91 / 610 : ℝ) < gamma * (1 + 2 * ell) := by
    have he : 4 / 5 < ell := hell.1
    nlinarith only [hfloorprod, he]
  have hell2 : (16 / 25 : ℝ) < ell ^ 2 := by
    have h := mul_pos (show 0 < ell - 4 / 5 by exact sub_pos.mpr hell.1)
      (show 0 < ell + 4 / 5 by linarith only [hell0])
    nlinarith only [h]
  have hellsq : ell ^ 2 < 1 := by
    have h := mul_pos (show 0 < 1 - ell by exact sub_pos.mpr hell.2)
      (show 0 < 1 + ell by linarith only [hell0])
    nlinarith only [h]
  have hmassprod := mul_pos (show 0 < 2 / 5 - A by exact sub_pos.mpr hAhi)
    (show 0 < 1 - ell ^ 2 by linarith only [hellsq])
  nlinarith only [hpaid, hlow, hell2, hmassprod]
theorem UniversalPhysicalPrimal.ae_universal_upperE2_negative_missing_le
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c : ℝ}
    (P : S.UniversalPhysicalPrimal r c) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r) (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m))
    (hu : μ.real (S.universalPartnerCommonRegion r p) < 1 - 2 * S.originalAtomMass r) :
    ∀ᵐ x ∂μ.restrict (S.universalNegativeRegion r p),
      1 - (∫ z, adjacencyKernel W x z ∂μ) ≤
        min (1 - 3 * S.originalAtomMass r + S.originalAtomMass p)
          ((1 - μ.real (S.universalPartnerCommonRegion r p) +
              2 * m * S.originalAtomMass r - 3 * (2 * (c - m * d) + m)) / (-m)) := by
  have hB := S.measurableSet_universalUpperE2BadRegion r p d c
  have hsub := S.universalNegativeRegion_subset_upperE2Bad r p d c
    (by linarith only [hA]) hmargin (by linarith only [hell.2])
  have hrow := (ae_restrict_iff' hB).mp
    (P.ae_empty_sat_corner_bad_row S r p hpair hW hd hgap hN hA hAhalf hell hmargin)
  have hdegree := (ae_restrict_iff' hB).mp
    (P.ae_universalUpperE2Bad_originalDegree_ge S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin)
  have hell0 : 0 < -m := by linarith only [hell.1]
  filter_upwards [ae_restrict_of_ae hrow, ae_restrict_of_ae hdegree,
    S.ae_universalNegativeCharge_mem_Ioo r p hW hd hgap hN,
    ae_restrict_mem (S.measurableSet_universalNegativeRegion r p)] with x hr hdg hx hxB
  have hxBad := hsub hxB
  refine le_min (by linarith only [hdg hxBad]) ?_
  apply (le_div_iff₀ hell0).mpr
  have hproduct := mul_le_mul_of_nonneg_right hx.2.le
    (show 0 ≤ 1 - 2 * S.originalAtomMass r -
      μ.real (S.universalPartnerCommonRegion r p) by linarith only [hu])
  nlinarith only [hr hxBad, hproduct]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
