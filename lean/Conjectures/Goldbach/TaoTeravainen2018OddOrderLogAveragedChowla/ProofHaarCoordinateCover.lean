import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCornerFactorMaps
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantKernelOperator
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofErgodicEigenlines
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPoweredPairLawInvariance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofModuleOrbits

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped MeasureTheory

noncomputable section

variable {X Y : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  [mY : MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : Measure Y} [IsProbabilityMeasure ν]

/-- Recoverable fields contain every ambient measurable representative of
each of their events modulo null sets. -/
theorem measurableSet_cornerFactor_of_ae (T : StationaryIntAction X μ) (d : ℕ) {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet[cornerFactor d T] t) (he : s =ᵐ[μ] t) :
    MeasurableSet[cornerFactor d T] s := by
  let P := fullCubeCoordinates d T
  obtain ⟨_,a,ha,ha'⟩ := ht
  exact ⟨hs,a,ha,(P.cube.preserves.quasiMeasurePreserving.preimage_ae_eq he).trans ha'⟩

/-- Every factor carried by a positive cube field is of that same order.
If a bounded observable has zero cube moment downstairs, its pullback is
both measurable in the upstairs field and orthogonal to it. -/
theorem cornerFactor_eq_of_measurable_ae_factor (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν)
    (d : ℕ) {p : X → Y} (hp : MeasurePreserving p μ ν) (ht : ∀ k, ∀ᵐ x ∂μ, p (T.shift k x) = S.shift k (p x))
    (hm : @Measurable X Y (cornerFactor (d+1) T) mY p) :
    cornerFactor (d+1) S = mY := by
  have zero (g : UnitObservation Y) (hg : cubeMoment (d+1) S g = 0) : g.val =ᵐ[ν] 0 := by
    let a := g.pullback p hp.measurable
    have ha₀ := (cubeMoment_zero_iff_cornerProjection d T a).mp ((cubeMoment_pullback_ae_factor
      (hp := hp) ht (d+1) g).trans hg)
    have ha : Measurable[cornerFactor (d+1) T] a.val := g.measurable.comp hm
    have he := condExp_ae_eq_integral_condExpKernel (μ := μ) (cornerFactor_le (d+1) T) a.integrable
    rw [condExp_of_stronglyMeasurable (cornerFactor_le (d+1) T) ha.stronglyMeasurable a.integrable] at he
    rw [←hp.map_eq]
    apply (ae_map_iff hp.measurable.aemeasurable (measurableSet_eq_fun g.measurable measurable_const)).mpr
    exact he.trans ha₀
  apply le_antisymm (cornerFactor_le _ S)
  intro s hs
  let f := UnitObservation.indicatorOne s hs
  let g := cornerProjection (d+1) S f
  have hz := zero (f.halfDiff g) ((realHostKraPower_eq_cubeMoment d S (f.halfDiff g)).symm.trans (cornerProjection_residual d S f))
  have he : f.val =ᵐ[ν] g.val := hz.mono fun y hy => by
    change (f y-g y)/2 = 0 at hy
    linarith
  have hm' : Measurable[cornerFactor (d+1) S] g.val := f.measurable.stronglyMeasurable.integral_condExpKernel.measurable
  apply measurableSet_cornerFactor_of_ae S (d+1) hs (hm' (measurableSet_singleton (1:ℝ)))
  filter_upwards [he] with y hy
  change y ∈ s ↔ g y = 1
  rw [←hy]
  by_cases h : y ∈ s <;> simp [f,UnitObservation.indicatorOne,h]

theorem cornerFactor_eq_of_measurable_factor (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν)
    (d : ℕ) {p : X → Y} (hp : MeasurePreserving p μ ν) (ht : ∀ k x, p (T.shift k x) = S.shift k (p x))
    (hm : @Measurable X Y (cornerFactor (d+1) T) mY p) : cornerFactor (d+1) S = mY :=
  cornerFactor_eq_of_measurable_ae_factor T S d hp (fun k => ae_of_all _ (ht k)) hm

/-- The coded spatial realization of a positive cube factor is itself
entirely recoverable at that level. -/
theorem coded_cornerFactor_eq (T : StationaryIntAction X μ) (d : ℕ)
    [IsProbabilityMeasure (μ.map (T.factorCode (cornerFactor (d+1) T)))] :
    cornerFactor (d+1) (T.codedBase (cornerFactor_le (d+1) T) (cornerFactor_invariant (d+1) T)) =
      (inferInstance : MeasurableSpace LawSignal) := by
  let p := T.factorCode (cornerFactor (d+1) T)
  have hm : Measurable[cornerFactor (d+1) T] p := T.measurable_factorCode (cornerFactor_invariant (d+1) T)
  exact cornerFactor_eq_of_measurable_factor T _ d ⟨hm.mono (cornerFactor_le _ T) le_rfl,rfl⟩ T.factorCode_shift hm

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Filter Function TopologicalSpace
open scoped ProbabilityTheory MeasureTheory

noncomputable section

variable {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [MetricSpace V] [CompactSpace V] [MeasurableSpace V]
  [BorelSpace V] [MulAction G V] [ContinuousSMul G V]

/-- A normalized Haar orbit law on the original coordinate space. -/
def closedOrbitLaw (H : Subgroup G) (hH : IsClosed (H : Set G)) (v : V) : Measure V := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  exact (compactHaarProbability H).map (fun g : H => (g : G) • v)

/-- For an ergodic total system a compact coordinate cocycle has a single
homogeneous probability fiber, with the actual joint law identified after a
measurable coordinate change. No ergodicity of the group lift is assumed. -/
theorem exists_homogeneous_coordinate_law [Nonempty V] {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [mY : MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {η : Measure Y} [IsProbabilityMeasure η] (T : StationaryIntAction X μ) (S : StationaryIntAction Y η)
    (hT : Ergodic (T.shift 1) μ) {π : X → Y} (hp : MeasurePreserving π μ η)
    (hπ : ∀ k x, π (T.shift k x) = S.shift k (π x)) {u : X → V} (hu : Measurable u)
    (C : StrictFactorCocycle S mY G) (he : ∀ k, ∀ᵐ x ∂μ, u (T.shift k x) = C.val k (π x) • u x) :
    ∃ (b : Y → G), Measurable b ∧ ∃ (H : Subgroup G) (hH : IsClosed (H : Set G)) (v : V),
      μ.map (fun x => (π x,(b (π x))⁻¹ • u x)) = η.prod (closedOrbitLaw H hH v) ∧
      ∀ k, ∀ᵐ y ∂η, (b (S.shift k y))⁻¹ * C.val k y * b y ∈ H := by
  let Q := condDistrib u π μ
  have hS := hp.ergodic_of_ergodic_semiconj hT (S.preserves 1).measurable (hπ 1)
  have hQ (k : ℤ) : ∀ᵐ y ∂η, Q (S.shift k y) = (Q y).map (fun v : V => C.val k y • v) := by
    apply Eq.mp (congrArg (fun θ : Measure Y => ∀ᵐ y ∂θ, Q (S.shift k y) =
      (Q y).map (fun v : V => C.val k y • v)) hp.map_eq)
    exact T.condDistrib_shift hp.measurable hu S.shift (fun j => (S.preserves j).measurable)
      hπ C.val C.measurable (fun g v => g • v) continuous_smul.measurable he k
  obtain ⟨ν,b,hb,hg,hprod,hstab⟩ := exists_product_kernel_gauge hS C Q hQ
  let : MulAction G (ProbabilityMeasure V) := probabilityPushAction
  let : ContinuousSMul G (ProbabilityMeasure V) := continuous_probabilityPushAction
  let H := MulAction.stabilizer G ν
  have hH : IsClosed (H : Set G) := isClosed_eq (continuous_id.smul continuous_const) continuous_const
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hmem (k : ℤ) : ∀ᵐ y ∂η, (b (S.shift k y))⁻¹ * C.val k y * b y ∈ H :=
    (hstab k).mono fun _ h => Subtype.ext h
  let w (x : X) := (b (π x))⁻¹ • u x
  have hw : Measurable w := (hb.comp hp.measurable).inv.smul hu
  have hj : μ.map (fun x => (π x,w x)) = η.prod ν.toMeasure := by
    have hF : Measurable (fun z : Y × V => (z.1,(b z.1)⁻¹ • z.2)) :=
      measurable_fst.prodMk ((hb.comp measurable_fst).inv.smul measurable_snd)
    have hh := compProd_map_condDistrib (μ := μ) hp.measurable.aemeasurable hu.aemeasurable
    rw [hp.map_eq] at hh
    rw [←hprod,hh,Measure.map_map hF (hp.measurable.prodMk hu)]
    rfl
  have hwm : μ.map w = ν.toMeasure := by
    have h := congrArg Measure.snd hj
    rwa [Measure.snd_map_prodMk hp.measurable hw,Measure.snd_prod] at h
  have hworb : ∀ᵐ x ∂μ, w (T.shift 1 x) ∈ MulAction.orbit H (w x) := by
    filter_upwards [hp.quasiMeasurePreserving.ae (hmem 1),he 1] with x h hx
    refine ⟨⟨_,h⟩,?_⟩
    change ((b (S.shift 1 (π x)))⁻¹ * C.val 1 (π x) * b (π x)) • w x = w (T.shift 1 x)
    simp only [w,hπ,hx,mul_smul,smul_inv_smul]
  obtain ⟨v,d,hd,hv⟩ := exists_ergodic_orbit_gauge (G := H) hT hw hworb
  have horb : IsClosed (MulAction.orbit H v) := (isCompact_range (continuous_id.smul (continuous_const (y := v)))).isClosed
  have hsupp : ∀ᵐ z ∂ν.toMeasure, z ∈ MulAction.orbit H v := by
    rw [←hwm]
    apply (ae_map_iff hw.aemeasurable horb.measurableSet).mpr
    exact hv.mono fun x h => ⟨d x,h.symm⟩
  have hinv (g : H) : ν.toMeasure.map (fun z : V => g • z) = ν.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure g.property
  have hν : ν.toMeasure = closedOrbitLaw H hH v := eq_haar_orbit_of_invariant ν.toMeasure v hsupp hinv
  exact ⟨b,hb,H,hH,v,hν ▸ hj,hmem⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {Y G : Type*} [MeasurableSpace Y] [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Normalized Haar on a closed subgroup, with compactness supplied by closedness. -/
def closedSubgroupHaar (K : Subgroup G) (hK : IsClosed (K : Set G)) : Measure K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  exact compactHaarProbability K

instance closedSubgroupHaar.probability (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    IsProbabilityMeasure (closedSubgroupHaar K hK) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  exact inferInstanceAs (IsProbabilityMeasure (compactHaarProbability K))

instance closedSubgroupHaar.haar (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    Measure.IsHaarMeasure (closedSubgroupHaar K hK) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  exact inferInstanceAs (Measure.IsHaarMeasure (compactHaarProbability K))

/-- A single right coset of a closed subgroup in the left-regular action is a
copy of that subgroup. Undoing the base-dependent gauge turns its product
Haar law into the original measure, with a measurable inverse on the image. -/
theorem coset_haar_representation {η : Measure Y} [SFinite η] {ρ : Measure (Y × G)}
    (b : Y → G) (hb : Measurable b) (K : Subgroup G) (hK : IsClosed (K : Set G)) (t : G)
    (hj : ρ.map (fun z => (z.1,(b z.1)⁻¹ * z.2)) = η.prod (closedOrbitLaw K hK t)) :
    let j (z : Y × K) := (z.1,b z.1 * (z.2 : G) * t)
    MeasurePreserving j (η.prod (closedSubgroupHaar K hK)) ρ ∧
      ∃ r : Y × G → Y × K, Measurable r ∧ LeftInverse r j := by
  let e (z : Y × G) := (z.1,(b z.1)⁻¹ * z.2)
  let d (z : Y × G) := (z.1,b z.1 * z.2)
  have he : Measurable e := measurable_fst.prodMk ((hb.comp measurable_fst).inv.mul measurable_snd)
  have hd : Measurable d := measurable_fst.prodMk ((hb.comp measurable_fst).mul measurable_snd)
  have hde : d ∘ e = id := funext fun z => Prod.ext rfl (by simp [d,e])
  have hdmp : MeasurePreserving d (η.prod (closedOrbitLaw K hK t)) ρ := ⟨hd,by
    rw [←hj,Measure.map_map hd he,hde,Measure.map_id]⟩
  let q (a : K) := (a : G)*t
  have hq : MeasurePreserving q (closedSubgroupHaar K hK) (closedOrbitLaw K hK t) :=
    ⟨measurable_subtype_coe.mul_const t,rfl⟩
  have hprod := hdmp.comp ((MeasurePreserving.id η).prod hq)
  have hj' : (fun z : Y × K => (z.1,b z.1 * (z.2 : G) * t)) = d ∘ Prod.map id q := by
    ext z <;> simp [d,q,mul_assoc]
  dsimp only
  rw [hj']
  refine ⟨hprod,?_⟩
  obtain ⟨a,ha,haK⟩ := hK.measurableSet.exists_measurable_proj ⟨1,K.one_mem⟩
  let r (z : Y × G) := (z.1,a (((b z.1)⁻¹ * z.2) * t⁻¹))
  refine ⟨r,measurable_fst.prodMk (ha.comp (((hb.comp measurable_fst).inv.mul measurable_snd).mul_const _)),?_⟩
  intro z
  refine Prod.ext rfl ?_
  change a (((b z.1)⁻¹ * (b z.1 * ((z.2 : G) * t))) * t⁻¹) = z.2
  simpa only [inv_mul_cancel_left,mul_inv_cancel_right] using haK z.2

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Group G]
  [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {η : Measure Y} [IsProbabilityMeasure η]

/-- An ergodic component on a compact-group skew product with the original
base marginal is isomorphic over the base, modulo null sets, to an ergodic
skew product with *Haar* probability on a closed subgroup. The right coset
offset and the left gauge account for the original component measure. -/
theorem exists_haar_component_model (S : StationaryIntAction Y η) (C : StrictFactorCocycle S mY G)
    (ρ : Measure (Y × G)) [IsProbabilityMeasure ρ] (hp : ρ.map Prod.fst = η)
    (hρ : Ergodic (fun z : Y × G => (S.shift 1 z.1,C.val 1 z.1 * z.2)) ρ) :
    ∃ (K : Subgroup G) (hK : IsClosed (K : Set G)) (D : StrictFactorCocycle S mY K)
      (b : Y → G) (t : G), Measurable b ∧
      let j (z : Y × K) := (z.1,b z.1 * (z.2 : G) * t)
      MeasurePreserving j (η.prod (closedSubgroupHaar K hK)) ρ ∧
      (∃ r : Y × G → Y × K, Measurable r ∧ LeftInverse r j) ∧
      Ergodic (fun z : Y × K => (S.shift 1 z.1,D.val 1 z.1 * z.2)) (η.prod (closedSubgroupHaar K hK)) ∧
      ∀ k, ∀ᵐ z ∂η.prod (closedSubgroupHaar K hK),
        j (S.shift k z.1,D.val k z.1 * z.2) = (S.shift k (j z).1,C.val k (j z).1 * (j z).2) := by
  let A := C.groupLift (compactHaarProbability G)
  let E := A.withInvariantMeasure ρ hρ.toMeasurePreserving
  have hpmp : MeasurePreserving Prod.fst ρ η := ⟨measurable_fst,hp⟩
  obtain ⟨b,hb,K,hK,t,hj,hstab⟩ := exists_homogeneous_coordinate_law E S hρ hpmp
    (fun _ _ => rfl) measurable_snd C (fun _ => ae_of_all _ fun _ => rfl)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let C' := C.gauge (fun k => (S.preserves k).measurable) b hb
  obtain ⟨D,hD⟩ := C'.exists_subgroup_model S (fun k => (S.preserves k).measurable) K hK.measurableSet hstab
  let F := D.groupLift (closedSubgroupHaar K hK)
  let j (z : Y × K) := (z.1,b z.1 * (z.2 : G) * t)
  obtain ⟨hmp,r,hr,hleft⟩ := coset_haar_representation b hb K hK t hj
  have hd (k : ℤ) : j ∘ F.shift k =ᵐ[η.prod (closedSubgroupHaar K hK)] E.shift k ∘ j := by
    filter_upwards [(measurePreserving_fst (μ := η) (ν := closedSubgroupHaar K hK)).quasiMeasurePreserving.ae (hD k)] with z hz
    have hd' : (D.val k z.1 : G) = (b (S.shift k z.1))⁻¹ * C.val k z.1 * b z.1 := hz
    refine Prod.ext rfl ?_
    change b (S.shift k z.1) * ((D.val k z.1 : G) * (z.2 : G)) * t = C.val k z.1 * (b z.1 * (z.2 : G) * t)
    rw [hd']
    group
  have hef := ergodic_of_ae_factor_retract hmp hr hleft hρ (F.preserves 1).measurable (hd 1)
  exact ⟨K,hK,D,b,t,hb,hmp,⟨r,hr,hleft⟩,hef,hd⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

/-- An isomorphism modulo null sets over the specified base to an ergodic
skew product with Haar probability on a closed subgroup of G. -/
def HasHaarGroupModelOver (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {X W : Type*} [MeasurableSpace X] [mW : MeasurableSpace W]
    {γ : Measure X} {ζ : Measure W} (E : StationaryIntAction X γ) (R : StationaryIntAction W ζ) (ω : X → W) : Prop :=
  ∃ (K : Subgroup G) (hK : IsClosed (K : Set G)) (D : StrictFactorCocycle R mW K)
    (q : W × K → X) (r : X → W × K),
    MeasurePreserving q (ζ.prod (closedSubgroupHaar K hK)) γ ∧
    MeasurePreserving r γ (ζ.prod (closedSubgroupHaar K hK)) ∧
    q ∘ r =ᵐ[γ] id ∧ r ∘ q =ᵐ[ζ.prod (closedSubgroupHaar K hK)] id ∧
    ω ∘ q =ᵐ[ζ.prod (closedSubgroupHaar K hK)] Prod.fst ∧
    Ergodic (fun z : W × K => (R.shift 1 z.1,D.val 1 z.1 * z.2)) (ζ.prod (closedSubgroupHaar K hK)) ∧
    ∀ k, ∀ᵐ z ∂ζ.prod (closedSubgroupHaar K hK), q (R.shift k z.1,D.val k z.1*z.2) = E.shift k (q z)

variable {Y W G : Type*} [mY : MeasurableSpace Y] [mW : MeasurableSpace W]
  [StandardBorelSpace W] [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {η : Measure Y} [IsProbabilityMeasure η]
  {ζ : Measure W} [IsProbabilityMeasure ζ]

/-- The subgroup model over an intermediate factor has explicit coset
coordinates inside the original fiber, including the measurable gauge. -/
theorem intermediate_haar_coset_model (S : StationaryIntAction Y η) (R : StationaryIntAction W ζ)
    (C : StrictFactorCocycle S mY G)
    (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    {ω : Y × G → W} (hω : MeasurePreserving ω (η.prod (compactHaarProbability G)) ζ)
    (htω : ∀ k, ω ∘ (C.groupLift (compactHaarProbability G)).shift k =ᵐ[η.prod (compactHaarProbability G)] R.shift k ∘ ω)
    {p : W → Y} (hp : Measurable p) (htp : ∀ k, p ∘ R.shift k =ᵐ[ζ] S.shift k ∘ p)
    (hbase : p ∘ ω =ᵐ[η.prod (compactHaarProbability G)] Prod.fst) :
    ∃ (K : Subgroup G) (hK : IsClosed (K : Set G)) (D : StrictFactorCocycle R mW K)
      (b : W → G) (t : G) (r : Y × G → W × K), Measurable b ∧
      let q (z : W × K) := (p z.1,b z.1 * (z.2 : G) * t)
      let τ := ζ.prod (closedSubgroupHaar K hK)
      let γ := η.prod (compactHaarProbability G)
      MeasurePreserving q τ γ ∧ MeasurePreserving r γ τ ∧
      q ∘ r =ᵐ[γ] id ∧ r ∘ q =ᵐ[τ] id ∧ ω ∘ q =ᵐ[τ] Prod.fst ∧
      Ergodic (fun z : W × K => (R.shift 1 z.1,D.val 1 z.1 * z.2)) τ ∧
      ∀ k, ∀ᵐ z ∂τ, q (R.shift k z.1,D.val k z.1*z.2) = (C.groupLift (compactHaarProbability G)).shift k (q z) := by
  let γ := η.prod (compactHaarProbability G)
  let E := C.groupLift (compactHaarProbability G)
  obtain ⟨A,hA⟩ := C.exists_ae_pullback S R hp htp
  let i (z : Y × G) := (ω z,z.2)
  let back (z : W × G) := (p z.1,z.2)
  have hi : Measurable i := hω.measurable.prodMk measurable_snd
  have hb : Measurable back := (hp.comp measurable_fst).prodMk measurable_snd
  let θ := γ.map i
  let : IsProbabilityMeasure θ := (Measure.isProbabilityMeasure_map_iff hi.aemeasurable).mpr inferInstance
  have hi' : MeasurePreserving i γ θ := ⟨hi,rfl⟩
  have inv₁ : back ∘ i =ᵐ[γ] id := hbase.mono fun _ hx => Prod.ext hx rfl
  have backmp := measurePreserving_ae_inverse hi' hb inv₁
  have inv₂ := ae_right_inverse_of_ae_left hi' hb inv₁
  have hmarg : θ.map Prod.fst = ζ := by
    rw [show θ = γ.map i from rfl,Measure.map_map measurable_fst hi]
    exact hω.map_eq
  let U (k : ℤ) (z : W × G) := (R.shift k z.1,A.val k z.1 * z.2)
  have hU (k : ℤ) : Measurable (U k) := ((R.preserves k).measurable.comp measurable_fst).prodMk
    (((A.measurable k).comp measurable_fst).mul measurable_snd)
  have hcomm (k : ℤ) : i ∘ E.shift k =ᵐ[γ] U k ∘ i := by
    filter_upwards [htω k,hω.quasiMeasurePreserving.ae (hA k),hbase] with z h ht hπ
    change A.val k (ω z) = C.val k (p (ω z)) at ht
    change p (ω z) = z.1 at hπ
    exact Prod.ext h (by change C.val k z.1 * z.2 = A.val k (ω z) * z.2; rw [ht,hπ])
  have hθ := ergodic_ae_factor hi' hE (hU 1) (hcomm 1)
  obtain ⟨K,hK,D,b,t,hb',hj,⟨inv,hinv,hm⟩,ein,htj⟩ := exists_haar_component_model R A θ hmarg hθ
  let j (z : W × K) := (z.1,b z.1 * (z.2 : G) * t)
  have hleft : LeftInverse inv j := hm
  have inv₃ : inv ∘ j =ᵐ[ζ.prod (closedSubgroupHaar K hK)] id := ae_of_all _ hleft
  have inv₄ := ae_right_inverse_of_ae_left hj hinv inv₃
  have invmp := measurePreserving_ae_inverse hj hinv inv₃
  let q := back ∘ j
  let r := inv ∘ i
  have hr : MeasurePreserving r γ (ζ.prod (closedSubgroupHaar K hK)) := invmp.comp hi'
  have hq : MeasurePreserving q (ζ.prod (closedSubgroupHaar K hK)) γ := backmp.comp hj
  refine ⟨K,hK,D,b,t,r,hb',hq,hr,?_,?_,?_,ein,?_⟩
  · filter_upwards [hi'.quasiMeasurePreserving.ae inv₄,inv₁] with z hz he
    change j (inv (i z)) = i z at hz
    exact (congrArg back hz).trans he
  · filter_upwards [hj.quasiMeasurePreserving.ae inv₂] with z hz
    change i (back (j z)) = j z at hz
    exact (congrArg inv hz).trans (hleft z)
  · filter_upwards [hj.quasiMeasurePreserving.ae inv₂] with z hz
    exact congrArg Prod.fst hz
  · intro k
    filter_upwards [htj k,(measurePreserving_fst (μ := ζ) (ν := closedSubgroupHaar K hK)).quasiMeasurePreserving.ae (htp k),
      (measurePreserving_fst (μ := ζ) (ν := closedSubgroupHaar K hK)).quasiMeasurePreserving.ae (hA k)] with z hz h₁ h₂
    change j (R.shift k z.1,D.val k z.1 * z.2) = U k (j z) at hz
    change back (j (R.shift k z.1,D.val k z.1 * z.2)) = E.shift k (back (j z))
    rw [hz]
    exact Prod.ext h₁ (congrArg (fun g : G => g * (j z).2) h₂)

/-- Furstenberg--Weiss intermediate group-extension lemma. For an ergodic
group extension over Y, every intermediate standard factor W is itself a
base for a group-extension presentation of the same total system. -/
theorem intermediate_haar_group_extension (S : StationaryIntAction Y η) (R : StationaryIntAction W ζ)
    (C : StrictFactorCocycle S mY G)
    (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    {ω : Y × G → W} (hω : MeasurePreserving ω (η.prod (compactHaarProbability G)) ζ)
    (htω : ∀ k, ω ∘ (C.groupLift (compactHaarProbability G)).shift k =ᵐ[η.prod (compactHaarProbability G)] R.shift k ∘ ω)
    {p : W → Y} (hp : Measurable p) (htp : ∀ k, p ∘ R.shift k =ᵐ[ζ] S.shift k ∘ p)
    (hbase : p ∘ ω =ᵐ[η.prod (compactHaarProbability G)] Prod.fst) :
    HasHaarGroupModelOver G (C.groupLift (compactHaarProbability G)) R ω := by
  obtain ⟨K,hK,D,b,t,r,_,hq,hr,hi,hj,hp',he,ht⟩ := intermediate_haar_coset_model S R C hE hω htω hp htp hbase
  exact ⟨K,hK,D,_,r,hq,hr,hi,hj,hp',he,ht⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Filter Function

noncomputable section

variable {Y G V : Type*} [mY : MeasurableSpace Y] {η : Measure Y} [SFinite η]
  {T : StationaryIntAction Y η} [Group G] [MeasurableSpace G] [MeasurableSpace V]
  [MulAction G V] [MeasurableSMul₂ G V]

/-- A cocycle acting on an invariant probability fiber gives an invertible skew action. -/
def StrictFactorCocycle.fiberLift (C : StrictFactorCocycle T mY G) (ν : Measure V) [SFinite ν]
    (hi : ∀ g : G, ν.map (g • ·) = ν) : StationaryIntAction (Y × V) (η.prod ν) where
  shift k z := (T.shift k z.1,C.val k z.1 • z.2)
  shift_zero z := by simp [T.shift_zero,C.zero]
  shift_add a b z := by
    change (T.shift (a+b) z.1,C.val (a+b) z.1 • z.2) = _
    rw [T.shift_add,add_comm a b,C.add,mul_smul]
  preserves k := by
    have hf : Measurable (fun z : Y × V => C.val k z.1 • z.2) :=
      ((C.measurable k).comp measurable_fst).smul measurable_snd
    have hshear : MeasurePreserving (fun z : Y × V => (z.1,C.val k z.1 • z.2)) (η.prod ν) (η.prod ν) := by
      refine ⟨measurable_fst.prodMk hf,?_⟩
      rw [←Measure.compProd_const]
      exact compProd_map_fiber η (Kernel.const Y ν) (Kernel.const Y ν) hf (ae_of_all _ fun y => hi (C.val k y))
    exact ((T.preserves k).prod (MeasurePreserving.id ν)).comp hshear

section Orbit

variable {H Z : Type*} [Group H] [MetricSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction H Z] [ContinuousSMul H Z]

omit [CompactSpace Z] in
/-- Multiplication on the group projects to translation of its homogeneous fiber. -/
theorem invariant_closedOrbitLaw (K : Subgroup H) (hK : IsClosed (K : Set H))
    (v : Z) (a : K) : (closedOrbitLaw K hK v).map (a • ·) = closedOrbitLaw K hK v := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let q (g : K) := (g : H) • v
  have hq : Measurable q := (continuous_subtype_val.smul continuous_const).measurable
  change ((compactHaarProbability K).map q).map _ = (compactHaarProbability K).map q
  rw [Measure.map_map (continuous_const_smul a).measurable hq]
  have heq : (fun z : Z => a • z) ∘ q = q ∘ (fun g : K => a*g) :=
    funext fun g => (mul_smul (a : H) (g : H) v).symm
  rw [heq,←Measure.map_map hq (measurable_const_mul a),map_mul_left_eq_self]

instance closedOrbitLaw.isProbability (K : Subgroup H) (hK : IsClosed (K : Set H)) (v : Z) :
    IsProbabilityMeasure (closedOrbitLaw K hK v) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  apply (Measure.isProbabilityMeasure_map_iff (f := fun g : K => (g : H) • v)
    (continuous_subtype_val.smul continuous_const).measurable.aemeasurable).mpr
  infer_instance

end Orbit

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Filter Function

noncomputable section

variable {X Y G V : Type*} [MeasurableSpace X] [mY : MeasurableSpace Y] [StandardBorelSpace Y]
  [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V] [MulAction G V] [ContinuousSMul G V]
  {μ : Measure X} {η : Measure Y} [IsProbabilityMeasure η]

/-- A compact homogeneous coordinate factor of an ergodic system lifts to
an ergodic measure on a group skew product. Its orbit projection has exactly
the original joint law; its base marginal is the original base measure. -/
theorem exists_ergodic_orbit_lift (T : StationaryIntAction X μ) (S : StationaryIntAction Y η)
    (hT : Ergodic (T.shift 1) μ) {π : X → Y} (hp : MeasurePreserving π μ η)
    (hπ : ∀ x, π (T.shift 1 x) = S.shift 1 (π x)) {w : X → V} (hw : Measurable w)
    (C : StrictFactorCocycle S mY G) (H : Subgroup G) (hH : IsClosed (H : Set G)) (v : V)
    (hc : ∀ k, ∀ᵐ y ∂η, C.val k y ∈ H)
    (he : ∀ᵐ x ∂μ, w (T.shift 1 x) = C.val 1 (π x) • w x)
    (hj : μ.map (fun x => (π x,w x)) = η.prod (closedOrbitLaw H hH v)) :
    ∃ D : StrictFactorCocycle S mY H, (∀ k, ∀ᵐ y ∂η, ↑(D.val k y) = C.val k y) ∧
      ∃ ρ : ProbabilityMeasure (Y × H),
        Ergodic (fun z : Y × H => (S.shift 1 z.1,D.val 1 z.1 * z.2)) ρ.toMeasure ∧
        ρ.toMeasure.map (fun z => (z.1,(z.2 : G) • v)) = η.prod (closedOrbitLaw H hH v) ∧
        ρ.toMeasure.map Prod.fst = η := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  obtain ⟨D,hD⟩ := C.exists_subgroup_model S (fun k => (S.preserves k).measurable) H hH.measurableSet hc
  let W := D.fiberLift (closedOrbitLaw H hH v) (invariant_closedOrbitLaw H hH v)
  let E := D.groupLift (compactHaarProbability H)
  let a (x : X) := (π x,w x)
  have ha : MeasurePreserving a μ (η.prod (closedOrbitLaw H hH v)) := ⟨hp.measurable.prodMk hw,hj⟩
  have haT : a ∘ T.shift 1 =ᵐ[μ] W.shift 1 ∘ a := by
    filter_upwards [he,hp.quasiMeasurePreserving.ae (hD 1)] with x hx hd
    exact Prod.ext (hπ x) (hx.trans (congrArg (fun g : G => g • w x) hd.symm))
  have hW := ergodic_ae_factor ha hT (W.preserves 1).measurable haT
  let q (g : H) := (g : G) • v
  have hq : Measurable q := (continuous_subtype_val.smul continuous_const).measurable
  have hqmp : MeasurePreserving q (compactHaarProbability H) (closedOrbitLaw H hH v) := ⟨hq,rfl⟩
  let p : Y × H → Y × V := Prod.map id q
  have hpE : MeasurePreserving p (η.prod (compactHaarProbability H)) (η.prod (closedOrbitLaw H hH v)) :=
    (MeasurePreserving.id η).prod hqmp
  have hf : Semiconj p (E.shift 1) (W.shift 1) := fun z => Prod.ext rfl (mul_smul (D.val 1 z.1 : G) (z.2 : G) v)
  obtain ⟨ρ,hρ,hmap⟩ := exists_ergodic_lift_measure (E.preserves 1) hW hpE hf
  have hb : MeasurePreserving Prod.fst ρ.toMeasure η :=
    (measurePreserving_fst (μ := η) (ν := closedOrbitLaw H hH v)).comp (show MeasurePreserving p ρ.toMeasure _ from ⟨hpE.measurable,hmap⟩)
  exact ⟨D,hD,ρ,hρ,hmap,hb.map_eq⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

universe u

/-- An ergodic group extension of a given base with an observation of exactly
the required joint law and every signed-time coordinate transformation. -/
structure HaarCoordinateCover {Y G V : Type*} [mY : MeasurableSpace Y] [MeasurableSpace G]
    [Group G] [MeasurableSpace V] [SMul G V] {η : Measure Y} (S : StationaryIntAction Y η)
    (C : StrictFactorCocycle S mY G) (ν : Measure (Y × V)) where
  Fiber : Type u
  [groupFiber : Group Fiber]
  [metricFiber : MetricSpace Fiber]
  [topologicalGroupFiber : IsTopologicalGroup Fiber]
  [compactFiber : CompactSpace Fiber]
  [measurableFiber : MeasurableSpace Fiber]
  [borelFiber : BorelSpace Fiber]
  cocycle : StrictFactorCocycle S mY Fiber
  observe : Y × Fiber → V
  ergodic : Ergodic (fun z : Y × Fiber => (S.shift 1 z.1,cocycle.val 1 z.1 * z.2))
    (η.prod (compactHaarProbability Fiber))
  projects : MeasurePreserving (fun z => (z.1,observe z)) (η.prod (compactHaarProbability Fiber)) ν
  time : ∀ k, ∀ᵐ z ∂η.prod (compactHaarProbability Fiber),
    observe (S.shift k z.1,cocycle.val k z.1 * z.2) = C.val k z.1 • observe z

instance HaarCoordinateCover.groupFiberInstance.{proofLevel2, proofLevel3, proofLevel4} :
    {Y : Type proofLevel2} → {G : Type proofLevel3} → {V : Type proofLevel4} → [_mY : MeasurableSpace Y] → [_inst : MeasurableSpace G] → [_inst_1 : Group G] → [_inst_2 : MeasurableSpace V] → [_inst_3 : SMul G V] → {η : MeasureTheory.Measure Y} → {S : StationaryIntAction Y η} → {C : StrictFactorCocycle S _mY G} → {ν : MeasureTheory.Measure (Y × V)} → (self : HaarCoordinateCover S C ν) → Group self.Fiber := @HaarCoordinateCover.groupFiber
instance HaarCoordinateCover.metricFiberInstance.{proofLevel2, proofLevel3, proofLevel4} :
    {Y : Type proofLevel2} → {G : Type proofLevel3} → {V : Type proofLevel4} → [_mY : MeasurableSpace Y] → [_inst : MeasurableSpace G] → [_inst_1 : Group G] → [_inst_2 : MeasurableSpace V] → [_inst_3 : SMul G V] → {η : MeasureTheory.Measure Y} → {S : StationaryIntAction Y η} → {C : StrictFactorCocycle S _mY G} → {ν : MeasureTheory.Measure (Y × V)} → (self : HaarCoordinateCover S C ν) → MetricSpace self.Fiber := @HaarCoordinateCover.metricFiber
instance HaarCoordinateCover.topologicalGroupFiberInstance.{proofLevel2, proofLevel3, proofLevel4} :
    ∀ {Y : Type proofLevel2} {G : Type proofLevel3} {V : Type proofLevel4} [_mY : MeasurableSpace Y] [_inst : MeasurableSpace G] [_inst_1 : Group G] [_inst_2 : MeasurableSpace V] [_inst_3 : SMul G V] {η : MeasureTheory.Measure Y} {S : StationaryIntAction Y η} {C : StrictFactorCocycle S _mY G} {ν : MeasureTheory.Measure (Y × V)} (self : HaarCoordinateCover S C ν), IsTopologicalGroup self.Fiber := @HaarCoordinateCover.topologicalGroupFiber
instance HaarCoordinateCover.compactFiberInstance.{proofLevel2, proofLevel3, proofLevel4} :
    ∀ {Y : Type proofLevel2} {G : Type proofLevel3} {V : Type proofLevel4} [_mY : MeasurableSpace Y] [_inst : MeasurableSpace G] [_inst_1 : Group G] [_inst_2 : MeasurableSpace V] [_inst_3 : SMul G V] {η : MeasureTheory.Measure Y} {S : StationaryIntAction Y η} {C : StrictFactorCocycle S _mY G} {ν : MeasureTheory.Measure (Y × V)} (self : HaarCoordinateCover S C ν), CompactSpace self.Fiber := @HaarCoordinateCover.compactFiber
instance HaarCoordinateCover.measurableFiberInstance.{proofLevel2, proofLevel3, proofLevel4} :
    {Y : Type proofLevel2} → {G : Type proofLevel3} → {V : Type proofLevel4} → [_mY : MeasurableSpace Y] → [_inst : MeasurableSpace G] → [_inst_1 : Group G] → [_inst_2 : MeasurableSpace V] → [_inst_3 : SMul G V] → {η : MeasureTheory.Measure Y} → {S : StationaryIntAction Y η} → {C : StrictFactorCocycle S _mY G} → {ν : MeasureTheory.Measure (Y × V)} → (self : HaarCoordinateCover S C ν) → MeasurableSpace self.Fiber := @HaarCoordinateCover.measurableFiber
instance HaarCoordinateCover.borelFiberInstance.{proofLevel2, proofLevel3, proofLevel4} :
    ∀ {Y : Type proofLevel2} {G : Type proofLevel3} {V : Type proofLevel4} [_mY : MeasurableSpace Y] [_inst : MeasurableSpace G] [_inst_1 : Group G] [_inst_2 : MeasurableSpace V] [_inst_3 : SMul G V] {η : MeasureTheory.Measure Y} {S : StationaryIntAction Y η} {C : StrictFactorCocycle S _mY G} {ν : MeasureTheory.Measure (Y × V)} (self : HaarCoordinateCover S C ν), BorelSpace self.Fiber := @HaarCoordinateCover.borelFiber

variable {X Y V : Type*} {G : Type u} [MeasurableSpace X] [StandardBorelSpace X]
  [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MetricSpace V] [CompactSpace V]
  [MeasurableSpace V] [BorelSpace V] [MulAction G V] [ContinuousSMul G V] [Nonempty V]
  {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure Y} [IsProbabilityMeasure η]

/-- Every compact coordinate factor of an ergodic standard Borel system is
covered, over its prescribed base, by an ergodic compact *group* skew product.
The cover reproduces the original observables before the orbit gauge. -/
theorem exists_ergodic_haar_coordinate_cover (T : StationaryIntAction X μ) (S : StationaryIntAction Y η)
    (hT : Ergodic (T.shift 1) μ) {π : X → Y} (hp : MeasurePreserving π μ η)
    (hπ : ∀ k x, π (T.shift k x) = S.shift k (π x)) {u : X → V} (hu : Measurable u)
    (C : StrictFactorCocycle S mY G) (he : ∀ k, ∀ᵐ x ∂μ, u (T.shift k x) = C.val k (π x) • u x) :
    Nonempty (HaarCoordinateCover.{u} S C (μ.map (fun x => (π x,u x)))) := by
  obtain ⟨b,hb,H,hH,v,hj,hstab⟩ := exists_homogeneous_coordinate_law T S hT hp hπ hu C he
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let w (x : X) := (b (π x))⁻¹ • u x
  have hw : Measurable w := (hb.comp hp.measurable).inv.smul hu
  let C' := C.gauge (fun k => (S.preserves k).measurable) b hb
  have he' : ∀ᵐ x ∂μ, w (T.shift 1 x) = C'.val 1 (π x) • w x := by
    filter_upwards [he 1] with x hx
    simp [w,C',StrictFactorCocycle.gauge,hπ,hx,mul_smul]
  obtain ⟨D,hD,ρ,hρ,hproj,hbase⟩ := exists_ergodic_orbit_lift T S hT hp (hπ 1) hw C' H hH v hstab he' hj
  obtain ⟨K,hK,L,d,t,hd,hjmp,_,hL,hjtime⟩ := exists_haar_component_model S D ρ.toMeasure hbase hρ
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let j (z : Y × K) := (z.1,d z.1 * (z.2 : H) * t)
  let p (z : Y × H) := (z.1,(z.2 : G) • v)
  have hp' : MeasurePreserving p ρ.toMeasure (η.prod (closedOrbitLaw H hH v)) := ⟨
    measurable_fst.prodMk ((measurable_subtype_coe.comp measurable_snd).smul measurable_const),hproj⟩
  let undo (z : Y × V) := (z.1,b z.1 • z.2)
  have hundo : Measurable undo := measurable_fst.prodMk ((hb.comp measurable_fst).smul measurable_snd)
  have hundo' : MeasurePreserving undo (η.prod (closedOrbitLaw H hH v)) (μ.map (fun x => (π x,u x))) := by
    refine ⟨hundo,?_⟩
    rw [←hj,Measure.map_map hundo (hp.measurable.prodMk hw)]
    apply congrArg (fun f => μ.map f)
    exact funext fun x => Prod.ext rfl (smul_inv_smul _ _)
  let readout (z : Y × K) := (undo (p (j z))).2
  refine ⟨{ Fiber := K, cocycle := L, observe := readout, ergodic := hL,
            projects := hundo'.comp (hp'.comp hjmp), time := ?_ }⟩
  intro k
  filter_upwards [hjtime k,(measurePreserving_fst (μ := η) (ν := closedSubgroupHaar K hK)).quasiMeasurePreserving.ae (hD k)] with z ht hd'
  change j (S.shift k z.1,L.val k z.1 * z.2) = (S.shift k (j z).1,D.val k (j z).1 * (j z).2) at ht
  change (undo (p (j (S.shift k z.1,L.val k z.1 * z.2)))).2 = C.val k z.1 • readout z
  rw [ht]
  change b (S.shift k z.1) • (((D.val k z.1 : G) * ((j z).2 : G)) • v) = C.val k z.1 • (b z.1 • (((j z).2 : G) • v))
  change (D.val k z.1 : G) = (b (S.shift k z.1))⁻¹ * C.val k z.1 * b z.1 at hd'
  rw [hd']
  simp [mul_smul]

end

end OddLogChowla

end
