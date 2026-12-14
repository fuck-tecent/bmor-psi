import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTorusMonomialLocalSection
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRotationLiftGroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Complex.Circle
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHorizontalReductionInheritance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCornerFactorMaps
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRelativeCompactOrbitModel
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRestrictedPairCosetOrbits

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {H B V : Type*} [Group H] [TopologicalSpace H] [SecondCountableTopology H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [CommGroup V] [MetricSpace V] [IsTopologicalGroup V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
  (p : H →* B) (e : p.ker →* V) (z : V →* p.ker)
  [MeasurableSpace (H ⧸ liftOriginLattice p e)] [BorelSpace (H ⧸ liftOriginLattice p e)]

omit [MetricSpace B] [BorelSpace B] [IsTopologicalGroup B] [CompactSpace B] [IsTopologicalGroup V] [CompactSpace V] in
theorem measurable_liftCosetCoordinates (hzc : Continuous z) (j : B → H) (hj : Measurable j) :
    Measurable (liftCosetCoordinates p e z j) :=
  QuotientGroup.continuous_mk.measurable.comp (((continuous_subtype_val.comp hzc).measurable.comp measurable_snd).mul
    (hj.comp measurable_fst)).inv

omit [IsTopologicalGroup B] [IsTopologicalGroup V] in
/-- The coset parametrization has a Borel inverse even when the section
is merely Borel. This is the measurable bijection theorem applied to
the explicit algebraic bijection onto the non-normal quotient. -/
theorem liftCoset_measurable_equiv [MeasurableSpace.CountablySeparated (H ⧸ liftOriginLattice p e)]
    (hz : LeftInverse e z) (hzc : Continuous z) (j : B → H) (hj : Measurable j) (hr : RightInverse j p) :
    ∃ E : (B × V) ≃ᵐ (H ⧸ liftOriginLattice p e), ∀ w, E w = liftCosetCoordinates p e z j w := by
  have h := liftCosetCoordinates_bijective p e z hz j hr
  have hm := measurable_liftCosetCoordinates p e z hzc j hj
  have he := hm.measurableEmbedding h.injective
  exact ⟨⟨⟨_,he.invFun,he.leftInverse_invFun,he.leftInverse_invFun.rightInverse_of_surjective h.surjective⟩,hm,he.measurable_invFun⟩,fun _ => rfl⟩

/-- The pushforward of base Haar times fiber Haar is invariant under all
left translations of the coset space. The section increment changes each
fiber by a Haar-preserving translation. -/
theorem liftCoset_invariant (hz : LeftInverse e z) (hzc : Continuous z) (he : Continuous e)
    (j : B → H) (hj : Measurable j) (hr : RightInverse j p) (g : H) :
    let ρ := (compactHaarProbability B).prod (compactHaarProbability V)
    let ν := ρ.map (liftCosetCoordinates p e z j)
    MeasurePreserving (fun q : H ⧸ liftOriginLattice p e => g⁻¹ • q) ν ν := by
  let ρ := (compactHaarProbability B).prod (compactHaarProbability V)
  let π := liftCosetCoordinates p e z j
  let k := liftCosetIncrement p j hr g
  have hk : Measurable k := ((hj.mul measurable_const).mul ((hj.comp (measurable_mul_const (p g))).inv)).subtype_mk
  let U (w : B × V) := (w.1*p g,w.2*e (k w.1))
  have hU : MeasurePreserving U ρ ρ := (measurePreserving_mul_right (compactHaarProbability B) (p g)).skew_product
    (measurable_snd.mul (he.measurable.comp (hk.comp measurable_fst))) (ae_of_all _ (fun y =>
      (measurePreserving_mul_right (compactHaarProbability V) (e (k y))).map_eq))
  have hπ := measurable_liftCosetCoordinates p e z hzc j hj
  let τ (q : H ⧸ liftOriginLattice p e) := g⁻¹ • q
  have ht : Measurable τ := (continuous_const_smul g⁻¹).measurable
  have htπ : τ ∘ π = π ∘ U := funext fun w => liftCosetCoordinates_translation p e z hz j hr g w.1 w.2
  refine ⟨ht,?_⟩
  change (ρ.map π).map τ = ρ.map π
  rw [Measure.map_map ht hπ,htπ,←Measure.map_map hπ hU.measurable,hU.map_eq]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set
open scoped commutatorElement

variable {H B V : Type*} [Group H] [CommGroup B] [CommGroup V] (p : H →* B)
  (e : p.ker →* V) (j : B → H) (hr : RightInverse j p)

def horizontalKernelCommutator (g h : H) : p.ker :=
  ⟨⁅g,h⁆,by change p ⁅g,h⁆ = 1; rw [map_commutatorElement,(Commute.all _ _).commutator_eq]⟩

/-- The increment of a Borel section satisfies the group law at every
base point, including points lying in a Haar-null orbit coset. -/
theorem lift_increment_mul (g h : H) (x : B) :
    liftCosetIncrement p j hr (g*h) x =
      liftCosetIncrement p j hr g x * liftCosetIncrement p j hr h (x*p g) := by
  apply Subtype.ext
  change j x*(g*h)*(j (x*p (g*h)))⁻¹ =
    (j x*g*(j (x*p g))⁻¹)*(j (x*p g)*h*(j ((x*p g)*p h))⁻¹)
  rw [map_mul,←mul_assoc x]
  group

theorem lift_increment_central (c : p.ker) (hc : c.val ∈ Subgroup.center H) (x : B) :
    liftCosetIncrement p j hr c.val x = c := by
  apply Subtype.ext
  change j x*c.val*(j (x*p c.val))⁻¹ = c.val
  rw [show p c.val = 1 from c.property,mul_one,Subgroup.mem_center_iff.mp hc (j x),mul_inv_cancel_right]

/-- With right increments, the scalar obtained by interchanging first
h then g with first g then h is the character of [h,g]. -/
theorem lift_increment_square (g h : H) (hc : ⁅h,g⁆ ∈ Subgroup.center H) (x : B) :
    e (liftCosetIncrement p j hr g (x*p h)) * e (liftCosetIncrement p j hr h x) =
      e (horizontalKernelCommutator p h g) *
        (e (liftCosetIncrement p j hr h (x*p g)) * e (liftCosetIncrement p j hr g x)) := by
  let c := horizontalKernelCommutator p h g
  have hg : h*g = c.val*(g*h) := by change h*g = ⁅h,g⁆*(g*h); rw [commutatorElement_def]; group
  have hb : x*p c.val = x := by rw [show p c.val = 1 from c.property,mul_one]
  calc
    _ = e (liftCosetIncrement p j hr (h*g) x) := by rw [lift_increment_mul,map_mul,mul_comm]
    _ = e c * e (liftCosetIncrement p j hr (g*h) x) := by
      rw [hg,lift_increment_mul,map_mul,lift_increment_central p j hr c hc,hb]
    _ = _ := by rw [lift_increment_mul,map_mul,mul_comm (e (liftCosetIncrement p j hr g x))]

theorem kernel_commutator_dilated (h₂ : commutator H ≤ Subgroup.center H) (g h : H) (n : ℕ) :
    horizontalKernelCommutator p (g^n) (h^n) = (horizontalKernelCommutator p g h)^(n*n) := by
  apply Subtype.ext
  change ⁅g^n,h^n⁆ = ⁅g,h⁆^(n*n)
  have hc (a b t : H) : Commute t ⁅a,b⁆ := Subgroup.mem_center_iff.mp (h₂
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))) t
  rw [←(hc (g^n) h h).commutatorElement_pow_right,←(hc g h g).commutatorElement_pow_left,←pow_mul]

/-- Evaluation on the two square-dilated fiber coordinates. -/
noncomputable def squaredFiberPhase (p₁ p₂ : ℕ) (ψ : (V × V) →* Circle) : p.ker →* Circle :=
  ψ.comp (((powMonoidHom (p₁*p₁)).prod (powMonoidHom (p₂*p₂))).comp e)

def pairIncrementPhase (p₁ p₂ : ℕ) (ψ : (V × V) →* Circle) (g : H) (y : B × B) : Circle :=
  ψ (e (liftCosetIncrement p j hr (g^p₁) y.1),e (liftCosetIncrement p j hr (g^p₂) y.2))

def pairBaseShift (p₁ p₂ : ℕ) (g : H) (y : B × B) : B × B := (y.1*p (g^p₁),y.2*p (g^p₂))

/-- The commutator square for the two actual powered lifts is valid on
every point of the product base and hence on each horizontal orbit. -/
theorem pair_increment_square (h₂ : commutator H ≤ Subgroup.center H) (p₁ p₂ : ℕ) (ψ : (V × V) →* Circle)
    (g h : H) (y : B × B) :
    pairIncrementPhase p e j hr p₁ p₂ ψ g (pairBaseShift p p₁ p₂ h y) * pairIncrementPhase p e j hr p₁ p₂ ψ h y =
      squaredFiberPhase p e p₁ p₂ ψ (horizontalKernelCommutator p h g) *
        (pairIncrementPhase p e j hr p₁ p₂ ψ h (pairBaseShift p p₁ p₂ g y) * pairIncrementPhase p e j hr p₁ p₂ ψ g y) := by
  have h (n : ℕ) (x : B) := lift_increment_square p e j hr (g^n) (h^n)
    (h₂ (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))) x
  have h₁ := h p₁ y.1
  have h₂' := h p₂ y.2
  simp only [kernel_commutator_dilated p h₂,map_pow] at h₁ h₂'
  unfold pairIncrementPhase squaredFiberPhase
  simp only [MonoidHom.comp_apply,MonoidHom.prod_apply,powMonoidHom_apply,←map_mul]
  apply congrArg ψ
  apply Prod.ext
  · simpa only [pairBaseShift,Prod.fst_mul,map_pow] using h₁
  · simpa only [pairBaseShift,Prod.snd_mul,map_pow] using h₂'

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set

variable {H B V : Type*} [Group H] [CommGroup B] [CommGroup V] (p : H →* B) (e : p.ker →* V)

/-- The horizontal projection on the non-normal quotient. Inverting the
representative is dictated by the convention for the forward lift. -/
def cosetHorizontal (q : H ⧸ liftOriginLattice p e) : B :=
  Quotient.liftOn' q (fun g : H => (p g)⁻¹) (by
    intro g h hgh
    obtain ⟨c,_,hc⟩ := QuotientGroup.leftRel_apply.mp hgh
    have hbase : p (g⁻¹*h) = 1 := hc ▸ c.property
    rw [map_mul,map_inv,inv_mul_eq_one] at hbase
    rw [hbase])

theorem continuous_cosetHorizontal [TopologicalSpace H] [TopologicalSpace B] [IsTopologicalGroup B]
    (hp : Continuous p) : Continuous (cosetHorizontal p e) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hp.inv

theorem cosetHorizontal_translation (g : H) (x : H ⧸ liftOriginLattice p e) :
    cosetHorizontal p e (g⁻¹ • x) = cosetHorizontal p e x * p g := by
  induction x using Quotient.inductionOn' with
  | _ h =>
    change (p (g⁻¹*h))⁻¹ = (p h)⁻¹*p g
    rw [map_mul,map_inv,mul_inv_rev,inv_inv]

theorem cosetHorizontal_coordinates (z : V →* p.ker) (j : B → H) (hr : RightInverse j p) (y : B × V) :
    cosetHorizontal p e (liftCosetCoordinates p e z j y) = y.1 := by
  change (p (((z y.2).val*j y.1)⁻¹))⁻¹ = y.1
  rw [map_inv,inv_inv,map_mul,show p (z y.2).val = 1 from (z y.2).property,one_mul,hr]

variable {Q : Type*} [MulAction H Q]

def poweredPairStep (τ : H) (r s : ℕ) (x : Q × Q) : Q × Q := ((τ^r)⁻¹ • x.1,(τ^s)⁻¹ • x.2)

theorem poweredPairStep_iterate (τ : H) (r s n : ℕ) (x : Q × Q) :
    (poweredPairStep τ r s)^[n] x = poweredPairStep (τ^n) r s x := by
  induction n generalizing x with
  | zero => simp [poweredPairStep]
  | succ n ih =>
    rw [iterate_succ_apply,ih]
    have h (k : ℕ) : ((τ^n)^k)⁻¹ * (τ^k)⁻¹ = ((τ^(n+1))^k)⁻¹ := by
      rw [←mul_inv_rev,←pow_mul,←pow_mul,←pow_add]
      congr 2
      ring
    apply Prod.ext <;> dsimp [poweredPairStep] <;> rw [←mul_smul,h]

theorem continuous_poweredPairStep [TopologicalSpace Q] [ContinuousConstSMul H Q] (τ : H) (r s : ℕ) :
    Continuous (poweredPairStep (Q := Q) τ r s) :=
  ((continuous_const_smul _).comp continuous_fst).prodMk ((continuous_const_smul _).comp continuous_snd)

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set MeasureTheory Filter
open scoped Topology

noncomputable section

variable {H B V : Type*} [Group H] [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B]
    [MeasurableSpace B] [BorelSpace B] [CommGroup V] (p : H →* B)

def poweredBaseParam (r s : ℕ) (b : B × B) : C(B,B × B) :=
  ⟨fun v => (b.1*v^r,b.2*v^s),(continuous_const.mul (continuous_id.pow r)).prodMk (continuous_const.mul (continuous_id.pow s))⟩

def poweredBaseLaw (r s : ℕ) (b : B × B) : Measure (B × B) := (compactHaarProbability B).map (poweredBaseParam r s b)

instance (r s : ℕ) (b : B × B) : IsProbabilityMeasure (poweredBaseLaw r s b) :=
  (Measure.isProbabilityMeasure_map_iff (poweredBaseParam r s b).continuous.measurable.aemeasurable).mpr inferInstance

omit [CompactSpace B] [MeasurableSpace B] [BorelSpace B] in
theorem continuous_pairBaseShift (r s : ℕ) (g : H) : Continuous (pairBaseShift p r s g) :=
  (continuous_fst.mul continuous_const).prodMk (continuous_snd.mul continuous_const)

omit [CompactSpace B] [MeasurableSpace B] [BorelSpace B] in
theorem poweredBaseParam_semiconj (r s : ℕ) (b : B × B) (g : H) :
    Semiconj (poweredBaseParam r s b) (fun x => p g*x) (pairBaseShift p r s g) := by
  intro x
  apply Prod.ext <;> dsimp [poweredBaseParam,pairBaseShift] <;> rw [mul_pow,map_pow] <;> ac_rfl

theorem poweredBaseLaw_preserves (r s : ℕ) (b : B × B) (g : H) :
    MeasurePreserving (pairBaseShift p r s g) (poweredBaseLaw r s b) (poweredBaseLaw r s b) :=
  (show MeasurePreserving (poweredBaseParam r s b) (compactHaarProbability B) (poweredBaseLaw r s b) from
    ⟨(poweredBaseParam r s b).continuous.measurable,rfl⟩).of_semiconj (measurePreserving_mul_left _ (p g))
    (poweredBaseParam_semiconj p r s b g) (continuous_pairBaseShift p r s g).measurable

theorem poweredBaseLaw_ergodic (r s : ℕ) (b : B × B) (τ : H) (ha : Ergodic (fun x => p τ*x) (compactHaarProbability B)) :
    Ergodic (pairBaseShift p r s τ) (poweredBaseLaw r s b) :=
  ergodic_ae_factor (show MeasurePreserving (poweredBaseParam r s b) (compactHaarProbability B) (poweredBaseLaw r s b) from
    ⟨(poweredBaseParam r s b).continuous.measurable,rfl⟩) ha (continuous_pairBaseShift p r s τ).measurable
    (ae_of_all _ (poweredBaseParam_semiconj p r s b τ))

variable [TopologicalSpace H] [IsTopologicalGroup H] (e : p.ker →* V)

def pairCosetHorizontal (hp : Continuous p) :
    C((H ⧸ liftOriginLattice p e) × (H ⧸ liftOriginLattice p e),B × B) :=
  ⟨fun x => (cosetHorizontal p e x.1,cosetHorizontal p e x.2),
    ((continuous_cosetHorizontal p e hp).comp continuous_fst).prodMk ((continuous_cosetHorizontal p e hp).comp continuous_snd)⟩

omit [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [IsTopologicalGroup H] in
theorem poweredPairStep_horizontal (hp : Continuous p) (r s : ℕ) (g : H)
    (x : (H ⧸ liftOriginLattice p e) × (H ⧸ liftOriginLattice p e)) :
    pairCosetHorizontal p e hp (poweredPairStep g r s x) = pairBaseShift p r s g (pairCosetHorizontal p e hp x) :=
  Prod.ext (cosetHorizontal_translation p e _ _) (cosetHorizontal_translation p e _ _)

variable [CompactSpace (H ⧸ liftOriginLattice p e)] [T2Space (H ⧸ liftOriginLattice p e)]
    [SecondCountableTopology (H ⧸ liftOriginLattice p e)] [MeasurableSpace (H ⧸ liftOriginLattice p e)] [BorelSpace (H ⧸ liftOriginLattice p e)]

theorem coset_pair_subsequence (hp : Continuous p) (τ : H) (ha : Ergodic (fun x => p τ*x) (compactHaarProbability B))
    (r s : ℕ) (x : (H ⧸ liftOriginLattice p e) × (H ⧸ liftOriginLattice p e)) (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) :
    let T := poweredPairStep (Q := H ⧸ liftOriginLattice p e) τ r s
    let π := pairCosetHorizontal p e hp
    ∃ (v : ℕ → ℕ) (ν : ProbabilityMeasure ((H ⧸ liftOriginLattice p e) × (H ⧸ liftOriginLattice p e))),
      StrictMono v ∧ MeasurePreserving T (ν : Measure _) ν ∧ MeasurePreserving π (ν : Measure _) (poweredBaseLaw r s (π x)) ∧
      ∀ f : C(_,ℝ), Tendsto (fun j => integerMean (u (v j)) (fun n => f (T^[n] x))) atTop (𝓝 (∫ y, f y ∂(ν : Measure _))) := by
  intro T π
  obtain ⟨v,ν,hv,hν,_,ht⟩ := integer_orbit_subsequence T (continuous_poweredPairStep τ r s) x u hu
  refine ⟨v,ν,hv,hν,?_,ht⟩
  apply orbit_factor_haar_marginal (p τ) ha 1 (poweredBaseParam r s (π x)) π (fun n => T^[n] x) _ ν (u ∘ v)
    (hu.comp hv.tendsto_atTop) ht
  intro n
  rw [mul_left_iterate_apply_one]
  change pairCosetHorizontal p e hp ((poweredPairStep τ r s)^[n] x) = _
  rw [poweredPairStep_iterate,poweredPairStep_horizontal]
  simp [pairBaseShift,poweredBaseParam,π]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function

noncomputable section

variable {K : Type*} [CommGroup K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

private theorem range_rightCoset_of_mem {G : Type*} [Group G] (D : Subgroup G) {b z : G}
    (hz : z ∈ Set.range (fun d : D => d.val*b)) :
    Set.range (fun d : D => d.val*b) = Set.range (fun d : D => d.val*z) := by
  obtain ⟨k,rfl⟩ := hz
  ext y
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨g*k⁻¹,?_⟩
    change (g.val*k.val⁻¹)*(k.val*b) = g.val*b
    rw [mul_assoc,inv_mul_cancel_left]
  · rintro ⟨g,rfl⟩
    exact ⟨g*k,mul_assoc _ _ _⟩

/-- Rebase the horizontal Haar marginal at any one point of its support.
The subgroup is the actual powered image, including for noncoprime p,q. -/
theorem poweredBaseLaw_support (p q : ℕ) (b : K × K) {z : K × K} (hz : z ∈ (poweredBaseLaw p q b).support) :
    let D := ((powMonoidHom p : K →* K).prod (powMonoidHom q)).range
    (poweredBaseLaw p q b).support = Set.range (fun d : D => d.val*z) := by
  let d := (powMonoidHom p : K →* K).prod (powMonoidHom q)
  let D := d.range
  have he : (poweredBaseLaw p q b).support = Set.range (fun g : D => g.val*b) := by
    change ((compactHaarProbability K).map (poweredBaseParam p q b)).support = _
    rw [compact_image_measure_support,Measure.support_eq_univ,image_univ]
    ext y
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨⟨d v,⟨v,rfl⟩⟩,Prod.ext (mul_comm _ _) (mul_comm _ _)⟩
    · rintro ⟨⟨_,⟨v,rfl⟩⟩,rfl⟩
      exact ⟨v,Prod.ext (mul_comm _ _) (mul_comm _ _)⟩
  exact he.trans (range_rightCoset_of_mem D (he ▸ hz))

/-- An arbitrary support point of the actual law can be used as origin
when its continuous horizontal factor is the powered Haar marginal. -/
theorem projected_powered_support_at {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (π : C(X,K × K)) (p q : ℕ) (b : K × K)
    (hπ : μ.map π = poweredBaseLaw p q b) {x : X} (hx : x ∈ μ.support) :
    let D := ((powMonoidHom p : K →* K).prod (powMonoidHom q)).range
    (μ.map π).support = Set.range (fun g : D => g.val*π x) := by
  have hmem : π x ∈ (μ.map π).support := compact_image_measure_support μ π ▸ mem_image_of_mem π hx
  rw [hπ] at hmem ⊢
  exact poweredBaseLaw_support p q b hmem

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Filter Topology MeasureTheory

noncomputable section

variable {G K X : Type*} [Group G] [TopologicalSpace G] [CommGroup K] [MetricSpace K]
  [CompactSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [MulAction G X]

/-- The horizontal subgroup of the actual powered pair law is the entire
powered diagonal, including all of its finite components. -/
theorem HasHomogeneousPoweredLaws.horizontal_image {a : G} {x : X} (h : HasHomogeneousPoweredLaws a x)
    (b : G →* K) (π : C(X,K)) (he : ∀ g, π (g • x) = b g * π x)
    (ha : Ergodic (fun y => b a*y) (compactHaarProbability K)) (p q : ℕ) :
    ∃ (S : Subgroup (G × G)) (μ : ProbabilityMeasure (X × X)), SigmaCompactSpace S ∧ (a^p,a^q) ∈ S ∧
      S.map (b.prodMap b) = ((powMonoidHom p : K →* K).prod (powMonoidHom q)).range ∧
      (∀ g ∈ S, MeasurePreserving (fun z : X × X => (g.1 • z.1,g.2 • z.2)) μ.toMeasure μ.toMeasure) ∧
      ∀ F : C(X × X,ℝ), Tendsto (fun N => integerMean N (fun k => F (a^(p*k) • x,a^(q*k) • x)))
        atTop (𝓝 (∫ z, F z ∂μ.toMeasure)) := by
  obtain ⟨S,μ,hσ,hat,hs,hm,hl⟩ := h p q
  let _ := independentPairAction G X
  let F : C(X × X,K × K) := ⟨Prod.map π π,π.continuous.prodMap π.continuous⟩
  let z (k : ℕ) := (a^(p*k) • x,a^(q*k) • x)
  let c := (π x,π x)
  have hproj : MeasurePreserving F μ.toMeasure (poweredBaseLaw p q c) :=
    orbit_factor_haar_marginal (b a) ha 1 (poweredBaseParam p q c) F z (by
      intro k
      rw [mul_left_iterate_apply_one]
      change (π (a^(p*k) • x),π (a^(q*k) • x)) = (π x*((b a)^k)^p,π x*((b a)^k)^q)
      rw [he,he,map_pow,map_pow,←pow_mul,←pow_mul,Nat.mul_comm k p,Nat.mul_comm k q,mul_comm (π x),mul_comm (π x)])
      μ id tendsto_id hl
  have hmem : (x,x) ∈ μ.toMeasure.support := hs ▸ ⟨1,Prod.ext (one_smul G _) (one_smul G _)⟩
  exact ⟨S,μ,hσ,hat,subgroup_image_of_homogeneous_support μ.toMeasure F (b.prodMap b) S _ (x,x)
    (fun g => Prod.ext (he g.1) (he g.2)) hs (projected_powered_support_at μ.toMeasure F p q c hproj.map_eq hmem),hm,hl⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function

noncomputable section

variable {B V Q : Type*} [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace Q]

/-- Put the two base coordinates first in a pair of strict coset charts. -/
def pairCosetChart (E : (B × V) ≃ᵐ Q) : (Q × Q) ≃ᵐ ((B × B) × (V × V)) where
  toFun x := (((E.symm x.1).1,(E.symm x.2).1),((E.symm x.1).2,(E.symm x.2).2))
  invFun t := (E (t.1.1,t.2.1),E (t.1.2,t.2.2))
  left_inv x := by simp
  right_inv t := by simp
  measurable_toFun := (((E.symm.measurable.comp measurable_fst).fst.prodMk (E.symm.measurable.comp measurable_snd).fst).prodMk
    ((E.symm.measurable.comp measurable_fst).snd.prodMk (E.symm.measurable.comp measurable_snd).snd))
  measurable_invFun := (E.measurable.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    (E.measurable.comp (measurable_fst.snd.prodMk measurable_snd.snd))

variable {H : Type*} [Group H] [CommGroup B] [CommGroup V] (p : H →* B) (e : p.ker →* V) (z : V →* p.ker)
  (hz : LeftInverse e z) (j : B → H) (hr : RightInverse j p) [MeasurableSpace (H ⧸ liftOriginLattice p e)]
  (E : (B × V) ≃ᵐ (H ⧸ liftOriginLattice p e)) (hE : ∀ w, E w = liftCosetCoordinates p e z j w)

include hE hr in
theorem cosetChart_fst (x : H ⧸ liftOriginLattice p e) : (E.symm x).1 = cosetHorizontal p e x := by
  have h := cosetHorizontal_coordinates p e z j hr (E.symm x)
  rw [←hE,E.apply_symm_apply] at h
  exact h.symm

include hE hz hr in
theorem cosetChart_translate (g : H) (x : H ⧸ liftOriginLattice p e) :
    E.symm (g⁻¹ • x) = ((E.symm x).1*p g,(E.symm x).2*e (liftCosetIncrement p j hr g (E.symm x).1)) := by
  apply E.injective
  rw [E.apply_symm_apply,hE]
  have h := liftCosetCoordinates_translation p e z hz j hr g (E.symm x).1 (E.symm x).2
  simpa only [Prod.mk.eta,←hE,E.apply_symm_apply] using h

include hE hz hr in
theorem pairChart_fiber_translate (g : H) (r s : ℕ) (x : (H ⧸ liftOriginLattice p e) × (H ⧸ liftOriginLattice p e)) :
    (pairCosetChart E (poweredPairStep g r s x)).2 = (pairCosetChart E x).2 *
      (e (liftCosetIncrement p j hr (g^r) (pairCosetChart E x).1.1),e (liftCosetIncrement p j hr (g^s) (pairCosetChart E x).1.2)) := by
  apply Prod.ext
  · exact congrArg (fun v : B × V => v.2) (cosetChart_translate p e z hz j hr E hE (g^r) x.1)
  · exact congrArg (fun v : B × V => v.2) (cosetChart_translate p e z hz j hr E hE (g^s) x.2)

def pairCentralStep (d : V × V) (x : (H ⧸ liftOriginLattice p e) × (H ⧸ liftOriginLattice p e)) :
    (H ⧸ liftOriginLattice p e) × (H ⧸ liftOriginLattice p e) := ((z d.1).val⁻¹ • x.1,(z d.2).val⁻¹ • x.2)

include hE hz hr in
theorem pairChart_central (hc : ∀ v, (z v).val ∈ Subgroup.center H) (d : V × V)
    (x : (H ⧸ liftOriginLattice p e) × (H ⧸ liftOriginLattice p e)) :
    pairCosetChart E (pairCentralStep p e z d x) = ((pairCosetChart E x).1,(pairCosetChart E x).2*d) := by
  have h (v : V) (y : H ⧸ liftOriginLattice p e) : E.symm ((z v).val⁻¹ • y) = ((E.symm y).1,(E.symm y).2*v) := by
    rw [cosetChart_translate p e z hz j hr E hE,show p (z v).val = 1 from (z v).property,mul_one,
      lift_increment_central p j hr _ (hc v),hz]
  change ((((E.symm ((z d.1).val⁻¹ • x.1)).1,(E.symm ((z d.2).val⁻¹ • x.2)).1),
    ((E.symm ((z d.1).val⁻¹ • x.1)).2,(E.symm ((z d.2).val⁻¹ • x.2)).2))) = _
  rw [h,h]
  rfl

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function MeasureTheory

noncomputable section

/-- A strict measurable integer action preserves a given measure at
every time as soon as its generator preserves that measure. -/
def stationaryOfGenerator {X : Type*} [MeasurableSpace X] (μ : Measure X) (F : ℤ → X → X)
    (h0 : ∀ x, F 0 x = x) (hadd : ∀ k l x, F (k+l) x = F k (F l x))
    (hm : ∀ k, Measurable (F k)) (h : MeasurePreserving (F 1) μ μ) : StationaryIntAction X μ where
  shift := F
  shift_zero := h0
  shift_add := hadd
  preserves k := by
    have hnat (n : ℕ) : MeasurePreserving (F n) μ μ := by
      induction n with
      | zero => simpa only [Nat.cast_zero,show F 0 = id from funext h0] using MeasurePreserving.id μ
      | succ n ih =>
        rw [Nat.cast_succ,show F ((n:ℤ)+1) = F n ∘ F 1 from funext (hadd _ _)]
        exact ih.comp h
    cases k with
    | ofNat n => exact hnat n
    | negSucc n =>
      let k : ℤ := n+1
      let E : X ≃ᵐ X := {
        toFun := F k
        invFun := F (-k)
        left_inv := fun x => by rw [←hadd,neg_add_cancel,h0]
        right_inv := fun x => by rw [←hadd,add_neg_cancel,h0]
        measurable_toFun := hm k
        measurable_invFun := hm (-k) }
      exact MeasurePreserving.symm E (hnat (n+1))

variable {H Q : Type*} [Group H] [MulAction H Q] [TopologicalSpace Q] [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q] [ContinuousConstSMul H Q]

/-- Integer powers of the two coset translations, under any probability
invariant for their joint time one. -/
def poweredPairAction (τ : H) (r s : ℕ) (ν : Measure (Q × Q)) (hν : MeasurePreserving (poweredPairStep τ r s) ν ν) :
    StationaryIntAction (Q × Q) ν :=
  stationaryOfGenerator ν (fun k => poweredPairStep (τ^k) r s) (by simp [poweredPairStep]) (by
    intro k l x
    have h (m : ℕ) : ((τ^(k+l))^m)⁻¹ = ((τ^k)^m)⁻¹*((τ^l)^m)⁻¹ := by
      rw [add_comm k l,zpow_add,(Commute.zpow_zpow_self τ l k).mul_pow,mul_inv_rev]
    apply Prod.ext <;> dsimp [poweredPairStep] <;> rw [h,mul_smul])
    (fun k => (continuous_poweredPairStep (τ^k) r s).measurable) (by simpa only [zpow_one] using hν)

variable {B : Type*} [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B]
    [MeasurableSpace B] [BorelSpace B]

def poweredBaseAction (p : H →* B) (τ : H) (r s : ℕ) (b : B × B) : StationaryIntAction (B × B) (poweredBaseLaw r s b) where
  shift k := pairBaseShift p r s (τ^k)
  shift_zero := by simp [pairBaseShift]
  shift_add k l y := by
    apply Prod.ext <;> dsimp [pairBaseShift] <;> simp only [map_pow,map_zpow,zpow_add,map_mul,mul_pow] <;> ac_rfl
  preserves k := poweredBaseLaw_preserves p r s b (τ^k)

end

end OddLogChowla

end
