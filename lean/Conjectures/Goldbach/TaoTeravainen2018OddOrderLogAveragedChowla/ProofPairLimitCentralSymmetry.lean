import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofJointL2Representative
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHorizontalReductionInheritance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofStationaryPairPowers
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTorusMonomialLocalSection
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSquareCharacterModes
import Mathlib.Topology.Separation.CompletelyRegular
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTwistedProductCoboundary
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

section

namespace OddLogChowla

open MeasureTheory Function Set Submodule
open scoped BoundedContinuousFunction

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

private def continuousMeanForm (μ : Measure G) [IsFiniteMeasure μ] : C(G,ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

omit [CommGroup G] [IsTopologicalGroup G] in
private theorem continuousMeanForm_apply (μ : Measure G) [IsFiniteMeasure μ] (f : C(G,ℂ)) :
    continuousMeanForm μ f = ∫ x, f x ∂μ := by
  change L1.integralCLM' ℂ (ContinuousMap.toLp 1 μ ℂ f) = _
  rw [←L1.integral_eq',L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ f)

/-- Scalar Fourier moments determine an arbitrary finite Borel measure on
a compact metrizable abelian group. Uniform density works for singular
probabilities as well. -/
theorem compact_character_measure_ext (μ ν : Measure G) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ χ : ContinuousMonoidHom G Circle, (∫ x, (χ x : ℂ) ∂μ) = ∫ x, (χ x : ℂ) ∂ν) : μ = ν := by
  have hle : (span ℂ (range (complexCharacter (G := G)))).topologicalClosure ≤
      (continuousMeanForm μ).eqLocus (continuousMeanForm ν) := by
    apply Submodule.topologicalClosure_minimal _ _ (ContinuousLinearMap.isClosed_eqLocus _ _)
    apply span_le.mpr
    rintro _ ⟨χ,rfl⟩
    change continuousMeanForm μ (complexCharacter χ) = continuousMeanForm ν (complexCharacter χ)
    rw [continuousMeanForm_apply,continuousMeanForm_apply]
    exact h χ
  rw [continuous_character_span_dense] at hle
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(G,ℂ) := ⟨fun x => (f x : ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have hg := hle (show g ∈ (⊤ : Submodule ℂ C(G,ℂ)) from Submodule.mem_top)
  change continuousMeanForm μ g = continuousMeanForm ν g at hg
  rw [continuousMeanForm_apply,continuousMeanForm_apply] at hg
  change (∫ x, (f x : ℂ) ∂μ) = ∫ x, (f x : ℂ) ∂ν at hg
  simpa only [integral_complex_ofReal,Complex.ofReal_inj] using hg

variable {B V : Type*} [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B] [CommGroup V] [MetricSpace V] [IsTopologicalGroup V] [CompactSpace V]
  [MeasurableSpace V] [BorelSpace V]

/-- Killing every nontrivial vertical Fourier moment, weighted by
horizontal characters, proves translation invariance of the same
probability. There is no extraction depending on the translation. -/
theorem fiber_translation_of_moments (μ : Measure (B × V)) [IsFiniteMeasure μ] (d : V)
    (h : ∀ (χ : ContinuousMonoidHom B Circle) (ψ : ContinuousMonoidHom V Circle), ψ d ≠ 1 →
      (∫ x, (χ x.1 : ℂ)*(ψ x.2 : ℂ) ∂μ) = 0) :
    MeasurePreserving (fun x : B × V => (x.1,x.2*d)) μ μ := by
  let T (x : B × V) := (x.1,x.2*d)
  have hT : Continuous T := continuous_fst.prodMk (continuous_snd.mul continuous_const)
  refine ⟨hT.measurable,compact_character_measure_ext _ _ (fun ξ => ?_)⟩
  let χ : ContinuousMonoidHom B Circle := ξ.comp ⟨MonoidHom.inl B V,continuous_id.prodMk continuous_const⟩
  let ψ : ContinuousMonoidHom V Circle := ξ.comp ⟨MonoidHom.inr B V,continuous_const.prodMk continuous_id⟩
  have hsplit (x : B × V) : (ξ x : ℂ) = (χ x.1 : ℂ)*(ψ x.2 : ℂ) := by
    change (ξ x : ℂ) = (ξ (x.1,1) : ℂ)*(ξ (1,x.2) : ℂ)
    rw [←Circle.coe_mul,←map_mul]
    simp
  have hstep (x : B × V) : (ξ (T x) : ℂ) = (ψ d : ℂ)*(ξ x : ℂ) := by
    have he : T x = x*(1,d) := Prod.ext (mul_one _).symm rfl
    rw [he,map_mul,Circle.coe_mul,mul_comm]
    rfl
  change (∫ x, (ξ x : ℂ) ∂μ.map T) = ∫ x, (ξ x : ℂ) ∂μ
  rw [integral_map (μ := μ) (f := fun x => (ξ x : ℂ)) hT.measurable.aemeasurable
    (show Continuous (fun x => (ξ x : ℂ)) from continuous_subtype_val.comp ξ.continuous).aestronglyMeasurable]
  simp_rw [hstep]
  rw [integral_const_mul]
  by_cases hd : ψ d = 1
  · rw [hd,Circle.coe_one,one_mul]
  · simp_rw [hsplit]
    rw [h χ ψ hd,mul_zero]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set
open scoped commutatorElement

variable {H B : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup B] [TopologicalSpace B] [T2Space B]

/-- A continuous character of the horizontal kernel annihilating the
component-component and time-component commutators vanishes on the
whole closed derived group of the reduced time group. -/
theorem reduced_derived_phase_kernel (p : H →* B) (hp : Continuous p) (φ : p.ker →* Circle) (hφ : Continuous φ)
    (h₂ : commutator H ≤ Subgroup.center H) (C : Subgroup H) (τ : H)
    (ht : ∀ u : C, φ (horizontalKernelCommutator p τ u) = 1)
    (hc : ∀ u v : C, φ (horizontalKernelCommutator p u v) = 1) :
    let K := C ⊔ Subgroup.zpowers τ
    (commutator K).topologicalClosure ≤ (liftOriginLattice p φ).subgroupOf K := by
  intro K
  let L := liftOriginLattice p φ
  let N := (L ⊓ Subgroup.center H).subgroupOf K
  let : N.Normal := Subgroup.normal_of_le_center (by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext (Subgroup.mem_center_iff.mp hx.2 y.val))
  let i : C →* K := Subgroup.inclusion (show C ≤ K from le_sup_left)
  let t : K := ⟨τ,(show Subgroup.zpowers τ ≤ K from le_sup_right) (Subgroup.mem_zpowers τ)⟩
  have hmem (x y : K) (h : φ (horizontalKernelCommutator p x.val y.val) = 1) : ⁅x,y⁆ ∈ N :=
    ⟨⟨horizontalKernelCommutator p x.val y.val,h,rfl⟩,h₂
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top x.val) (Subgroup.mem_top y.val))⟩
  have hn : commutator K ≤ N := by
    apply commutator_le_of_generators (range i ∪ {t}) (component_time_generators C τ)
    rintro x (⟨u,rfl⟩|rfl) y (⟨v,rfl⟩|rfl)
    · exact hmem _ _ (hc u v)
    · rw [←commutatorElement_inv]
      exact N.inv_mem (hmem _ _ (ht u))
    · exact hmem _ _ (ht v)
    · rw [commutatorElement_self]; exact N.one_mem
  apply Subgroup.topologicalClosure_minimal _ (fun _ hk => (hn hk).1)
  exact (liftOriginLattice_closed p φ hp hφ).preimage continuous_subtype_val

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {Y : Type*}

/-- The scalar phase of a lift in a new measurable fiber coordinate. -/
def correctedPhase (s : Y → Y) (F q : Y → Circle) (y : Y) : Circle := F y*q y/q (s y)

private theorem combine_phase {A : Type*} [CommGroup A] (u v b c d : A) :
    (u*b/c)*(v*d/b) = (u*v)*(d/c) := by
  calc
    _ = (b*b⁻¹)*((u*v)*(d/c)) := by simp only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
    _ = _ := by rw [mul_inv_cancel,one_mul]

/-- Changing the fiber coordinate preserves a central commutation
constant exactly when the two horizontal translations commute. -/
theorem correctedPhase_square (s t : Y → Y) (F G q : Y → Circle) (c : Circle) (hst : Function.Commute s t)
    (h : ∀ y, F (t y)*G y = c*(G (s y)*F y)) (y : Y) :
    correctedPhase s F q (t y)*correctedPhase t G q y =
      c*(correctedPhase t G q (s y)*correctedPhase s F q y) := by
  simp only [correctedPhase,combine_phase,h,hst y,mul_assoc]

variable [MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η]

omit [IsProbabilityMeasure η] in
/-- A coboundary at time one makes the corrected phase of every fixed
lift transform by its scalar commutator with time. -/
theorem correctedPhase_time_covariance (s t : Y → Y) (F G q : Y → Circle) (c : Circle)
    (hst : Function.Commute s t) (hs : QuasiMeasurePreserving s η η)
    (h : ∀ y, F (t y)*G y = c*(G (s y)*F y)) (ht : ∀ᵐ y ∂η, q (t y) = G y*q y) :
    ∀ᵐ y ∂η, correctedPhase s F q (t y) = c*correctedPhase s F q y := by
  have hone : ∀ᵐ y ∂η, correctedPhase t G q y = 1 := ht.mono (fun y hy => by
    simp only [correctedPhase,hy,div_eq_mul_inv,mul_inv_cancel])
  filter_upwards [hone,hs.ae hone] with y hy hy'
  have he := correctedPhase_square s t F G q c hst h y
  simpa only [hy,hy',mul_one,one_mul] using he

/-- A continuous connected family of actual commutator phases taking
values in the countable point spectrum must be constant. No continuity
is required for the corresponding measurable eigenfunctions. -/
theorem connected_phase_eigenvalues {U : Type*} [TopologicalSpace U] [PreconnectedSpace U]
    [StandardBorelSpace Y] (t : Y → Y) (ht : MeasurePreserving t η η) (c : U → Circle)
    (hc : Continuous c) (he : ∀ u, c u ∈ phaseEigenvalues t η) (u₀ u : U) : c u = c u₀ := by
  have hs : (range c).Subsingleton := (phaseEigenvalues_countable ht).isTotallyDisconnected _
    (range_subset_iff.mpr he) (isPreconnected_range hc)
  exact hs (mem_range_self u) (mem_range_self u₀)

/-- Two corrected lifts that are almost surely constant force their
central commutator phase to be trivial. Only finitely many translated
conull sets are intersected. -/
theorem commutation_phase_one_of_constants (s t : Y → Y) (F G q : Y → Circle) (c : Circle)
    (hst : Function.Commute s t) (hs : QuasiMeasurePreserving s η η) (ht : QuasiMeasurePreserving t η η)
    (h : ∀ y, F (t y)*G y = c*(G (s y)*F y)) (u v : Circle)
    (hu : ∀ᵐ y ∂η, correctedPhase s F q y = u) (hv : ∀ᵐ y ∂η, correctedPhase t G q y = v) : c = 1 := by
  have hh : ∀ᵐ y ∂η, u*v = c*(v*u) := by
    filter_upwards [hu,hv,ht.ae hu,hs.ae hv] with y h₁ h₂ h₃ h₄
    have he := correctedPhase_square s t F G q c hst h y
    simpa only [h₁,h₂,h₃,h₄] using he
  obtain ⟨_,he⟩ := hh.exists
  apply mul_right_cancel (b := v*u)
  simpa only [one_mul,mul_comm u v] using he.symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped MeasureTheory

noncomputable section

variable {X Y : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [mY : MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure Y}

set_option maxHeartbeats 550000 in
/-- A nonzero base-weighted Fourier moment for an arbitrary invariant
probability gives a circle-valued transfer on its ergodic base. No
absolute continuity with respect to an ambient Haar law is assumed. -/
theorem unit_transfer_of_weighted_moment (T : StationaryIntAction X μ) (S : StationaryIntAction Y η)
    (hS : Ergodic (S.shift 1) η) {p : X → Y} (hp : MeasurePreserving p μ η)
    (ht : ∀ k x, p (T.shift k x) = S.shift k (p x)) (c : ℤ → Y → Circle) (hc : ∀ k, Measurable (c k))
    (u : X → ℂ) (hu : Measurable u) (hi : Integrable u μ)
    (he : ∀ k, ∀ᵐ x ∂μ, u (T.shift k x) = (c k (p x) : ℂ)*u x)
    (w : Y → ℂ) (hw : Measurable w) (hwu : Integrable (fun x => w (p x)*u x) μ)
    (hn : (∫ x, w (p x)*u x ∂μ) ≠ 0) :
    ∃ q : Y → Circle, Measurable q ∧ ∀ᵐ y ∂η, q (S.shift 1 y) = c 1 y * q y := by
  let K := condDistrib u p μ
  let b (y : Y) := ∫ v : ℂ, v ∂K y
  have hb : Measurable b := (StronglyMeasurable.integral_kernel (κ := K) (stronglyMeasurable_id : StronglyMeasurable (id : ℂ → ℂ))).measurable
  have hmean : μ[u | mY.comap p] =ᵐ[μ] b ∘ p := condExp_ae_eq_integral_condDistrib' hp.measurable hi
  have hne : ¬ b =ᵐ[η] 0 := by
    intro hz
    apply hn
    have hw' : StronglyMeasurable[mY.comap p] (w ∘ p) := (hw.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hmul := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hw' hwu hi
    have hzero : μ[u | mY.comap p] =ᵐ[μ] 0 := hmean.trans (hp.quasiMeasurePreserving.ae hz)
    rw [←integral_condExp (m := mY.comap p) (μ := μ) (f := fun x => w (p x)*u x) hp.measurable.comap_le]
    apply integral_eq_zero_of_ae
    filter_upwards [hmul,hzero] with x hx hx'
    change (μ[fun y => w (p y)*u y | mY.comap p]) x = w (p x)*(μ[u | mY.comap p] x) at hx
    rw [hx,hx',Pi.zero_apply,mul_zero]
  let act (s : Circle) (v : ℂ) := (s:ℂ)*v
  have ha : Measurable (uncurry act) := (measurable_subtype_coe.comp measurable_fst).mul measurable_snd
  have hK := T.condDistrib_shift hp.measurable hu S.shift (fun k => (S.preserves k).measurable) ht c hc act ha he 1
  rw [hp.map_eq] at hK
  have hbT : ∀ᵐ y ∂η, b (S.shift 1 y) = (c 1 y : ℂ)*b y := by
    filter_upwards [hK] with y hy
    change K (S.shift 1 y) = (K y).map (act (c 1 y)) at hy
    change (∫ v : ℂ, v ∂K (S.shift 1 y)) = _
    rw [hy]
    have hm : Measurable (act (c 1 y)) := ha.comp measurable_prodMk_left
    exact (integral_map (μ := K y) (f := fun v : ℂ => v) hm.aemeasurable
      stronglyMeasurable_id.aestronglyMeasurable).trans (integral_const_mul _ _)
  obtain ⟨s,q,hs,hnz,hsT,hq,hqT⟩ := local_circle_of_complex_transfer (c 1) b hb hne hbT
  have hzero := (hS.measure_self_or_compl_eq_zero hs.nullMeasurableSet hsT).resolve_left hnz
  have hmem : ∀ᵐ y ∂η, y ∈ s := by simpa only [notMem_compl_iff] using measure_eq_zero_iff_ae_notMem.mp hzero
  exact ⟨q,hq,hmem.mp hqT⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Filter Function MeasureTheory

noncomputable section

variable {Y U : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] {η : Measure Y}
  [IsProbabilityMeasure η] [TopologicalSpace U] [PreconnectedSpace U]

/-- If a vertical phase is a measurable coboundary along an ergodic
rotation, its commutators with a connected family of lifts vanish.
Pairs of lifts in the family then have trivial commutator phase as well. -/
theorem connected_lift_commutation (t : Y → Y) (he : Ergodic t η)
    (s : U → Y → Y) (hs : ∀ u, MeasurePreserving (s u) η η)
    (F : U → Y → Circle) (hF : ∀ u, Measurable (F u)) (G q : Y → Circle) (hq : Measurable q)
    (ht : ∀ᵐ y ∂η, q (t y) = G y*q y)
    (l : U → Circle) (hl : Continuous l) (u₀ : U) (hl₀ : l u₀ = 1)
    (k : U → U → Circle) (hct : ∀ u, Function.Commute (s u) t)
    (hcs : ∀ u v, Function.Commute (s u) (s v))
    (hT : ∀ u y, F u (t y)*G y = l u*(G (s u y)*F u y))
    (hP : ∀ u v y, F u (s v y)*F v y = k u v*(F v (s u y)*F u y)) :
    (∀ u, l u = 1) ∧ ∀ u v, k u v = 1 := by
  let E (u : U) := correctedPhase (s u) (F u) q
  have hm (u : U) : Measurable (E u) := ((hF u).mul hq).div (hq.comp (hs u).measurable)
  have hc (u : U) : ∀ᵐ y ∂η, E u (t y) = l u*E u y :=
    correctedPhase_time_covariance _ _ _ _ _ _ (hct u) (hs u).quasiMeasurePreserving (hT u) ht
  have htriv (u : U) : l u = 1 := (connected_phase_eigenvalues t he.toMeasurePreserving l hl
    (fun v => ⟨E v,hm v,hc v⟩) u₀ u).trans hl₀
  have hconst (u : U) : ∃ d, ∀ᵐ y ∂η, E u y = d := by
    apply he.ae_eq_const_of_ae_eq_comp₀ (hm u).nullMeasurable
    change ∀ᵐ y ∂η, E u (t y) = E u y
    simpa only [htriv u,one_mul] using hc u
  refine ⟨htriv,fun u v => ?_⟩
  obtain ⟨d,hd⟩ := hconst u
  obtain ⟨b,hb⟩ := hconst v
  exact commutation_phase_one_of_constants _ _ _ _ _ _ (hcs u v)
    (hs u).quasiMeasurePreserving (hs v).quasiMeasurePreserving (hP u v) d b hd hb

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set MeasureTheory Filter
open scoped commutatorElement

noncomputable section

variable {H B V : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]
  [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [CommGroup V] [TopologicalSpace V] [IsTopologicalGroup V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V]
  (p : H →* B) (e : p.ker →* V) (j : B → H) (hr : RightInverse j p)

omit [CompactSpace B] [IsTopologicalGroup V] in
theorem measurable_pairIncrementPhase (he : Continuous e) (hj : Measurable j) (p₁ p₂ : ℕ)
    (ψ : ContinuousMonoidHom (V × V) Circle) (g : H) :
    Measurable (pairIncrementPhase p e j hr p₁ p₂ ψ.toMonoidHom g) := by
  have hm (h : H) : Measurable (liftCosetIncrement p j hr h) :=
    ((hj.mul measurable_const).mul (hj.comp (measurable_mul_const (p h))).inv).subtype_mk
  exact ψ.continuous.measurable.comp (((he.measurable.comp (hm _)).comp measurable_fst).prodMk
    ((he.measurable.comp (hm _)).comp measurable_snd))

omit [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] in
theorem pairBaseShift_commute (p₁ p₂ : ℕ) (g h : H) :
    Function.Commute (pairBaseShift p p₁ p₂ g) (pairBaseShift p p₁ p₂ h) := by
  intro y
  apply Prod.ext <;> dsimp [pairBaseShift] <;> ac_rfl

/-- On any ergodic horizontal orbit law preserved by the component
lifts, a Fourier coboundary kills every square-dilated central direction
in the closed derived group of time and the component. -/
theorem square_dilated_fiber_of_transfer (hp : Continuous p) (he : Continuous e) (hj : Measurable j)
    (h₂ : commutator H ≤ Subgroup.center H) (C : Subgroup H) [PreconnectedSpace C] (τ : H)
    (p₁ p₂ : ℕ) (ψ : ContinuousMonoidHom (V × V) Circle) (η : Measure (B × B)) [IsProbabilityMeasure η]
    (ht : Ergodic (pairBaseShift p p₁ p₂ τ) η)
    (hs : ∀ u : C, MeasurePreserving (pairBaseShift p p₁ p₂ u.val) η η)
    (q : B × B → Circle) (hq : Measurable q)
    (htransfer : ∀ᵐ y ∂η, q (pairBaseShift p p₁ p₂ τ y) = pairIncrementPhase p e j hr p₁ p₂ ψ.toMonoidHom τ y*q y) :
    let K := C ⊔ Subgroup.zpowers τ
    (commutator K).topologicalClosure ≤ (liftOriginLattice p (squaredFiberPhase p e p₁ p₂ ψ.toMonoidHom)).subgroupOf K := by
  let F := pairIncrementPhase p e j hr p₁ p₂ ψ.toMonoidHom
  let φ := squaredFiberPhase p e p₁ p₂ ψ.toMonoidHom
  have hφ : Continuous φ := ψ.continuous.comp ((he.pow _).prodMk (he.pow _))
  let l (u : C) := φ (horizontalKernelCommutator p τ u.val)
  have hl : Continuous l := by
    apply hφ.comp
    exact (((continuous_const.mul continuous_subtype_val).mul continuous_const).mul continuous_subtype_val.inv).subtype_mk _
  have hl₀ : l 1 = 1 := by
    have h : horizontalKernelCommutator p τ ((1:C) : H) = 1 := Subtype.ext (commutatorElement_one_right τ)
    change φ (horizontalKernelCommutator p τ ((1:C) : H)) = 1
    rw [h,map_one]
  let k (u v : C) := φ (horizontalKernelCommutator p v.val u.val)
  have hh := connected_lift_commutation _ ht (fun u : C => pairBaseShift p p₁ p₂ u.val) hs
    (fun u : C => F u.val) (fun u => measurable_pairIncrementPhase p e j hr he hj p₁ p₂ ψ u.val) (F τ) q hq htransfer
    l hl 1 hl₀ k (fun u => pairBaseShift_commute p p₁ p₂ _ _) (fun u v => pairBaseShift_commute p p₁ p₂ _ _)
    (fun u => pair_increment_square p e j hr h₂ p₁ p₂ _ u.val τ)
    (fun u v => pair_increment_square p e j hr h₂ p₁ p₂ _ u.val v.val)
  exact reduced_derived_phase_kernel p hp φ hφ h₂ C τ hh.1 (fun u v => hh.2 v u)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set MeasureTheory Filter

noncomputable section

variable {H B V X : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B] [CommGroup V] [TopologicalSpace V] [IsTopologicalGroup V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [MeasurableSpace X] [StandardBorelSpace X]

/-- For an arbitrary stationary joining projecting to an ergodic
horizontal orbit, a nonresonant fiber observable has zero moment against
every integrable base weight. The joining may be singular. -/
theorem nonresonant_pair_moment_zero_of_derived (p : H →* B) (hp : Continuous p) (e : p.ker →* V)
    (he : Continuous e) (z : V →* p.ker) (hz : LeftInverse e z) (j : B → H) (hj : Measurable j)
    (hr : RightInverse j p) (h₂ : commutator H ≤ Subgroup.center H) (C : Subgroup H) [PreconnectedSpace C] (τ : H)
    (p₁ p₂ : ℕ) (ψ : ContinuousMonoidHom (V × V) Circle)
    (hn : ∃ (v : V) (k : ↥(C ⊔ Subgroup.zpowers τ)), k.val = (z v).val ∧
      k ∈ (commutator ↥(C ⊔ Subgroup.zpowers τ)).topologicalClosure ∧ ψ (v^(p₁*p₁),v^(p₂*p₂)) ≠ 1)
    {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure (B × B)} [IsProbabilityMeasure η]
    (T : StationaryIntAction X μ) (S : StationaryIntAction (B × B) η)
    (hS : Ergodic (S.shift 1) η) (horiz : S.shift 1 = pairBaseShift p p₁ p₂ τ)
    (hs : ∀ u : C, MeasurePreserving (pairBaseShift p p₁ p₂ u.val) η η)
    (π : X → B × B) (hπ : MeasurePreserving π μ η) (hπT : ∀ k x, π (T.shift k x) = S.shift k (π x))
    (u : X → ℂ) (hu : Measurable u) (hi : Integrable u μ)
    (hfreq : ∀ k, ∀ᵐ x ∂μ, u (T.shift k x) =
      (pairIncrementPhase p e j hr p₁ p₂ ψ.toMonoidHom (τ^k) (π x) : ℂ)*u x)
    (w : B × B → ℂ) (hw : Measurable w) (hwu : Integrable (fun x => w (π x)*u x) μ) :
    ∫ x, w (π x)*u x ∂μ = 0 := by
  by_contra hne
  obtain ⟨q,hq,hqt⟩ := unit_transfer_of_weighted_moment T S hS hπ hπT
    (fun k => pairIncrementPhase p e j hr p₁ p₂ ψ.toMonoidHom (τ^k))
    (fun k => measurable_pairIncrementPhase p e j hr he hj p₁ p₂ ψ _) u hu hi hfreq w hw hwu hne
  rw [horiz,zpow_one] at hqt
  have hD := square_dilated_fiber_of_transfer p e j hr hp he hj h₂ C τ p₁ p₂ ψ η (horiz ▸ hS) hs q hq hqt
  obtain ⟨v,k,hk,hkd,hv⟩ := hn
  obtain ⟨c,hc,hcv⟩ := hD hkd
  have hc' : c = z v := Subtype.ext (hcv.trans hk)
  change ψ ((e c)^(p₁*p₁),(e c)^(p₂*p₂)) = 1 at hc
  exact hv (by simpa only [hc',hz v] using hc)

/-- Specialization when every central direction lies in the closed derived group. -/
theorem nonresonant_pair_moment_zero (p : H →* B) (hp : Continuous p) (e : p.ker →* V)
    (he : Continuous e) (z : V →* p.ker) (hz : LeftInverse e z) (j : B → H) (hj : Measurable j)
    (hr : RightInverse j p) (h₂ : commutator H ≤ Subgroup.center H) (C : Subgroup H) [PreconnectedSpace C] (τ : H)
    (hV : ∀ v : V, ∃ k : ↥(C ⊔ Subgroup.zpowers τ), k.val = (z v).val ∧ k ∈ (commutator ↥(C ⊔ Subgroup.zpowers τ)).topologicalClosure)
    (p₁ p₂ : ℕ) (ψ : ContinuousMonoidHom (V × V) Circle) (hn : ∃ v : V, ψ (v^(p₁*p₁),v^(p₂*p₂)) ≠ 1)
    {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure (B × B)} [IsProbabilityMeasure η]
    (T : StationaryIntAction X μ) (S : StationaryIntAction (B × B) η)
    (hS : Ergodic (S.shift 1) η) (horiz : S.shift 1 = pairBaseShift p p₁ p₂ τ)
    (hs : ∀ u : C, MeasurePreserving (pairBaseShift p p₁ p₂ u.val) η η)
    (π : X → B × B) (hπ : MeasurePreserving π μ η) (hπT : ∀ k x, π (T.shift k x) = S.shift k (π x))
    (u : X → ℂ) (hu : Measurable u) (hi : Integrable u μ)
    (hfreq : ∀ k, ∀ᵐ x ∂μ, u (T.shift k x) =
      (pairIncrementPhase p e j hr p₁ p₂ ψ.toMonoidHom (τ^k) (π x) : ℂ)*u x)
    (w : B × B → ℂ) (hw : Measurable w) (hwu : Integrable (fun x => w (π x)*u x) μ) :
    ∫ x, w (π x)*u x ∂μ = 0 := by
  obtain ⟨v,hv⟩ := hn
  obtain ⟨k,hk,hkd⟩ := hV v
  exact nonresonant_pair_moment_zero_of_derived p hp e he z hz j hj hr h₂ C τ p₁ p₂ ψ
    ⟨v,k,hk,hkd,hv⟩ T S hS horiz hs π hπ hπT u hu hi hfreq w hw hwu

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set MeasureTheory Filter

noncomputable section

variable {H B V : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [CommGroup V] [MetricSpace V] [IsTopologicalGroup V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
  (p : H →* B) (e : p.ker →* V) (z : V →* p.ker)
  [CompactSpace (H ⧸ liftOriginLattice p e)] [T2Space (H ⧸ liftOriginLattice p e)]
  [MeasurableSpace (H ⧸ liftOriginLattice p e)] [BorelSpace (H ⧸ liftOriginLattice p e)]

/-- One derived direction suffices, even when the horizontal orbit law
is singular in the ambient compact base. The same probability works
for all derived directions. -/
theorem pair_law_preserves_derived_direction (hp : Continuous p) (he : Continuous e) (hz : LeftInverse e z)
    (hzc : Continuous z) (hzC : ∀ v, (z v).val ∈ Subgroup.center H) (j : B → H) (hj : Measurable j)
    (hr : RightInverse j p) (h₂ : commutator H ≤ Subgroup.center H) (C : Subgroup H) [PreconnectedSpace C] (τ : H)
    (r s : ℕ) (η : Measure (B × B)) [IsProbabilityMeasure η]
    (ha : Ergodic (pairBaseShift p r s τ) η)
    (hs : ∀ u : C, MeasurePreserving (pairBaseShift p r s u.val) η η)
    (ν : ProbabilityMeasure ((H ⧸ liftOriginLattice p e) × (H ⧸ liftOriginLattice p e)))
    (ht : MeasurePreserving (poweredPairStep (Q := H ⧸ liftOriginLattice p e) τ r s) ν.toMeasure ν.toMeasure)
    (hπ : MeasurePreserving (pairCosetHorizontal p e hp) (ν : Measure _) η) (v : V)
    (hv : ∃ k : ↥(C ⊔ Subgroup.zpowers τ), k.val = (z v).val ∧
      k ∈ (commutator ↥(C ⊔ Subgroup.zpowers τ)).topologicalClosure) :
    MeasurePreserving (pairCentralStep p e z (v^(r*r),v^(s*s))) (ν : Measure _) ν := by
  let Q := H ⧸ liftOriginLattice p e
  let : MetricSpace Q := TopologicalSpace.metrizableSpaceMetric Q
  let : StandardBorelSpace Q := inferInstance
  let π := pairCosetHorizontal p e hp
  let T := poweredPairAction τ r s (ν : Measure (Q × Q)) ht
  let S := stationaryOfGenerator η (fun k : ℤ => pairBaseShift p r s (τ^k))
    (by simp [pairBaseShift])
    (by intro k l y; apply Prod.ext <;> dsimp [pairBaseShift] <;> simp only [map_pow,map_zpow,zpow_add,map_mul,mul_pow] <;> ac_rfl)
    (fun k => ((measurable_fst.mul measurable_const).prodMk (measurable_snd.mul measurable_const)))
    (by simpa only [zpow_one] using ha.toMeasurePreserving)
  have hS : S.shift 1 = pairBaseShift p r s τ := by change pairBaseShift p r s (τ^(1:ℤ)) = _; rw [zpow_one]
  have heS : Ergodic (S.shift 1) η := hS ▸ ha
  obtain ⟨k₀,hval,hder⟩ := hv
  obtain ⟨E,hE⟩ := liftCoset_measurable_equiv p e z hz hzc j hj hr
  let A := pairCosetChart E
  have hA (x : Q × Q) : (A x).1 = π x := Prod.ext (cosetChart_fst p e z j hr E hE x.1) (cosetChart_fst p e z j hr E hE x.2)
  let ρ := (ν : Measure (Q × Q)).map A
  have hρ : MeasurePreserving A (ν : Measure (Q × Q)) ρ := ⟨A.measurable,rfl⟩
  let d : V × V := (v^(r*r),v^(s*s))
  have htrans : MeasurePreserving (fun y : (B × B) × (V × V) => (y.1,y.2*d)) ρ ρ := by
    apply fiber_translation_of_moments
    intro χ ψ hd
    let w (y : B × B) := (χ y : ℂ)
    let U (x : Q × Q) := (ψ (A x).2 : ℂ)
    have hw : Measurable w := measurable_subtype_coe.comp χ.continuous.measurable
    have hU : Measurable U := measurable_subtype_coe.comp (ψ.continuous.measurable.comp A.measurable.snd)
    have hUi : Integrable U (ν : Measure _) := Integrable.of_bound hU.aestronglyMeasurable 1 (ae_of_all _ fun x => (Circle.norm_coe _).le)
    have hwi : Integrable (fun x => w (π x)*U x) (ν : Measure _) := Integrable.of_bound
      ((hw.comp hπ.measurable).mul hU).aestronglyMeasurable 1 (ae_of_all _ fun x => by simp [w,U])
    have hfreq (k : ℤ) : ∀ᵐ x ∂(ν : Measure _), U (T.shift k x) =
        (pairIncrementPhase p e j hr r s ψ.toMonoidHom (τ^k) (π x) : ℂ)*U x := by
      apply ae_of_all
      intro x
      change (ψ (A (poweredPairStep (τ^k) r s x)).2 : ℂ) = _
      rw [pairChart_fiber_translate p e z hz j hr E hE,map_mul,Circle.coe_mul]
      change (ψ (A x).2 : ℂ)*(pairIncrementPhase p e j hr r s ψ.toMonoidHom (τ^k) (A x).1 : ℂ) = _
      rw [hA,mul_comm]
    have hzero := nonresonant_pair_moment_zero_of_derived p hp e he z hz j hj hr h₂ C τ r s ψ
      ⟨v,k₀,hval,hder,hd⟩ T S heS hS hs π hπ
      (fun k x => poweredPairStep_horizontal p e hp r s (τ^k) x) U hU hUi hfreq w hw hwi
    let f (y : (B × B) × (V × V)) := w y.1*(ψ y.2 : ℂ)
    have hm : Measurable f := (hw.comp measurable_fst).mul (measurable_subtype_coe.comp (ψ.continuous.measurable.comp measurable_snd))
    change ∫ y, f y ∂(ν : Measure (Q × Q)).map A = 0
    rw [integral_map A.measurable.aemeasurable hm.aestronglyMeasurable]
    change (∫ x, w (A x).1*U x ∂(ν : Measure _)) = 0
    simpa only [hA] using hzero
  apply (MeasurePreserving.symm A hρ).of_semiconj htrans
  · intro y
    apply A.injective
    rw [A.apply_symm_apply,pairChart_central p e z hz j hr E hE hzC,A.apply_symm_apply]
  · exact (((continuous_const_smul _).comp continuous_fst).prodMk ((continuous_const_smul _).comp continuous_snd)).measurable

/-- When the full vertical group is derived and time is ergodic on the
full base, all square-dilated central translations preserve the law. -/
theorem pair_law_preserves_square_center (hp : Continuous p) (he : Continuous e) (hz : LeftInverse e z)
    (hzc : Continuous z) (hzC : ∀ v, (z v).val ∈ Subgroup.center H) (j : B → H) (hj : Measurable j)
    (hr : RightInverse j p) (h₂ : commutator H ≤ Subgroup.center H) (C : Subgroup H) [PreconnectedSpace C] (τ : H)
    (hV : ∀ v : V, ∃ k : ↥(C ⊔ Subgroup.zpowers τ), k.val = (z v).val ∧ k ∈ (commutator ↥(C ⊔ Subgroup.zpowers τ)).topologicalClosure)
    (ha : Ergodic (fun x => p τ*x) (compactHaarProbability B)) (r s : ℕ) (b : B × B)
    (ν : ProbabilityMeasure ((H ⧸ liftOriginLattice p e) × (H ⧸ liftOriginLattice p e)))
    (ht : MeasurePreserving (poweredPairStep (Q := H ⧸ liftOriginLattice p e) τ r s) ν.toMeasure ν.toMeasure)
    (hπ : MeasurePreserving (pairCosetHorizontal p e hp) (ν : Measure _) (poweredBaseLaw r s b)) (v : V) :
    MeasurePreserving (pairCentralStep p e z (v^(r*r),v^(s*s))) (ν : Measure _) ν := by
  exact pair_law_preserves_derived_direction p e z hp he hz hzc hzC j hj hr h₂ C τ r s
    (poweredBaseLaw r s b) (poweredBaseLaw_ergodic p r s b τ ha)
    (fun u => poweredBaseLaw_preserves p r s b u.val) ν ht hπ v (hV v)

end

end OddLogChowla

end
