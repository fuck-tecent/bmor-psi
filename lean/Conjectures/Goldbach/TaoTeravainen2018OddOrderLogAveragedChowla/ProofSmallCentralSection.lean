import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofComponentTypeInvariance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofWeakDualOrbitModel
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofVerticalPhaseSubgroups
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofJointL2Representative
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPoweredPairLawInvariance
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.ContinuousMonoidHom

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ProbabilityTheory MeasureTheory

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- For an ergodic base, the componentwise type of the first cube derivative
has probability zero or one. A positive set of components already detects
the next type on the base. -/
theorem square_component_type_zero_one (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (d : ℕ) (K : Kernel (X × X) (X × X)) [IsMarkovKernel K]
    (hk : ∀ z, MeasurePreserving (T.cubeStep.shift 1) (K z) (K z))
    (heq : (K : X × X → Measure (X × X)) =ᵐ[relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))]
      ergodicComponentKernel (relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))) (T.cubeStep.shift 1))
    (q : X → Circle) (hq : Measurable q) :
    let γ := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))
    let E := {z | HasCubePhase (T.cubeStep.withInvariantMeasure (K z) (hk z)) d (fun y => q y.1 / q y.2)}
    MeasurableSet E ∧ (γ E = 0 ∨ ∀ᵐ z ∂γ, z ∈ E) ∧ (HasCubePhase T (d+1) q ↔ γ E ≠ 0) := by
  let γ := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))
  let V := T.cubeStep
  let r (y : X × X) := q y.1 / q y.2
  have hr : Measurable r := (hq.comp measurable_fst).div (hq.comp measurable_snd)
  let E := {z | HasCubePhase (V.withInvariantMeasure (K z) (hk z)) d r}
  have hm : MeasurableSet E := measurableSet_kernel_cubePhase d V K hk (fun p => r p.2) (hr.comp measurable_snd)
  have commute (k l : ℤ) (x : X) : T.shift k (T.shift l x) = T.shift l (T.shift k x) := by
    rw [← T.shift_add, ← T.shift_add, add_comm k l]
  have full (hpos : γ E ≠ 0) : ∀ᵐ z ∂γ, z ∈ E := by
    apply cube_face_invariant_full T hE (fullCubeCoordinates 1 T) hm hpos
    · intro i
      cases i with
      | some i => exact i.elim
      | none =>
        let F := (fullCubeCoordinates 1 T).cube.faceAction none
        apply component_type_event_invariant V F d K hk heq (fun k l z => Prod.ext rfl (commute k l z.2)) 1 r
          (fun z => (q z.2)⁻¹) (hq.comp measurable_snd).inv
        intro z
        change q z.1 / q (T.shift 1 z.2) = (q z.1 / q z.2) * ((q (T.shift 1 z.2))⁻¹ / (q z.2)⁻¹)
        simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
    · apply component_type_event_invariant V V d K hk heq
        (fun k l z => Prod.ext (commute k l z.1) (commute k l z.2)) 1 r r hr
      intro z
      simp [div_eq_mul_inv,mul_comm]
  have hmix : (K : X × X → Measure (X × X)) ∘ₘ γ = γ :=
    (Measure.bind_congr_right heq).trans (ergodicComponentKernel_comp_self γ (V.shift 1))
  have iff_full := (hasCubePhase_succ_iff T d q).trans (hasCubePhase_iff_ae_rows d V K hk γ hmix r hr)
  refine ⟨hm,or_iff_not_imp_left.mpr full,iff_full.trans ⟨fun h hz => ?_,full⟩⟩
  obtain ⟨z,hzE,hzN⟩ := (h.and (measure_eq_zero_iff_ae_notMem.mp hz)).exists
  exact hzN hzE

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ProbabilityTheory MeasureTheory

noncomputable section

variable {I X : Type*} [MeasurableSpace I] [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- Borel type test for a jointly measurable family on one fixed system. -/
theorem measurableSet_family_cubePhase (T : StationaryIntAction X μ) (d : ℕ)
    (q : I × X → Circle) (hq : Measurable q) :
    MeasurableSet {i | HasCubePhase T d (fun x => q (i,x))} :=
  measurableSet_kernel_cubePhase d T (Kernel.const I μ) (fun _ => T.preserves 1) q hq

def HasPositiveQuasiFamily (T : StationaryIntAction X μ) (σ : Measure I) (q : I × X → Circle) : Prop :=
  ∃ A : Set I, MeasurableSet A ∧ σ A ≠ 0 ∧
    ∀ i ∈ A, ∀ j ∈ A, HasCubePhase T 1 (fun x => q (i,x)/q (j,x))

set_option maxHeartbeats 1200000 in
/-- A positive probability of pairwise type two suffices. One countable
class occurs on a positive set of pairs. Fixing its first parameter gives
a Borel set on which every pair has type-one difference. -/
theorem positive_quasi_family_of_type_two_pairs (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (σ : Measure I) [IsProbabilityMeasure σ] (q : I × X → Circle) (hq : Measurable q)
    (hpos : (σ.prod σ) {ij : I × I | HasCubePhase T 2 (fun x => q (ij.1,x)/q (ij.2,x))} ≠ 0) :
    HasPositiveQuasiFamily T σ q := by
  classical
  obtain ⟨D,hD,hM,hR⟩ := countable_ergodic_type_two_classes T hE
  have : Countable D := hD.to_subtype
  let f (z : (I × I) × X) := q (z.1.1,z.2)/q (z.1.2,z.2)
  have hf : Measurable f := (hq.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).div
    (hq.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let C (r : D) := {ij : I × I | HasCubePhase T 1 (fun x => f (ij,x)/r.val x)}
  have hm (r : D) : MeasurableSet (C r) := measurableSet_family_cubePhase T 1 (fun z : (I × I) × X => f z/r.val z.2)
    (hf.div ((hM r.val r.property).comp measurable_snd))
  obtain ⟨r,hr⟩ : ∃ r : D, (σ.prod σ) (C r) ≠ 0 := by
    by_contra! hn
    have he : ∀ᵐ ij ∂σ.prod σ, ∀ r : D, ij ∉ C r := ae_all_iff.mpr fun r => measure_eq_zero_iff_ae_notMem.mp (hn r)
    apply hpos
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [he] with ij hij ht
    obtain ⟨r,hr,h⟩ := hR (fun x => f (ij,x)) (hf.comp measurable_prodMk_left) ht
    exact hij ⟨r,hr⟩ h
  obtain ⟨i,hi⟩ : ∃ i, σ (Prod.mk i ⁻¹' C r) ≠ 0 := by
    by_contra! hn
    exact hr ((Measure.measure_prod_null (hm r)).mpr (ae_of_all _ hn))
  refine ⟨Prod.mk i ⁻¹' C r,measurable_prodMk_left (hm r),hi,?_⟩
  intro a ha b hb
  change HasCubePhase T 1 (fun x => f ((i,a),x)/r.val x) at ha
  change HasCubePhase T 1 (fun x => f ((i,b),x)/r.val x) at hb
  have h := hasCubePhase_div T 1 (f := fun x => f ((i,b),x)/r.val x) (g := fun x => f ((i,a),x)/r.val x) hb ha
  simpa only [f,div_div_div_cancel_right,div_div_div_cancel_left] using h

theorem positive_quasi_family_of_ae_type_two (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (σ : Measure I) [IsProbabilityMeasure σ] (q : I × X → Circle) (hq : Measurable q)
    (ht : ∀ᵐ i ∂σ, HasCubePhase T 2 (fun x => q (i,x))) : HasPositiveQuasiFamily T σ q := by
  apply positive_quasi_family_of_type_two_pairs T hE σ q hq
  intro hn
  have hπ₁ : MeasurePreserving Prod.fst (σ.prod σ) σ := measurePreserving_fst
  have hπ₂ : MeasurePreserving Prod.snd (σ.prod σ) σ := measurePreserving_snd
  obtain ⟨ij,h₁,h₂,hN⟩ := ((hπ₁.quasiMeasurePreserving.ae ht).and
    ((hπ₂.quasiMeasurePreserving.ae ht).and (measure_eq_zero_iff_ae_notMem.mp hn))).exists
  exact hN (hasCubePhase_div T 2 h₁ h₂)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ProbabilityTheory MeasureTheory

noncomputable section

variable {I X : Type*} [MeasurableSpace I] [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

private def familySquareDerivative (q : I × X → Circle) (p : I × (X × X)) : Circle :=
  q (p.1,p.2.1)/q (p.1,p.2.2)

omit [StandardBorelSpace X] in
private theorem measurable_familySquareDerivative (q : I × X → Circle) (hq : Measurable q) :
    Measurable (familySquareDerivative q) :=
  (hq.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).div
    (hq.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

private theorem measurableSet_component_family (T : StationaryIntAction X μ) (d : ℕ) (K : Kernel X X) [IsMarkovKernel K]
    (hk : ∀ z, MeasurePreserving (T.shift 1) (K z) (K z)) (q : I × X → Circle) (hq : Measurable q) :
    MeasurableSet {p : I × X | HasCubePhase (T.withInvariantMeasure (K p.2) (hk p.2)) d (fun x => q (p.1,x))} :=
  measurableSet_kernel_cubePhase d T (K.comap Prod.snd measurable_snd) (fun p => hk p.2)
    (fun z : (I × X) × X => q (z.1.1,z.2))
    (hq.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

set_option maxHeartbeats 1200000 in
/-- Positive quasi-coboundary families on almost every relative-square
component force a positive family on the original ergodic system. The
component sets are tested by Fubini without selecting sets measurably. -/
private theorem quasi_family_of_square_families (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (σ : Measure I) [IsProbabilityMeasure σ] (q : I × X → Circle) (hq : Measurable q)
    (K : Kernel (X × X) (X × X)) [IsMarkovKernel K]
    (hk : ∀ z, MeasurePreserving (T.cubeStep.shift 1) (K z) (K z))
    (heq : (K : X × X → Measure (X × X)) =ᵐ[relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))]
      ergodicComponentKernel (relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))) (T.cubeStep.shift 1))
    (hc : ∀ᵐ z ∂relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1)),
      HasPositiveQuasiFamily (T.cubeStep.withInvariantMeasure (K z) (hk z)) σ (familySquareDerivative q)) :
    HasPositiveQuasiFamily T σ q := by
  let γ := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))
  let V := T.cubeStep
  let R (z : X × X) := V.withInvariantMeasure (K z) (hk z)
  let f (p : (I × I) × X) := q (p.1.1,p.2)/q (p.1.2,p.2)
  have hf : Measurable f := (hq.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).div
    (hq.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let B := {p : (I × I) × (X × X) | HasCubePhase (R p.2) 1 (fun y => familySquareDerivative f (p.1,y))}
  have hB : MeasurableSet B := measurableSet_component_family V 1 K hk (familySquareDerivative f) (measurable_familySquareDerivative f hf)
  apply positive_quasi_family_of_type_two_pairs T hE σ q hq
  intro hn
  have hnull (ij : I × I) (hh : ¬ HasCubePhase T 2 (fun x => f (ij,x))) : γ (Prod.mk ij ⁻¹' B) = 0 := by
    by_contra hp
    exact hh ((square_component_type_zero_one T hE 1 K hk heq (fun x => f (ij,x)) (hf.comp measurable_prodMk_left)).2.2.mpr hp)
  have ha : ∀ᵐ ij ∂σ.prod σ, ∀ᵐ z ∂γ, (ij,z) ∉ B :=
    (measure_eq_zero_iff_ae_notMem.mp hn).mono fun ij hh => measure_eq_zero_iff_ae_notMem.mp (hnull ij hh)
  have hz := (Measure.ae_ae_comm (p := fun ij z => (ij,z) ∉ B) hB.compl).mp ha
  obtain ⟨z,⟨A,hA,hp,hpair⟩,hN⟩ := (hc.and hz).exists
  have sub : A ×ˢ A ⊆ {ij | (ij,z) ∈ B} := by
    intro ij hij
    change HasCubePhase (R z) 1 (fun y => f (ij,y.1)/f (ij,y.2))
    have eq : (fun y : X × X => f (ij,y.1)/f (ij,y.2)) =
        (fun y => familySquareDerivative q (ij.1,y)/familySquareDerivative q (ij.2,y)) :=
      funext fun y => div_div_div_comm _ _ _ _
    rw [eq]
    exact hpair ij.1 hij.1 ij.2 hij.2
  have hnA : (σ.prod σ) (A ×ˢ A) = 0 := measure_mono_null sub (measure_eq_zero_iff_ae_notMem.mpr hN)
  rw [Measure.prod_prod] at hnA
  exact (mul_ne_zero hp hp) hnA

set_option maxHeartbeats 1200000 in
/-- Host–Kra's positive-family theorem for all types at least two.
The input may have exceptional parameters. The conclusion holds for
every pair in a positive Borel set of parameters. -/
theorem positive_quasi_family_of_ae_type (k : ℕ) (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (σ : Measure I) [IsProbabilityMeasure σ] (q : I × X → Circle) (hq : Measurable q)
    (ht : ∀ᵐ i ∂σ, HasCubePhase T (k+2) (fun x => q (i,x))) : HasPositiveQuasiFamily T σ q := by
  induction k generalizing X with
  | zero => exact positive_quasi_family_of_ae_type_two T hE σ q hq ht
  | succ k ih =>
    let γ := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))
    let V := T.cubeStep
    obtain ⟨K,hM,hk,hmix,heq⟩ := exists_stationary_component_version V
    let : IsMarkovKernel K := hM
    let R (z : X × X) := V.withInvariantMeasure (K z) (hk z)
    have hq' := measurable_familySquareDerivative q hq
    have hA := measurableSet_component_family V (k+2) K hk (familySquareDerivative q) hq'
    have ha : ∀ᵐ i ∂σ, ∀ᵐ z ∂γ, HasCubePhase (R z) (k+2) (fun y => familySquareDerivative q (i,y)) :=
      ht.mono fun i hi => (hasCubePhase_iff_ae_rows (k+2) V K hk γ hmix
        (fun y => familySquareDerivative q (i,y)) (hq'.comp measurable_prodMk_left)).mp
        ((hasCubePhase_succ_iff T (k+2) (fun x => q (i,x))).mp hi)
    have ha' := (Measure.ae_ae_comm (p := fun i z =>
      HasCubePhase (R z) (k+2) (fun y => familySquareDerivative q (i,y))) hA).mp ha
    apply quasi_family_of_square_families T hE σ q hq K hk heq
    filter_upwards [ha',heq,ae_ergodic_ergodicComponentKernel (V.preserves 1)] with z hz he he'
    have hzE : Ergodic (V.shift 1) (K z) := by
      rw [he]
      exact he'
    exact ih (R z) hzE (familySquareDerivative q) hq' hz

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter
open scoped Pointwise Topology

noncomputable section

variable {G X : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

set_option maxHeartbeats 1000000 in
/-- The entire group of quasi-coboundary displacements of a finite-type
circle cocycle is open. The compact action and its commutation with time
are specified separately; the latter is needed only almost everywhere. -/
theorem exists_open_quasi_translation_subgroup (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (a : G → X → X) (h₁ : ∀ x, a 1 x = x) (hmul : ∀ u v x, a (u*v) x = a u (a v x))
    (hm : Measurable (fun p : G × X => a p.1 p.2)) (hp : ∀ u, MeasurePreserving (a u) μ μ)
    (ht : ∀ u n, a u ∘ T.shift n =ᵐ[μ] T.shift n ∘ a u) (q : X → Circle) (hq : Measurable q)
    (k : ℕ) (hqt : HasCubePhase T (k+2) q) :
    ∃ H : OpenSubgroup G, ∀ u, u ∈ H ↔ HasCubePhase T 1 (fun x => q (a u x)/q x) := by
  let Hμ := compactHaarProbability G
  let f (p : G × X) := q (a p.1 p.2)
  have hf : Measurable f := hq.comp hm
  have hft (u : G) : HasCubePhase T (k+2) (fun x => f (u,x)) :=
    hasCubePhase_pullback_ae T T (k+2) (a u) (hp u) (ht u) q hqt
  obtain ⟨A,hA,hpos,hpair⟩ := positive_quasi_family_of_ae_type k T hE Hμ f hf (ae_of_all _ hft)
  let L := {u : G | HasCubePhase T 1 (fun x => q (a u x)/q x)}
  have pair (u v : G) (hh : HasCubePhase T 1 (fun x => q (a u x)/q (a v x))) : u/v ∈ L := by
    have hl := hasCubePhase_pullback_ae T T 1 (a v⁻¹) (hp v⁻¹) (ht v⁻¹) (fun x => q (a u x)/q (a v x)) hh
    change HasCubePhase T 1 (fun x => q (a (u/v) x)/q x)
    simpa only [comp_def,←hmul,mul_inv_cancel,h₁,div_eq_mul_inv] using hl
  let H : Subgroup G := Subgroup.ofDiv L (by
    refine ⟨1,?_⟩
    change HasCubePhase T 1 (fun x => q (a 1 x)/q x)
    simpa only [h₁,div_self'] using hasCubePhase_boundary T 1 (fun _ => (1:Circle)) measurable_const)
    (by
      intro u hu v hv
      change HasCubePhase T 1 (fun x => q (a u x)/q x) at hu
      change HasCubePhase T 1 (fun x => q (a v x)/q x) at hv
      rw [←div_eq_mul_inv]
      apply pair u v
      simpa only [div_div_div_cancel_right] using hasCubePhase_div T 1
        (f := fun x => q (a u x)/q x) (g := fun x => q (a v x)/q x) hu hv)
  have hopen : IsOpen (H : Set G) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := (1:G))
    apply mem_of_superset (Measure.div_mem_nhds_one_of_haar_pos_ne_top Hμ A hA (pos_iff_ne_zero.mpr hpos) (measure_ne_top _ _))
    rintro _ ⟨u,hu,v,hv,rfl⟩
    exact pair u v (hpair u hu v hv)
  exact ⟨⟨H,hopen⟩,fun _ => Iff.rfl⟩

variable {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  {S : StationaryIntAction Y η}

/-- Applied to an actual Haar skew product, this gives the open subgroup
of vertical directions used to descend each finite torus coordinate. -/
theorem open_quasi_vertical_directions (C : StrictFactorCocycle S mY G)
    (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (q : Y × G → Circle) (hq : Measurable q) (k : ℕ)
    (hqt : HasCubePhase (C.groupLift (compactHaarProbability G)) (k+2) q) :
    ∃ H : OpenSubgroup G, ∀ u, u ∈ H ↔ ∃ c, verticalPhaseCondition C q u c := by
  let E := C.groupLift (compactHaarProbability G)
  let γ := η.prod (compactHaarProbability G)
  have hm : Measurable (fun p : G × (Y × G) => fiberRight p.1 p.2) :=
    (measurable_fst.comp measurable_snd).prodMk ((measurable_snd.comp measurable_snd).mul measurable_fst)
  obtain ⟨H,hH⟩ := exists_open_quasi_translation_subgroup E hE (fun u => fiberRight u)
    (fun z => Prod.ext rfl (mul_one _)) (fun u v z => Prod.ext rfl (by change z.2*(u*v) = z.2*v*u; ac_rfl)) hm
    (fun u => measurePreserving_fiberRight u) (fun u n => ae_of_all _ fun z => Prod.ext rfl (mul_assoc _ _ _)) q hq k hqt
  refine ⟨H,fun u => (hH u).trans ?_⟩
  let d (x : Y × G) := q (fiberRight u x)/q x
  have hd : Measurable d := (hq.comp (measurePreserving_fiberRight (η := η) u).measurable).div hq
  rw [hasCubePhase_one_iff_quasi E hE d hd]
  constructor
  · rintro ⟨c,b,hb,he⟩
    refine ⟨c,b,hb,he.mono fun x hx => ?_⟩
    change b (E.shift 1 x) = (d x/c)*b x
    change d x = c*(b (E.shift 1 x)/b x) at hx
    rw [hx,mul_div_cancel_left,div_mul_cancel]
  · rintro ⟨c,b,hb,he⟩
    refine ⟨c,b,hb,he.mono fun x hx => ?_⟩
    change b (E.shift 1 x) = (d x/c)*b x at hx
    rw [hx,mul_div_cancel_right,mul_comm,div_mul_cancel]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {S : StationaryIntAction Y η} (C : StrictFactorCocycle S mY G)

private def scalarFiberTime : FiberMotion η G × Circle →* FiberMotion η G where
  toFun p := fiberScalar p.2 * fiberMotionTime C p.1
  map_one' := by change fiberScalar 1 * fiberMotionTime C 1 = 1; rw [map_one,map_one,one_mul]
  map_mul' x y := by
    change fiberScalar (x.2*y.2) * fiberMotionTime C (x.1*y.1) = _
    rw [map_mul,map_mul]
    calc
      _ = fiberScalar x.2*(fiberScalar y.2*fiberMotionTime C x.1)*fiberMotionTime C y.1 := by group
      _ = (fiberScalar x.2*fiberMotionTime C x.1)*(fiberScalar y.2*fiberMotionTime C y.1) := by
        rw [(fiberScalar_commute y.2 (fiberMotionTime C x.1)).eq]; group

/-- All lifts of a vertical translation obeying the time equation up to
a scalar. Keeping the scalar makes it a continuous character of the group. -/
def quasiFiberLift (q : FiberPhase η G) : Subgroup (FiberMotion η G × Circle) :=
  (((MulAut.conj (SemidirectProduct.inl q : FiberMotion η G)⁻¹).toMonoidHom).comp
    (MonoidHom.fst (FiberMotion η G) Circle)).eqLocus (scalarFiberTime C)

theorem quasiFiberLift_mem_iff (q : FiberPhase η G) (h : FiberMotion η G) (c : Circle) :
    (h,c) ∈ quasiFiberLift C q ↔ h.left*fiberPhasePull h.right q =
      q*(AEEqFun.const (Y × G) c * phasePull ((C.groupLift (compactHaarProbability G)).preserves 1) h.left) := by
  let F : FiberMotion η G := SemidirectProduct.inl q
  change F⁻¹*h*(F⁻¹)⁻¹ = fiberScalar c*fiberMotionTime C h ↔ _
  rw [inv_inv,mul_assoc,inv_mul_eq_iff_eq_mul]
  constructor
  · intro he
    have hl := congrArg SemidirectProduct.left he
    change h.left*fiberPhasePull h.right q =
      q*fiberPhasePull 1 (AEEqFun.const _ c*fiberPhasePull 1 (phasePull _ h.left)) at hl
    simpa only [fiberPhasePull_one] using hl
  · intro he
    apply SemidirectProduct.ext
    · change h.left*fiberPhasePull h.right q = q*fiberPhasePull 1 (AEEqFun.const _ c*fiberPhasePull 1 (phasePull _ h.left))
      simpa only [fiberPhasePull_one] using he
    · change h.right*1 = 1*(1*h.right)
      simp

def quasiFiberLiftBase (q : FiberPhase η G) : quasiFiberLift C q →* G :=
  (SemidirectProduct.rightHom.comp (MonoidHom.fst (FiberMotion η G) Circle)).comp (quasiFiberLift C q).subtype

def quasiFiberLiftScalar (q : FiberPhase η G) : Circle →* quasiFiberLift C q :=
  (MonoidHom.prod fiberScalar 1).codRestrict _ fun c => by
    apply (quasiFiberLift_mem_iff C q (fiberScalar c) 1).mpr
    change AEEqFun.const _ c*fiberPhasePull 1 q = q*(1*AEEqFun.const _ c)
    rw [fiberPhasePull_one,one_mul,mul_comm]

theorem quasiFiberLiftScalar_commute (q : FiberPhase η G) (c : Circle) (h : quasiFiberLift C q) :
    Commute (quasiFiberLiftScalar C q c) h :=
  Subtype.ext (Prod.ext (fiberScalar_commute c h.val.1).eq (by change 1*h.val.2 = h.val.2*1; simp))

theorem quasiFiberLiftScalar_injective (q : FiberPhase η G) : Injective (quasiFiberLiftScalar C q) := by
  intro c d he
  have eq : (AEEqFun.const (Y × G) c : FiberPhase η G) = AEEqFun.const _ d :=
    congrArg (fun h : quasiFiberLift C q => h.val.1.left) he
  exact (AEEqFun.mk_eq_mk.mp eq).exists.choose_spec

theorem mem_quasiFiberLiftBase_range (q : Y × G → Circle) (hq : Measurable q)
    (u : G) (c : Circle) (h : verticalPhaseCondition C q u c) :
    u ∈ (quasiFiberLiftBase C (AEEqFun.mk q hq.aestronglyMeasurable)).range := by
  obtain ⟨b,hb,he⟩ := h
  let B : FiberPhase η G := AEEqFun.mk b hb.aestronglyMeasurable
  let Q : FiberPhase η G := AEEqFun.mk q hq.aestronglyMeasurable
  refine ⟨⟨(⟨B,u⟩,c),(quasiFiberLift_mem_iff C Q _ c).mpr ?_⟩,rfl⟩
  apply AEEqFun.mk_eq_mk.mpr
  filter_upwards [he] with x hx
  change b x*q (fiberRight u x) = q x*(c*b ((C.groupLift (compactHaarProbability G)).shift 1 x))
  rw [hx]
  calc
    _ = b x*((q (fiberRight u x)/q x/c)*c*q x) := by rw [div_mul_cancel,div_mul_cancel]
    _ = _ := by ac_rfl

theorem quasiFiberLift_range_open [StandardBorelSpace Y]
    (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (q : Y × G → Circle) (hq : Measurable q) (k : ℕ)
    (ht : HasCubePhase (C.groupLift (compactHaarProbability G)) (k+2) q) :
    IsOpen ((quasiFiberLiftBase C (AEEqFun.mk q hq.aestronglyMeasurable)).range : Set G) := by
  obtain ⟨H,hH⟩ := open_quasi_vertical_directions C hE q hq k ht
  apply Subgroup.isOpen_of_mem_nhds _ (g := (1:G))
  apply mem_of_superset (H.isOpen.mem_nhds H.one_mem)
  intro u hu
  obtain ⟨c,hc⟩ := (hH u).mp hu
  exact mem_quasiFiberLiftBase_range C q hq u c hc

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Filter Set
open scoped Pointwise Topology

noncomputable section

variable {H G : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group G] [TopologicalSpace G]

/-- An open lift projection with a central scalar ambiguity near the
identity admits a continuous local section there. The projection need
only cover an open subgroup of the target. -/
theorem scalar_local_section (p : H →* G) (hp : Continuous p) (ho : IsOpenMap p)
    (j : Circle →* H) (hj : Continuous j) (hj0 : ∀ c, p (j c) = 1)
    (M : H → ℂ) (hM : Continuous M) (h₁ : M 1 = 1) (hscale : ∀ c h, M (j c*h) = (c:ℂ)*M h)
    (hker : ∀ h, p h = 1 → M h ≠ 0 → ∃ c, h = j c) :
    ∃ (θ : G → H) (V : Set G), IsOpen V ∧ 1 ∈ V ∧ θ 1 = 1 ∧
      ∀ s ∈ V, ContinuousAt θ s ∧ p (θ s) = s := by
  classical
  let N (h : H) := j (meanDirection (M h))⁻¹*h
  have hN1 : N 1 = 1 := by simp [N,h₁,meanDirection_one]
  have hNp (h : H) : p (N h) = p h := by simp [N,map_mul,hj0]
  have hNc (h : H) (hh : M h ∈ Complex.slitPlane) : ContinuousAt N h :=
    (hj.continuousAt.comp ((continuousAt_meanDirection hh).comp hM.continuousAt).inv).mul continuousAt_id
  have orbit (c : Circle) (h : H) (hh : M h ≠ 0) : N (j c*h) = N h := by
    simp only [N,hscale,meanDirection_circle_mul c hh,mul_inv_rev,map_mul,map_inv]
    group
  let O := M ⁻¹' Complex.slitPlane
  have hop : IsOpen O := Complex.isOpen_slitPlane.preimage hM
  have hone : (1:H) ∈ O := by simp [O,h₁]
  obtain ⟨B,hB,_,hBi,hBB⟩ := exists_closed_nhds_one_inv_eq_mul_subset (hop.mem_nhds hone)
  let D := interior B ∩ O
  have hD : IsOpen D := isOpen_interior.inter hop
  have hD1 : 1 ∈ D := ⟨mem_interior_iff_mem_nhds.mpr hB,hone⟩
  have unq (h : H) (hh : h ∈ D) (g : H) (hg : g ∈ D) (he : p h = p g) : N h = N g := by
    have hd : h/g ∈ B/B := div_mem_div (interior_subset hh.1) (interior_subset hg.1)
    rw [div_eq_mul_inv,hBi] at hd
    obtain ⟨c,hc⟩ := hker (h/g) (by rw [map_div,he,div_self']) (Complex.slitPlane_ne_zero (hBB hd))
    rw [div_eq_iff_eq_mul.mp hc,orbit c g (Complex.slitPlane_ne_zero hg.2)]
  let V := p '' D
  let θ (s : G) := if hs : s ∈ V then N hs.choose else 1
  have he (h : H) (hh : h ∈ D) : θ (p h) = N h := by
    have hs : p h ∈ V := ⟨h,hh,rfl⟩
    dsimp only [θ]
    rw [dite_eq_left hs]
    exact unq _ hs.choose_spec.1 _ hh hs.choose_spec.2
  refine ⟨θ,V,ho D hD,⟨1,hD1,map_one p⟩,?_,?_⟩
  · simpa only [map_one,hN1] using he 1 hD1
  · rintro _ ⟨h,hh,rfl⟩
    refine ⟨?_,by rw [he h hh,hNp]⟩
    have hcomp : ContinuousAt (θ ∘ p) h := by
      apply (hNc h hh.2).congr_of_eventuallyEq
      filter_upwards [hD.mem_nhds hh] with x hx
      exact he x hx
    change Tendsto θ (𝓝 (p h)) (𝓝 (θ (p h)))
    rw [←ho.map_nhds_eq (hp.continuousAt (x := h))]
    exact tendsto_map'_iff.mpr hcomp

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set
open scoped Real

noncomputable section

variable {U : Type*} [Group U] [MetricSpace U] [IsTopologicalGroup U] [CompactSpace U]

set_option maxHeartbeats 800000 in
/-- A continuous central circle defect on a compact group that stays in a
small arc is an explicit coboundary. The primitive is the Haar average of
the principal arguments, with the same uniform bound. -/
theorem small_circle_defect_coboundary (β : U → U → Circle) (hc : Continuous (uncurry β))
    (hm : ∀ u v w, β u v * β (u*v) w = β v w * β u (v*w)) {r : ℝ} (hr : r ≤ Real.pi/4)
    (ha : ∀ u v, β u v ∈ Circle.centeredArc r) :
    ∃ a : C(U,ℝ), (∀ u, |a u| ≤ r) ∧ ∀ u v, β u v = Circle.exp (a u + a v - a (u*v)) := by
  borelize U
  let ν := compactHaarProbability U
  let b (u v : U) := Complex.arg (β u v : ℂ)
  have hπ : 0 < Real.pi := Real.pi_pos
  have hb (u v : U) : |b u v| < r := (Circle.mem_centeredArc (by linarith : r ≤ Real.pi)).mp (ha u v)
  have hcb : Continuous (uncurry b) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have harg : (β z.1 z.2 : ℂ).arg < Real.pi := lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le (hb _ _) (by linarith))
    have hval : ContinuousAt (fun t : U × U => (β t.1 t.2 : ℂ)) z := (continuous_subtype_val.comp hc).continuousAt
    change ContinuousAt (Complex.arg ∘ (fun t : U × U => (β t.1 t.2 : ℂ))) z
    exact ContinuousAt.comp (f := fun t : U × U => (β t.1 t.2 : ℂ)) (x := z)
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.mpr ⟨harg.ne,(β z.1 z.2).coe_ne_zero⟩)) hval
  have hsum (u v w : U) : b u v + b (u*v) w = b v w + b u (v*w) := by
    have hI (i j k l : U) : b i j + b k l ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
      obtain ⟨h₁,h₂⟩ := abs_lt.mp (hb i j)
      obtain ⟨h₃,h₄⟩ := abs_lt.mp (hb k l)
      constructor <;> linarith
    apply Circle.exp_injOn_Icc (by linarith : Real.pi/2 - (-(Real.pi/2)) < 2*Real.pi) (hI _ _ _ _) (hI _ _ _ _)
    simpa only [Circle.exp_add,b,Circle.exp_arg] using hm u v w
  let a : C(U,ℝ) := ⟨fun u => ∫ w, b u w ∂ν,by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous (μ := ν) hcb
      (isCompact_univ : IsCompact (univ : Set U))⟩
  have hi (u : U) : Integrable (b u) ν :=
    (hcb.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨a,fun u => ?_,fun u v => ?_⟩
  · simpa only [a,ContinuousMap.coe_mk,Real.norm_eq_abs,probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := ν) (f := b u) (ae_of_all _ fun w => (hb u w).le)
  · have h : b u v + a (u*v) = a v + a u := calc
      _ = ∫ w, b u v + b (u*v) w ∂ν := by simp [a,integral_add (integrable_const _) (hi _)]
      _ = ∫ w, b v w + b u (v*w) ∂ν := integral_congr_ae (ae_of_all _ (hsum u v))
      _ = a v + a u := by
        have hvc : Continuous (fun w : U => b u (v*w)) :=
          hcb.comp (continuous_const.prodMk (continuous_const.mul continuous_id))
        have hv := hvc.integrable_of_hasCompactSupport (μ := ν) (.of_compactSpace _)
        rw [integral_add (hi v) hv,integral_mul_left_eq_self (μ := ν) (b u) v]
        rfl
    have he : b u v = a u + a v - a (u*v) := by linarith
    rw [←he]
    exact (Circle.exp_arg _).symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set
open scoped Real

noncomputable section

/-- No nontrivial group of circle phases is contained in a fixed small
arc. Principal arguments would define a bounded additive homomorphism. -/
theorem circle_hom_trivial_of_small_arc {D : Type*} [Monoid D] (χ : D →* Circle)
    (ha : ∀ u, χ u ∈ Circle.centeredArc (Real.pi/4)) : χ = 1 := by
  let b (u : D) := Complex.arg (χ u : ℂ)
  have hπ := Real.pi_pos
  have hb (u : D) : |b u| < Real.pi/4 := (Circle.mem_centeredArc (by linarith)).mp (ha u)
  have hm (u v : D) : b (u*v) = b u + b v := by
    have hu := abs_lt.mp (hb u)
    have hv := abs_lt.mp (hb v)
    have huv := abs_lt.mp (hb (u*v))
    apply Circle.exp_injOn_Icc (a := -(Real.pi/2)) (b := Real.pi/2) (by linarith)
      (by constructor <;> linarith) (by constructor <;> linarith)
    simp only [b,Circle.exp_arg,Circle.exp_add,map_mul]
  have hn (u : D) (n : ℕ) : b (u^n) = (n:ℝ)*b u := by
    induction n with
    | zero => simp [b]
    | succ n ih => rw [pow_succ,hm,ih,Nat.cast_succ,add_mul,one_mul]
  apply MonoidHom.ext
  intro u
  have hz : b u = 0 := by
    by_contra h
    have hp := abs_pos.mpr h
    obtain ⟨n,hn'⟩ := exists_nat_gt (Real.pi/4 / |b u|)
    have he := hb (u^n)
    rw [hn,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at he
    linarith [(div_lt_iff₀ hp).mp hn']
  change χ u = 1
  rw [←Circle.exp_arg (χ u)]
  change Circle.exp (b u) = 1
  rw [hz,Circle.exp_zero]

variable {U L : Type*} [Group U] [MetricSpace U] [IsTopologicalGroup U] [CompactSpace U]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

omit [MetricSpace U] [IsTopologicalGroup U] [CompactSpace U] [TopologicalSpace L] [IsTopologicalGroup L] in
/-- Centrality and associativity force the scalar multiplication defect of a
section to be a two-cocycle. -/
theorem central_section_defect_identity (j : Circle →* L) (hj : Injective j) (θ : U → L)
    (β : U → U → Circle) (hcent : ∀ c u, Commute (j c) (θ u))
    (hd : ∀ u v, θ u*θ v = j (β u v)*θ (u*v)) (u v w : U) :
    β u v * β (u*v) w = β v w * β u (v*w) := by
  apply hj
  apply mul_right_cancel (b := θ (u*(v*w)))
  calc
    _ = j (β u v) * (j (β (u*v) w) * θ ((u*v)*w)) := by rw [map_mul,mul_assoc,mul_assoc u v w]
    _ = θ u * (θ v * θ w) := by rw [←hd,←mul_assoc,←hd,mul_assoc]
    _ = j (β v w) * (θ u * θ (v*w)) := by rw [hd v w,←mul_assoc,(hcent _ _).symm.eq,mul_assoc]
    _ = _ := by rw [hd u (v*w),map_mul,mul_assoc]

/-- Correct a continuous section with small central multiplication defect
to an actual homomorphism without changing its projection modulo the center. -/
theorem split_small_central_section (j : ContinuousMonoidHom Circle L) (hj : Injective j) (θ : C(U,L))
    (β : U → U → Circle) (hc : Continuous (uncurry β)) (hcent : ∀ c u, Commute (j c) (θ u))
    (hd : ∀ u v, θ u*θ v = j (β u v)*θ (u*v)) {r : ℝ} (hr : r ≤ Real.pi/4)
    (ha : ∀ u v, β u v ∈ Circle.centeredArc r) :
    ∃ (a : C(U,ℝ)) (φ : ContinuousMonoidHom U L), (∀ u, |a u| ≤ r) ∧
      ∀ u, φ u = j (Circle.exp (-(a u))) * θ u := by
  have hm := central_section_defect_identity j.toMonoidHom hj θ β hcent hd
  obtain ⟨a,hab,he⟩ := small_circle_defect_coboundary β hc hm hr ha
  let l (u : U) := j (Circle.exp (-(a u)))
  let f (u : U) := l u * θ u
  have hc' (u v : U) : l u * l v * j (β u v) = l (u*v) := by
    simp only [l,he,←map_mul,←Circle.exp_add]
    congr 2
    ring
  have hf (u v : U) : f u * f v = f (u*v) := by
    change (l u * θ u) * (l v * θ v) = l (u*v) * θ (u*v)
    calc
      _ = (l u*l v)*(θ u*θ v) := by
        have hs : θ u*l v = l v*θ u := (hcent _ _).symm.eq
        simp only [mul_assoc]
        rw [←mul_assoc (θ u),hs,mul_assoc]
      _ = _ := by rw [hd,←mul_assoc,hc']
  let φ : ContinuousMonoidHom U L := {
    toFun := f
    map_one' := by
      have h : f 1 * f 1 = f 1 * 1 := by rw [hf,one_mul,mul_one]
      exact mul_left_cancel h
    map_mul' := fun u v => (hf u v).symm
    continuous_toFun := (j.continuous.comp (Circle.exp.continuous.comp a.continuous.neg)).mul θ.continuous }
  exact ⟨a,φ,hab,fun _ => rfl⟩

end

end OddLogChowla

end
