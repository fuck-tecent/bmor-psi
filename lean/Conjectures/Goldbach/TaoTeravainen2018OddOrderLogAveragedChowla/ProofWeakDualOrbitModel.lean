import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofQuadraticCommutators
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofAbelianCornerCover
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantKernelOperator
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Measure.SeparableMeasure

section

namespace OddLogChowla

open MeasureTheory Set Function

noncomputable section

/-- If each constant vertical right shift is realized by a measure-preserving
transformation, averaging over the group identifies the exact joint law. -/
theorem joint_law_of_vertical_right_shifts {Ω B H : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [Group H] [MeasurableSpace H] [MeasurableMul₂ H] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {σ : Measure B} (ξ : Measure H) [IsProbabilityMeasure ξ] [Measure.IsMulLeftInvariant ξ]
    (b : Ω → B) (hb : MeasurePreserving b ρ σ) (u : Ω → H) (hu : Measurable u)
    (hshift : ∀ h : H, ∃ U : Ω → Ω, MeasurePreserving U ρ ρ ∧ ∀ z, b (U z) = b z ∧ u (U z) = u z*h) :
    MeasurePreserving (fun z => (b z,u z)) ρ (σ.prod ξ) := by
  let q := fun z => (b z,u z)
  let p := fun z : Ω × H => (b z.1,u z.1*z.2)
  have hq : Measurable q := hb.measurable.prodMk hu
  have hp : MeasurePreserving p (ρ.prod ξ) (σ.prod ξ) :=
    hb.skew_product ((hu.comp measurable_fst).mul measurable_snd)
      (ae_of_all _ fun z => (measurePreserving_mul_left ξ (u z)).map_eq)
  refine ⟨hq,?_⟩
  ext s hs
  rw [Measure.map_apply hq hs,←hp.map_eq,Measure.map_apply hp.measurable hs,Measure.prod_apply_symm (hp.measurable hs)]
  have hsec (h : H) : ρ ((fun z => (z,h)) ⁻¹' (p ⁻¹' s)) = ρ (q ⁻¹' s) := by
    obtain ⟨U,hU,hval⟩ := hshift h
    have he : (fun z => (z,h)) ⁻¹' (p ⁻¹' s) = U ⁻¹' (q ⁻¹' s) := by
      ext z
      change (b z,u z*h) ∈ s ↔ (b (U z),u (U z)) ∈ s
      rw [(hval z).1,(hval z).2]
    exact he ▸ hU.measure_preimage (hq hs).nullMeasurableSet
  simp only [hsec,lintegral_const,measure_univ,mul_one]

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]
  [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {η : Measure Y} [IsProbabilityMeasure η] (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)

/-- Separate each vertex of a true cube of a skew product into its base
coordinate and its group coordinate. -/
def skewCubeGrouping (d : ℕ) :
    (fullCubeCoordinates d (D.groupLift (compactHaarProbability G))).cube.Space →
      (fullCubeCoordinates d S).cube.Space × (CubeAddress d → G) :=
  let E := D.groupLift (compactHaarProbability G)
  fun z => (fullCubeFactorMap E S Prod.fst d z,fun w => (cubeVertex E d w z).2)

/-- The true cube law, in grouped coordinates, is the base cube joined
with an independent Haar variable at every vertex. This stops at the
highest level for which the lower projections are supplied. -/
theorem skewCubeGrouping_preserves (d : ℕ)
    (hfactor : ∀ j < d, ∀ a : UnitObservation (Y × G), ∃ b : UnitObservation Y,
      (cornerProjection (j+1) (D.groupLift (compactHaarProbability G)) a).val =ᵐ[η.prod (compactHaarProbability G)] b.val ∘ Prod.fst) :
    MeasurePreserving (skewCubeGrouping S D d) (fullCubeCoordinates d (D.groupLift (compactHaarProbability G))).cube.measure
      ((fullCubeCoordinates d S).cube.measure.prod (Measure.pi (fun _ : CubeAddress d => compactHaarProbability G))) := by
  let E := D.groupLift (compactHaarProbability G)
  let P := fullCubeCoordinates d E
  let B := fullCubeCoordinates d S
  let b := fullCubeFactorMap E S Prod.fst d
  let u (z : P.cube.Space) (w : CubeAddress d) := (cubeVertex E d w z).2
  let ξ := Measure.pi (fun _ : CubeAddress d => compactHaarProbability G)
  have hb : MeasurePreserving b P.cube.measure B.cube.measure :=
    fullCubeFactorMap_preserves E S Prod.fst measurePreserving_fst (fun _ _ => rfl) d
  have hu : Measurable u := Measurable.of_eval fun w => measurable_snd.comp (cubeVertex_preserves E d w).measurable
  apply joint_law_of_vertical_right_shifts ξ b hb u hu
  intro h
  let f (w : CubeAddress d) := fiberRight (Y := Y) (h w)
  refine ⟨vertexwiseCubeMap E d f,vertexwiseCubeMap_preserves E S (p := Prod.fst) measurePreserving_fst
    (fun _ _ => rfl) d hfactor f (fun w => measurePreserving_fiberRight (h w)) (fun _ _ => rfl),?_⟩
  intro z
  refine ⟨fullCubeFactorMap_vertexwise E S Prod.fst d f (fun _ _ => rfl) z,funext fun w => ?_⟩
  exact congrArg Prod.snd (vertexwiseCubeMap_vertex E d f w z)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {Y : Type*} [MeasurableSpace Y] {η : Measure Y}

/-- In an ergodic system the diagonal and all origin-fixing time faces act
jointly ergodically on every genuine cube measure. -/
theorem cube_face_invariant_full (S : StationaryIntAction Y η) (hE : Ergodic (S.shift 1) η)
    (P : CubeCoordinates S) {s : Set P.cube.Space} (hs : MeasurableSet s) (hpos : P.cube.measure s ≠ 0)
    (hface : ∀ i, (P.cube.faceAction i).shift 1 ⁻¹' s =ᵐ[P.cube.measure] s)
    (hdiag : P.cube.diagonal.shift 1 ⁻¹' s =ᵐ[P.cube.measure] s) : ∀ᵐ z ∂P.cube.measure, z ∈ s := by
  let H := UnitObservation.indicatorOne s hs
  have inv {u : P.cube.Space → P.cube.Space} (h : u ⁻¹' s =ᵐ[P.cube.measure] s) :
      H.val ∘ u =ᵐ[P.cube.measure] H.val := by
    filter_upwards [h] with z hz
    change u z ∈ s ↔ z ∈ s at hz
    by_cases hx : z ∈ s <;> simp [H,UnitObservation.indicatorOne,hz,hx]
  obtain ⟨g,hg⟩ := P.cube.fixed H (fun i => inv (hface i))
  have hg' : g.val ∘ S.shift 1 =ᵐ[η] g.val := by
    apply ae_eq_of_comp_cover P.cube.preserves (g.measurable.comp (S.preserves 1).measurable) g.measurable
    filter_upwards [(P.cube.diagonal.preserves 1).quasiMeasurePreserving.ae hg,inv hdiag,hg] with z h₁ h₂ h₃
    change g (S.shift 1 (P.cube.origin z)) = g (P.cube.origin z)
    rw [←P.origin_comm]
    exact h₁.symm.trans (h₂.trans h₃)
  obtain ⟨c,hc⟩ := hE.ae_eq_const_of_ae_eq_comp₀ g.measurable.nullMeasurable hg'
  have hH : H.val =ᵐ[P.cube.measure] fun _ => c := hg.trans (P.cube.preserves.quasiMeasurePreserving.ae hc)
  have hn : c ≠ 0 := by
    rintro rfl
    apply hpos
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hH] with z hz hx
    simp [H,UnitObservation.indicatorOne,hx] at hz
  filter_upwards [hH] with z hz
  by_contra hx
  exact hn (by simpa [H,UnitObservation.indicatorOne,hx] using hz.symm)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] {η : Measure Y} [IsProbabilityMeasure η]

/-- The total time at a vertex when each origin-fixing face receives an
independent integer time. The outermost face uses index zero. -/
def faceTimeWeight : (d : ℕ) → (Fin d → ℤ) → CubeAddress d → ℤ
  | 0, _, _ => 0
  | d+1, a, (false,v) => faceTimeWeight d (fun i => a i.succ) v
  | d+1, a, (true,v) => a 0 + faceTimeWeight d (fun i => a i.succ) v

theorem faceTimeWeight_add (d : ℕ) (a b : Fin d → ℤ) (v : CubeAddress d) :
    faceTimeWeight d (a+b) v = faceTimeWeight d a v+faceTimeWeight d b v := by
  induction d with
  | zero => simp [faceTimeWeight]
  | succ d ih =>
    rcases v with ⟨t,v⟩
    cases t
    · exact ih _ _ v
    · change (a 0+b 0)+faceTimeWeight d _ v = (a 0+faceTimeWeight d _ v)+(b 0+faceTimeWeight d _ v)
      rw [show (fun i : Fin d => (a+b) i.succ) = (fun i => a i.succ)+(fun i => b i.succ) from rfl,ih]
      abel

theorem faceTimeWeight_zero (d : ℕ) (v : CubeAddress d) : faceTimeWeight d 0 v = 0 := by
  have h := faceTimeWeight_add d 0 0 v
  rw [zero_add] at h
  omega

theorem cubeVertex_shift (S : StationaryIntAction Y η) (d : ℕ) (v : CubeAddress d) (k : ℤ)
    (z : (fullCubeCoordinates d S).cube.Space) :
    cubeVertex S d v ((fullCubeCoordinates d S).cube.diagonal.shift k z) = S.shift k (cubeVertex S d v z) := by
  induction d with
  | zero => rfl
  | succ d ih => rcases v with ⟨b,v⟩; cases b <;> exact ih v _

theorem cubeVertex_ext (S : StationaryIntAction Y η) (d : ℕ) {z w : (fullCubeCoordinates d S).cube.Space}
    (h : ∀ v, cubeVertex S d v z = cubeVertex S d v w) : z = w := by
  induction d with
  | zero => exact h ()
  | succ d ih => exact Prod.ext (ih (fun v => h (false,v))) (ih (fun v => h (true,v)))

/-- The corresponding product of the actual time faces, written
recursively in the true cube coordinates. -/
def cubeTimeFaces (S : StationaryIntAction Y η) : (d : ℕ) → (Fin d → ℤ) →
    (fullCubeCoordinates d S).cube.Space → (fullCubeCoordinates d S).cube.Space
  | 0, _ => id
  | d+1, a =>
    let L := cubeTimeFaces S d (fun i => a i.succ)
    Prod.map L ((fullCubeCoordinates d S).cube.diagonal.shift (a 0) ∘ L)

theorem cubeTimeFaces_vertex (S : StationaryIntAction Y η) (d : ℕ) (a : Fin d → ℤ)
    (v : CubeAddress d) (z : (fullCubeCoordinates d S).cube.Space) :
    cubeVertex S d v (cubeTimeFaces S d a z) = S.shift (faceTimeWeight d a v) (cubeVertex S d v z) := by
  induction d with
  | zero => exact (S.shift_zero _).symm
  | succ d ih =>
    rcases v with ⟨b,v⟩
    cases b
    · exact ih _ v z.1
    · change cubeVertex S d v ((fullCubeCoordinates d S).cube.diagonal.shift (a 0) (cubeTimeFaces S d _ z.2)) =
        S.shift (a 0+faceTimeWeight d _ v) (cubeVertex S d v z.2)
      rw [cubeVertex_shift,ih,S.shift_add]

theorem cubeTimeFaces_add (S : StationaryIntAction Y η) (d : ℕ) (a b : Fin d → ℤ)
    (z : (fullCubeCoordinates d S).cube.Space) :
    cubeTimeFaces S d a (cubeTimeFaces S d b z) = cubeTimeFaces S d (a+b) z := by
  apply cubeVertex_ext S d
  intro v
  simp only [cubeTimeFaces_vertex,faceTimeWeight_add,S.shift_add]

theorem cubeTimeFaces_zero (S : StationaryIntAction Y η) (d : ℕ) (z : (fullCubeCoordinates d S).cube.Space) :
    cubeTimeFaces S d 0 z = z := by
  apply cubeVertex_ext S d
  intro v
  rw [cubeTimeFaces_vertex,faceTimeWeight_zero,S.shift_zero]

theorem cubeTimeFaces_comm (S : StationaryIntAction Y η) (d : ℕ) (a : Fin d → ℤ) (k : ℤ)
    (z : (fullCubeCoordinates d S).cube.Space) :
    cubeTimeFaces S d a ((fullCubeCoordinates d S).cube.diagonal.shift k z) =
      (fullCubeCoordinates d S).cube.diagonal.shift k (cubeTimeFaces S d a z) := by
  apply cubeVertex_ext S d
  intro v
  simp only [cubeTimeFaces_vertex,cubeVertex_shift,←S.shift_add,add_comm _ k]

theorem cubeTimeFaces_preserves (S : StationaryIntAction Y η) (d : ℕ) (a : Fin d → ℤ) :
    MeasurePreserving (cubeTimeFaces S d a) (fullCubeCoordinates d S).cube.measure (fullCubeCoordinates d S).cube.measure := by
  induction d with
  | zero => exact MeasurePreserving.id η
  | succ d ih =>
    let P := fullCubeCoordinates d S
    let L := cubeTimeFaces S d (fun i => a i.succ)
    have hl := relativeSquare_map_factor P.cube.diagonal P.cube.diagonal L (ih _)
      (fun n => cubeTimeFaces_comm S d _ n)
    exact ((P.step.cube.faceAction none).preserves (a 0)).comp hl

/-- Every individual generating face occurs in the finite tuple of time translations. -/
theorem cubeTimeFaces_generator (S : StationaryIntAction Y η) (d : ℕ) (i : (fullCubeCoordinates d S).cube.Face) :
    ∃ a : Fin d → ℤ, cubeTimeFaces S d a = ((fullCubeCoordinates d S).cube.faceAction i).shift 1 := by
  induction d with
  | zero => exact i.elim
  | succ d ih =>
    cases i with
    | none =>
      refine ⟨Fin.cons 1 0,funext fun z => ?_⟩
      exact Prod.ext (cubeTimeFaces_zero S d z.1)
        (congrArg ((fullCubeCoordinates d S).cube.diagonal.shift 1) (cubeTimeFaces_zero S d z.2))
    | some i =>
      obtain ⟨b,hb⟩ := ih i
      refine ⟨Fin.cons 0 b,funext fun z => ?_⟩
      exact Prod.ext (congrFun hb z.1) (((fullCubeCoordinates d S).cube.diagonal.shift_zero _).trans (congrFun hb z.2))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Reconstruct a point of the recursive cube space from its labelled
vertices. This concerns the measurable space and imposes no law on it. -/
def cubeFromVertices (T : StationaryIntAction X μ) : (d : ℕ) → (CubeAddress d → X) → (fullCubeCoordinates d T).cube.Space
  | 0,f => f ()
  | d+1,f => (cubeFromVertices T d (fun w => f (false,w)),cubeFromVertices T d (fun w => f (true,w)))

theorem cubeVertex_from_vertices (T : StationaryIntAction X μ) (d : ℕ) (f : CubeAddress d → X) (w : CubeAddress d) :
    cubeVertex T d w (cubeFromVertices T d f) = f w := by
  induction d with
  | zero => cases w; rfl
  | succ d ih => rcases w with ⟨b,w⟩; cases b <;> exact ih _ w

theorem measurable_cubeFromVertices (T : StationaryIntAction X μ) (d : ℕ) : Measurable (cubeFromVertices T d) := by
  induction d with
  | zero => exact measurable_pi_apply ()
  | succ d ih =>
    have hl : Measurable (fun f : CubeAddress (d+1) → X => fun w : CubeAddress d => f (false,w)) :=
      Measurable.of_eval fun w => measurable_pi_apply (false,w)
    have hr : Measurable (fun f : CubeAddress (d+1) → X => fun w : CubeAddress d => f (true,w)) :=
      Measurable.of_eval fun w => measurable_pi_apply (true,w)
    exact (ih.comp hl).prodMk (ih.comp hr)

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Group G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {η : Measure Y} [IsProbabilityMeasure η]
  (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)

/-- Grouping base and fibre vertices of a skew cube is a Borel
isomorphism of the underlying spaces in all dimensions. -/
def skewCubeGroupingEquiv (d : ℕ) :
    (fullCubeCoordinates d (D.groupLift (compactHaarProbability G))).cube.Space ≃ᵐ
      (fullCubeCoordinates d S).cube.Space × (CubeAddress d → G) := by
  let E := D.groupLift (compactHaarProbability G)
  let π := fullCubeFactorMap E S Prod.fst d
  let r (z : (fullCubeCoordinates d S).cube.Space × (CubeAddress d → G)) :=
    cubeFromVertices E d (fun w => (cubeVertex S d w z.1,z.2 w))
  have hπ := fullCubeFactorMap_preserves E S Prod.fst (measurePreserving_fst (μ := η) (ν := compactHaarProbability G)) (fun _ _ => rfl) d
  refine { toFun := skewCubeGrouping S D d, invFun := r,
           measurable_toFun := hπ.measurable.prodMk (Measurable.of_eval (fun w => measurable_snd.comp (cubeVertex_preserves E d w).measurable)),
           measurable_invFun := (measurable_cubeFromVertices E d).comp (Measurable.of_eval (fun w =>
             ((cubeVertex_preserves S d w).measurable.comp measurable_fst).prodMk ((measurable_pi_apply w).comp measurable_snd))),
           left_inv := ?_, right_inv := ?_ }
  · intro z
    apply cubeVertex_ext E d
    intro w
    change cubeVertex E d w (cubeFromVertices E d _) = _
    rw [cubeVertex_from_vertices]
    exact Prod.ext (fullCubeFactorMap_vertex E S Prod.fst d w z) rfl
  · intro z
    apply Prod.ext
    · apply cubeVertex_ext S d
      intro w
      change cubeVertex S d w (fullCubeFactorMap E S Prod.fst d (r z)) = _
      rw [fullCubeFactorMap_vertex]
      exact congrArg Prod.fst (cubeVertex_from_vertices E d _ w)
    · funext w
      exact congrArg Prod.snd (cubeVertex_from_vertices E d _ w)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X G : Type*} [mX : MeasurableSpace X] [Group G] {μ : Measure X}

/-- Representatives of a group action in the measure algebra. Each pair
satisfies the composition law on its own conull set. -/
structure MeasuredGroupRepresentatives (G X : Type*) [Group G] [MeasurableSpace X] (μ : Measure X) where
  act : G → X → X
  preserves : ∀ g, MeasurePreserving (act g) μ μ
  one_ae : act 1 =ᵐ[μ] id
  mul_ae : ∀ g h, act (g*h) =ᵐ[μ] act g ∘ act h

variable [StandardBorelSpace X] [IsProbabilityMeasure μ] (T : StationaryIntAction X μ)

theorem vertexwiseCubeMap_measurable (n : ℕ) (f : CubeAddress n → X → X) (hf : ∀ v, Measurable (f v)) :
    Measurable (vertexwiseCubeMap T n f) := by
  induction n with
  | zero => exact hf ()
  | succ n ih =>
    exact ((ih _ (fun v => hf (false,v))).comp measurable_fst).prodMk
      ((ih _ (fun v => hf (true,v))).comp measurable_snd)

theorem vertexwiseCubeMap_congr_ae (n : ℕ) {f g : CubeAddress n → X → X} (h : ∀ v, f v =ᵐ[μ] g v) :
    vertexwiseCubeMap T n f =ᵐ[(fullCubeCoordinates n T).cube.measure] vertexwiseCubeMap T n g := by
  have hh (v : CubeAddress n) := (cubeVertex_preserves T n v).quasiMeasurePreserving.ae (h v)
  filter_upwards [ae_all_iff.mpr hh] with z hz
  apply cubeVertex_ext T n
  intro v
  simpa only [vertexwiseCubeMap_vertex] using hz v

theorem vertexwiseCubeMap_id (n : ℕ) : vertexwiseCubeMap T n (fun _ => id) = id := by
  funext z
  apply cubeVertex_ext T n
  exact fun v => vertexwiseCubeMap_vertex T n _ v z

theorem vertexwiseCubeMap_comp (n : ℕ) (f g : CubeAddress n → X → X) :
    vertexwiseCubeMap T n (fun v => f v ∘ g v) = vertexwiseCubeMap T n f ∘ vertexwiseCubeMap T n g := by
  funext z
  apply cubeVertex_ext T n
  intro v
  simp only [comp_apply,vertexwiseCubeMap_vertex]

variable (A : MeasuredGroupRepresentatives G X μ)

/-- All vertex tuples preserving the true cube law, with their inverses.
This construction also works for actions defined only modulo null sets. -/
def admissibleCubeTuples (n : ℕ) : Subgroup (CubeAddress n → G) := by
  let ν := (fullCubeCoordinates n T).cube.measure
  let B (u : CubeAddress n → G) := vertexwiseCubeMap T n (A.act ∘ u)
  let Q (u : CubeAddress n → G) := MeasurePreserving (B u) ν ν
  have hm (u : CubeAddress n → G) : Measurable (B u) :=
    vertexwiseCubeMap_measurable T n _ (fun v => (A.preserves (u v)).measurable)
  have h1 : Q 1 := by
    have e := vertexwiseCubeMap_congr_ae T n (f := fun _ => A.act 1) (g := fun _ => id) (fun _ => A.one_ae)
    rw [vertexwiseCubeMap_id] at e
    exact ⟨hm 1,(Measure.map_congr e).trans Measure.map_id⟩
  have hmul (u v : CubeAddress n → G) (hu : Q u) (hv : Q v) : Q (u*v) := by
    have e := vertexwiseCubeMap_congr_ae T n (fun w => A.mul_ae (u w) (v w))
    rw [vertexwiseCubeMap_comp] at e
    exact ⟨hm _,(Measure.map_congr e).trans (hu.comp hv).map_eq⟩
  exact {
    carrier := {u | Q u ∧ Q u⁻¹}
    one_mem' := ⟨h1,by simpa only [inv_one] using h1⟩
    mul_mem' := fun {u v} hu hv => ⟨hmul _ _ hu.1 hv.1,by rw [mul_inv_rev]; exact hmul _ _ hv.2 hu.2⟩
    inv_mem' := fun {u} hu => ⟨hu.2,by simpa only [inv_inv] using hu.1⟩ }

theorem admissibleCubeTuples_preserves (n : ℕ) {u : CubeAddress n → G} (hu : u ∈ admissibleCubeTuples T A n) :
    MeasurePreserving (vertexwiseCubeMap T n (A.act ∘ u))
      (fullCubeCoordinates n T).cube.measure (fullCubeCoordinates n T).cube.measure := hu.1

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter
open scoped ENNReal Topology

noncomputable section

variable {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X}

namespace MeasuredGroupRepresentatives

/-- Inverse pullback on real Hilbert space for a group acting in the
measure algebra. The isometry is defined separately for each element. -/
def realKoopman (A : MeasuredGroupRepresentatives G X μ) (g : G) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (A.act g⁻¹) (A.preserves g⁻¹)

theorem realKoopman_mul (A : MeasuredGroupRepresentatives G X μ) (g h : G) (v : Lp ℝ 2 μ) :
    A.realKoopman (g*h) v = A.realKoopman g (A.realKoopman h v) := by
  apply Lp.ext
  change ⇑(Lp.compMeasurePreserving (A.act (g*h)⁻¹) (A.preserves (g*h)⁻¹) v) =ᵐ[μ] _
  simp only [mul_inv_rev]
  filter_upwards [Lp.coeFn_compMeasurePreserving v (A.preserves (h⁻¹*g⁻¹)),A.mul_ae h⁻¹ g⁻¹,
    Lp.coeFn_compMeasurePreserving (A.realKoopman h v) (A.preserves g⁻¹),
    (A.preserves g⁻¹).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v (A.preserves h⁻¹))]
    with x h1 h2 h3 h4
  exact h1.trans ((congrArg v h2).trans (h4.symm.trans h3.symm))

theorem realKoopman_ae_bound (A : MeasuredGroupRepresentatives G X μ) (v : Lp ℝ 2 μ)
    (hv : ∀ᵐ x ∂μ, |v x| ≤ 1) (g : G) : ∀ᵐ x ∂μ, |(A.realKoopman g v) x| ≤ 1 := by
  filter_upwards [Lp.coeFn_compMeasurePreserving v (A.preserves g⁻¹),
    (A.preserves g⁻¹).quasiMeasurePreserving.ae hv] with x hx h
  change |Lp.compMeasurePreserving (A.act g⁻¹) (A.preserves g⁻¹) v x| ≤ 1
  rwa [hx]

end MeasuredGroupRepresentatives

variable {Y : Type*} [MeasurableSpace Y] (m : Measure Y)

private theorem realL2_orderedModule : IsOrderedModule ℝ (Lp ℝ 2 μ) := by
  apply IsOrderedModule.of_smul_nonneg
  intro a ha b hb
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [(Lp.coeFn_nonneg b).mpr hb,Lp.coeFn_smul a b] with x hx he
  rw [he]
  exact mul_nonneg ha hx

/-- Bochner smoothing of a Hilbert-space-valued orbit by an L¹ test. -/
def l2OrbitIntegral (F : Y → Lp ℝ 2 μ) (φ : Lp ℝ 1 m) : Lp ℝ 2 μ := ∫ g, φ g • F g ∂m

theorem integrable_l2OrbitIntegrand (F : Y → Lp ℝ 2 μ) (hF : AEStronglyMeasurable F m) (B : ℝ)
    (hB : ∀ᵐ y ∂m, ‖F y‖ ≤ B) (φ : Lp ℝ 1 m) : Integrable (fun g => φ g • F g) m :=
  (L1.integrable_coeFn φ).smul_bdd B hF hB

/-- The essential bound for the integral follows by integration in the
ordered real L² space. Each group element may have its own null set. -/
theorem l2OrbitIntegral_ae_bound [IsFiniteMeasure μ] (F : Y → Lp ℝ 2 μ)
    (hF : AEStronglyMeasurable F m) (B : ℝ) (hB : ∀ᵐ g ∂m, ‖F g‖ ≤ B)
    (hb : ∀ᵐ g ∂m, ∀ᵐ x ∂μ, |F g x| ≤ 1) (φ : Lp ℝ 1 m) :
    ∀ᵐ x ∂μ, |l2OrbitIntegral m F φ x| ≤ ‖φ‖ := by
  let _ : IsOrderedModule ℝ (Lp ℝ 2 μ) := realL2_orderedModule
  let w := Lp.const 2 μ (1:ℝ)
  let L := fun g : Y => -(‖φ g‖) • w
  let U := fun g : Y => ‖φ g‖ • w
  let Z := fun g : Y => φ g • F g
  have hi : Integrable Z m := integrable_l2OrbitIntegrand m F hF B hB φ
  have hφ := (L1.integrable_coeFn φ).norm
  have hl : Integrable L m := hφ.neg.smul_const w
  have hu : Integrable U m := hφ.smul_const w
  have horder : ∀ᵐ g ∂m, L g ≤ Z g ∧ Z g ≤ U g := by
    filter_upwards [hb] with g hg
    have hpx : ∀ᵐ x ∂μ, L g x ≤ Z g x ∧ Z g x ≤ U g x := by
      filter_upwards [hg,Lp.coeFn_smul (-‖φ g‖) w,Lp.coeFn_smul ‖φ g‖ w,Lp.coeFn_smul (φ g) (F g),
        Lp.coeFn_const (p := 2) (μ := μ) (c := (1:ℝ))] with x hx hlx hux hzx hwx
      change (-‖φ g‖ • w) x ≤ (φ g • F g) x ∧ (φ g • F g) x ≤ (‖φ g‖ • w) x
      have hw : w x = 1 := hwx
      have hs : |φ g * F g x| ≤ ‖φ g‖ := by
        rw [abs_mul,Real.norm_eq_abs]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (abs_nonneg (φ g))
      simpa only [hlx,hux,hzx,Pi.smul_apply,smul_eq_mul,hw,mul_one] using abs_le.mp hs
    exact ⟨(Lp.coeFn_le _ _).mp (hpx.mono (fun x hx => hx.1)),(Lp.coeFn_le _ _).mp (hpx.mono (fun x hx => hx.2))⟩
  have h₁ := integral_mono_ae hl hi (horder.mono (fun g hg => hg.1))
  have h₂ := integral_mono_ae hi hu (horder.mono (fun g hg => hg.2))
  rw [show (∫ g, L g ∂m) = (-‖φ‖) • w by dsimp only [L]; rw [integral_smul_const,integral_neg,←L1.norm_eq_integral_norm]] at h₁
  rw [show (∫ g, U g ∂m) = ‖φ‖ • w by dsimp only [U]; rw [integral_smul_const,←L1.norm_eq_integral_norm]] at h₂
  filter_upwards [(Lp.coeFn_le _ _).mpr h₁,(Lp.coeFn_le _ _).mpr h₂,Lp.coeFn_smul (-‖φ‖) w,Lp.coeFn_smul ‖φ‖ w,
    Lp.coeFn_const (p := 2) (μ := μ) (c := (1:ℝ))] with x hx hy h1 h2 hw
  apply abs_le.mpr
  have hw' : w x = 1 := hw
  change -‖φ‖ ≤ (∫ g, Z g ∂m) x ∧ (∫ g, Z g ∂m) x ≤ ‖φ‖
  simpa only [h1,h2,Pi.smul_apply,smul_eq_mul,hw',mul_one] using And.intro hx hy

/-- For a strongly continuous real Koopman orbit, smoothing gives a
bounded observable for every L¹ test, with its precise essential bound. -/
theorem MeasuredGroupRepresentatives.smoothing_bound [IsFiniteMeasure μ] [TopologicalSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [OpensMeasurableSpace G] (A : MeasuredGroupRepresentatives G X μ)
    (m : Measure G) (v : Lp ℝ 2 μ) (hc : Continuous (fun g => A.realKoopman g v))
    (hv : ∀ᵐ x ∂μ, |v x| ≤ 1) (φ : Lp ℝ 1 m) :
    ∀ᵐ x ∂μ, |l2OrbitIntegral m (fun g => A.realKoopman g v) φ x| ≤ ‖φ‖ :=
  l2OrbitIntegral_ae_bound m _ hc.aestronglyMeasurable ‖v‖
    (ae_of_all _ (fun g => ((A.realKoopman g).norm_map v).le)) (ae_of_all _ (A.realKoopman_ae_bound v hv)) φ

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}

/-- Smoothing is continuous and real linear in the entire L¹ test
space, with Hilbert operator norm bounded by the orbit norm bound. -/
def l2OrbitIntegralCLM (m : Measure Y) (F : Y → Lp ℝ 2 μ) (hF : AEStronglyMeasurable F m)
    (B : ℝ) (hB : ∀ᵐ y ∂m, ‖F y‖ ≤ B) : Lp ℝ 1 m →L[ℝ] Lp ℝ 2 μ :=
  let I : Lp ℝ 1 m →ₗ[ℝ] Lp ℝ 2 μ := {
    toFun := l2OrbitIntegral m F
    map_add' := fun φ ψ => by
      unfold l2OrbitIntegral
      rw [← integral_add (integrable_l2OrbitIntegrand m F hF B hB φ) (integrable_l2OrbitIntegrand m F hF B hB ψ)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add φ ψ] with g hg
      rw [hg,Pi.add_apply,add_smul]
    map_smul' := fun c φ => by
      change (∫ g, (c • φ) g • F g ∂m) = c • ∫ g, φ g • F g ∂m
      rw [←integral_smul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c φ] with g hg
      rw [hg,Pi.smul_apply,smul_eq_mul,smul_smul] }
  I.mkContinuous B (fun φ => by
    change ‖∫ g, φ g • F g ∂m‖ ≤ B*‖φ‖
    calc
      _ ≤ ∫ g, ‖φ g • F g‖ ∂m := norm_integral_le_integral_norm _
      _ ≤ ∫ g, ‖φ g‖*B ∂m := by
        apply integral_mono_ae (integrable_l2OrbitIntegrand m F hF B hB φ).norm ((L1.integrable_coeFn φ).norm.mul_const B)
        filter_upwards [hB] with g hg
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left hg (norm_nonneg _)
      _ = _ := by rw [integral_mul_const,←L1.norm_eq_integral_norm,mul_comm])

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] (m : Measure G) [m.IsMulLeftInvariant]

/-- The left regular action on L¹ tests, with inverse translation in
the argument. Left Haar measure suffices for the isometry. -/
def leftHaarTest (g : G) : Lp ℝ 1 m →ₗᵢ[ℝ] Lp ℝ 1 m :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun h => g⁻¹*h) (measurePreserving_mul_left m g⁻¹)

theorem leftHaarTest_ae (g : G) (φ : Lp ℝ 1 m) :
    leftHaarTest m g φ =ᵐ[m] (fun h => φ (g⁻¹*h)) := Lp.coeFn_compMeasurePreserving φ (measurePreserving_mul_left m g⁻¹)

theorem leftHaarTest_mul (a b : G) (φ : Lp ℝ 1 m) : leftHaarTest m (a*b) φ = leftHaarTest m a (leftHaarTest m b φ) := by
  apply Lp.ext
  filter_upwards [leftHaarTest_ae m (a*b) φ,leftHaarTest_ae m a (leftHaarTest m b φ),
    (measurePreserving_mul_left m a⁻¹).quasiMeasurePreserving.ae_eq_comp (leftHaarTest_ae m b φ)] with h h1 h2 h3
  exact h1.trans ((congrArg φ (by rw [mul_inv_rev,mul_assoc])).trans (h3.symm.trans h2.symm))

theorem continuous_leftHaarTest [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
    [IsLocallyFiniteMeasure m] [m.InnerRegularCompactLTTop] (φ : Lp ℝ 1 m) :
    Continuous (fun g => leftHaarTest m g φ) := by
  let _ : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  change Continuous (fun g : G => DomMulAct.mk g⁻¹ • φ)
  exact (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const

/-- Covariance of the Hilbert-space smoothing operator for actual
measure-algebra actions. Only left translation of the test is needed. -/
theorem MeasuredGroupRepresentatives.smoothing_covariant (A : MeasuredGroupRepresentatives G X μ) (a : G) (v : Lp ℝ 2 μ)
    (φ : Lp ℝ 1 m) :
    A.realKoopman a (l2OrbitIntegral m (fun g => A.realKoopman g v) φ) =
      l2OrbitIntegral m (fun g => A.realKoopman g v) (leftHaarTest m a φ) := by
  unfold l2OrbitIntegral
  rw [←(A.realKoopman a).integral_comp_comm]
  let f (h : G) := φ (a⁻¹*h) • A.realKoopman h v
  calc
    _ = ∫ g, f (a*g) ∂m := by
      apply integral_congr_ae
      exact ae_of_all _ (fun g => by simp only [f,inv_mul_cancel_left,map_smul,A.realKoopman_mul])
    _ = ∫ h, f h ∂m := integral_mul_left_eq_self f a
    _ = _ := integral_congr_ae ((leftHaarTest_ae m a φ).mono (fun h he => congrArg (fun c : ℝ => c • A.realKoopman h v) he.symm))

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Filter Set Metric Topology TopologicalSpace MeasureTheory

noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weak-star unit ball of real bounded tests. -/
abbrev WeakTestBall := ↥(WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) 1)

instance weakTestBallCompact : CompactSpace (WeakTestBall E) :=
  isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1)

instance weakTestBallMetrizable [SeparableSpace E] : MetrizableSpace (WeakTestBall E) :=
  WeakDual.metrizable_of_isCompact ℝ E _ (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1)

variable {E}

/-- Unit dual vectors evaluate jointly continuously on a varying test
in norm and a varying functional in the weak-star topology. -/
theorem continuous_weakTestBall_evaluate : Continuous (fun z : WeakTestBall E × E => z.1.val z.2) := by
  have hbound (b : WeakTestBall E) (x y : E) : dist (b.val x) (b.val y) ≤ dist x y :=
    (b.val.toStrongDual.dist_le_opNorm x y).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp b.property) (dist_nonneg (x := x) (y := y)))
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hfix : Continuous (fun t : WeakTestBall E × E => t.1.val z.2) :=
    (WeakDual.eval_continuous z.2).comp (continuous_subtype_val.comp continuous_fst)
  filter_upwards [Metric.tendsto_nhds.mp (continuous_snd.tendsto z) _ (half_pos hε),
    Metric.tendsto_nhds.mp (hfix.tendsto z) _ (half_pos hε)] with w hv hw
  exact (dist_triangle _ (w.1.val z.2) _).trans_lt ((add_lt_add ((hbound w.1 w.2 z.2).trans_lt hv) hw).trans_eq (add_halves _))

variable {G : Type*} [Group G] (U : G → E →ₗᵢ[ℝ] E)

def weakTestMove (g : G) (b : WeakTestBall E) : WeakTestBall E :=
  ⟨StrongDual.toWeakDual (b.val.toStrongDual.comp (U g⁻¹).toContinuousLinearMap),by
    apply mem_closedBall_zero_iff.mpr
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
      (mem_closedBall_zero_iff.mp b.property) (U g⁻¹).norm_toContinuousLinearMap_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _))⟩

/-- A genuine group action on the whole compact dual ball. All points
and all group elements satisfy the group laws. -/
abbrev weakTestBallAction (h1 : ∀ x, U 1 x = x)
    (hm : ∀ g h x, U (g*h) x = U g (U h x)) : MulAction G (WeakTestBall E) where
  smul := weakTestMove U
  one_smul b := by
    apply Subtype.ext
    apply DFunLike.ext
    intro x
    change b.val (U (1:G)⁻¹ x) = b.val x
    rw [inv_one,h1]
  mul_smul g h b := by
    apply Subtype.ext
    apply DFunLike.ext
    intro x
    change b.val (U (g*h)⁻¹ x) = b.val (U h⁻¹ (U g⁻¹ x))
    rw [mul_inv_rev,hm]

theorem continuous_weakTestMove [TopologicalSpace G] [ContinuousInv G] (hc : ∀ x, Continuous (fun g => U g x)) :
    Continuous (fun z : G × WeakTestBall E => weakTestMove U z.1 z.2) := by
  apply Continuous.subtype_mk
  apply WeakDual.continuous_of_continuous_eval
  intro x
  exact continuous_weakTestBall_evaluate.comp (continuous_snd.prodMk ((hc x).comp (continuous_inv.comp continuous_fst)))

/-- The compact ball for left Haar L¹ tests has a strict continuous
action by precomposition with the inverse left regular translation. -/
theorem continuous_haar_weakTestMove [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] (m : Measure G) [m.IsMulLeftInvariant] [IsLocallyFiniteMeasure m] [m.InnerRegularCompactLTTop] :
    Continuous (fun z : G × WeakTestBall (Lp ℝ 1 m) => weakTestMove (leftHaarTest m) z.1 z.2) :=
  continuous_weakTestMove _ (continuous_leftHaarTest m)

end

end OddLogChowla

end
