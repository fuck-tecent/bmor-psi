import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCubePolynomialReadout
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMarkedCubeAxes
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofAbelianCornerCover
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCriticalLiftNormalizers
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDiagonalCubeSideMotions
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMeasuredPhaseMotionTopology

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

abbrev CriticalFaceIndex (n r : ℕ) := {w : CubeAddress n // cubeFaceRank n w = r}

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {η : Measure Y} [IsProbabilityMeasure η]
  (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)

def criticalFaceArray (n r : ℕ) (g : (fullCubeCoordinates r S).cube.Space → G)
    (z : (fullCubeCoordinates n (D.groupLift (compactHaarProbability G))).cube.Space) (i : CriticalFaceIndex n r) : G :=
  verticalDifference S D n i.val z / g (rankedCubeFace S n i.val i.property (skewCubeGrouping S D n z).1)

theorem measurable_criticalFaceArray (n r : ℕ) {g : (fullCubeCoordinates r S).cube.Space → G} (hg : Measurable g) :
    Measurable (criticalFaceArray S D n r g) := Measurable.of_eval fun i =>
  (measurable_verticalDifference S D n i.val).div ((hg.comp (rankedCubeFace_preserves S n i.val i.property).measurable).comp
    (measurable_fst.comp (skewCubeGroupingEquiv S D n).measurable))

variable {W : Type*} [MeasurableSpace W] {ζ : Measure W} {R : StationaryIntAction W ζ} {d : ℕ} {S}
  (A : AbelianCornerCover d S R)

/-- All critical-rank coordinates are independent Haar, jointly independent
of the full base cube law. This continues beyond the independent-vertex range. -/
theorem AbelianCornerCover.criticalFaceArray_preserves (n : ℕ) {g : (fullCubeCoordinates (d+1) S).cube.Space → A.Fiber}
    (hg : Measurable g) :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let P := fullCubeCoordinates n E
    let Q := fullCubeCoordinates n S
    let π := fullCubeFactorMap E S Prod.fst n
    MeasurePreserving (fun z => (π z,criticalFaceArray S A.cocycle n (d+1) g z)) P.cube.measure
      (Q.cube.measure.prod (Measure.pi (fun _ : CriticalFaceIndex n (d+1) => compactHaarProbability A.Fiber))) := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let π := fullCubeFactorMap E S Prod.fst n
  have hπ := fullCubeFactorMap_preserves E S Prod.fst (measurePreserving_fst (μ := η) (ν := compactHaarProbability A.Fiber))
    (fun _ _ => rfl) n
  apply joint_law_of_vertical_right_shifts _ π hπ _ (measurable_criticalFaceArray S A.cocycle n _ hg)
  intro t
  let p (w : CubeAddress n) := cubeFaceRank n w = d+1
  let h := selectedCubeLift n p t
  have hh := A.polynomialCube_preserves n (selectedCubeLift_polynomial n (d+1) t)
  refine ⟨rightCubeTuple S A.cocycle n h,hh,?_⟩
  intro z
  let U := rightCubeTuple S A.cocycle n h
  let e := skewCubeGrouping S A.cocycle n
  have he : e (U z) = ((e z).1,(e z).2*h) := skewGrouping_translate S A.cocycle n h z
  have hb := congrArg (fun v : (fullCubeCoordinates n S).cube.Space × (CubeAddress n → A.Fiber) => v.1) he
  refine ⟨hb,funext fun i => ?_⟩
  have hv : verticalDifference S A.cocycle n i.val (U z) = verticalDifference S A.cocycle n i.val z * t i := by
    change cubeDifferences n (e (U z)).2 i.val = cubeDifferences n (e z).2 i.val * t i
    rw [congrArg Prod.snd he,map_mul,Pi.mul_apply]
    exact congrArg (cubeDifferences n (e z).2 i.val * ·) (congrFun (selectedCubeDifferences_lift n p t) i)
  change verticalDifference S A.cocycle n i.val (U z) / g (rankedCubeFace S n i.val i.property (e (U z)).1) = _ * t i
  rw [hb,hv]
  exact mul_div_right_comm _ _ _

theorem AbelianCornerCover.criticalFaceArray_time (n : ℕ) (g : (fullCubeCoordinates (d+1) S).cube.Space → A.Fiber)
    (hgt : ∀ᵐ y ∂(fullCubeCoordinates (d+1) S).cube.measure, ∀ k : ℤ,
      g ((fullCubeCoordinates (d+1) S).cube.diagonal.shift k y) = (A.cocycle.cubeDerivative (d+1)).val k y*g y) :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let P := fullCubeCoordinates n E
    ∀ᵐ z ∂P.cube.measure, ∀ k : ℤ,
      criticalFaceArray S A.cocycle n (d+1) g (P.cube.diagonal.shift k z) = criticalFaceArray S A.cocycle n (d+1) g z := by
  have hi (i : CriticalFaceIndex n (d+1)) := A.criticalFace_time n i.val i.property g hgt
  filter_upwards [ae_all_iff.mpr hi] with z hz
  exact fun k => funext fun i => hz i k

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace H]
  {μ : Measure X} {η : Measure Y} [IsProbabilityMeasure η] (T : StationaryIntAction X μ) (S : StationaryIntAction Y η)

/-- Suppose invariant observations descend to a product factor on which
only the first coordinate evolves. They are then exactly the readouts of
the invariant code on the first coordinate and the second coordinate. -/
theorem stationary_product_factor_code (ξ : Measure H) [IsProbabilityMeasure ξ] (J : X → Y × H)
    (hJ : MeasurePreserving J μ (η.prod ξ)) (ht : J ∘ T.shift 1 =ᵐ[μ] Prod.map (S.shift 1) id ∘ J)
    (hread : ∀ f : UnitObservation X, f.val ∘ T.shift 1 =ᵐ[μ] f.val →
      ∃ b : UnitObservation (Y × H), f.val =ᵐ[μ] b.val ∘ J)
    (f : UnitObservation X) :
    (f.val ∘ T.shift 1 =ᵐ[μ] f.val) ↔ ∃ q : UnitObservation (LawSignal × H),
      ∀ᵐ x ∂μ, f x = q (invariantFieldCode S (J x).1,(J x).2) := by
  let D := Prod.map (S.shift 1) (id : H → H)
  let k (v : Y × H) := (invariantFieldCode S v.1,v.2)
  constructor
  · intro hi
    obtain ⟨b,hb⟩ := hread f hi
    have hbi : b.val ∘ D =ᵐ[η.prod ξ] b.val := by
      apply ae_eq_of_comp_cover hJ (b.measurable.comp ((S.preserves 1).measurable.prodMap measurable_id)) b.measurable
      filter_upwards [ht,(T.preserves 1).quasiMeasurePreserving.ae hb,hi,hb] with x hx hy hz hw
      exact (congrArg b.val hx.symm).trans (hy.symm.trans (hz.trans hw))
    obtain ⟨q,hq⟩ := invariant_product_readout S ξ b hbi
    exact ⟨q,hb.trans (hJ.quasiMeasurePreserving.ae hq)⟩
  · rintro ⟨q,hq⟩
    have hF : f.val =ᵐ[μ] q.val ∘ k ∘ J := hq
    filter_upwards [(T.preserves 1).quasiMeasurePreserving.ae hF,ht,hF] with x hx hz hy
    have he : k (D (J x)) = k (J x) := Prod.ext (invariantFieldCode_shift S 1 (J x).1) rfl
    exact hx.trans ((congrArg (q.val ∘ k) hz).trans ((congrArg q.val he).trans hy.symm))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {Y W : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}
  {d : ℕ} (A : AbelianCornerCover d S R)

/-- In every cube dimension, the invariant field of the pure abelian
extension is generated by the invariant field of the base cube and the
stationary phases of its anchored faces of the critical rank. One choice of
transfer is sufficient in every dimension. -/
theorem AbelianCornerCover.all_cube_invariant_fields
    (g : (fullCubeCoordinates (d+1) S).cube.Space → A.Fiber) (hg : Measurable g)
    (hgt : ∀ᵐ y ∂(fullCubeCoordinates (d+1) S).cube.measure, ∀ k : ℤ,
      g ((fullCubeCoordinates (d+1) S).cube.diagonal.shift k y) = (A.cocycle.cubeDerivative (d+1)).val k y*g y)
    (n : ℕ) :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let P := fullCubeCoordinates n E
    let Q := fullCubeCoordinates n S
    let π := fullCubeFactorMap E S Prod.fst n
    ∀ f : UnitObservation P.cube.Space, (f.val ∘ P.cube.diagonal.shift 1 =ᵐ[P.cube.measure] f.val) ↔
      ∃ b : UnitObservation (LawSignal × (CriticalFaceIndex n (d+1) → A.Fiber)), ∀ᵐ z ∂P.cube.measure,
        f z = b (invariantFieldCode Q.cube.diagonal (π z),criticalFaceArray S A.cocycle n (d+1) g z) := by
  classical
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let P := fullCubeCoordinates n E
  let Q := fullCubeCoordinates n S
  let π := fullCubeFactorMap E S Prod.fst n
  let J (z : P.cube.Space) := (π z,criticalFaceArray S A.cocycle n (d+1) g z)
  let H := CriticalFaceIndex n (d+1) → A.Fiber
  let ξ := Measure.pi (fun _ : CriticalFaceIndex n (d+1) => compactHaarProbability A.Fiber)
  have hJ : MeasurePreserving J P.cube.measure (Q.cube.measure.prod ξ) := A.criticalFaceArray_preserves n hg
  have ht : J ∘ P.cube.diagonal.shift 1 =ᵐ[P.cube.measure] Prod.map (Q.cube.diagonal.shift 1) id ∘ J := by
    filter_upwards [A.criticalFaceArray_time n g hgt] with z hz
    exact Prod.ext (fullCubeFactorMap_signed E S Prod.fst (fun _ _ => rfl) n 1 z) (hz 1)
  dsimp only
  intro f
  apply stationary_product_factor_code P.cube.diagonal Q.cube.diagonal ξ J hJ ht _ f
  intro F hF
  obtain ⟨q,hq⟩ := A.polynomial_readout n F hF
  let I := {w : CubeAddress n // d+1 < cubeFaceRank n w}
  let K := {w : CubeAddress n // d < cubeFaceRank n w}
  choose u hu he using fun i : I => A.higherDifference_on_base g hg hgt n i.val i.property
  let assemble (y : Q.cube.Space × H) (i : K) : A.Fiber :=
    if h : cubeFaceRank n i.val = d+1 then y.2 ⟨i.val,h⟩ * g (rankedCubeFace S n i.val h y.1)
    else u ⟨i.val,by have := i.property; omega⟩ y.1
  have hm : Measurable assemble := by
    apply Measurable.of_eval
    intro i
    by_cases h : cubeFaceRank n i.val = d+1
    · simp only [assemble,dite_eq_left h]
      exact ((measurable_pi_apply (⟨i.val,h⟩ : CriticalFaceIndex n (d+1))).comp measurable_snd).mul
        ((hg.comp (rankedCubeFace_preserves S n i.val h).measurable).comp measurable_fst)
    · simp only [assemble,dite_eq_right h]
      exact (hu ⟨i.val,by have := i.property; omega⟩).comp measurable_fst
  let b := q.pullback (fun y : Q.cube.Space × H => (y.1,assemble y)) (measurable_fst.prodMk hm)
  refine ⟨b,?_⟩
  filter_upwards [hq,ae_all_iff.mpr he] with z hz hz'
  apply hz.trans
  apply congrArg q.val
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  change verticalDifference S A.cocycle n i.val z = assemble (J z) i
  by_cases h : cubeFaceRank n i.val = d+1
  · simp only [assemble,dite_eq_left h,J,criticalFaceArray]
    exact (div_mul_cancel _ _).symm
  · simp only [assemble,dite_eq_right h,J]
    exact hz' ⟨i.val,by have := i.property; omega⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

def rankedFaceInclude (n : ℕ) (v : CubeAddress n) {r : ℕ} (h : cubeFaceRank n v = r) :
    CubeAddress r → CubeAddress n := h ▸ cubeFaceInclude n v (originCubeAddress n)

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem rankedFace_vertexwise (T : StationaryIntAction X μ) (n : ℕ) (v : CubeAddress n) {r : ℕ}
    (h : cubeFaceRank n v = r) (f : CubeAddress n → X → X) (z : (fullCubeCoordinates n T).cube.Space) :
    rankedCubeFace T n v h (vertexwiseCubeMap T n f z) =
      vertexwiseCubeMap T r (f ∘ rankedFaceInclude n v h) (rankedCubeFace T n v h z) := by
  subst r
  apply cubeVertex_ext T _
  intro w
  simp only [rankedCubeFace,rankedFaceInclude,vertexwiseCubeMap_vertex,cubeFaceProjection_vertex,comp_apply]

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {η : Measure Y} [IsProbabilityMeasure η]
  (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)

theorem criticalFaceArray_on_face (n r : ℕ) (g : (fullCubeCoordinates r S).cube.Space → G)
    (i : CriticalFaceIndex n r) (z : (fullCubeCoordinates n (D.groupLift (compactHaarProbability G))).cube.Space) :
    let E := D.groupLift (compactHaarProbability G)
    let F := rankedCubeFace E n i.val i.property z
    criticalFaceArray S D n r g z i = verticalCubeParity S D r F / g (fullCubeFactorMap E S Prod.fst r F) := by
  dsimp only
  rw [rankedCubeFace_base,←verticalDifference_face]
  rfl

theorem adjusted_cube_parity_of_lift (r : ℕ) (g : (fullCubeCoordinates r S).cube.Space → G)
    (a : CubeAddress r → Y → Y) (b : CubeAddress r → Y → G)
    (ht : ∀ᵐ y ∂(fullCubeCoordinates r S).cube.measure, g (vertexwiseCubeMap S r a y) =
      alternatingCubeHom r (cubeLiftMultiplier S r b y)*g y) :
    let E := D.groupLift (compactHaarProbability G)
    let π := fullCubeFactorMap E S Prod.fst r
    let U := cubeVertexLift S D r a b
    ∀ᵐ z ∂(fullCubeCoordinates r E).cube.measure,
      verticalCubeParity S D r (U z)/g (π (U z)) = verticalCubeParity S D r z/g (π z) := by
  let E := D.groupLift (compactHaarProbability G)
  let π := fullCubeFactorMap E S Prod.fst r
  let U := cubeVertexLift S D r a b
  have hπ := fullCubeFactorMap_preserves E S Prod.fst (measurePreserving_fst (μ := η) (ν := compactHaarProbability G))
    (fun _ _ => rfl) r
  filter_upwards [hπ.quasiMeasurePreserving.ae ht] with z hz
  have he : π (U z) = vertexwiseCubeMap S r a (π z) := congrArg Prod.fst (grouped_cubeVertexLift S D r a b z)
  change verticalCubeParity S D r (U z)/g (π (U z)) = _
  rw [he,hz,verticalCubeParity_lift]
  exact mul_div_mul_left_eq_div _ _ _

/-- The phase equation only has to be checked in its critical dimension.
Pullback along each actual face gives all corrected coefficient identities. -/
theorem criticalFaceArray_fixed_of_faces (n r : ℕ) (g : (fullCubeCoordinates r S).cube.Space → G)
    (a : CubeAddress n → Y → Y) (b : CubeAddress n → Y → G)
    (ht : ∀ i : CriticalFaceIndex n r, ∀ᵐ y ∂(fullCubeCoordinates r S).cube.measure,
      g (vertexwiseCubeMap S r (a ∘ rankedFaceInclude n i.val i.property) y) =
        alternatingCubeHom r (cubeLiftMultiplier S r (b ∘ rankedFaceInclude n i.val i.property) y)*g y) :
    let E := D.groupLift (compactHaarProbability G)
    ∀ᵐ z ∂(fullCubeCoordinates n E).cube.measure,
      criticalFaceArray S D n r g (cubeVertexLift S D n a b z) = criticalFaceArray S D n r g z := by
  let E := D.groupLift (compactHaarProbability G)
  have h (i : CriticalFaceIndex n r) := (rankedCubeFace_preserves E n i.val i.property).quasiMeasurePreserving.ae
    (adjusted_cube_parity_of_lift S D r g _ _ (ht i))
  filter_upwards [ae_all_iff.mpr h] with z hz
  funext i
  rw [criticalFaceArray_on_face,criticalFaceArray_on_face]
  unfold cubeVertexLift
  rw [rankedFace_vertexwise]
  exact hz i

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

abbrev CubeLiftLabels (Y G : Type*) (n : ℕ) := CubeAddress n → (Y → Y) × (Y → G)

variable {Y W : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}
  {d : ℕ} (A : AbelianCornerCover d S R)

/-- A critical-dimension lift test valid in every cube dimension. The
family of labels can encode a group-dependent face filtration. The proof
builds preservation of the actual higher laws by relative squaring. -/
theorem AbelianCornerCover.all_cube_face_lifts
    (g : (fullCubeCoordinates (d+1) S).cube.Space → A.Fiber) (hg : Measurable g)
    (hgt : ∀ᵐ y ∂(fullCubeCoordinates (d+1) S).cube.measure, ∀ k : ℤ,
      g ((fullCubeCoordinates (d+1) S).cube.diagonal.shift k y) = (A.cocycle.cubeDerivative (d+1)).val k y*g y)
    (F : (n : ℕ) → Set (CubeLiftLabels Y A.Fiber n))
    (halves : ∀ n u, u ∈ F (n+1) → ∀ c : Bool, (fun w => u (c,w)) ∈ F n)
    (critical : ∀ n u, u ∈ F n → ∀ i : CriticalFaceIndex n (d+1), u ∘ rankedFaceInclude n i.val i.property ∈ F (d+1))
    (hbase : ∀ n u, u ∈ F n →
      let B := vertexwiseCubeMap S n (fun v => (u v).1)
      let Q := (fullCubeCoordinates n S).cube
      MeasurePreserving B Q.measure Q.measure ∧
        invariantFieldCode Q.diagonal ∘ B =ᵐ[Q.measure] invariantFieldCode Q.diagonal)
    (hm : ∀ u ∈ F 0, ∀ v, Measurable (u v).2)
    (hcrit : ∀ u ∈ F (d+1), ∀ᵐ y ∂(fullCubeCoordinates (d+1) S).cube.measure,
      g (vertexwiseCubeMap S (d+1) (fun v => (u v).1) y) =
        alternatingCubeHom (d+1) (cubeLiftMultiplier S (d+1) (fun v => (u v).2) y)*g y) :
    ∀ n u, u ∈ F n →
      let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
      let P := (fullCubeCoordinates n E).cube
      let U := cubeVertexLift S A.cocycle n (fun v => (u v).1) (fun v => (u v).2)
      MeasurePreserving U P.measure P.measure ∧
        ∀ f : UnitObservation P.Space, f.val ∘ P.diagonal.shift 1 =ᵐ[P.measure] f.val → f.val ∘ U =ᵐ[P.measure] f.val := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let V (n : ℕ) (u : CubeLiftLabels Y A.Fiber n) := cubeVertexLift S A.cocycle n (fun v => (u v).1) (fun v => (u v).2)
  have fix (n : ℕ) (u : CubeLiftLabels Y A.Fiber n) (hu : u ∈ F n)
      (hU : MeasurePreserving (V n u) (fullCubeCoordinates n E).cube.measure (fullCubeCoordinates n E).cube.measure)
      (f : UnitObservation (fullCubeCoordinates n E).cube.Space)
      (hf : f.val ∘ (fullCubeCoordinates n E).cube.diagonal.shift 1 =ᵐ[(fullCubeCoordinates n E).cube.measure] f.val) :
      f.val ∘ V n u =ᵐ[(fullCubeCoordinates n E).cube.measure] f.val := by
    let π := fullCubeFactorMap E S Prod.fst n
    let B := vertexwiseCubeMap S n (fun v => (u v).1)
    let p := invariantFieldCode (fullCubeCoordinates n S).cube.diagonal
    have hπ := fullCubeFactorMap_preserves E S Prod.fst (measurePreserving_fst (μ := η) (ν := compactHaarProbability A.Fiber))
      (fun _ _ => rfl) n
    obtain ⟨q,hq⟩ := (A.all_cube_invariant_fields g hg hgt n f).mp hf
    have hc := criticalFaceArray_fixed_of_faces S A.cocycle n (d+1) g (fun v => (u v).1) (fun v => (u v).2)
      (fun i => hcrit _ (critical n u hu i))
    filter_upwards [hU.quasiMeasurePreserving.ae hq,hq,hπ.quasiMeasurePreserving.ae (hbase n u hu).2,hc] with z h₁ h₂ h₃ h₄
    have hb : π (V n u z) = B (π z) := congrArg Prod.fst (grouped_cubeVertexLift S A.cocycle n _ _ z)
    exact h₁.trans ((congrArg q.val (Prod.ext ((congrArg p hb).trans h₃) h₄)).trans h₂.symm)
  intro n
  induction n with
  | zero =>
    intro u hu
    have hp := cubeVertexLift_preserves S A.cocycle 0 (fun v => (u v).1) (fun v => (u v).2)
      (hm u hu) (fun j hj => False.elim (Nat.not_lt_zero _ hj)) (hbase 0 u hu).1
    exact ⟨hp,fix 0 u hu hp⟩
  | succ n ih =>
    intro u hu
    let P := (fullCubeCoordinates n E).cube
    let m (c : Bool) := V n (fun v => u (c,v))
    have hh (c : Bool) := ih _ (halves n u hu c)
    have hhalf (c : Bool) := cube_half_preserves_of_fixing_invariants P.diagonal (hh c).1 (hh c).2
    have hs := relativeSquare_swap_preserves (ν := P.measure) (MeasurableSpace.invariants_le (P.diagonal.shift 1))
    have hp : MeasurePreserving (V (n+1) u) (fullCubeCoordinates (n+1) E).cube.measure
        (fullCubeCoordinates (n+1) E).cube.measure := (hhalf false).comp (hs.comp ((hhalf true).comp hs))
    exact ⟨hp,fix (n+1) u hu hp⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set TopologicalSpace

noncomputable section

variable {X Y G : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ) [Group G] [TopologicalSpace G] [PolishSpace G] [IsTopologicalGroup G]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] (M : MeasuredGroupRepresentatives G X μ)

/-- The induction hypothesis passed from one toral extension to the next:
the full diagonal preserves every genuine cube and fixes its invariant field. -/
def HasDiagonalCubeAction {X G : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : StationaryIntAction X μ) [Group G] (M : MeasuredGroupRepresentatives G X μ) : Prop :=
  ∀ n (g : G), let Q := (fullCubeCoordinates n T).cube
    let U := vertexwiseCubeMap T n (fun _ => M.act g)
    MeasurePreserving U Q.measure Q.measure ∧ FixesInvariants Q.diagonal U

/-- For every element of the actual closed lower central layer, produce all
the base small-face normalizers and large-face fixers required in HK 10.10. -/
theorem spatial_closed_lowerCentral_cube_faces (code : X → Y) (hp : Measurable code) (r : Y → X) (hr : Measurable r)
    (hleft : r ∘ code =ᵐ[μ] id) (heq : ∀ g, ∀ᵐ x ∂μ, code (M.act g x) = g • code x)
    (hd : HasDiagonalCubeAction T M) (j : ℕ) {g : G} (hg : g ∈ closedLowerCentralLayer G j) (n : ℕ) :
    let Q := (fullCubeCoordinates (n+(j+1)) T).cube
    let B := cubeBlockMap T n (M.act g) (j+1)
    let P := (fullCubeCoordinates (n+1+j) T).cube
    let U := cubeBlockMap T (n+1) (M.act g) j
    (MeasurePreserving B Q.measure Q.measure ∧ PullsBackInvariants Q.diagonal B) ∧
      (MeasurePreserving U P.measure P.measure ∧ FixesInvariants P.diagonal U) := by
  have side (k : ℕ) {a : G} (ha : a ∈ closedLowerCentralLayer G j) :=
    closed_lowerCentral_block_preserves T M k j (isClosed_admissibleCubeTuples_of_code T M code hp r hr hleft heq _)
      (sides_of_diagonal_cube_fix T M (k+j) (hd (k+j))) ha
  have normal {a : G} (ha : a ∈ closedLowerCentralLayer G j) :=
    cubeBlock_normalizes_of_all_free_dimensions T (j+1) (M.preserves a).measurable (fun k => side k ha) n
  have hl := (cubeBlock_normalizer_iff_parallel_fix T n j (M.preserves g).measurable (M.preserves g⁻¹).measurable
    ((M.mul_ae g g⁻¹).symm.trans (by rw [mul_inv_cancel]; exact M.one_ae))
    ((M.mul_ae g⁻¹ g).symm.trans (by rw [inv_mul_cancel]; exact M.one_ae))).mp
    ⟨⟨side n hg,normal hg⟩,⟨side n ((closedLowerCentralLayer G j).inv_mem hg),normal ((closedLowerCentralLayer G j).inv_mem hg)⟩⟩
  exact ⟨⟨side n hg,normal hg⟩,hl.1⟩

/-- Restrict the parameters of a measured action through a homomorphism;
this also covers closed subgroups with the subspace topology. -/
def MeasuredGroupRepresentatives.alongHom {K G X : Type*} [Group K] [Group G] [MeasurableSpace X] {μ : Measure X}
    (M : MeasuredGroupRepresentatives G X μ) (p : K →* G) : MeasuredGroupRepresentatives K X μ where
  act g := M.act (p g)
  preserves g := M.preserves (p g)
  one_ae := (map_one p).symm ▸ M.one_ae
  mul_ae g h := (map_mul p g h).symm ▸ M.mul_ae (p g) (p h)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {Z X : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
  [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure ν] in
theorem alternating_phase_values (n : ℕ) (u : CubeAddress n → Z →ₘ[ν] Circle) :
    ∀ᵐ z ∂ν, (alternatingCubeHom n u) z = alternatingCubeHom n (fun v => (u v) z) := by
  induction n with
  | zero => exact ae_of_all _ fun _ => rfl
  | succ n ih =>
    let l := alternatingCubeHom n (fun v => u (false,v))
    let r := alternatingCubeHom n (fun v => u (true,v))
    filter_upwards [AEEqFun.coeFn_div l r,ih (fun v => u (false,v)),ih (fun v => u (true,v))] with z hz h₁ h₂
    change (l/r) z = alternatingCubeHom n (fun v => (u (false,v)) z)/alternatingCubeHom n (fun v => (u (true,v)) z)
    exact hz.trans (congrArg₂ (· / ·) h₁ h₂)

/-- Masked alternating evaluation as a continuous map on measurable
phases. The evaluations may be any maps with the stated marginals. -/
def maskedPhaseEvaluation (n : ℕ) (t : CubeAddress n → Bool) {e : CubeAddress n → Z → X}
    (he : ∀ v, MeasurePreserving (e v) ν μ) (b : X →ₘ[μ] Circle) : Z →ₘ[ν] Circle :=
  alternatingCubeHom n (fun v => if t v then phasePullAlong (he v) b else 1)

theorem continuous_maskedPhaseEvaluation (n : ℕ) (t : CubeAddress n → Bool) {e : CubeAddress n → Z → X}
    (he : ∀ v, MeasurePreserving (e v) ν μ) : Continuous (maskedPhaseEvaluation n t he) := by
  apply (continuous_alternatingCubeHom n).comp
  apply continuous_pi
  intro v
  cases h : t v with
  | false => exact continuous_const
  | true => exact continuous_phasePullAlong (he v)

omit [IsProbabilityMeasure μ] in
theorem maskedPhaseEvaluation_value (n : ℕ) (t : CubeAddress n → Bool) {e : CubeAddress n → Z → X}
    (he : ∀ v, MeasurePreserving (e v) ν μ) (b : X →ₘ[μ] Circle) :
    ∀ᵐ z ∂ν, maskedPhaseEvaluation n t he b z =
      alternatingCubeHom n (fun v => if t v then b (e v z) else 1) := by
  let M (v : CubeAddress n) : Z →ₘ[ν] Circle := if t v then phasePullAlong (he v) b else 1
  have hv (v : CubeAddress n) : ∀ᵐ z ∂ν, (M v) z = if t v then b (e v z) else 1 := by
    cases h : t v with
    | false => exact ae_of_all _ fun z => by simp [M,h,AEEqFun.coeFn_one_eq]
    | true =>
      simp only [M,h,ite_true]
      filter_upwards [AEEqFun.coeFn_compMeasurePreserving b (he v)] with z hz
      exact hz
  filter_upwards [alternating_phase_values n M,ae_all_iff.mpr hv] with z hz h
  exact hz.trans (congrArg (alternatingCubeHom n) (funext (fun v => h v)))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {G X : Type*} [Group G] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (A : MeasuredGroupRepresentatives G X μ) {n : ℕ} (t : CubeAddress n → Bool)

namespace MeasuredGroupRepresentatives

def maskedArrayMap (g : G) (y : CubeAddress n → X) (v : CubeAddress n) : X :=
  if t v then A.act g (y v) else y v

variable {ν : Measure (CubeAddress n → X)} [IsProbabilityMeasure ν]
  (hm : ∀ v : CubeAddress n, MeasurePreserving (fun y : CubeAddress n → X => y v) ν μ)
  (hB : ∀ g, MeasurePreserving (A.maskedArrayMap t g) ν ν)

/-- The measured base action on one face of a cube. Only the prescribed
vertex marginals and preservation of this cube law are used. -/
def maskedArrayAction : MeasuredGroupRepresentatives G (CubeAddress n → X) ν where
  act := A.maskedArrayMap t
  preserves := hB
  one_ae := by
    have hv (v : CubeAddress n) := (hm v).quasiMeasurePreserving.ae A.one_ae
    filter_upwards [ae_all_iff.mpr hv] with y hy
    funext v
    cases h : t v with
    | false => simp [maskedArrayMap,h]
    | true => simpa only [maskedArrayMap,h,ite_true,id_eq] using hy v
  mul_ae g h := by
    have hv (v : CubeAddress n) := (hm v).quasiMeasurePreserving.ae (A.mul_ae g h)
    filter_upwards [ae_all_iff.mpr hv] with y hy
    funext v
    cases hv : t v with
    | false => simp [comp_apply,maskedArrayMap,hv]
    | true => simpa only [comp_apply,maskedArrayMap,hv,ite_true] using hy v

end MeasuredGroupRepresentatives

/-- The masked alternating product is multiplicative. -/
def maskedArrayPhaseHom {ν : Measure (CubeAddress n → X)} [IsProbabilityMeasure ν]
    (hm : ∀ v : CubeAddress n, MeasurePreserving (fun y : CubeAddress n → X => y v) ν μ) :
    (X →ₘ[μ] Circle) →* ((CubeAddress n → X) →ₘ[ν] Circle) where
  toFun := maskedPhaseEvaluation n t hm
  map_one' := by
    unfold maskedPhaseEvaluation
    convert (alternatingCubeHom n).map_one using 2
    funext v
    cases t v <;> simp
  map_mul' b c := by
    unfold maskedPhaseEvaluation
    rw [←map_mul]
    apply congrArg
    funext v
    cases h : t v <;> simp [h]

namespace MeasuredGroupRepresentatives

variable {ν : Measure (CubeAddress n → X)} [IsProbabilityMeasure ν]
  (hm : ∀ v : CubeAddress n, MeasurePreserving (fun y : CubeAddress n → X => y v) ν μ)
  (hB : ∀ g, MeasurePreserving (A.maskedArrayMap t g) ν ν)

omit [IsProbabilityMeasure μ] in
theorem maskedArrayPhase_equivariant (g : G) (b : X →ₘ[μ] Circle) :
    maskedArrayPhaseHom t hm (A.phaseTranslate g b) =
      (A.maskedArrayAction t hm hB).phaseTranslate g (maskedArrayPhaseHom t hm b) := by
  let V := A.maskedArrayAction t hm hB
  have hv (v : CubeAddress n) := (hm v).quasiMeasurePreserving.ae_eq_comp
    (AEEqFun.coeFn_compMeasurePreserving b (A.preserves g⁻¹))
  apply AEEqFun.ext
  filter_upwards [maskedPhaseEvaluation_value n t hm (A.phaseTranslate g b),ae_all_iff.mpr hv,
    AEEqFun.coeFn_compMeasurePreserving (maskedArrayPhaseHom t hm b) (V.preserves g⁻¹),
    (V.preserves g⁻¹).quasiMeasurePreserving.ae (maskedPhaseEvaluation_value n t hm b)] with y hl hvec hr hro
  apply hl.trans
  apply Eq.trans _ (hro.symm.trans hr.symm)
  apply congrArg (alternatingCubeHom n)
  funext v
  cases h : t v with
  | false => simp
  | true =>
    simp only [ite_true]
    exact (hvec v).trans (congrArg b (by simp only [V,maskedArrayAction,maskedArrayMap,h,ite_true]))

end MeasuredGroupRepresentatives

end

end OddLogChowla

end
