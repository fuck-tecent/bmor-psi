import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMeasuredPhaseMotionTopology
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofWeakDualOrbitModel
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCriticalLiftNormalizers
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofAbelianCornerCover
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDiagonalCubeSideMotions

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ)

/-- The genuine recursive cube, written as its finite labelled array. -/
def indexedCubeEquiv (n : ℕ) : (fullCubeCoordinates n T).cube.Space ≃ᵐ (CubeAddress n → X) where
  toFun z v := cubeVertex T n v z
  invFun := cubeFromVertices T n
  left_inv z := cubeVertex_ext T n (fun v => cubeVertex_from_vertices T n (fun i => cubeVertex T n i z) v)
  right_inv _ := funext (cubeVertex_from_vertices T n _)
  measurable_toFun := Measurable.of_eval fun v => (cubeVertex_preserves T n v).measurable
  measurable_invFun := measurable_cubeFromVertices T n

def indexedCubeLaw (n : ℕ) : Measure (CubeAddress n → X) := (fullCubeCoordinates n T).cube.measure.map (indexedCubeEquiv T n)

theorem indexedCubeEquiv_preserves (n : ℕ) : MeasurePreserving (indexedCubeEquiv T n) (fullCubeCoordinates n T).cube.measure
    (indexedCubeLaw T n) := ⟨(indexedCubeEquiv T n).measurable,rfl⟩

instance indexedCubeLaw_probability (n : ℕ) : IsProbabilityMeasure (indexedCubeLaw T n) :=
  (Measure.isProbabilityMeasure_map_iff (indexedCubeEquiv T n).measurable.aemeasurable).mpr inferInstance

theorem indexed_cube_vertex_preserves (n : ℕ) (v : CubeAddress n) :
    MeasurePreserving (fun z : CubeAddress n → X => z v) (indexedCubeLaw T n) μ := by
  have he : (fun z : CubeAddress n → X => z v) = cubeVertex T n v ∘ (indexedCubeEquiv T n).symm :=
    funext fun z => (cubeVertex_from_vertices T n z v).symm
  rw [he]
  exact (cubeVertex_preserves T n v).comp ((indexedCubeEquiv_preserves T n).symm (indexedCubeEquiv T n))

theorem indexed_cube_map_preserves (n : ℕ) (a : CubeAddress n → X → X)
    (ha : MeasurePreserving (vertexwiseCubeMap T n a) (fullCubeCoordinates n T).cube.measure (fullCubeCoordinates n T).cube.measure) :
    MeasurePreserving (fun z : CubeAddress n → X => fun v => a v (z v)) (indexedCubeLaw T n) (indexedCubeLaw T n) := by
  let e := indexedCubeEquiv T n
  have he := indexedCubeEquiv_preserves T n
  have eq : (fun z : CubeAddress n → X => fun v => a v (z v)) = e ∘ vertexwiseCubeMap T n a ∘ e.symm := by
    funext z v
    change a v (z v) = cubeVertex T n v (vertexwiseCubeMap T n a (cubeFromVertices T n z))
    rw [vertexwiseCubeMap_vertex,cubeVertex_from_vertices]
  rw [eq]
  exact he.comp (ha.comp (he.symm e))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set TopologicalSpace

noncomputable section

/-- Weak continuity of a jointly continuous family acting on one fixed
probability law, including noncompact parameter groups. -/
theorem isClosed_preserving_continuous_family {P V : Type*} [TopologicalSpace P] [PolishSpace P]
    [TopologicalSpace V] [PolishSpace V] [MeasurableSpace V] [BorelSpace V] (ν : Measure V) [IsProbabilityMeasure ν]
    (B : P → V → V) (hB : Continuous (uncurry B)) : IsClosed {p | MeasurePreserving (B p) ν ν} := by
  borelize P
  let σ : ProbabilityMeasure V := ⟨ν,inferInstance⟩
  have hb (p : P) : Continuous (B p) := hB.comp (continuous_const.prodMk continuous_id)
  let orbit (p : P) := σ.map (B p)
  have hc : Continuous orbit := by
    have hpr : Continuous (fun p : P => (diracProba p).prod σ) :=
      ProbabilityMeasure.continuous_prod.comp (continuous_diracProba.prodMk continuous_const)
    convert (ProbabilityMeasure.continuous_map hB).comp hpr using 1
    funext p
    apply Subtype.ext
    change ν.map (B p) = ((Measure.dirac p).prod ν).map (uncurry B)
    rw [Measure.dirac_prod,Measure.map_map hB.measurable measurable_prodMk_left]
    rfl
  have eq : {p | MeasurePreserving (B p) ν ν} = {p | orbit p = σ} := by
    ext p
    exact ⟨fun h => Subtype.ext h.map_eq,fun h => ⟨(hb p).measurable,congrArg ProbabilityMeasure.toMeasure h⟩⟩
  rw [eq]; exact isClosed_eq hc continuous_const

variable {X Y G : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ) [Group G] [TopologicalSpace G] [PolishSpace G] [IsTopologicalGroup G]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] (M : MeasuredGroupRepresentatives G X μ)

/-- A compact or Polish continuous realization, even only isomorphic
modulo null sets, makes the admissible tuples on every genuine cube
closed. Each vertex marginal supplies its own decoding identity. -/
theorem isClosed_admissibleCubeTuples_of_code (code : X → Y) (hp : Measurable code) (r : Y → X) (hr : Measurable r)
    (hleft : r ∘ code =ᵐ[μ] id) (heq : ∀ g, ∀ᵐ x ∂μ, code (M.act g x) = g • code x) (n : ℕ) :
    IsClosed (admissibleCubeTuples T M n : Set (CubeAddress n → G)) := by
  let P := (fullCubeCoordinates n T).cube
  let E (z : P.Space) (v : CubeAddress n) := code (cubeVertex T n v z)
  let D (y : CubeAddress n → Y) := cubeFromVertices T n (fun v => r (y v))
  have hmE : Measurable E := Measurable.of_eval fun v => hp.comp (cubeVertex_preserves T n v).measurable
  have hmD : Measurable D := (measurable_cubeFromVertices T n).comp
    (Measurable.of_eval fun v => hr.comp (measurable_pi_apply v))
  let ν := P.measure.map E
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmE.aemeasurable).mpr inferInstance
  have hE : MeasurePreserving E P.measure ν := ⟨hmE,rfl⟩
  have hDE : D ∘ E =ᵐ[P.measure] id := by
    filter_upwards [ae_all_iff.mpr (fun v => (cubeVertex_preserves T n v).quasiMeasurePreserving.ae hleft)] with z hz
    apply cubeVertex_ext T n
    exact fun v => (cubeVertex_from_vertices T n _ v).trans (hz v)
  have hD : MeasurePreserving D ν P.measure :=
    ⟨hmD,(Measure.map_map hmD hmE).trans ((Measure.map_congr hDE).trans Measure.map_id)⟩
  let B (g : CubeAddress n → G) (y : CubeAddress n → Y) (v : CubeAddress n) := g v • y v
  have hc : Continuous (uncurry B) := continuous_pi fun v => ((continuous_apply v).comp continuous_fst).smul
    ((continuous_apply v).comp continuous_snd)
  let U (g : CubeAddress n → G) := vertexwiseCubeMap T n (M.act ∘ g)
  have hU (g) : Measurable (U g) := vertexwiseCubeMap_measurable T n _ fun v => (M.preserves (g v)).measurable
  have same (g) : MeasurePreserving (U g) P.measure P.measure ↔ MeasurePreserving (B g) ν ν := by
    have hz (v : CubeAddress n) := (cubeVertex_preserves T n v).quasiMeasurePreserving.ae (heq (g v))
    have hg : E ∘ U g =ᵐ[P.measure] B g ∘ E := by
      filter_upwards [ae_all_iff.mpr hz] with z h
      funext v
      exact (congrArg code (vertexwiseCubeMap_vertex T n _ v z)).trans (h v)
    have hmB : Measurable (B g) := (hc.comp (continuous_const.prodMk continuous_id)).measurable
    constructor
    · intro h
      exact ⟨hmB,(Measure.map_map hmB hmE).trans ((Measure.map_congr hg).symm.trans ((hE.comp h).map_eq))⟩
    · intro h
      have hcode (v : CubeAddress n) := (cubeVertex_preserves T n v).quasiMeasurePreserving.ae
        ((M.preserves (g v)).quasiMeasurePreserving.ae hleft)
      have dec : D ∘ B g ∘ E =ᵐ[P.measure] U g := by
        filter_upwards [ae_all_iff.mpr hcode,hg] with z h hz'
        change D (B g (E z)) = U g z
        rw [←show E (U g z) = B g (E z) from hz']
        apply cubeVertex_ext T n
        intro v
        rw [show cubeVertex T n v (D (E (U g z))) = r (code (cubeVertex T n v (U g z))) from cubeVertex_from_vertices T n _ v,
          vertexwiseCubeMap_vertex]
        exact h v
      exact ⟨hU g,(Measure.map_congr dec).symm.trans (hD.comp (h.comp hE)).map_eq⟩
  have closed := isClosed_preserving_continuous_family ν B hc
  have eq : (admissibleCubeTuples T M n : Set (CubeAddress n → G)) =
      {g | MeasurePreserving (B g) ν ν} ∩ Inv.inv ⁻¹' {g | MeasurePreserving (B g) ν ν} := by
    ext g
    exact and_congr (same g) (same g⁻¹)
  rw [eq]; exact closed.inter (closed.preimage continuous_inv)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ)

/-- The face anchored at zero, with target dimension expressed as a chosen rank. -/
def rankedCubeFace (n : ℕ) (m : CubeAddress n) {r : ℕ} (h : cubeFaceRank n m = r) :
    (fullCubeCoordinates n T).cube.Space → (fullCubeCoordinates r T).cube.Space :=
  h ▸ cubeFaceProjection T n m (originCubeAddress n)

theorem rankedCubeFace_preserves (n : ℕ) (m : CubeAddress n) {r : ℕ} (h : cubeFaceRank n m = r) :
    MeasurePreserving (rankedCubeFace T n m h) (fullCubeCoordinates n T).cube.measure (fullCubeCoordinates r T).cube.measure := by
  subst r
  exact cubeFaceProjection_preserves _ _ _ _

theorem rankedCubeFace_shift (n : ℕ) (m : CubeAddress n) {r : ℕ} (h : cubeFaceRank n m = r) (k : ℤ)
    (z : (fullCubeCoordinates n T).cube.Space) :
    rankedCubeFace T n m h ((fullCubeCoordinates n T).cube.diagonal.shift k z) =
      (fullCubeCoordinates r T).cube.diagonal.shift k (rankedCubeFace T n m h z) := by
  subst r
  exact cubeFaceProjection_shift _ _ _ _ _ _

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {η : Measure Y} [IsProbabilityMeasure η]
  (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)

def verticalDifference (n : ℕ) (m : CubeAddress n)
    (z : (fullCubeCoordinates n (D.groupLift (compactHaarProbability G))).cube.Space) :=
  cubeDifferences n (skewCubeGrouping S D n z).2 m

theorem verticalDifference_outer_true (n : ℕ) (w : CubeAddress n)
    (z : (fullCubeCoordinates (n+1) (D.groupLift (compactHaarProbability G))).cube.Space) :
    verticalDifference S D (n+1) (true,w) z = verticalDifference S D n w z.1 / verticalDifference S D n w z.2 :=
  congrFun (map_div (cubeDifferences n) (skewCubeGrouping S D n z.1).2 (skewCubeGrouping S D n z.2).2) w

theorem measurable_verticalDifference (n : ℕ) (m : CubeAddress n) : Measurable (verticalDifference S D n m) :=
  (measurable_pi_apply m).comp ((continuous_cubeDifferences n).measurable.comp
    (measurable_snd.comp (skewCubeGroupingEquiv S D n).measurable))

theorem rankedCubeFace_base (n : ℕ) (m : CubeAddress n) {r : ℕ} (h : cubeFaceRank n m = r)
    (z : (fullCubeCoordinates n (D.groupLift (compactHaarProbability G))).cube.Space) :
    let E := D.groupLift (compactHaarProbability G)
    fullCubeFactorMap E S Prod.fst r (rankedCubeFace E n m h z) =
      rankedCubeFace S n m h (fullCubeFactorMap E S Prod.fst n z) := by
  subst r
  let E := D.groupLift (compactHaarProbability G)
  apply cubeVertex_ext S _
  intro w
  simp only [rankedCubeFace,fullCubeFactorMap_vertex,cubeFaceProjection_vertex]

theorem verticalDifference_face (n : ℕ) (m : CubeAddress n) {r : ℕ} (h : cubeFaceRank n m = r)
    (z : (fullCubeCoordinates n (D.groupLift (compactHaarProbability G))).cube.Space) :
    verticalDifference S D n m z =
      verticalCubeParity S D r (rankedCubeFace (D.groupLift (compactHaarProbability G)) n m h z) := by
  subst r
  unfold verticalDifference
  rw [cubeDifferences_on_face]
  apply congrArg (alternatingCubeHom _)
  funext w
  change ((skewCubeGrouping S D n z).2 (cubeFaceInclude n m (originCubeAddress n) w)) =
    (cubeVertex _ _ w (cubeFaceProjection _ n m (originCubeAddress n) z)).2
  rw [cubeFaceProjection_vertex]
  rfl

variable {W : Type*} [MeasurableSpace W] {ζ : Measure W} {R : StationaryIntAction W ζ} {d : ℕ} {S}
  (A : AbelianCornerCover d S R)

/-- Each corrected coefficient at the critical rank is a stationary
observable of every larger true cube. -/
theorem AbelianCornerCover.criticalFace_time (n : ℕ) (m : CubeAddress n) (h : cubeFaceRank n m = d+1) :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let P := fullCubeCoordinates n E
    let Q := fullCubeCoordinates (d+1) S
    let π := fullCubeFactorMap E S Prod.fst n
    ∀ (g : Q.cube.Space → A.Fiber),
      (∀ᵐ y ∂Q.cube.measure, ∀ k : ℤ, g (Q.cube.diagonal.shift k y) = (A.cocycle.cubeDerivative (d+1)).val k y*g y) →
      ∀ᵐ z ∂P.cube.measure, ∀ k : ℤ,
        let f (x : P.cube.Space) := verticalDifference S A.cocycle n m x / g (rankedCubeFace S n m h (π x))
        f (P.cube.diagonal.shift k z) = f z := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  dsimp only
  intro g hg
  filter_upwards [(rankedCubeFace_preserves E n m h).quasiMeasurePreserving.ae (A.adjustedParity_time g hg)] with z hz
  intro k
  have he := congrArg (fun t : (fullCubeCoordinates (d+1) S).cube.Space × A.Fiber => t.2) (hz k)
  change verticalCubeParity S A.cocycle _ _ / g (fullCubeFactorMap E S Prod.fst _ _) =
    verticalCubeParity S A.cocycle _ _ / g (fullCubeFactorMap E S Prod.fst _ _) at he
  rw [←rankedCubeFace_shift] at he
  simpa only [E,verticalDifference_face S A.cocycle n m h,rankedCubeFace_base S A.cocycle n m h] using he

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

/-- Above the order of the extension each Boolean difference is determined
by the base cube. The first higher difference follows from equality of the
two copies of a stationary critical face. Further differences are ratios
of base functions on the two halves. -/
theorem AbelianCornerCover.higherDifference_on_base
    (g : (fullCubeCoordinates (d+1) S).cube.Space → A.Fiber) (hg : Measurable g)
    (hgt : ∀ᵐ y ∂(fullCubeCoordinates (d+1) S).cube.measure, ∀ k : ℤ,
      g ((fullCubeCoordinates (d+1) S).cube.diagonal.shift k y) = (A.cocycle.cubeDerivative (d+1)).val k y*g y)
    (n : ℕ) (m : CubeAddress n) (h : d+1 < cubeFaceRank n m) :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let P := fullCubeCoordinates n E
    let Q := fullCubeCoordinates n S
    let π := fullCubeFactorMap E S Prod.fst n
    ∃ u : Q.cube.Space → A.Fiber, Measurable u ∧ ∀ᵐ z ∂P.cube.measure, verticalDifference S A.cocycle n m z = u (π z) := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  induction n with
  | zero => have := cubeFaceRank_le 0 m; omega
  | succ n ih =>
    let P := fullCubeCoordinates n E
    let Q := fullCubeCoordinates n S
    let π := fullCubeFactorMap E S Prod.fst n
    have hp : MeasurePreserving π P.cube.measure Q.cube.measure := fullCubeFactorMap_preserves E S Prod.fst
      (measurePreserving_fst (μ := η) (ν := compactHaarProbability A.Fiber)) (fun _ _ => rfl) n
    have hfst : MeasurePreserving Prod.fst P.step.cube.measure P.cube.measure := ⟨measurable_fst,relativeSquare_map_fst _ _⟩
    have hsnd : MeasurePreserving Prod.snd P.step.cube.measure P.cube.measure := ⟨measurable_snd,relativeSquare_map_snd _ _⟩
    rcases m with ⟨b,m⟩
    cases b with
    | false =>
      obtain ⟨u,hu,he⟩ := ih m (by simpa [cubeFaceRank] using h)
      exact ⟨u ∘ Prod.fst,hu.comp measurable_fst,hfst.quasiMeasurePreserving.ae he⟩
    | true =>
      by_cases hm : d+1 < cubeFaceRank n m
      · obtain ⟨u,hu,he⟩ := ih m hm
        refine ⟨fun y => u y.1 / u y.2,(hu.comp measurable_fst).div (hu.comp measurable_snd),?_⟩
        filter_upwards [hfst.quasiMeasurePreserving.ae he,hsnd.quasiMeasurePreserving.ae he] with z h₁ h₂
        exact (verticalDifference_outer_true S A.cocycle n m z).trans (congrArg₂ (· / ·) h₁ h₂)
      · have hr : cubeFaceRank n m = d+1 := by simp [cubeFaceRank] at h; omega
        let L := rankedCubeFace S n m hr
        let u := g ∘ L
        have hu : Measurable u := hg.comp (rankedCubeFace_preserves S n m hr).measurable
        let f (z : P.cube.Space) := verticalDifference S A.cocycle n m z / u (π z)
        have hf : Measurable f := (measurable_verticalDifference S A.cocycle n m).div (hu.comp hp.measurable)
        have hfi : f ∘ P.cube.diagonal.shift 1 =ᵐ[P.cube.measure] f :=
          (A.criticalFace_time n m hr g hgt).mono fun _ h => h 1
        refine ⟨fun y => u y.1 / u y.2,(hu.comp measurable_fst).div (hu.comp measurable_snd),?_⟩
        filter_upwards [relativeSquare_shared_invariant P.cube.diagonal hf hfi] with z hz
        exact (verticalDifference_outer_true S A.cocycle n m z).trans (div_eq_div_iff_div_eq_div.mp hz)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function

noncomputable section

variable {G : Type*} [CommGroup G]

/-- Remember exactly the selected Boolean coordinates. -/
def selectedCubeDifferences (n : ℕ) (p : CubeAddress n → Prop) :
    (CubeAddress n → G) →* ({w // p w} → G) where
  toFun f i := cubeDifferences n f i.val
  map_one' := funext fun i => congrFun (map_one (cubeDifferences n)) i.val
  map_mul' f g := funext fun i => congrFun (map_mul (cubeDifferences n) f g) i.val

/-- Reconstruct a vertical tuple with prescribed selected coordinates,
setting all other coefficients to the identity. -/
def selectedCubeLift (n : ℕ) (p : CubeAddress n → Prop) (t : {w // p w} → G) : CubeAddress n → G := by
  classical
  exact (cubeDifferences n).symm (fun w => if h : p w then t ⟨w,h⟩ else 1)

theorem cubeDifferences_selectedCubeLift (n : ℕ) (p : CubeAddress n → Prop) (t : {w // p w} → G)
    (w : CubeAddress n) [Decidable (p w)] :
    cubeDifferences n (selectedCubeLift n p t) w = if h : p w then t ⟨w,h⟩ else 1 := by
  unfold selectedCubeLift
  rw [MulEquiv.apply_symm_apply]
  split <;> rfl

theorem selectedCubeDifferences_lift (n : ℕ) (p : CubeAddress n → Prop) (t : {w // p w} → G) :
    selectedCubeDifferences n p (selectedCubeLift n p t) = t := by
  classical
  funext i
  change cubeDifferences n _ i.val = _
  rw [cubeDifferences_selectedCubeLift,dite_eq_left i.property]

theorem continuous_selectedCubeDifferences [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) (p : CubeAddress n → Prop) :
    Continuous (selectedCubeDifferences (G := G) n p) :=
  continuous_pi fun i => (continuous_apply i.val).comp (continuous_cubeDifferences n)

theorem selectedCubeLift_polynomial (n k : ℕ) (t : {w : CubeAddress n // cubeFaceRank n w = k} → G) :
    selectedCubeLift n (fun w => cubeFaceRank n w = k) t ∈ polynomialCubeTuples k n := by
  intro w hw
  rw [cubeDifferences_selectedCubeLift,dite_eq_right (show ¬cubeFaceRank n w = k by omega)]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function

noncomputable section

variable {G : Type*} [CommGroup G]

local instance (n : ℕ) : DecidableEq (CubeAddress n) := Classical.decEq _

/-- The tuple with one prescribed Boolean coefficient. Each free outer
direction adds an inverse on the positive half under the alternating sign. -/
def cubeMonomial : (n : ℕ) → CubeAddress n → G → CubeAddress n → G
  | 0,_,g,_ => g
  | n+1,(false,w),g,(_,v) => cubeMonomial n w g v
  | n+1,(true,w),g,(b,v) => if b then (cubeMonomial n w g v)⁻¹ else 1

private theorem sameBit {n : ℕ} (b : Bool) (v w : CubeAddress n) :
    ((b,v) : CubeAddress (n+1)) = (b,w) ↔ v = w :=
  ⟨fun h => congrArg (fun z : Bool × CubeAddress n => z.2) h,fun h => h ▸ rfl⟩

private theorem differentBit {n : ℕ} {b c : Bool} (h : b ≠ c) (v w : CubeAddress n) :
    ((b,v) : CubeAddress (n+1)) ≠ (c,w) := fun e => h (congrArg (fun z : Bool × CubeAddress n => z.1) e)

private theorem cubeDifferences_monomial_pair (n : ℕ) (w : CubeAddress n) (g : G) (v : CubeAddress n) :
    (v = w → cubeDifferences n (cubeMonomial n w g) v = g) ∧
      (v ≠ w → cubeDifferences n (cubeMonomial n w g) v = 1) := by
  induction n with
  | zero => cases w; cases v; exact ⟨fun _ => rfl,fun h => (h rfl).elim⟩
  | succ n ih =>
    rcases w with ⟨b,w⟩
    rcases v with ⟨c,v⟩
    cases b <;> cases c
    · exact ⟨fun h => (ih w v).1 ((sameBit false v w).mp h),fun h => (ih w v).2 (fun e => h ((sameBit false v w).mpr e))⟩
    · have he : (fun v => cubeMonomial (n+1) (false,w) g (false,v) / cubeMonomial (n+1) (false,w) g (true,v)) = 1 :=
        funext fun v => div_self' _
      refine ⟨fun h => (differentBit (by decide : true ≠ false) v w h).elim,fun _ => ?_⟩
      rw [cubeDifferences_true,he,map_one]; rfl
    · refine ⟨fun h => (differentBit (by decide : false ≠ true) v w h).elim,fun _ => ?_⟩
      change cubeDifferences n (1 : CubeAddress n → G) v = 1
      rw [map_one]; rfl
    · have he : (fun v => cubeMonomial (n+1) (true,w) g (false,v) / cubeMonomial (n+1) (true,w) g (true,v)) =
          cubeMonomial n w g := funext fun v => by simp [cubeMonomial]
      rw [cubeDifferences_true,he]
      exact ⟨fun h => (ih w v).1 ((sameBit true v w).mp h),fun h => (ih w v).2 (fun e => h ((sameBit true v w).mpr e))⟩

theorem cubeDifferences_monomial (n : ℕ) (w : CubeAddress n) (g : G) :
    cubeDifferences n (cubeMonomial n w g) = Pi.mulSingle (M := fun _ : CubeAddress n => G) w g := by
  funext v
  by_cases h : v = w
  · subst v
    exact ((cubeDifferences_monomial_pair n w g w).1 rfl).trans (Pi.mulSingle_eq_same (M := fun _ : CubeAddress n => G) w g).symm
  · exact ((cubeDifferences_monomial_pair n w g v).2 h).trans (Pi.mulSingle_eq_of_ne (M := fun _ : CubeAddress n => G) h g).symm

theorem cubeMonomial_polynomial {n k : ℕ} (w : CubeAddress n) (hw : cubeFaceRank n w ≤ k) (g : G) :
    cubeMonomial n w g ∈ polynomialCubeTuples k n := by
  intro v hv
  have h : v ≠ w := fun e => (not_lt_of_ge hw) (e ▸ hv)
  rw [cubeDifferences_monomial]
  exact Pi.mulSingle_eq_of_ne h _

/-- To contain all tuples of a given degree, it suffices to contain the
one-coefficient tuples of each rank up to that degree. -/
theorem polynomialCubeTuples_le_of_monomials (n k : ℕ) (H : Subgroup (CubeAddress n → G))
    (hH : ∀ w, cubeFaceRank n w ≤ k → ∀ g : G, cubeMonomial n w g ∈ H) : polynomialCubeTuples k n ≤ H := by
  classical
  intro u hu
  let c := cubeDifferences n u
  have e : (∏ w, cubeMonomial n w (c w)) = u := by
    apply (cubeDifferences n).injective
    rw [map_prod]
    simpa only [cubeDifferences_monomial] using Finset.univ_prod_mulSingle c
  rw [←e]
  apply H.prod_mem
  intro w _
  by_cases h : cubeFaceRank n w ≤ k
  · exact hH w h (c w)
  · have he : c w = 1 := hu w (by omega)
    have hz : cubeMonomial n w (1:G) = 1 := (cubeDifferences n).injective (by rw [cubeDifferences_monomial,map_one]; simp)
    rw [he,hz]
    exact H.one_mem

/-- A monomial of rank below the ambient dimension is obtained by duplicating
a lower-dimensional monomial along an absent direction. -/
theorem cubeMonomial_duplicate {n : ℕ} (w : CubeAddress (n+1)) (hw : cubeFaceRank (n+1) w < n+1) :
    ∃ (a : MarkedCubeAxis n) (u : CubeAddress n), cubeFaceRank n u = cubeFaceRank (n+1) w ∧
      ∀ g : G, cubeMonomial (n+1) w g = duplicateCubeAxis a (cubeMonomial n u g) := by
  induction n with
  | zero =>
    rcases w with ⟨b,v⟩
    cases b with
    | false => exact ⟨.outer,v,rfl,fun _ => rfl⟩
    | true => simp [cubeFaceRank] at hw
  | succ n ih =>
    rcases w with ⟨b,w⟩
    cases b with
    | false => exact ⟨.outer,w,rfl,fun _ => rfl⟩
    | true =>
      have h : cubeFaceRank (n+1) w < n+1 := by simpa [cubeFaceRank] using hw
      obtain ⟨a,u,hr,he⟩ := ih w h
      refine ⟨.inner a,(true,u),by simp [cubeFaceRank,hr],?_⟩
      intro g
      funext ⟨b,v⟩
      cases b with
      | false => exact (duplicateCubeAxis_const a (1:G) v).symm
      | true =>
        change (cubeMonomial (n+1) w g v)⁻¹ = duplicateCubeAxis a (fun t => (cubeMonomial n u g t)⁻¹) v
        rw [he]
        exact duplicateCubeAxis_map (fun x : G => x⁻¹) a _ v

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

/-- In dimensions up to the order of the extension all vertical tuples act
on the genuine cube. In higher dimensions this includes all polynomial
tuples of degree at most that order. -/
theorem AbelianCornerCover.polynomialCube_preserves (n : ℕ) :
    polynomialCubeTuples (d+1) n ≤ rightTupleMeasureSubgroup S A.cocycle n := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  have hall (n : ℕ) (hn : n ≤ d+1) (f : CubeAddress n → A.Fiber) :
      f ∈ rightTupleMeasureSubgroup S A.cocycle n :=
    vertexwiseCubeMap_preserves E S (p := Prod.fst) measurePreserving_fst (fun _ _ => rfl) n
      (fun j hj => A.lower_projects j (by omega)) _ (fun w => measurePreserving_fiberRight (f w)) (fun _ _ => rfl)
  induction n with
  | zero => exact fun f _ => hall 0 (by omega) f
  | succ n ih =>
    by_cases hn : n+1 ≤ d+1
    · exact fun f _ => hall (n+1) hn f
    apply polynomialCubeTuples_le_of_monomials
    intro w hw g
    obtain ⟨a,u,hr,he⟩ := cubeMonomial_duplicate (G := A.Fiber) w (by omega)
    let f := cubeMonomial n u g
    have hf : f ∈ rightTupleMeasureSubgroup S A.cocycle n := ih (cubeMonomial_polynomial u (hr ▸ hw) g)
    rw [he g]
    have eq : (fun v => fiberRight (Y := Y) (duplicateCubeAxis a f v)) =
        duplicateCubeAxis a (fun v => fiberRight (Y := Y) (f v)) :=
      funext fun v => duplicateCubeAxis_map (fiberRight (Y := Y)) a f v
    change MeasurePreserving (vertexwiseCubeMap E (n+1) (fun v => fiberRight (Y := Y) (duplicateCubeAxis a f v))) _ _
    rw [eq]
    exact duplicate_axis_preserves_next_cube E a _ hf (fun k => rightCubeTuple_shift S A.cocycle n f k)

theorem firstHalf_polynomial {G : Type*} [CommGroup G] (k n : ℕ) (f : CubeAddress n → G)
    (hf : f ∈ polynomialCubeTuples k n) :
    (fun w : CubeAddress (n+1) => if w.1 then 1 else f w.2) ∈ polynomialCubeTuples (k+1) (n+1) := by
  rintro ⟨b,v⟩ hv
  cases b with
  | false =>
    rw [cubeDifferences_false]
    exact hf v (by simp [cubeFaceRank] at hv; omega)
  | true =>
    rw [cubeDifferences_true]
    change cubeDifferences n (fun v => f v / 1) v = 1
    simp only [div_one]
    exact hf v (by simpa [cubeFaceRank] using hv)

/-- In every dimension, translations of degree strictly below the order
of the extension fix all diagonal-invariant observables of its true cube. -/
theorem AbelianCornerCover.polynomialCube_fixes_invariants (n : ℕ) (f : CubeAddress n → A.Fiber)
    (hf : f ∈ polynomialCubeTuples d n) {V : Type*} [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V] :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let P := fullCubeCoordinates n E
    ∀ F : P.cube.Space → V, Measurable F → F ∘ P.cube.diagonal.shift 1 =ᵐ[P.cube.measure] F →
      F ∘ rightCubeTuple S A.cocycle n f =ᵐ[P.cube.measure] F := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let P := fullCubeCoordinates n E
  let u (w : CubeAddress (n+1)) := if w.1 then 1 else f w.2
  have hm : MeasurePreserving (rightCubeTuple S A.cocycle (n+1) u) P.step.cube.measure P.step.cube.measure :=
    A.polynomialCube_preserves (n+1) (firstHalf_polynomial d n f hf)
  have he : rightCubeTuple S A.cocycle (n+1) u = Prod.map (rightCubeTuple S A.cocycle n f) id := by
    funext z
    exact Prod.ext rfl (congrFun (rightCubeTuple_one S A.cocycle n) z.2)
  rw [he] at hm
  dsimp only
  intro F hF hi
  have hs := relativeSquare_shared_invariant P.cube.diagonal hF hi
  have hp : MeasurePreserving Prod.fst P.step.cube.measure P.cube.measure :=
    ⟨measurable_fst,relativeSquare_map_fst _ _⟩
  apply ae_eq_of_comp_cover hp (hF.comp (measurable_rightCubeTuple S A.cocycle n f)) hF
  filter_upwards [hm.quasiMeasurePreserving.ae hs,hs] with z h₁ h₂
  exact h₁.trans h₂.symm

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

/-- In all dimensions an invariant observable descends through the lower
polynomial translation group. Only the base and the coefficients at or
above the order of the extension remain. -/
theorem AbelianCornerCover.polynomial_readout (n : ℕ) :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    let P := fullCubeCoordinates n E
    let Q := fullCubeCoordinates n S
    let α := selectedCubeDifferences (G := A.Fiber) n (fun w => d < cubeFaceRank n w)
    ∀ (F : UnitObservation P.cube.Space), F.val ∘ P.cube.diagonal.shift 1 =ᵐ[P.cube.measure] F.val →
      ∃ q : UnitObservation (Q.cube.Space × ({w : CubeAddress n // d < cubeFaceRank n w} → A.Fiber)),
        ∀ᵐ z ∂P.cube.measure, F z = q ((skewCubeGrouping S A.cocycle n z).1,α (skewCubeGrouping S A.cocycle n z).2) := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let P := fullCubeCoordinates n E
  let Q := fullCubeCoordinates n S
  let p (w : CubeAddress n) := d < cubeFaceRank n w
  let α := selectedCubeDifferences (G := A.Fiber) n p
  let e := skewCubeGroupingEquiv S A.cocycle n
  let γ := P.cube.measure.map e
  have hm : MeasurePreserving e P.cube.measure γ := ⟨e.measurable,rfl⟩
  let : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  dsimp only
  intro F hF
  let f := F.pullback e.symm e.symm.measurable
  have hfix (u : α.ker) : ∀ᵐ z ∂γ, f (z.1,z.2*u.val) = f z := by
    have hu : u.val ∈ polynomialCubeTuples d n := fun w hw => congrFun u.property ⟨w,hw⟩
    have hv : Measurable (fun z : Q.cube.Space × (CubeAddress n → A.Fiber) => (z.1,z.2*u.val)) :=
      measurable_fst.prodMk (measurable_snd.mul measurable_const)
    apply ae_eq_of_comp_cover hm (f.measurable.comp hv) f.measurable
    filter_upwards [A.polynomialCube_fixes_invariants n u.val hu F.val F.measurable hF] with z hz
    have eq : e (rightCubeTuple S A.cocycle n u.val z) = ((e z).1,(e z).2*u.val) :=
      skewGrouping_translate S A.cocycle n u.val z
    change F (e.symm ((e z).1,(e z).2*u.val)) = F (e.symm (e z))
    rw [←eq,e.symm_apply_apply,e.symm_apply_apply]
    exact hz
  obtain ⟨q,hq⟩ := fiberQuotient_readout α (continuous_selectedCubeDifferences n p)
    (fun t => ⟨selectedCubeLift n p t,selectedCubeDifferences_lift n p t⟩) γ f hfix
  refine ⟨q,?_⟩
  filter_upwards [hm.quasiMeasurePreserving.ae hq] with z hz
  change F (e.symm (e z)) = q ((e z).1,α (e z).2) at hz
  rw [e.symm_apply_apply] at hz
  exact hz

end

end OddLogChowla

end
