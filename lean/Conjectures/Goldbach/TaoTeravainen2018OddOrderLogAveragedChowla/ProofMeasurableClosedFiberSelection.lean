import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMaskedCubeGroupActions
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMeasuredPhaseMotionTopology
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCubePolynomialReadout
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDiagonalCubeSideMotions
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCornerFactorMaps
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantFiberPhaseDescent
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofJointL2Representative
import Mathlib.Analysis.SpecificLimits.Basic

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {G X : Type*} [Group G] [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ) (A : MeasuredGroupRepresentatives G X μ) (n : ℕ) (t : CubeAddress n → Bool)

namespace MeasuredGroupRepresentatives

variable (hB : ∀ g, MeasurePreserving (A.maskedArrayMap t g) (indexedCubeLaw T n) (indexedCubeLaw T n))

/-- Exact lifts on a specified face of the actual Host–Kra cube form
a subgroup of the original base and measured phase semidirect product. -/
def cubeFaceLiftSubgroup (F : (CubeAddress n → X) →ₘ[indexedCubeLaw T n] Circle) : Subgroup A.PhaseMotion :=
  A.phaseLiftStabilizer (A.maskedArrayAction t (indexed_cube_vertex_preserves T n) hB)
    (maskedArrayPhaseHom t (indexed_cube_vertex_preserves T n)) (A.maskedArrayPhase_equivariant t _ hB) F

theorem mem_cubeFaceLiftSubgroup (F : (CubeAddress n → X) →ₘ[indexedCubeLaw T n] Circle) (m : A.PhaseMotion) :
    m ∈ A.cubeFaceLiftSubgroup T n t hB F ↔ ∀ᵐ z ∂indexedCubeLaw T n,
      F (A.maskedArrayMap t m.right z) = alternatingCubeHom n (fun v => if t v then A.sourcePhase m (z v) else 1)*F z := by
  let C := A.maskedArrayAction t (indexed_cube_vertex_preserves T n) hB
  let M := maskedArrayPhaseHom t (indexed_cube_vertex_preserves T n)
  change m ∈ A.phaseLiftStabilizer C M _ F ↔ _
  rw [A.mem_phaseLiftStabilizer_iff]
  have hl := AEEqFun.coeFn_compMeasurePreserving F (C.preserves m.right)
  have hr := AEEqFun.coeFn_mul (M (A.sourcePhase m)) F
  have hm := maskedPhaseEvaluation_value n t (indexed_cube_vertex_preserves T n) (A.sourcePhase m)
  constructor
  · intro he
    filter_upwards [hl,hr,hm] with z h₁ h₂ h₃
    have hz := congrArg (fun p : (CubeAddress n → X) →ₘ[indexedCubeLaw T n] Circle => p z) he
    exact h₁.symm.trans (hz.trans (h₂.trans (congrArg (· * F z) h₃)))
  · intro he
    apply AEEqFun.ext
    filter_upwards [hl,hr,hm,he] with z h₁ h₂ h₃ h₄
    exact h₁.trans (h₄.trans ((congrArg (· * F z) h₃.symm).trans h₂.symm))

section Topology

variable [MetricSpace X] [CompactSpace X] [BorelSpace X] [TopologicalSpace G] [IsTopologicalGroup G]
  (ha : Continuous (fun p : G × X => A.act p.1 p.2))

include ha in
theorem isClosed_cubeFaceLiftSubgroup (F : (CubeAddress n → X) →ₘ[indexedCubeLaw T n] Circle) :
    IsClosed (A.cubeFaceLiftSubgroup T n t hB F : Set A.PhaseMotion) := by
  let C := A.maskedArrayAction t (indexed_cube_vertex_preserves T n) hB
  let M := maskedArrayPhaseHom t (indexed_cube_vertex_preserves T n)
  have hC : Continuous (fun p : G × (CubeAddress n → X) => C.act p.1 p.2) := by
    apply continuous_pi
    intro v
    by_cases hv : t v = true
    · simpa only [C,maskedArrayAction,maskedArrayMap,hv,ite_true,Function.comp_def] using
        (ha.comp (continuous_fst.prodMk ((continuous_apply v).comp continuous_snd)))
    · simpa only [C,maskedArrayAction,maskedArrayMap,ite_eq_right_of_eq_false _ _ (eq_false hv),Function.comp_def] using
        (continuous_apply v).comp (continuous_snd (X := G))
  have hm : Continuous M := continuous_maskedPhaseEvaluation n t (indexed_cube_vertex_preserves T n)
  have hc : Continuous (fun m : A.PhaseMotion => M m.left*C.phaseTranslate m.right F) :=
    (hm.comp A.continuous_phaseMotion_left).mul ((C.continuous_phaseTranslate hC).comp
      (A.continuous_phaseMotion_right.prodMk continuous_const))
  exact isClosed_eq hc continuous_const

end Topology

end MeasuredGroupRepresentatives

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X Z G : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Z] [StandardBorelSpace Z]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Z} [IsProbabilityMeasure ν]
  (T : StationaryIntAction X μ) (W : StationaryIntAction Z ν)

/-- The full list of coded base vertices in one genuine cube. -/
def codedCubeArray (s : ℕ) (p : X → Z) (x : (fullCubeCoordinates s T).cube.Space) (v : CubeAddress s) : Z :=
  p (cubeVertex T s v x)

def readCubeArray (s : ℕ) (r : Z → X) (z : CubeAddress s → Z) := cubeFromVertices T s (fun v => r (z v))

omit [StandardBorelSpace Z] in
theorem measurable_readCubeArray (s : ℕ) {r : Z → X} (hr : Measurable r) : Measurable (readCubeArray T s r) :=
  (measurable_cubeFromVertices T s).comp (Measurable.of_eval fun v => hr.comp (measurable_pi_apply v))

theorem codedCubeArray_preserves {p : X → Z} (hp : MeasurePreserving p μ ν)
    (ht : ∀ k : ℤ, ∀ᵐ x ∂μ, p (T.shift k x) = W.shift k (p x)) (s : ℕ) :
    MeasurePreserving (codedCubeArray T s p) (fullCubeCoordinates s T).cube.measure (indexedCubeLaw W s) := by
  have hf (n : ℕ) : (fullCubeCoordinateFactorAE (hp := hp) ht n).full = fullCubeFactorMap T W p n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg₂ Prod.map ih ih
  have h := (fullCubeCoordinateFactorAE (hp := hp) ht s).preserves
  rw [hf] at h
  have eq : codedCubeArray T s p = indexedCubeEquiv W s ∘ fullCubeFactorMap T W p s := by
    funext x v
    exact (fullCubeFactorMap_vertex T W p s v x).symm
  rw [eq]; exact (indexedCubeEquiv_preserves W s).comp h

omit [MeasurableSpace Z] [StandardBorelSpace Z] in
theorem read_codedCubeArray (s : ℕ) {p : X → Z} {r : Z → X} (h : r ∘ p =ᵐ[μ] id) :
    readCubeArray T s r ∘ codedCubeArray T s p =ᵐ[(fullCubeCoordinates s T).cube.measure] id := by
  filter_upwards [ae_all_iff.mpr (fun v => (cubeVertex_preserves T s v).quasiMeasurePreserving.ae h)] with x hx
  apply cubeVertex_ext T s
  exact fun v => (cubeVertex_from_vertices T s _ v).trans (hx v)

variable [Group G] (B : MeasuredGroupRepresentatives G Z ν)

omit [StandardBorelSpace Z] [IsProbabilityMeasure ν] in
theorem codedCubeArray_block (n j : ℕ) {p : X → Z} {u : X → X} {g : G} (h : p ∘ u =ᵐ[μ] B.act g ∘ p) :
    codedCubeArray T (n+j) p ∘ cubeBlockMap T n u j =ᵐ[(fullCubeCoordinates (n+j) T).cube.measure]
    B.maskedArrayMap (standardBlockMask n j) g ∘ codedCubeArray T (n+j) p := by
  rw [←vertexwise_standardBlock]
  filter_upwards [ae_all_iff.mpr (fun v => (cubeVertex_preserves T (n+j) v).quasiMeasurePreserving.ae h)] with z hz
  funext v
  simp only [comp_apply,codedCubeArray,vertexwiseCubeMap_vertex,MeasuredGroupRepresentatives.maskedArrayMap,standardBlockLabels]
  cases e : standardBlockMask n j v with
  | false => rfl
  | true => exact hz v

/-- An exact phase equation on the spatial array is equivalent to the
same equation on the original recursive cube, for this standard block. -/
theorem coded_standardBlock_equation_iff (n j : ℕ) {p : X → Z} {r : Z → X} (hp : MeasurePreserving p μ ν)
    (ht : ∀ k : ℤ, ∀ᵐ x ∂μ, p (T.shift k x) = W.shift k (p x)) (hr : Measurable r) (hdec : r ∘ p =ᵐ[μ] id)
    (f : (fullCubeCoordinates (n+j) T).cube.Space → Circle) (hf : Measurable f)
    (u : X → X) (g : G) (hu : p ∘ u =ᵐ[μ] B.act g ∘ p)
    (hU : MeasurePreserving (cubeBlockMap T n u j) (fullCubeCoordinates (n+j) T).cube.measure (fullCubeCoordinates (n+j) T).cube.measure)
    (b : Z → Circle) (hb : Measurable b) :
    let mask := standardBlockMask n j
    let F := f ∘ readCubeArray T (n+j) r
    (∀ᵐ z ∂indexedCubeLaw W (n+j), F (B.maskedArrayMap mask g z) =
      alternatingCubeHom (n+j) (fun v => if mask v then b (z v) else 1)*F z) ↔
    (∀ᵐ x ∂(fullCubeCoordinates (n+j) T).cube.measure, f (cubeBlockMap T n u j x) =
      standardBlockMultiplier T n j (b ∘ p) x*f x) := by
  let s := n+j
  let F := f ∘ readCubeArray T s r
  let V := B.maskedArrayMap (standardBlockMask n j) g
  let E := codedCubeArray T s p
  let U := cubeBlockMap T n u j
  let K (z : CubeAddress s → Z) := alternatingCubeHom s (fun v => if standardBlockMask n j v then b (z v) else 1)
  have hE := codedCubeArray_preserves T W hp ht s
  have hd : F ∘ E =ᵐ[(fullCubeCoordinates s T).cube.measure] f := (read_codedCubeArray T s hdec).fun_comp f
  have hV : Measurable V := Measurable.of_eval fun v => by
    cases h : standardBlockMask n j v <;> simp only [V,MeasuredGroupRepresentatives.maskedArrayMap,h,ite_true,Bool.false_eq_true,ite_false]
    · exact measurable_pi_apply v
    · exact (B.preserves g).measurable.comp (measurable_pi_apply v)
  have hK : Measurable K := (measurable_alternatingCubeHom s).comp (Measurable.of_eval fun v => by
    cases standardBlockMask n j v <;> simp only [ite_true,Bool.false_eq_true,ite_false]
    · exact measurable_const
    · exact hb.comp (measurable_pi_apply v))
  have hF : Measurable F := hf.comp (measurable_readCubeArray T s hr)
  have hm (x : (fullCubeCoordinates s T).cube.Space) : K (E x) = standardBlockMultiplier T n j (b ∘ p) x := by
    apply Eq.trans _ (alternating_standardBlock T n j (b ∘ p) x)
    apply congrArg (alternatingCubeHom s)
    funext v
    cases h : standardBlockMask n j v <;> simp only [E,codedCubeArray,standardBlockLabels,cubeLiftMultiplier,h,ite_true,Bool.false_eq_true,ite_false,comp_apply]
    rfl
  have hB := codedCubeArray_block T B n j hu
  have hl : (F ∘ V) ∘ E =ᵐ[(fullCubeCoordinates s T).cube.measure] f ∘ U :=
    (hB.symm.fun_comp F).trans (hU.quasiMeasurePreserving.ae_eq_comp hd)
  have hx : (fun z => K z*F z) ∘ E =ᵐ[(fullCubeCoordinates s T).cube.measure] (fun x => standardBlockMultiplier T n j (b ∘ p) x*f x) :=
    hd.mono fun x h => congrArg₂ (·*·) (hm x) h
  change ((F ∘ V) =ᵐ[indexedCubeLaw W s] (fun z => K z*F z)) ↔
    (f ∘ U) =ᵐ[(fullCubeCoordinates s T).cube.measure] (fun x => standardBlockMultiplier T n j (b ∘ p) x*f x)
  constructor
  · intro h
    exact hl.symm.trans ((hE.quasiMeasurePreserving.ae_eq_comp h).trans hx)
  · intro h
    exact ae_eq_of_comp_cover hE (hF.comp hV) (hK.mul hF) (hl.trans (h.trans hx.symm))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {G Z ι : Type*} [Group G] [MeasurableSpace Z] {ν : Measure Z}
  (B : MeasuredGroupRepresentatives G Z ν)

namespace MeasuredGroupRepresentatives

/-- Set the multiplier in source coordinates of a measured phase motion. -/
def phaseMotionOfSource (g : G) (b : Z →ₘ[ν] Circle) : B.PhaseMotion := ⟨B.phaseTranslate g b,g⟩

theorem sourcePhase_ofSource (g : G) (b : Z →ₘ[ν] Circle) : B.sourcePhase (B.phaseMotionOfSource g b) = b := by
  change B.phaseTranslate g⁻¹ (B.phaseTranslate g b) = b
  rw [←B.phaseTranslate_mul,inv_mul_cancel,B.phaseTranslate_one]

theorem phaseMotionOfSource_eq (m : B.PhaseMotion) : B.phaseMotionOfSource m.right (B.sourcePhase m) = m := by
  apply SemidirectProduct.ext
  · change B.phaseTranslate m.right (B.phaseTranslate m.right⁻¹ m.left) = m.left
    rw [←B.phaseTranslate_mul,mul_inv_cancel,B.phaseTranslate_one]
  · rfl

variable (K : ι → Subgroup B.PhaseMotion)

/-- Fiber product of exact face groups over the original common parameter.
Keeping that parameter explicitly includes the zero-dimensional torus. -/
def synchronizedFaceLifts : Subgroup (G × (ι → B.PhaseMotion)) where
  carrier := {z | ∀ i, (z.2 i).right = z.1 ∧ z.2 i ∈ K i}
  one_mem' := fun i => ⟨rfl,(K i).one_mem⟩
  mul_mem' {_ _} hx hy := fun i => ⟨congrArg₂ (·*·) (hx i).1 (hy i).1,(K i).mul_mem (hx i).2 (hy i).2⟩
  inv_mem' {_} hx := fun i => ⟨congrArg Inv.inv (hx i).1,(K i).inv_mem (hx i).2⟩

abbrev faceLiftBase : B.synchronizedFaceLifts K →* G := (MonoidHom.fst _ _).comp (B.synchronizedFaceLifts K).subtype

abbrev faceLiftCoord (i : ι) : B.synchronizedFaceLifts K →* B.PhaseMotion :=
  (Pi.evalMonoidHom _ i).comp ((MonoidHom.snd _ _).comp (B.synchronizedFaceLifts K).subtype)

theorem mem_faceLiftBase_range (g : G) : g ∈ (B.faceLiftBase K).range ↔
    ∀ i, ∃ b : Z →ₘ[ν] Circle, B.phaseMotionOfSource g b ∈ K i := by
  constructor
  · rintro ⟨h,rfl⟩ i
    let m := B.faceLiftCoord K i h
    refine ⟨B.sourcePhase m,?_⟩
    have hr : m.right = B.faceLiftBase K h := (h.property i).1
    rw [←hr,B.phaseMotionOfSource_eq]; exact (h.property i).2
  · intro h
    choose b hb using h
    exact ⟨⟨(g,fun i => B.phaseMotionOfSource g (b i)),fun i => ⟨rfl,hb i⟩⟩,rfl⟩

variable [IsProbabilityMeasure ν] [TopologicalSpace G] [T2Space G]

theorem isClosed_synchronizedFaceLifts (hK : ∀ i, IsClosed (K i : Set B.PhaseMotion)) :
    IsClosed (B.synchronizedFaceLifts K : Set (G × (ι → B.PhaseMotion))) := by
  change IsClosed {z : G × (ι → B.PhaseMotion) | ∀ i, (z.2 i).right = z.1 ∧ z.2 i ∈ K i}
  simp only [ofPred_forall,ofPred_and]
  exact isClosed_iInter fun i => (isClosed_eq (B.continuous_phaseMotion_right.comp ((continuous_apply i).comp continuous_snd))
    continuous_fst).inter ((hK i).preimage ((continuous_apply i).comp continuous_snd))

omit [T2Space G] in
theorem continuous_faceLiftBase : Continuous (B.faceLiftBase K) := continuous_fst.comp continuous_subtype_val

omit [T2Space G] in
theorem continuous_faceLiftCoord (i : ι) : Continuous (B.faceLiftCoord K i) :=
  (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)

end MeasuredGroupRepresentatives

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

/-- Fix one genuine group-valued type transfer throughout all the lift
levels. Reindexing the dimension never changes the chosen transfer. -/
structure CriticalCubeTransfer where
  val : (fullCubeCoordinates (d+1) S).cube.Space → A.Fiber
  measurable : Measurable val
  signed : ∀ᵐ y ∂(fullCubeCoordinates (d+1) S).cube.measure, ∀ k : ℤ,
    val ((fullCubeCoordinates (d+1) S).cube.diagonal.shift k y) = (A.cocycle.cubeDerivative (d+1)).val k y*val y

theorem criticalCubeTransfer_nonempty : Nonempty (CriticalCubeTransfer A) := by
  obtain ⟨v,hm,ht⟩ := A.cocycle_type
  exact ⟨⟨v,hm,ht⟩⟩

namespace CriticalCubeTransfer

variable {A} (F : CriticalCubeTransfer A)

def atRank {s : ℕ} (h : s = d+1) : (fullCubeCoordinates s S).cube.Space → A.Fiber := h.symm ▸ F.val

theorem atRank_measurable {s : ℕ} (h : s = d+1) : Measurable (F.atRank h) := by subst s; exact F.measurable

theorem atRank_signed {s : ℕ} (h : s = d+1) : ∀ᵐ y ∂(fullCubeCoordinates s S).cube.measure, ∀ k : ℤ,
    F.atRank h ((fullCubeCoordinates s S).cube.diagonal.shift k y) = (A.cocycle.cubeDerivative s).val k y*F.atRank h y := by
  subst s; exact F.signed

def blockDefect (n j : ℕ) (hs : n+j = d+1) (a : Y → Y) (b : Y → A.Fiber)
    (z : (fullCubeCoordinates (n+j) S).cube.Space) : A.Fiber :=
  (F.atRank hs (cubeBlockMap S n a j z)/F.atRank hs z)/standardBlockMultiplier S n j b z

private theorem normalizes_at_rank {s : ℕ} (hs : s = d+1)
    (a : CubeAddress s → Y → Y) (b : CubeAddress s → Y → A.Fiber) (hb : ∀ v, Measurable (b v))
    (ha : MeasurePreserving (vertexwiseCubeMap S s a) (fullCubeCoordinates s S).cube.measure (fullCubeCoordinates s S).cube.measure)
    (hN : PullsBackInvariants (fullCubeCoordinates s S).cube.diagonal (vertexwiseCubeMap S s a))
    (hD : let Q := (fullCubeCoordinates s S).cube
      let B := vertexwiseCubeMap S s a
      let K (z : Q.Space) := (F.atRank hs (B z)/F.atRank hs z)/alternatingCubeHom s (cubeLiftMultiplier S s b z)
      K ∘ Q.diagonal.shift 1 =ᵐ[Q.measure] K) :
    let P := (fullCubeCoordinates s (A.cocycle.groupLift (compactHaarProbability A.Fiber))).cube
    let L := cubeVertexLift S A.cocycle s a b
    MeasurePreserving L P.measure P.measure ∧ PullsBackInvariants P.diagonal L := by
  subst s
  let Q := (fullCubeCoordinates (d+1) S).cube
  let B := vertexwiseCubeMap S (d+1) a
  let p := invariantFieldCode Q.diagonal
  let M (z : Q.Space) := alternatingCubeHom (d+1) (cubeLiftMultiplier S (d+1) b z)
  let K (z : Q.Space) := (F.val (B z)/F.val z)/M z
  have hp : Measurable p := (invariantFieldCode_measurable _).mono (MeasurableSpace.invariants_le _) le_rfl
  have hp₀ : p ∘ Q.diagonal.shift 1 =ᵐ[Q.measure] p := ae_of_all _ (invariantFieldCode_shift Q.diagonal 1)
  have hK : K ∘ Q.diagonal.shift 1 =ᵐ[Q.measure] K := hD
  have he (z : Q.Space) : M z*F.val z/F.val (B z) = (K z)⁻¹ := by simp [K,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  refine ⟨cubeVertexLift_preserves S A.cocycle (d+1) a b hb A.lower_projects ha,?_⟩
  apply (A.cube_lift_normalizer F.val F.measurable F.signed a b hb ha).mpr
  filter_upwards [hN.measurable_target Q.diagonal p hp hp₀,hK] with z h₁ h₂
  apply Prod.ext h₁
  change M _*F.val _/F.val (B _) = M _*F.val _/F.val (B _)
  rw [he,he,show K (Q.diagonal.shift 1 z) = K z from h₂]

/-- A stationary defect for the common transfer normalizes the genuine
lifted invariant field. Only the inverse-direction base normalizer is
needed separately when a two-sided motion is formed. -/
theorem normalizes_of_stationary_block (n j : ℕ) (hs : n+j = d+1) (a : Y → Y) (b : Y → A.Fiber)
    (hb : Measurable b) (ha : MeasurePreserving (cubeBlockMap S n a j)
      (fullCubeCoordinates (n+j) S).cube.measure (fullCubeCoordinates (n+j) S).cube.measure)
    (hN : PullsBackInvariants (fullCubeCoordinates (n+j) S).cube.diagonal (cubeBlockMap S n a j))
    (hK : (F.blockDefect n j hs a b) ∘ (fullCubeCoordinates (n+j) S).cube.diagonal.shift 1
      =ᵐ[(fullCubeCoordinates (n+j) S).cube.measure] F.blockDefect n j hs a b) :
    let P := (fullCubeCoordinates (n+j) (A.cocycle.groupLift (compactHaarProbability A.Fiber))).cube
    let L := cubeBlockMap (A.cocycle.groupLift (compactHaarProbability A.Fiber)) n (fiberPhaseMotion A a b) j
    MeasurePreserving L P.measure P.measure ∧ PullsBackInvariants P.diagonal L := by
  let u := standardBlockLabels n j a id
  let v := standardBlockLabels n j b (fun _ => 1)
  have hv (i) : Measurable (v i) := by cases h : standardBlockMask n j i <;> simp [v,standardBlockLabels,h,hb]
  have h := F.normalizes_at_rank hs u v hv (by simpa only [u,vertexwise_standardBlock] using ha)
    (by simpa only [u,vertexwise_standardBlock] using hN)
    (by dsimp only; simp only [u,v,vertexwise_standardBlock,alternating_standardBlock]; exact hK)
  simpa only [u,v,standardBlock_lift] using h

end CriticalCubeTransfer

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {Y W G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}
  {d : ℕ} {A : AbelianCornerCover d S R} (F : CriticalCubeTransfer A) [Group G]
  (M : MeasuredGroupRepresentatives G Y η)

namespace CriticalCubeTransfer

/-- All base motions admitting one measurable group-valued multiplier on
this standard face, for the fixed original critical transfer. -/
def HasBlockLift (n j : ℕ) (hs : n+j = d+1) (g : G) : Prop :=
  ∃ b : Y → A.Fiber, Measurable b ∧ ∀ᵐ z ∂(fullCubeCoordinates (n+j) S).cube.measure,
    F.atRank hs (cubeBlockMap S n (M.act g) j z) = standardBlockMultiplier S n j b z*F.atRank hs z

/-- The projected exact lift condition is a subgroup even for base
actions represented only modulo null sets. -/
def blockLiftImage (n j : ℕ) (hs : n+j = d+1)
    (hB : ∀ g : G, MeasurePreserving (cubeBlockMap S n (M.act g) j)
      (fullCubeCoordinates (n+j) S).cube.measure (fullCubeCoordinates (n+j) S).cube.measure) : Subgroup G := by
  let B (g : G) := cubeBlockMap S n (M.act g) j
  let f := F.atRank hs
  let K (b : Y → A.Fiber) := standardBlockMultiplier S n j b
  have h1 : B 1 =ᵐ[(fullCubeCoordinates (n+j) S).cube.measure] id := by
    rw [←cubeBlockMap_identity S n j]; exact cubeBlockMap_congr_ae S n j M.one_ae
  have hm (g h : G) : B (g*h) =ᵐ[(fullCubeCoordinates (n+j) S).cube.measure] B g ∘ B h := by
    rw [←cubeBlockMap_compose]; exact cubeBlockMap_congr_ae S n j (M.mul_ae g h)
  have hk (b : Y → A.Fiber) (g : G) (z) : K (b ∘ M.act g) z = K b (B g z) := by
    simp only [K,B,standardBlockMultiplier,block_vertex_after_map,comp_apply]
  refine {
    carrier := {g | F.HasBlockLift M n j hs g}
    one_mem' := ?unit, mul_mem' := ?mul, inv_mem' := ?inv }
  case unit =>
    refine ⟨fun _ => 1,measurable_const,h1.mono fun z hz => ?_⟩
    change f (B 1 z) = alternatingCubeHom n 1*f z
    rw [show B 1 z = z from hz,map_one,one_mul]
  case mul =>
    rintro g h ⟨b,hb,ht⟩ ⟨c,hc,hv⟩
    let e (y : Y) := b (M.act h y)*c y
    refine ⟨e,(hb.comp (M.preserves h).measurable).mul hc,?_⟩
    filter_upwards [hm g h,(hB h).quasiMeasurePreserving.ae ht,hv] with z h₁ h₂ h₃
    change f (B (g*h) z) = K e z*f z
    change f (B g (B h z)) = K b (B h z)*f (B h z) at h₂
    change f (B h z) = K c z*f z at h₃
    have he : K e z = K (b ∘ M.act h) z*K c z := map_mul (alternatingCubeHom n) _ _
    rw [show B (g*h) z = B g (B h z) from h₁,h₂,h₃,he,hk,mul_assoc]
  case inv =>
    rintro g ⟨b,hb,ht⟩
    let e (y : Y) := (b (M.act g⁻¹ y))⁻¹
    refine ⟨e,(hb.comp (M.preserves g⁻¹).measurable).inv,?_⟩
    have hcomp : B g ∘ B g⁻¹ =ᵐ[(fullCubeCoordinates (n+j) S).cube.measure] id :=
      (hm g g⁻¹).symm.trans (by rw [mul_inv_cancel]; exact h1)
    filter_upwards [hcomp,(hB g⁻¹).quasiMeasurePreserving.ae ht] with z h₁ h₂
    change f (B g⁻¹ z) = K e z*f z
    change f (B g (B g⁻¹ z)) = K b (B g⁻¹ z)*f (B g⁻¹ z) at h₂
    have he : K e z = (K (b ∘ M.act g⁻¹) z)⁻¹ := map_inv (alternatingCubeHom n) _
    rw [show B g (B g⁻¹ z) = z from h₁] at h₂
    rw [he,hk,h₂,inv_mul_cancel_left]

end CriticalCubeTransfer

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X Z G : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Z] [StandardBorelSpace Z]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Z} [IsProbabilityMeasure ν] [Group G]
  (T : StationaryIntAction X μ) (W : StationaryIntAction Z ν) (M : MeasuredGroupRepresentatives G X μ)
  (B : MeasuredGroupRepresentatives G Z ν)

/-- A stationary coding of the measured base motions in the common spatial
model. The decoding identity and each equivariance hold modulo null sets. -/
structure SpatialFaceLiftChart where
  code : X → Z
  readout : Z → X
  projects : MeasurePreserving code μ ν
  readout_measurable : Measurable readout
  decode : readout ∘ code =ᵐ[μ] id
  time : ∀ k : ℤ, ∀ᵐ x ∂μ, code (T.shift k x) = W.shift k (code x)
  motion : ∀ g : G, code ∘ M.act g =ᵐ[μ] B.act g ∘ code

variable {T W M B}

namespace SpatialFaceLiftChart

variable (C : SpatialFaceLiftChart T W M B) (n j : ℕ)
  (hU : ∀ g, MeasurePreserving (cubeBlockMap T n (M.act g) j) (fullCubeCoordinates (n+j) T).cube.measure
    (fullCubeCoordinates (n+j) T).cube.measure)

include C hU in
theorem masked_preserves (g : G) : MeasurePreserving (B.maskedArrayMap (standardBlockMask n j) g)
    (indexedCubeLaw W (n+j)) (indexedCubeLaw W (n+j)) := by
  let E := codedCubeArray T (n+j) C.code
  let V := B.maskedArrayMap (standardBlockMask n j) g
  have hE := codedCubeArray_preserves T W C.projects C.time (n+j)
  have he := codedCubeArray_block T B n j (C.motion g)
  have hV : Measurable V := Measurable.of_eval fun v => by
    cases h : standardBlockMask n j v <;> simp only [V,MeasuredGroupRepresentatives.maskedArrayMap,h,ite_true,Bool.false_eq_true,ite_false]
    · exact measurable_pi_apply v
    · exact (B.preserves g).measurable.comp (measurable_pi_apply v)
  refine ⟨hV,?_⟩
  calc
    (indexedCubeLaw W (n+j)).map V = ((fullCubeCoordinates (n+j) T).cube.measure.map E).map V := congrArg (Measure.map V) hE.map_eq.symm
    _ = (fullCubeCoordinates (n+j) T).cube.measure.map (V ∘ E) := Measure.map_map hV hE.measurable
    _ = _ := (Measure.map_congr he).symm.trans (hE.comp (hU g)).map_eq

def scalarFaceGroup (f : (fullCubeCoordinates (n+j) T).cube.Space → Circle) (hf : Measurable f) : Subgroup B.PhaseMotion :=
  B.cubeFaceLiftSubgroup W (n+j) (standardBlockMask n j) (C.masked_preserves n j hU)
    (AEEqFun.mk (f ∘ readCubeArray T (n+j) C.readout) (hf.comp (measurable_readCubeArray T _ C.readout_measurable)).aestronglyMeasurable)

theorem mem_scalarFaceGroup (f : (fullCubeCoordinates (n+j) T).cube.Space → Circle) (hf : Measurable f) (m : B.PhaseMotion) :
    m ∈ C.scalarFaceGroup n j hU f hf ↔ ∀ᵐ x ∂(fullCubeCoordinates (n+j) T).cube.measure,
      f (cubeBlockMap T n (M.act m.right) j x) =
        standardBlockMultiplier T n j (B.sourcePhase m ∘ C.code) x*f x := by
  let mask := standardBlockMask n j
  let F := f ∘ readCubeArray T (n+j) C.readout
  have hF : Measurable F := hf.comp (measurable_readCubeArray T _ C.readout_measurable)
  let v : (CubeAddress (n+j) → Z) →ₘ[indexedCubeLaw W (n+j)] Circle := AEEqFun.mk F hF.aestronglyMeasurable
  have hv : (fun z => v z) =ᵐ[indexedCubeLaw W (n+j)] F := AEEqFun.coeFn_mk _ _
  let V := B.maskedArrayMap mask m.right
  let K (z : CubeAddress (n+j) → Z) := alternatingCubeHom (n+j) (fun i => if mask i then B.sourcePhase m (z i) else 1)
  have hw : ∀ᵐ z ∂indexedCubeLaw W (n+j), (v (V z) = K z*v z) ↔ (F (V z) = K z*F z) := by
    filter_upwards [(C.masked_preserves n j hU m.right).quasiMeasurePreserving.ae hv,hv] with z h₁ h₂
    change v (V z) = F (V z) at h₁
    change v z = F z at h₂
    rw [h₁,h₂]
  change m ∈ B.cubeFaceLiftSubgroup W (n+j) mask (C.masked_preserves n j hU) v ↔ _
  rw [B.mem_cubeFaceLiftSubgroup]
  apply (Filter.eventually_congr hw).trans
  exact coded_standardBlock_equation_iff T W B n j C.projects C.time C.readout_measurable C.decode f hf
    (M.act m.right) m.right (C.motion m.right) (hU m.right) _ (B.sourcePhase m).measurable

variable [MetricSpace Z] [CompactSpace Z] [BorelSpace Z] [TopologicalSpace G] [IsTopologicalGroup G]
  (hB : Continuous (fun z : G × Z => B.act z.1 z.2))

include hB in
theorem isClosed_scalarFaceGroup (f : (fullCubeCoordinates (n+j) T).cube.Space → Circle) (hf : Measurable f) :
    IsClosed (C.scalarFaceGroup n j hU f hf : Set B.PhaseMotion) :=
  B.isClosed_cubeFaceLiftSubgroup W (n+j) _ _ hB _

end SpatialFaceLiftChart

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ)

theorem standardBlockMultiplier_congr_ae {U : Type*} [CommGroup U] (n j : ℕ) {b c : X → U} (h : b =ᵐ[μ] c) :
    standardBlockMultiplier T n j b =ᵐ[(fullCubeCoordinates (n+j) T).cube.measure] standardBlockMultiplier T n j c := by
  have hv (v : CubeAddress n) := ((cubeVertex_preserves T n v).comp
    (cubeBlockProjection_preserves T n j)).quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.mpr hv] with z hz
  exact congrArg (alternatingCubeHom n) (funext (hz : ∀ v, _))

variable {T} {Z V G ι : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
  [MeasurableSpace V] {ζ : Measure V} {R : StationaryIntAction V ζ} {d : ℕ} {A : AbelianCornerCover d T R}
  {W : StationaryIntAction Z ν} [Group G] {M : MeasuredGroupRepresentatives G X μ} {B : MeasuredGroupRepresentatives G Z ν}
  (C : SpatialFaceLiftChart T W M B) (F : CriticalCubeTransfer A) [Fintype ι] (e : A.Fiber ≃* (ι → Circle))
  (he : Continuous e) (hi : Continuous e.symm) (n j : ℕ) (hs : n+j = d+1)
  (hU : ∀ g, MeasurePreserving (cubeBlockMap T n (M.act g) j) (fullCubeCoordinates (n+j) T).cube.measure
    (fullCubeCoordinates (n+j) T).cube.measure)

namespace SpatialFaceLiftChart

def coordinateFaceGroups (i : ι) : Subgroup B.PhaseMotion :=
  C.scalarFaceGroup n j hU (fun z => e (F.atRank hs z) i)
    ((measurable_pi_apply i).comp (he.measurable.comp (F.atRank_measurable hs)))

/-- The synchronized scalar equations are the one original torus equation,
including when the spatial and original multipliers agree only almost everywhere. -/
theorem coordinate_faces_iff (g : G) (m : ι → B.PhaseMotion) (hr : ∀ i, (m i).right = g)
    (b : X → A.Fiber) (hb : ∀ i, (B.sourcePhase (m i) ∘ C.code) =ᵐ[μ] fun x => e (b x) i) :
    (∀ i, m i ∈ C.coordinateFaceGroups F e he n j hs hU i) ↔
      ∀ᵐ z ∂(fullCubeCoordinates (n+j) T).cube.measure, F.atRank hs (cubeBlockMap T n (M.act g) j z) =
        standardBlockMultiplier T n j b z*F.atRank hs z := by
  let χ (i : ι) := (Pi.evalMonoidHom (fun _ : ι => Circle) i).comp e.toMonoidHom
  have test (i : ι) : m i ∈ C.coordinateFaceGroups F e he n j hs hU i ↔
      ∀ᵐ z ∂(fullCubeCoordinates (n+j) T).cube.measure,
        χ i (F.atRank hs (cubeBlockMap T n (M.act g) j z)) =
          χ i (standardBlockMultiplier T n j b z*F.atRank hs z) := by
    unfold coordinateFaceGroups
    rw [C.mem_scalarFaceGroup,hr i]
    apply Filter.eventually_congr
    filter_upwards [standardBlockMultiplier_congr_ae T n j (hb i)] with z hz
    rw [map_mul]
    rw [show standardBlockMultiplier T n j (B.sourcePhase (m i) ∘ C.code) z =
      standardBlockMultiplier T n j (χ i ∘ b) z from hz]
    rw [show χ i (standardBlockMultiplier T n j b z) = standardBlockMultiplier T n j (χ i ∘ b) z
      from alternatingCubeHom_natural (χ i) n _]
    rfl
  constructor
  · intro h
    filter_upwards [ae_all_iff.mpr (fun i => (test i).mp (h i))] with z hz
    exact e.injective (funext hz)
  · exact fun h i => (test i).mpr (h.mono fun z hz => congrArg (χ i) hz)

include hi in
/-- The closed spatial face group projects precisely onto the motions
admitting a measurable torus lift on the original cube. -/
theorem faceLiftBase_range_iff (g : G) : g ∈ (B.faceLiftBase (C.coordinateFaceGroups F e he n j hs hU)).range ↔
    F.HasBlockLift M n j hs g := by
  let K := C.coordinateFaceGroups F e he n j hs hU
  rw [B.mem_faceLiftBase_range]
  constructor
  · intro h
    choose β hβ using h
    let b (x : X) := e.symm (fun i => β i (C.code x))
    have hb : Measurable b := hi.measurable.comp (Measurable.of_eval fun i => (β i).measurable.comp C.projects.measurable)
    refine ⟨b,hb,(C.coordinate_faces_iff F e he n j hs hU g (fun i => B.phaseMotionOfSource g (β i))
      (fun _ => rfl) b ?_).mp hβ⟩
    intro i
    rw [B.sourcePhase_ofSource]
    exact ae_of_all _ fun x => (congrFun (e.apply_symm_apply (fun k => β k (C.code x))) i).symm
  · rintro ⟨b,hb,h⟩
    let f (i : ι) (z : Z) := e (b (C.readout z)) i
    have hf (i : ι) : Measurable (f i) := (measurable_pi_apply i).comp (he.measurable.comp (hb.comp C.readout_measurable))
    let β (i : ι) : Z →ₘ[ν] Circle := AEEqFun.mk (f i) (hf i).aestronglyMeasurable
    have hm := (C.coordinate_faces_iff F e he n j hs hU g (fun i => B.phaseMotionOfSource g (β i))
      (fun _ => rfl) b (fun i => by
        rw [B.sourcePhase_ofSource]
        have hh : (fun z => β i z) =ᵐ[ν] f i := AEEqFun.coeFn_mk _ _
        filter_upwards [C.projects.quasiMeasurePreserving.ae hh,C.decode] with x h₁ h₂
        exact h₁.trans (congrArg (fun y => e (b y) i) h₂))).mpr h
    exact fun i => ⟨β i,hm i⟩

end SpatialFaceLiftChart

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set TopologicalSpace
open scoped Topology

noncomputable section

private structure FiberCenter {Z X : Type*} [MeasurableSpace Z] [MetricSpace X]
    (C : Z → Set X) (s : ℕ → X) (r : ℝ) where
  index : Z → ℕ
  measurable : Measurable index
  same : ∀ z w, C z = C w → index z = index w
  hits : ∀ z, ∃ y ∈ C z, dist y (s (index z)) < r

/-- Select a point of each nonempty closed fiber in a complete separable
metric space. The selector depends only on the fiber; it is measurable
as soon as meeting any open set is a measurable condition. -/
theorem measurable_closed_fiber_selector {Z X : Type*} [MeasurableSpace Z] [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] (C : Z → Set X)
    (hn : ∀ z, (C z).Nonempty) (hc : ∀ z, IsClosed (C z))
    (hh : ∀ U : Set X, IsOpen U → MeasurableSet {z | (C z ∩ U).Nonempty}) :
    ∃ b : Z → X, Measurable b ∧ (∀ z, b z ∈ C z) ∧ ∀ z w, C z = C w → b z = b w := by
  classical
  let s := denseSeq X
  let r (n : ℕ) := (1/2 : ℝ)^n
  have hr (n : ℕ) : 0 < r n := pow_pos (by norm_num) _
  have approx (x : X) (n : ℕ) : ∃ i, dist x (s i) < r n := by
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := Metric.mem_closure_iff.mp (denseRange_denseSeq X x) _ (hr n)
    exact ⟨i,hi⟩
  let hit (n i : ℕ) (z : Z) := (C z ∩ Metric.ball (s i) (r n)).Nonempty
  have hm (n i : ℕ) : MeasurableSet {z | hit n i z} := hh _ Metric.isOpen_ball
  have ex₀ (z : Z) : ∃ i, hit 0 i z := by
    obtain ⟨x,hx⟩ := hn z
    obtain ⟨i,hi⟩ := approx x 0
    exact ⟨i,x,hx,hi⟩
  let a₀ : FiberCenter C s (r 0) := {
    index := fun z => Nat.find (ex₀ z)
    measurable := measurable_find ex₀ (hm 0)
    same := fun z w h => Nat.find_congr' (fun {i} => by simp only [hit,h])
    hits := fun z => Nat.find_spec (ex₀ z) }
  have step (n : ℕ) (a : FiberCenter C s (r n)) :
      ∃ b : FiberCenter C s (r (n+1)), ∀ z, dist (s (a.index z)) (s (b.index z)) < 2*r n := by
    let P (z : Z) (i : ℕ) := hit (n+1) i z ∧ dist (s (a.index z)) (s i) < 2*r n
    have ex (z : Z) : ∃ i, P z i := by
      obtain ⟨y,hy,hd⟩ := a.hits z
      obtain ⟨i,hi⟩ := approx y (n+1)
      refine ⟨i,⟨y,hy,hi⟩,(dist_triangle _ y _).trans_lt ?_⟩
      rw [dist_comm (s (a.index z)) y]
      have hr' : r (n+1) = r n/2 := by simp [r,pow_succ,div_eq_mul_inv,mul_comm]
      linarith [hr n]
    have hP (i) : MeasurableSet {z | P z i} := (hm (n+1) i).inter
      (measurableSet_lt (((measurable_of_countable s).comp a.measurable).dist measurable_const) measurable_const)
    let b : FiberCenter C s (r (n+1)) := {
      index := fun z => Nat.find (ex z)
      measurable := measurable_find ex hP
      same := fun z w h => Nat.find_congr' (fun {i} => by simp only [P,hit,h,a.same z w h])
      hits := fun z => (Nat.find_spec (ex z)).1 }
    exact ⟨b,fun z => (Nat.find_spec (ex z)).2⟩
  let A : (n : ℕ) → FiberCenter C s (r n) := Nat.rec a₀ fun n a => (step n a).choose
  let f (n : ℕ) (z : Z) := s ((A n).index z)
  have hf (n) : Measurable (f n) := (measurable_of_countable s).comp (A n).measurable
  have hdist (n : ℕ) (z : Z) : dist (f n z) (f (n+1) z) ≤ 2*r n := ((step n (A n)).choose_spec z).le
  have hlim (z : Z) : ∃ y, Tendsto (fun n => f n z) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) 2 (by norm_num) (fun n => hdist n z))
  let b (z : Z) := (hlim z).choose
  have hb (z : Z) : Tendsto (fun n => f n z) atTop (𝓝 (b z)) := (hlim z).choose_spec
  refine ⟨b,measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr hb),?_,?_⟩
  · intro z
    choose y hy hd using fun n => (A n).hits z
    have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    apply (hc z).mem_of_tendsto ((hb z).congr_dist _) (Eventually.of_forall hy)
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (hd n).le) hr₀
  · intro z w h
    apply tendsto_nhds_unique (hb z)
    have e : (fun n => f n z) = (fun n => f n w) := funext fun n => congrArg s ((A n).same z w h)
    rw [e]; exact hb w

end

end OddLogChowla

end
