import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMarkedCubeAxes
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCriticalLiftNormalizers
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofQuadraticAbelianExtension
import Mathlib.GroupTheory.Nilpotent
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofWeakDualOrbitModel
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCubeBlockGeometry

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

/-- A common label on the face cut out by the outer zero coordinates. -/
def standardBlockMask (n : ℕ) : (j : ℕ) → CubeAddress (n+j) → Bool
  | 0,_ => true
  | j+1,(b,v) => if b then false else standardBlockMask n j v

def standardBlockLabels {V : Type*} (n j : ℕ) (a o : V) (v : CubeAddress (n+j)) : V :=
  if standardBlockMask n j v then a else o

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ)

theorem vertexwise_standardBlock (n j : ℕ) (a : X → X) :
    vertexwiseCubeMap T (n+j) (standardBlockLabels n j a id) = cubeBlockMap T n a j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext z
    apply Prod.ext
    · exact congrFun ih z.1
    · exact congrFun (vertexwiseCubeMap_id T (n+j)) z.2

variable {U : Type*} [CommGroup U]

/-- Signed product over the free vertices of a standard face. -/
def standardBlockMultiplier (n j : ℕ) (b : X → U) (z : (fullCubeCoordinates (n+j) T).cube.Space) : U :=
  alternatingCubeHom n (fun v => b (cubeVertex T n v (cubeBlockProjection T n j z)))

theorem alternating_standardBlock (n j : ℕ) (b : X → U) (z : (fullCubeCoordinates (n+j) T).cube.Space) :
    alternatingCubeHom (n+j) (cubeLiftMultiplier T (n+j) (standardBlockLabels n j b (fun _ => 1)) z) =
      standardBlockMultiplier T n j b z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change alternatingCubeHom (n+j) (cubeLiftMultiplier T (n+j) (standardBlockLabels n j b (fun _ => 1)) z.1) /
      alternatingCubeHom (n+j) 1 = standardBlockMultiplier T n j b z.1
    rw [map_one,div_one,ih]

variable {Y W : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}
  {d : ℕ} (A : AbelianCornerCover d S R)

def fiberPhaseMotion (a : Y → Y) (b : Y → A.Fiber) (z : Y × A.Fiber) : Y × A.Fiber := (a z.1,b z.1*z.2)

theorem standardBlock_lift (n j : ℕ) (a : Y → Y) (b : Y → A.Fiber) :
    cubeVertexLift S A.cocycle (n+j) (standardBlockLabels n j a id) (standardBlockLabels n j b (fun _ => 1)) =
    cubeBlockMap (A.cocycle.groupLift (compactHaarProbability A.Fiber)) n (fiberPhaseMotion A a b) j := by
  rw [←vertexwise_standardBlock]
  unfold cubeVertexLift
  apply congrArg
  funext v z
  cases h : standardBlockMask n j v <;> simp [standardBlockLabels,h,fiberPhaseMotion]

private theorem standardBlockLabels_measurable (n j : ℕ) {b : Y → A.Fiber} (hb : Measurable b)
    (v : CubeAddress (n+j)) : Measurable (standardBlockLabels n j b (fun _ => 1) v) := by
  cases h : standardBlockMask n j v <;> simp [standardBlockLabels,h,hb]

private theorem criticalBlock_fix_at_rank (s : ℕ) (hs : s = d+1) (F : (fullCubeCoordinates s S).cube.Space → A.Fiber)
    (hF : Measurable F) (hFt : ∀ᵐ y ∂(fullCubeCoordinates s S).cube.measure, ∀ k : ℤ,
      F ((fullCubeCoordinates s S).cube.diagonal.shift k y) = (A.cocycle.cubeDerivative s).val k y*F y)
    (a : CubeAddress s → Y → Y) (b : CubeAddress s → Y → A.Fiber) (hb : ∀ v, Measurable (b v))
    (ha : MeasurePreserving (vertexwiseCubeMap S s a) (fullCubeCoordinates s S).cube.measure (fullCubeCoordinates s S).cube.measure) :
    let P := (fullCubeCoordinates s (A.cocycle.groupLift (compactHaarProbability A.Fiber))).cube
    let Q := (fullCubeCoordinates s S).cube
    (MeasurePreserving (cubeVertexLift S A.cocycle s a b) P.measure P.measure ∧
      FixesInvariants P.diagonal (cubeVertexLift S A.cocycle s a b)) ↔ ∀ᵐ y ∂Q.measure,
      invariantFieldCode Q.diagonal (vertexwiseCubeMap S s a y) = invariantFieldCode Q.diagonal y ∧
      F (vertexwiseCubeMap S s a y) = alternatingCubeHom s (cubeLiftMultiplier S s b y)*F y := by
  subst s
  exact (and_iff_right (cubeVertexLift_preserves S A.cocycle (d+1) a b hb A.lower_projects ha)).trans
    (A.cube_lift_criterion_of_transfer F hF hFt a b hb ha)

/-- The exact equation for one phase motion on a standard block tests the
true lifted invariant field, for every choice of the critical transfer. -/
theorem AbelianCornerCover.standardBlock_fix (n j : ℕ) (hs : n+j = d+1)
    (F : (fullCubeCoordinates (n+j) S).cube.Space → A.Fiber) (hF : Measurable F)
    (hFt : ∀ᵐ y ∂(fullCubeCoordinates (n+j) S).cube.measure, ∀ k : ℤ,
      F ((fullCubeCoordinates (n+j) S).cube.diagonal.shift k y) = (A.cocycle.cubeDerivative (n+j)).val k y*F y)
    (a : Y → Y) (b : Y → A.Fiber) (hb : Measurable b)
    (ha : MeasurePreserving (cubeBlockMap S n a j) (fullCubeCoordinates (n+j) S).cube.measure (fullCubeCoordinates (n+j) S).cube.measure) :
    let P := (fullCubeCoordinates (n+j) (A.cocycle.groupLift (compactHaarProbability A.Fiber))).cube
    let Q := (fullCubeCoordinates (n+j) S).cube
    let L := cubeBlockMap (A.cocycle.groupLift (compactHaarProbability A.Fiber)) n (fiberPhaseMotion A a b) j
    (MeasurePreserving L P.measure P.measure ∧ FixesInvariants P.diagonal L) ↔ ∀ᵐ y ∂Q.measure,
      invariantFieldCode Q.diagonal (cubeBlockMap S n a j y) = invariantFieldCode Q.diagonal y ∧
      F (cubeBlockMap S n a j y) = standardBlockMultiplier S n j b y*F y := by
  have h := criticalBlock_fix_at_rank A (n+j) hs F hF hFt (standardBlockLabels n j a id)
    (standardBlockLabels n j b (fun _ => 1)) (standardBlockLabels_measurable A n j hb)
    (by rwa [vertexwise_standardBlock])
  simpa only [standardBlock_lift,vertexwise_standardBlock,alternating_standardBlock] using h

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set
open scoped commutatorElement

noncomputable section

variable {V G : Type*} [Group G]

/-- A group element acting on the indicated set of labelled vertices. -/
def supportedCubeElement (s : Set V) : G →* (V → G) := by
  classical
  exact {
    toFun := fun g v => if v ∈ s then g else 1
    map_one' := funext fun v => by split <;> rfl
    map_mul' := fun a b => funext fun v => by
      by_cases h : v ∈ s <;> simp [h] }

theorem supportedCubeElement_commutator (s t : Set V) (g h : G) :
    supportedCubeElement (s ∩ t) ⁅g,h⁆ = ⁅supportedCubeElement s g,supportedCubeElement t h⁆ := by
  classical
  funext v
  by_cases hs : v ∈ s <;> by_cases ht : v ∈ t <;>
    simp [supportedCubeElement,commutatorElement_def,hs,ht]

def cubeFaceIntersection (s : Set V) (L : List (Set V)) : Set V :=
  {v | v ∈ s ∧ ∀ t ∈ L, v ∈ t}

/-- Independent copies of the whole group on the faces force a copy of
the corresponding lower central subgroup on their intersection. -/
theorem lowerCentral_on_cubeFaces (K : Subgroup (V → G)) (s : Set V) (L : List (Set V))
    (hs : ∀ a : G, supportedCubeElement s a ∈ K)
    (hL : ∀ t ∈ L, ∀ a : G, supportedCubeElement t a ∈ K) :
    (⊤ : Subgroup G).lowerCentralSeries L.length ≤ K.comap (supportedCubeElement (cubeFaceIntersection s L)) := by
  induction L with
  | nil =>
    have e : cubeFaceIntersection s [] = s := by ext v; simp [cubeFaceIntersection]
    rw [e]
    exact fun a _ => hs a
  | cons t l ih =>
    have h := ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))
    have e : cubeFaceIntersection s (t::l) = cubeFaceIntersection s l ∩ t := by
      ext v
      simp [cubeFaceIntersection,and_assoc,and_left_comm,and_comm]
    rw [e,List.length_cons,Subgroup.lowerCentralSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro a ha b _
    change supportedCubeElement (cubeFaceIntersection s l ∩ t) ⁅a,b⁆ ∈ K
    rw [supportedCubeElement_commutator]
    exact K.mul_mem (K.mul_mem (K.mul_mem (h ha) (hL t List.mem_cons_self b)) (K.inv_mem (h ha)))
      (K.inv_mem (hL t List.mem_cons_self b))

/-- The zero-side coordinate hyperplanes, listed from outside in. -/
def rootCubeHyperplanes : (n : ℕ) → List (Set (CubeAddress n))
  | 0 => []
  | n+1 => {v | v.1 = false} :: (rootCubeHyperplanes n).map (fun s => Prod.snd ⁻¹' s)

theorem rootCubeHyperplanes_length (n : ℕ) : (rootCubeHyperplanes n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rootCubeHyperplanes,ih]

theorem rootCubeHyperplanes_common (n : ℕ) (v : CubeAddress n) :
    (∀ t ∈ rootCubeHyperplanes n, v ∈ t) ↔ v = originCubeAddress n := by
  induction n with
  | zero =>
    constructor
    · intro _
      cases v
      rfl
    · intro _ t ht
      exact False.elim (List.not_mem_nil ht)
  | succ n ih =>
    rcases v with ⟨b,v⟩
    change (∀ t ∈ {w : Bool × CubeAddress n | w.1 = false} ::
      (rootCubeHyperplanes n).map (fun s => Prod.snd ⁻¹' s), (b,v) ∈ t) ↔ (b,v) = (false,originCubeAddress n)
    simp [ih]

theorem lowerCentral_on_cubeRoot (n : ℕ) (K : Subgroup (CubeAddress (n+1) → G))
    (hK : ∀ t ∈ rootCubeHyperplanes (n+1), ∀ a : G, supportedCubeElement t a ∈ K) :
    (⊤ : Subgroup G).lowerCentralSeries n ≤ K.comap (supportedCubeElement {originCubeAddress (n+1)}) := by
  let t : Set (CubeAddress (n+1)) := {v | v.1 = false}
  let l : List (Set (CubeAddress (n+1))) := (rootCubeHyperplanes n).map (fun s => Prod.snd ⁻¹' s)
  have he : rootCubeHyperplanes (n+1) = t::l := rfl
  have hi : cubeFaceIntersection t l = {originCubeAddress (n+1)} := by
    ext v
    change (v ∈ t ∧ ∀ u ∈ l, v ∈ u) ↔ v = originCubeAddress (n+1)
    rw [←rootCubeHyperplanes_common,he,List.forall_mem_cons]
  have h := lowerCentral_on_cubeFaces K t l (hK t (he ▸ List.mem_cons_self))
    (fun u hu => hK u (he ▸ List.mem_cons_of_mem _ hu))
  have hl : l.length = n := (List.length_map _).trans (rootCubeHyperplanes_length n)
  rwa [hi,hl] at h

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X G : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] (T : StationaryIntAction X μ)

theorem singleCubeRoot_measurable (f : X → X) (hf : Measurable f) (n : ℕ) : Measurable (singleCubeRoot T f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact (ih.comp measurable_fst).prodMk measurable_snd

open scoped Classical in
theorem cubeVertex_singleCubeRoot (n : ℕ) (f : X → X) (v : CubeAddress n) (z : (fullCubeCoordinates n T).cube.Space) :
    cubeVertex T n v (singleCubeRoot T f n z) =
      if v = originCubeAddress n then f (cubeVertex T n v z) else cubeVertex T n v z := by
  induction n with
  | zero =>
    have hv : v = originCubeAddress 0 := by cases v; rfl
    rw [ite_eq_left hv]
    rfl
  | succ n ih =>
    rcases v with ⟨b,v⟩
    cases b with
    | false =>
      split
      next h =>
        have e : v = originCubeAddress n := congrArg Prod.snd h
        exact (ih v z.1).trans (ite_eq_left e)
      next h =>
        have e : v ≠ originCubeAddress n := fun hv => h (congrArg (Prod.mk false) hv)
        exact (ih v z.1).trans (ite_eq_right e)
    | true =>
      split
      next h => exact Bool.noConfusion (congrArg Prod.fst h)
      next => rfl

/-- On a pure system a measure-preserving motion of the root alone is the
identity in the measure algebra. Countably many generating events suffice. -/
theorem ae_id_of_pure_root (n : ℕ) (hp : cornerFactor n T = mX) {f : X → X}
    (hf : Measurable f) (h : MeasurePreserving (singleCubeRoot T f n)
      (fullCubeCoordinates n T).cube.measure (fullCubeCoordinates n T).cube.measure) : f =ᵐ[μ] id := by
  let P := fullCubeCoordinates n T
  have he (i : ℕ) : f ⁻¹' MeasurableSpace.natGeneratingSequence X i =ᵐ[μ] MeasurableSpace.natGeneratingSequence X i := by
    apply P.fix_recoverable_of_root_map hf h (singleCubeRoot_origin T f n) (singleCubeRoot_puncture T f n)
    change MeasurableSet[cornerFactor n T] _
    rw [hp]
    exact MeasurableSpace.measurableSet_natGeneratingSequence i
  filter_upwards [ae_all_iff.mpr he] with x hx
  apply MeasurableSpace.injective_mapNatBool X
  funext i
  exact decide_eq_decide.mpr (hx i)

variable [Group G] (A : MeasuredGroupRepresentatives G X μ)

/-- The (n+1)-fold face commutator is trivial on a pure order-n system.
The action and all its group identities may be defined modulo null sets. -/
theorem pure_cube_face_action_nilpotent (n : ℕ) (hp : cornerFactor (n+1) T = mX)
    (hfaith : ∀ a : G, A.act a =ᵐ[μ] id → a = 1)
    (hfaces : ∀ t ∈ rootCubeHyperplanes (n+1), ∀ a : G,
      MeasurePreserving (vertexwiseCubeMap T (n+1) (A.act ∘ supportedCubeElement t a))
        (fullCubeCoordinates (n+1) T).cube.measure (fullCubeCoordinates (n+1) T).cube.measure) :
    Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ n := by
  classical
  let K := admissibleCubeTuples T A (n+1)
  have hm (t) (ht : t ∈ rootCubeHyperplanes (n+1)) (a : G) : supportedCubeElement t a ∈ K := by
    refine ⟨hfaces _ ht a,?_⟩
    have hi := hfaces _ ht a⁻¹
    rwa [map_inv] at hi
  have hK := lowerCentral_on_cubeRoot n K hm
  have hbot : (⊤ : Subgroup G).lowerCentralSeries n = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    apply hfaith
    apply ae_id_of_pure_root T (n+1) hp (A.preserves a).measurable
    have hU := admissibleCubeTuples_preserves T A (n+1) (hK ha)
    let v₀ := originCubeAddress (n+1)
    let q := supportedCubeElement ({v₀} : Set (CubeAddress (n+1))) a
    let U := vertexwiseCubeMap T (n+1) (A.act ∘ q)
    have hv (v : CubeAddress (n+1)) := (cubeVertex_preserves T (n+1) v).quasiMeasurePreserving.ae A.one_ae
    have he : singleCubeRoot T (A.act a) (n+1) =ᵐ[(fullCubeCoordinates (n+1) T).cube.measure] U := by
      filter_upwards [ae_all_iff.mpr hv] with z hz
      apply cubeVertex_ext T (n+1)
      intro v
      change cubeVertex T (n+1) v (singleCubeRoot T (A.act a) (n+1) z) = cubeVertex T (n+1) v (vertexwiseCubeMap T (n+1) (A.act ∘ q) z)
      rw [cubeVertex_singleCubeRoot,vertexwiseCubeMap_vertex]
      by_cases e : v = v₀
      · simp [q,supportedCubeElement,v₀,e]
      · simpa [q,supportedCubeElement,v₀,e] using (hz v).symm
    exact ⟨singleCubeRoot_measurable T _ (A.preserves a).measurable _,(Measure.map_congr he).trans hU.map_eq⟩
  have hnil := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨n,hbot⟩
  exact ⟨hnil,Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set Topology

noncomputable section

/-- The zero-side hyperplanes whose common intersection is the standard
face with n free coordinates and j prescribed outer coordinates. -/
private def outerBlockPlanes (n : ℕ) : (j : ℕ) → List (Set (CubeAddress (n+j)))
  | 0 => []
  | j+1 => {v | v.1 = false} :: (outerBlockPlanes n j).map (fun s => Prod.snd ⁻¹' s)

private theorem outerBlockPlanes_length (n j : ℕ) : (outerBlockPlanes n j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [outerBlockPlanes,ih]

private theorem outerBlockPlanes_subset (n j : ℕ) : ∀ s ∈ outerBlockPlanes n j, s ∈ rootCubeHyperplanes (n+j) := by
  induction j with
  | zero => simp [outerBlockPlanes]
  | succ j ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | h
    · exact List.mem_cons_self
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,ih v hv,rfl⟩)

private theorem outerBlockPlanes_common (n j : ℕ) (v : CubeAddress (n+j)) :
    (∀ t ∈ outerBlockPlanes n j, v ∈ t) ↔ standardBlockMask n j v = true := by
  induction j with
  | zero => simp [outerBlockPlanes,standardBlockMask]
  | succ j ih =>
    rcases v with ⟨b,v⟩
    change (∀ t ∈ {w : Bool × CubeAddress (n+j) | w.1 = false} :: (outerBlockPlanes n j).map (fun u => Prod.snd ⁻¹' u), (b,v) ∈ t) ↔ _
    rw [List.forall_mem_cons,List.forall_mem_map]
    change (b = false ∧ ∀ t ∈ outerBlockPlanes n j, v ∈ t) ↔ (if b then false else standardBlockMask n j v) = true
    rw [ih]
    cases b <;> simp

theorem continuous_supportedCubeElement {G V : Type*} [Group G] [TopologicalSpace G] (s : Set V) :
    Continuous (supportedCubeElement s : G → (V → G)) := by
  classical
  apply continuous_pi
  intro v
  by_cases h : v ∈ s
  · simp only [supportedCubeElement,MonoidHom.coe_mk,OneHom.coe_mk,ite_eq_left h]
    exact continuous_id
  · simp only [supportedCubeElement,MonoidHom.coe_mk,OneHom.coe_mk,ite_eq_right h]
    exact continuous_const

variable {X G : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (M : MeasuredGroupRepresentatives G X μ)

/-- On a genuine cube, side motions and closedness of the admissible
tuples force a standard-face action of the closed lower central layer. -/
theorem closed_lowerCentral_block_preserves (n j : ℕ)
    (hclosed : IsClosed (admissibleCubeTuples T M (n+(j+1)) : Set (CubeAddress (n+(j+1)) → G)))
    (hface : ∀ t ∈ rootCubeHyperplanes (n+(j+1)), ∀ a : G,
      supportedCubeElement t a ∈ admissibleCubeTuples T M (n+(j+1))) {g : G} (hg : g ∈ closedLowerCentralLayer G j) :
    MeasurePreserving (cubeBlockMap T n (M.act g) (j+1)) (fullCubeCoordinates (n+(j+1)) T).cube.measure
      (fullCubeCoordinates (n+(j+1)) T).cube.measure := by
  classical
  let s := n+(j+1)
  let K := admissibleCubeTuples T M s
  let t : Set (CubeAddress s) := {v | v.1 = false}
  let l : List (Set (CubeAddress s)) := (outerBlockPlanes n j).map (fun u => Prod.snd ⁻¹' u)
  let D := cubeFaceIntersection t l
  have hplanes : outerBlockPlanes n (j+1) = t::l := rfl
  have hD (v : CubeAddress s) : v ∈ D ↔ standardBlockMask n (j+1) v = true := by
    rw [←outerBlockPlanes_common,hplanes,List.forall_mem_cons]; rfl
  have hs (u) (hu : u ∈ t::l) := hface u (outerBlockPlanes_subset n (j+1) u (hplanes.symm ▸ hu))
  have hi := lowerCentral_on_cubeFaces K t l (hs t List.mem_cons_self) (fun u hu => hs u (List.mem_cons_of_mem _ hu))
  have hl : l.length = j := (List.length_map _).trans (outerBlockPlanes_length n j)
  rw [hl] at hi
  have hh : closedLowerCentralLayer G j ≤ K.comap (supportedCubeElement D) :=
    ((⊤ : Subgroup G).lowerCentralSeries j).topologicalClosure_minimal hi (hclosed.preimage (continuous_supportedCubeElement D))
  have hp := admissibleCubeTuples_preserves T M s (hh hg)
  have hmap (v : CubeAddress s) : (M.act ∘ supportedCubeElement D g) v =ᵐ[μ] standardBlockLabels n (j+1) (M.act g) id v := by
    cases h : standardBlockMask n (j+1) v with
    | true => simp [supportedCubeElement,standardBlockLabels,comp_apply,h,(hD v).mpr h]
    | false =>
      have hv : v ∉ D := fun a => Bool.noConfusion (h.symm.trans ((hD v).mp a))
      simpa [supportedCubeElement,standardBlockLabels,comp_apply,h,hv] using M.one_ae
  have eq := vertexwiseCubeMap_congr_ae T s hmap
  rw [vertexwise_standardBlock] at eq
  exact ⟨cubeBlockMap_measurable T n (j+1) (M.preserves g).measurable,(Measure.map_congr eq).symm.trans hp.map_eq⟩

/-- Motion of every free dimension supplies the inverse-field normalizer
on the small face, by reading the two parallel copies in one higher cube. -/
theorem cubeBlock_normalizes_of_all_free_dimensions (j : ℕ) {g : X → X} (hg : Measurable g)
    (h : ∀ n, MeasurePreserving (cubeBlockMap T n g j) (fullCubeCoordinates (n+j) T).cube.measure
      (fullCubeCoordinates (n+j) T).cube.measure) (n : ℕ) :
    PullsBackInvariants (fullCubeCoordinates (n+j) T).cube.diagonal (cubeBlockMap T n g j) := by
  let e := splitParallelCubeBlock T n j
  let B := cubeBlockMap T n g j
  have he := splitParallelCubeBlock_preserves T n j
  apply pullsBackInvariants_of_diagonal_square _ (cubeBlockMap_measurable T n j hg)
  have eq : Prod.map B B = e ∘ cubeBlockMap T (n+1) g j ∘ e.symm := by
    funext z
    have ht : e (cubeBlockMap T (n+1) g j (e.symm z)) = Prod.map B B (e (e.symm z)) := splitParallelCubeBlock_motion T n j g _
    exact (congrArg (Prod.map B B) (e.apply_symm_apply z)).symm.trans ht.symm
  rw [eq]; exact he.comp ((h (n+1)).comp (he.symm e))

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function

noncomputable section

/-- Number of free directions in the lower anchored face. -/
def cubeFaceRank : (n : ℕ) → CubeAddress n → ℕ
  | 0,_ => 0
  | n+1,(b,w) => cubeFaceRank n w + if b then 1 else 0

theorem cubeFaceRank_le (n : ℕ) (w : CubeAddress n) : cubeFaceRank n w ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => rcases w with ⟨b,w⟩; cases b <;> simp [cubeFaceRank] <;> have := ih w <;> omega

variable {G : Type*} [CommGroup G]

private def splitCubeTuple (n : ℕ) : (CubeAddress (n+1) → G) ≃* (CubeAddress n → G) × (CubeAddress n → G) where
  toFun f := (fun w => f (false,w),fun w => f (true,w))
  invFun u w := if w.1 then u.2 w.2 else u.1 w.2
  left_inv f := funext fun ⟨b,_⟩ => by cases b <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def differencePair (H : Type*) [CommGroup H] : (H × H) ≃* (H × H) where
  toFun z := (z.1,z.1/z.2)
  invFun z := (z.1,z.1/z.2)
  left_inv _ := Prod.ext rfl (div_div_cancel _ _)
  right_inv _ := Prod.ext rfl (div_div_cancel _ _)
  map_mul' _ _ := Prod.ext rfl (mul_div_mul_comm ..)

/-- Multiplicative Boolean Möbius coordinates. Each coordinate is the
alternating product on the corresponding face anchored at the origin. -/
def cubeDifferences : (n : ℕ) → (CubeAddress n → G) ≃* (CubeAddress n → G)
  | 0 => MulEquiv.refl _
  | n+1 =>
    let e := splitCubeTuple (G := G) n
    ((e.trans (differencePair _)).trans ((cubeDifferences n).prodCongr (cubeDifferences n))).trans e.symm

theorem cubeDifferences_false (n : ℕ) (f : CubeAddress (n+1) → G) (w : CubeAddress n) :
    cubeDifferences (n+1) f (false,w) = cubeDifferences n (fun v => f (false,v)) w := rfl

theorem cubeDifferences_true (n : ℕ) (f : CubeAddress (n+1) → G) (w : CubeAddress n) :
    cubeDifferences (n+1) f (true,w) = cubeDifferences n (fun v => f (false,v)/f (true,v)) w := rfl

/-- Cubes whose Boolean differences above the specified degree vanish. -/
def polynomialCubeTuples (k n : ℕ) : Subgroup (CubeAddress n → G) where
  carrier := {f | ∀ w, k < cubeFaceRank n w → cubeDifferences n f w = 1}
  one_mem' _ _ := congrFun (map_one (cubeDifferences n)) _
  mul_mem' {a b} ha hb w hw := by rw [map_mul,Pi.mul_apply,ha w hw,hb w hw,one_mul]
  inv_mem' {a} ha w hw := by rw [map_inv,Pi.inv_apply,ha w hw,inv_one]

theorem polynomialCubeTuples_of_dim_le {k n : ℕ} (h : n ≤ k) (f : CubeAddress n → G) :
    f ∈ polynomialCubeTuples k n := fun w hw => False.elim ((not_lt_of_ge ((cubeFaceRank_le n w).trans h)) hw)

theorem continuous_cubeDifferences [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) :
    Continuous (cubeDifferences (G := G) n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    let L (f : CubeAddress (n+1) → G) (v : CubeAddress n) := f (false,v)
    let R (f : CubeAddress (n+1) → G) (v : CubeAddress n) := f (true,v)
    have hL : Continuous L := continuous_pi fun v => continuous_apply (false,v)
    have hR : Continuous R := continuous_pi fun v => continuous_apply (true,v)
    apply continuous_pi
    rintro ⟨b,w⟩
    cases b with
    | false => exact (continuous_apply w).comp (ih.comp hL)
    | true => exact (continuous_apply w).comp (ih.comp (hL.div' hR))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

/-- Insert arbitrary fixed bits outside the free directions of a face. -/
def cubeFaceInclude : (n : ℕ) → (m t : CubeAddress n) → CubeAddress (cubeFaceRank n m) → CubeAddress n
  | 0,_,_,_ => ()
  | n+1,(false,m),(c,t),v => (c,cubeFaceInclude n m t v)
  | n+1,(true,m),(_,t),(b,v) => (b,cubeFaceInclude n m t v)

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ)

/-- Project the labelled true cube to a face, in the natural order of its
free coordinates. -/
def cubeFaceProjection : (n : ℕ) → (m t : CubeAddress n) → (fullCubeCoordinates n T).cube.Space →
    (fullCubeCoordinates (cubeFaceRank n m) T).cube.Space
  | 0,_,_,x => x
  | n+1,(false,m),(c,t),x => cubeFaceProjection n m t (if c then x.2 else x.1)
  | n+1,(true,m),(_,t),x => (cubeFaceProjection n m t x.1,cubeFaceProjection n m t x.2)

theorem cubeFaceProjection_vertex (n : ℕ) (m t : CubeAddress n) (v : CubeAddress (cubeFaceRank n m))
    (z : (fullCubeCoordinates n T).cube.Space) :
    cubeVertex T _ v (cubeFaceProjection T n m t z) = cubeVertex T n (cubeFaceInclude n m t v) z := by
  induction n with
  | zero => cases v; rfl
  | succ n ih =>
    rcases m with ⟨b,m⟩
    rcases t with ⟨c,t⟩
    cases b with
    | false => cases c <;> exact ih m t v _
    | true => rcases v with ⟨b,v⟩; cases b <;> exact ih m t v _

theorem cubeFaceProjection_shift (n : ℕ) (m t : CubeAddress n) (k : ℤ) (z : (fullCubeCoordinates n T).cube.Space) :
    cubeFaceProjection T n m t ((fullCubeCoordinates n T).cube.diagonal.shift k z) =
      (fullCubeCoordinates (cubeFaceRank n m) T).cube.diagonal.shift k (cubeFaceProjection T n m t z) := by
  apply cubeVertex_ext T _
  intro v
  simp only [cubeFaceProjection_vertex,cubeVertex_shift]

theorem cubeFaceProjection_preserves (n : ℕ) (m t : CubeAddress n) :
    MeasurePreserving (cubeFaceProjection T n m t) (fullCubeCoordinates n T).cube.measure
      (fullCubeCoordinates (cubeFaceRank n m) T).cube.measure := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih =>
    rcases m with ⟨b,m⟩
    rcases t with ⟨c,t⟩
    let P := fullCubeCoordinates n T
    cases b with
    | false =>
      cases c with
      | false => exact (ih m t).comp (show MeasurePreserving Prod.fst P.step.cube.measure P.cube.measure from ⟨measurable_fst,relativeSquare_map_fst _ _⟩)
      | true => exact (ih m t).comp (show MeasurePreserving Prod.snd P.step.cube.measure P.cube.measure from ⟨measurable_snd,relativeSquare_map_snd _ _⟩)
    | true =>
      exact relativeSquare_map_factor P.cube.diagonal (fullCubeCoordinates (cubeFaceRank n m) T).cube.diagonal
        (cubeFaceProjection T n m t) (ih m t) (fun k => cubeFaceProjection_shift T n m t k)

theorem cubeDifferences_on_face {G : Type*} [CommGroup G] (n : ℕ) (f : CubeAddress n → G) (m : CubeAddress n) :
    cubeDifferences n f m = alternatingCubeHom (cubeFaceRank n m) (f ∘ cubeFaceInclude n m (originCubeAddress n)) := by
  induction n with
  | zero => cases m; rfl
  | succ n ih =>
    rcases m with ⟨b,m⟩
    cases b with
    | false => exact ih (fun w => f (false,w)) m
    | true =>
      rw [cubeDifferences_true,ih]
      let t := cubeFaceInclude n m (originCubeAddress n)
      exact map_div (alternatingCubeHom (cubeFaceRank n m)) (fun v => f (false,t v)) (fun v => f (true,t v))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

def insertCubeBit : {n : ℕ} → MarkedCubeAxis n → Bool → CubeAddress n → CubeAddress (n+1)
  | _,.outer,b,v => (b,v)
  | _+1,.inner a,b,(c,v) => (c,insertCubeBit a b v)

def readCubeBit : {n : ℕ} → MarkedCubeAxis n → CubeAddress (n+1) → Bool
  | _,.outer,(b,_) => b
  | _+1,.inner a,(_,v) => readCubeBit a v

def eraseCubeBit : {n : ℕ} → MarkedCubeAxis n → CubeAddress (n+1) → CubeAddress n
  | _,.outer,(_,v) => v
  | _+1,.inner a,(b,v) => (b,eraseCubeBit a v)

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ)

/-- Expose a chosen relative-square splitting, selecting one of its halves. -/
def markedCubeSlice {n : ℕ} (a : MarkedCubeAxis n) (b : Bool)
    (z : (fullCubeCoordinates (n+1) T).cube.Space) : (fullCubeCoordinates n T).cube.Space :=
  if b then (bringCubeAxisToFront T a z).2 else (bringCubeAxisToFront T a z).1

theorem markedCubeSlice_vertex {n : ℕ} (a : MarkedCubeAxis n) (b : Bool) (v : CubeAddress n)
    (z : (fullCubeCoordinates (n+1) T).cube.Space) :
    cubeVertex T n v (markedCubeSlice T a b z) = cubeVertex T (n+1) (insertCubeBit a b v) z := by
  induction a with
  | outer => cases b <;> rfl
  | inner a ih =>
    rcases v with ⟨c,v⟩
    cases b <;> cases c <;> exact ih v _

theorem markedCubeSlice_shift {n : ℕ} (a : MarkedCubeAxis n) (b : Bool) (k : ℤ) (z : (fullCubeCoordinates (n+1) T).cube.Space) :
    markedCubeSlice T a b ((fullCubeCoordinates (n+1) T).cube.diagonal.shift k z) =
      (fullCubeCoordinates n T).cube.diagonal.shift k (markedCubeSlice T a b z) := by
  apply cubeVertex_ext T n
  intro v
  simp only [markedCubeSlice_vertex,cubeVertex_shift]

theorem markedCubeSlice_preserves {n : ℕ} (a : MarkedCubeAxis n) (b : Bool) :
    MeasurePreserving (markedCubeSlice T a b) (fullCubeCoordinates (n+1) T).cube.measure (fullCubeCoordinates n T).cube.measure := by
  let P := fullCubeCoordinates n T
  have hm := bringCubeAxisToFront_preserves T a
  cases b with
  | false => exact (show MeasurePreserving Prod.fst P.step.cube.measure P.cube.measure from ⟨measurable_fst,relativeSquare_map_fst _ _⟩).comp hm
  | true => exact (show MeasurePreserving Prod.snd P.step.cube.measure P.cube.measure from ⟨measurable_snd,relativeSquare_map_snd _ _⟩).comp hm

theorem markedCubeSlice_shared {n : ℕ} (a : MarkedCubeAxis n) (b c : Bool)
    {V : Type*} [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (f : (fullCubeCoordinates n T).cube.Space → V) (hm : Measurable f)
    (hi : f ∘ (fullCubeCoordinates n T).cube.diagonal.shift 1 =ᵐ[(fullCubeCoordinates n T).cube.measure] f) :
    f ∘ markedCubeSlice T a b =ᵐ[(fullCubeCoordinates (n+1) T).cube.measure] f ∘ markedCubeSlice T a c := by
  have he := (bringCubeAxisToFront_preserves T a).quasiMeasurePreserving.ae
    (relativeSquare_shared_invariant (fullCubeCoordinates n T).cube.diagonal hm hi)
  cases b <;> cases c <;> first | exact Filter.EventuallyEq.rfl | exact he | exact he.mono (fun _ h => h.symm)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

private theorem marked_root_side (n : ℕ) (t : Set (CubeAddress (n+1))) (h : t ∈ rootCubeHyperplanes (n+1)) :
    ∃ a : MarkedCubeAxis n, t = {v | readCubeBit a v = false} := by
  induction n with
  | zero =>
    have ht := List.mem_cons.mp h
    rcases ht with rfl | h
    · exact ⟨.outer,rfl⟩
    · exact False.elim (List.not_mem_nil h)
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact ⟨.outer,rfl⟩
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      obtain ⟨a,rfl⟩ := ih u hu
      exact ⟨.inner a,rfl⟩

private theorem read_insert_block_bit {n : ℕ} (a : MarkedCubeAxis n) (b : Bool) (v : CubeAddress n) :
    readCubeBit a (insertCubeBit a b v) = b := by
  induction a with
  | outer => rfl
  | inner a ih => exact ih v.2

variable {X G : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ) [Group G] (M : MeasuredGroupRepresentatives G X μ)

/-- A diagonal motion fixing the invariant field acts on each zero side
of the next true cube. The base motion need not commute with time. -/
theorem sides_of_diagonal_cube_fix (n : ℕ) (hf : ∀ g : G,
    let P := (fullCubeCoordinates n T).cube
    let U := vertexwiseCubeMap T n (fun _ => M.act g)
    MeasurePreserving U P.measure P.measure ∧ FixesInvariants P.diagonal U)
    (t : Set (CubeAddress (n+1))) (ht : t ∈ rootCubeHyperplanes (n+1)) (g : G) :
    supportedCubeElement t g ∈ admissibleCubeTuples T M (n+1) := by
  classical
  obtain ⟨a,rfl⟩ := marked_root_side n t ht
  let D := {v | readCubeBit a v = false}
  let e := bringCubeAxisToFront T a
  have he := bringCubeAxisToFront_preserves T a
  have hpres (g : G) : let P := (fullCubeCoordinates (n+1) T).cube
      MeasurePreserving (vertexwiseCubeMap T (n+1) (M.act ∘ supportedCubeElement D g)) P.measure P.measure := by
    let U := vertexwiseCubeMap T n (fun _ => M.act g)
    let u (v : CubeAddress (n+1)) : X → X := if readCubeBit a v then id else M.act g
    let V := vertexwiseCubeMap T (n+1) u
    have hconj (z : (fullCubeCoordinates (n+1) T).cube.Space) : e (V z) = Prod.map U id (e z) := by
      apply Prod.ext
      · change markedCubeSlice T a false (V z) = U (markedCubeSlice T a false z)
        apply cubeVertex_ext T n
        intro v
        simp only [V,U,markedCubeSlice_vertex,vertexwiseCubeMap_vertex,u,read_insert_block_bit,Bool.false_eq_true,ite_false]
      · change markedCubeSlice T a true (V z) = markedCubeSlice T a true z
        apply cubeVertex_ext T n
        intro v
        simp only [V,markedCubeSlice_vertex,vertexwiseCubeMap_vertex,u,read_insert_block_bit,ite_true,id_eq]
    have hm := cube_half_preserves_of_fixing_invariants (fullCubeCoordinates n T).cube.diagonal (hf g).1 (hf g).2
    have hV : MeasurePreserving V (fullCubeCoordinates (n+1) T).cube.measure (fullCubeCoordinates (n+1) T).cube.measure := by
      have eq : V = e.symm ∘ Prod.map U id ∘ e := funext fun z => e.eq_symm_apply.mpr (hconj z)
      rw [eq]; exact (he.symm e).comp (hm.comp he)
    have eq : vertexwiseCubeMap T (n+1) (M.act ∘ supportedCubeElement D g) =ᵐ[(fullCubeCoordinates (n+1) T).cube.measure] V := by
      apply vertexwiseCubeMap_congr_ae
      intro v
      cases h : readCubeBit a v with
      | false => simp [D,u,supportedCubeElement,h]
      | true => simpa [D,Set.mem_ofPred_eq,u,supportedCubeElement,h] using M.one_ae
    exact ⟨vertexwiseCubeMap_measurable T (n+1) _ (fun v => (M.preserves _).measurable),(Measure.map_congr eq).trans hV.map_eq⟩
  refine ⟨hpres g,?_⟩
  have h := hpres g⁻¹
  rwa [map_inv] at h

end

end OddLogChowla

end
