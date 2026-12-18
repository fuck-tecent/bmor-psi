import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AdaptivePivotCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotLossBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkIntegrands
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPolynomialRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WordRangeBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCoordinatePrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantSupportedTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FullAtomTransferWeight
import Mathlib.Data.List.FinRange
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentScheduleEquiv
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledPivotPartition
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CopiedAmplitudeFubini
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ExternalResidueReduction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingLeafAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLogBlockMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PairedRationalReduction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicProductDomination

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledSourceScheme.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped BigOperators Classical

theorem ancestorNodeIndex_injective (n : ℕ) (j : Fin (2 ^ n - 1)) :
    Function.Injective (ancestorNodeIndex n j) := by
  intro a b h
  have he := congrArg (fun i => (preorderNodePath n i).length) h
  rw [ancestorNodeIndex_path, ancestorNodeIndex_path, List.length_take, List.length_take,
    min_eq_left a.isLt.le, min_eq_left b.isLt.le] at he
  exact Fin.ext he

section
variable {I B : Type*} [Fintype I]
variable (role : I → CopyScheduleRole) (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
variable (left right : (j : Fin (2 ^ n - 1)) →
  CopyScheduleH role (n - ((preorderNodePath n j).length + 1)) →
    B ⊕ Fin (preorderNodePath n j).length)
variable (C : B → ℤ)


noncomputable def scheduledSourceScheme : PivotDependencyScheme (2 ^ n - 1) where
  frequencies j := singleTreeNodeFrequencies S n t j.val
  depth j := (preorderNodePath n j).length
  fixedLeft j := atomFixedProduct (left j) C
  fixedRight j := atomFixedProduct (right j) C
  ancestorsLeft j := (atomAncestorSet (left j)).image (ancestorNodeIndex n j)
  ancestorsRight j := (atomAncestorSet (right j)).image (ancestorNodeIndex n j)
  earlierLeft j i hi := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    exact ancestorNodeIndex_earlier n j a
  earlierRight j i hi := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    exact ancestorNodeIndex_earlier n j a

theorem scheduledSourceScheme_left
    (hinj : ∀ j, Function.Injective (left j))
    (p : Fin (2 ^ n - 1) → ℤ) (j : Fin (2 ^ n - 1)) :
    (scheduledSourceScheme role S n t left right C).leftCoefficient p j =
      ∏ h : CopyScheduleH role (n - ((preorderNodePath n j).length + 1)),
        Sum.elim C (fun a => p (ancestorNodeIndex n j a)) (left j h) := by
  change atomFixedProduct (left j) C *
    (∏ i ∈ (atomAncestorSet (left j)).image (ancestorNodeIndex n j), p i) = _
  rw [Finset.prod_image (ancestorNodeIndex_injective n j).injOn]
  exact (atomSource_product (left j) (hinj j) C (fun a => p (ancestorNodeIndex n j a))).symm

theorem scheduledSourceScheme_right
    (hinj : ∀ j, Function.Injective (right j))
    (p : Fin (2 ^ n - 1) → ℤ) (j : Fin (2 ^ n - 1)) :
    (scheduledSourceScheme role S n t left right C).rightCoefficient p j =
      ∏ h : CopyScheduleH role (n - ((preorderNodePath n j).length + 1)),
        Sum.elim C (fun a => p (ancestorNodeIndex n j a)) (right j h) := by
  change atomFixedProduct (right j) C *
    (∏ i ∈ (atomAncestorSet (right j)).image (ancestorNodeIndex n j), p i) = _
  rw [Finset.prod_image (ancestorNodeIndex_injective n j).injOn]
  exact (atomSource_product (right j) (hinj j) C (fun a => p (ancestorNodeIndex n j a))).symm

theorem scheduledSourceScheme_depth (j : Fin (2 ^ n - 1)) :
    (scheduledSourceScheme role S n t left right C).depth j ≤ n :=
  (preorderNodePath_length n j).le

theorem scheduledSourceScheme_root_ne_zero (hS : ∀ s ∈ S, s ≠ 0)
    (j : Fin (2 ^ n - 1)) :
    ((scheduledSourceScheme role S n t left right C).frequencies j).root ≠ 0 :=
  hS _ (singleTreeNodeFrequencies_root_mem S n t j.val j.isLt)

theorem scheduledSourceScheme_frequency_dvd (j : Fin (2 ^ n - 1)) :
    ((scheduledSourceScheme role S n t left right C).frequencies j).root.natAbs ∣
      historyFrequencyProduct S n t := by
  apply history_node_dvd_frequencyProduct S n t
  change singleTreeNodeFrequencies S n t j.val ∈ singleFrequencySplitList S n t
  rw [singleTreeNodeFrequencies, List.getD_eq_getElem _ _ (by
    simpa only [singleFrequencySplitList_length] using j.isLt)]
  exact List.getElem_mem _


theorem scheduledSourceScheme_valid
    (hinjL : ∀ j, Function.Injective (left j))
    (hinjR : ∀ j, Function.Injective (right j))
    (Q : ℕ) (a : SampledPivotHistory n Q)
    (hnode : ∀ j : Fin (2 ^ n - 1),
      let f := singleTreeNodeFrequencies S n t j.val
      let L := ∏ h, Sum.elim C (fun b => a.pivots (ancestorNodeIndex n j b)) (left j h)
      let R := ∏ h, Sum.elim C (fun b => a.pivots (ancestorNodeIndex n j b)) (right j h)
      f.left * L * a.rightProduct j - f.right * R * a.leftProduct j = f.root * a.pivots j ∧
        IsCoprime L f.root ∧ IsCoprime R f.root) :
    a.valid (scheduledSourceScheme role S n t left right C) := by
  constructor
  · intro j
    rw [scheduledSourceScheme_left role S n t left right C hinjL,
      scheduledSourceScheme_right role S n t left right C hinjR]
    exact (hnode j).1
  · intro j
    rw [scheduledSourceScheme_left role S n t left right C hinjL,
      scheduledSourceScheme_right role S n t left right C hinjR]
    exact (hnode j).2

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledNodeSources.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def boundAtomSources {A B : Type*} (d : ℕ) (source : A → B ⊕ ℕ)
    (hs : ∀ a, AtomSourceBefore d (source a)) (a : A) : B ⊕ Fin d :=
  match h : source a with
  | .inl b => .inl b
  | .inr j => .inr ⟨j, by simpa only [h, AtomSourceBefore] using hs a⟩

theorem boundAtomSources_unbound {A B : Type*} (d : ℕ) (source : A → B ⊕ ℕ)
    (hs : ∀ a, AtomSourceBefore d (source a)) (a : A) :
    Sum.map id Fin.val (boundAtomSources d source hs a) = source a := by
  unfold boundAtomSources
  split <;> rename_i v hv
  all_goals exact hv.symm

theorem boundAtomSources_injective {A B : Type*} (d : ℕ) (source : A → B ⊕ ℕ)
    (hs : ∀ a, AtomSourceBefore d (source a)) (hinj : Function.Injective source) :
    Function.Injective (boundAtomSources d source hs) := by
  intro a b h
  apply hinj
  have he := congrArg (Sum.map id Fin.val) h
  simpa only [boundAtomSources_unbound] using he

theorem boundAtomSources_eval {A B M : Type*} (d : ℕ) (source : A → B ⊕ ℕ)
    (hs : ∀ a, AtomSourceBefore d (source a)) (C : B → M) (p : ℕ → M) (a : A) :
    Sum.elim C (fun j : Fin d => p j.val) (boundAtomSources d source hs a) =
      Sum.elim C p (source a) := by
  unfold boundAtomSources
  split <;> rename_i v hv
  all_goals exact (congrArg (Sum.elim C p) hv).symm

def scheduledReversePath (n : ℕ) (j : Fin (2 ^ n - 1)) :
    Fin (preorderNodePath n j).length → Bool :=
  fun a => !((preorderNodePath n j)[a.val])

abbrev scheduledNodeLevel (n : ℕ) (j : Fin (2 ^ n - 1)) : ℕ :=
  n - ((preorderNodePath n j).length + 1)

theorem scheduledNodeLevel_add_depth (n : ℕ) (j : Fin (2 ^ n - 1)) :
    scheduledNodeLevel n j + 1 + (preorderNodePath n j).length = n := by
  have h := preorderNodePath_length n j
  dsimp only [scheduledNodeLevel]
  omega

noncomputable def scheduledNodeRootEquiv {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (j : Fin (2 ^ n - 1)) :
    CopyScheduleAtoms role (scheduledNodeLevel n j + 1 + (preorderNodePath n j).length) ≃
      CopyScheduleAtoms role n :=
  Equiv.cast (congrArg (CopyScheduleAtoms role) (scheduledNodeLevel_add_depth n j))

noncomputable def scheduledRawNodeSources {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (j : Fin (2 ^ n - 1)) :
    CopyScheduleAtoms role (scheduledNodeLevel n j + 1) → CopyScheduleAtoms role n ⊕ ℕ :=
  descendAtomSources role (preorderNodePath n j).length (scheduledNodeLevel n j + 1) 0
    (scheduledReversePath n j) (fun v => .inl (scheduledNodeRootEquiv role n j v))

theorem scheduledRawNodeSources_before {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (j : Fin (2 ^ n - 1)) :
    ∀ v, AtomSourceBefore (preorderNodePath n j).length (scheduledRawNodeSources role n j v) := by
  simpa only [Nat.zero_add, scheduledRawNodeSources] using descendAtomSources_before role (preorderNodePath n j).length
    (scheduledNodeLevel n j + 1) 0 (scheduledReversePath n j)
    (fun v => Sum.inl (scheduledNodeRootEquiv role n j v)) (fun _ => True.intro)

theorem scheduledRawNodeSources_injective {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (j : Fin (2 ^ n - 1))
    (hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b) :
    Function.Injective (scheduledRawNodeSources role n j) := by
  apply descendAtomSources_injective role _ _ 0 _ _
    (Sum.inl_injective.comp (scheduledNodeRootEquiv role n j).injective) (fun _ => trivial)
  intro k hk
  rw [scheduledNodeLevel_add_depth] at hk
  exact hu k hk

noncomputable def scheduledNodeSources {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (j : Fin (2 ^ n - 1)) :
    CopyScheduleAtoms role (scheduledNodeLevel n j + 1) →
      CopyScheduleAtoms role n ⊕ Fin (preorderNodePath n j).length :=
  boundAtomSources _ _ (scheduledRawNodeSources_before role n j)

theorem scheduledNodeSources_injective {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (j : Fin (2 ^ n - 1))
    (hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b) :
    Function.Injective (scheduledNodeSources role n j) :=
  boundAtomSources_injective _ _ _ (scheduledRawNodeSources_injective role n j hu)

noncomputable def scheduledNodeHSources {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (j : Fin (2 ^ n - 1)) :
    CopyScheduleH role (scheduledNodeLevel n j) →
      CopyScheduleAtoms role n ⊕ Fin (preorderNodePath n j).length :=
  fun h => scheduledNodeSources role n j ⟨.inl (b, h.val), h.property⟩

theorem scheduledNodeHSources_injective {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (j : Fin (2 ^ n - 1))
    (hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b) :
    Function.Injective (scheduledNodeHSources role n b j) := by
  intro v w h
  have he := scheduledNodeSources_injective role n j hu h
  apply Subtype.ext
  exact congrArg Prod.snd (Sum.inl.inj (congrArg Subtype.val he))

noncomputable def scheduledActualSourceScheme {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (C : CopyScheduleAtoms role n → ℤ) : PivotDependencyScheme (2 ^ n - 1) :=
  scheduledSourceScheme role S n t
    (scheduledNodeHSources role n false) (scheduledNodeHSources role n true) C

noncomputable def nodeAncestorValues {A : Type*} [Zero A] (n : ℕ) (j : Fin (2 ^ n - 1))
    (p : Fin (2 ^ n - 1) → A) (k : ℕ) : A :=
  if hk : k < (preorderNodePath n j).length then p (ancestorNodeIndex n j ⟨k, hk⟩) else 0

noncomputable def scheduledNodeValues {I A : Type*} [Zero A] (role : I → CopyScheduleRole)
    (n : ℕ) (j : Fin (2 ^ n - 1))
    (C : CopyScheduleAtoms role n → A) (p : Fin (2 ^ n - 1) → A) :
    CopyScheduleAtoms role (scheduledNodeLevel n j + 1) → A :=
  descendAtomValues role (preorderNodePath n j).length (scheduledNodeLevel n j + 1) 0
    (scheduledReversePath n j) (nodeAncestorValues n j p)
    (fun v => C (scheduledNodeRootEquiv role n j v))


theorem scheduledNodeSources_eval {I A : Type*} [Zero A] (role : I → CopyScheduleRole)
    (n : ℕ) (j : Fin (2 ^ n - 1))
    (C : CopyScheduleAtoms role n → A) (p : Fin (2 ^ n - 1) → A)
    (v : CopyScheduleAtoms role (scheduledNodeLevel n j + 1)) :
    Sum.elim C (fun a => p (ancestorNodeIndex n j a)) (scheduledNodeSources role n j v) =
      scheduledNodeValues role n j C p v := by
  have hp : (fun a : Fin (preorderNodePath n j).length => nodeAncestorValues n j p a.val) =
      (fun a => p (ancestorNodeIndex n j a)) := by
    funext a
    exact dite_eq_left a.isLt
  rw [← hp]
  change Sum.elim C (fun a : Fin (preorderNodePath n j).length => nodeAncestorValues n j p a.val)
    (boundAtomSources _ _ _ v) = _
  rw [boundAtomSources_eval]
  exact descendAtomSources_eval role (preorderNodePath n j).length
    (scheduledNodeLevel n j + 1) 0 (scheduledReversePath n j)
    (fun w => Sum.inl (scheduledNodeRootEquiv role n j w)) C (nodeAncestorValues n j p) v

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledPreorderNodes.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def transferNodeArray {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) (j : Fin (2 ^ n - 1)) :
    ReconstructedTransferNode State :=
  (transferNodeList sys n σ t).getD j.val ⟨σ, 0, 0, 0⟩

noncomputable def transferPivotArray {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) : Fin (2 ^ n - 1) → ℕ :=
  fun j => (transferNodeArray sys n σ t j).pivot sys

theorem transferNodeArray_path {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) (j : Fin (2 ^ n - 1)) :
    transferNodeArray sys n σ t j = transferNodeAtPath sys n σ t (preorderNodePath n j) := by
  unfold transferNodeArray
  rw [← nodePathIndex_preorderNodePath n j]
  exact transferNodeList_get_path sys n σ t _ (preorderNodePath_length n j) _

theorem transferNodeArray_valid {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) (hv : ValidTransferHistory sys n σ t)
    (j : Fin (2 ^ n - 1)) : (transferNodeArray sys n σ t j).Valid sys := by
  rw [transferNodeArray_path]
  exact transferNodeAtPath_valid sys n σ t hv _ (preorderNodePath_length n j)

theorem replayNodeIndices_preorder {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) (j : Fin (2 ^ n - 1)) :
    replayNodeIndices sys (preorderNodePath n j) 0
      (nodeAncestorValues n j (transferPivotArray sys n σ t)) σ =
        (transferNodeArray sys n σ t j).state := by
  rw [transferNodeArray_path]
  apply replayNodeIndices_actual sys n σ t _ (preorderNodePath_length n j)
  intro k hk
  simp only [Nat.zero_add, nodeAncestorValues, dite_eq_left hk, transferPivotArray]
  rw [transferNodeArray_path, ancestorNodeIndex_path]

def reversePathOfList (path : List Bool) : Fin path.length → Bool :=
  fun j => !(path[j.val])

theorem replayNodeIndices_schedule {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (path : List Bool) (n d : ℕ) (p : ℕ → ℕ)
    (C : CopyScheduleAtoms role (n + path.length) → ℕ) :
    replayNodeIndices (scheduleAtomSystem role childBound pivotBound) path d p
        ⟨n + path.length, C⟩ =
      ⟨n, descendAtomValues role path.length n d (reversePathOfList path) p C⟩ := by
  induction path generalizing d with
  | nil => rfl
  | cons b path ih =>
    have htail : Fin.tail (reversePathOfList (b :: path)) = reversePathOfList path := by
      funext j
      rfl
    cases b
    · change replayNodeIndices (scheduleAtomSystem role childBound pivotBound) path (d + 1) p
        ⟨n + path.length, reverseCopyLabelMap role (n + path.length) true (p d) C⟩ = _
      rw [ih]
      simp only [List.length_cons, descendAtomValues, htail]
      rfl
    · change replayNodeIndices (scheduleAtomSystem role childBound pivotBound) path (d + 1) p
        ⟨n + path.length, reverseCopyLabelMap role (n + path.length) false (p d) C⟩ = _
      rw [ih]
      simp only [List.length_cons, descendAtomValues, htail]
      rfl


theorem scheduledNodeValues_actual {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (n : ℕ) (C : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n)
    (j : Fin (2 ^ n - 1)) :
    (transferNodeArray (scheduleAtomSystem role childBound pivotBound) n ⟨n, C⟩ t j).state =
      ⟨scheduledNodeLevel n j + 1, scheduledNodeValues role n j C
        (transferPivotArray (scheduleAtomSystem role childBound pivotBound) n ⟨n, C⟩ t)⟩ := by
  rw [← replayNodeIndices_preorder]
  have hcast : (⟨scheduledNodeLevel n j + 1 + (preorderNodePath n j).length,
      fun v => C (scheduledNodeRootEquiv role n j v)⟩ : ScheduleAtomState role) = ⟨n, C⟩ := by
    have cast_state : ∀ {a b : ℕ} (e : a = b) (f : CopyScheduleAtoms role b → ℕ),
        (⟨a, fun v => f (Equiv.cast (congrArg (CopyScheduleAtoms role) e) v)⟩ :
          ScheduleAtomState role) = ⟨b, f⟩ := by
      intro a b e f
      subst b
      rfl
    exact cast_state (scheduledNodeLevel_add_depth n j) C
  rw [← hcast]
  exact replayNodeIndices_schedule role childBound pivotBound _ _ 0 _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledNodeFrequencies.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def ReconstructedTransferNode.frequencies {State : Type*}
    (node : ReconstructedTransferNode State) : NodeFrequencies :=
  ⟨node.root, node.left, node.right⟩

theorem transferNodeList_frequencies {State : Type*} (sys : TransferHistorySystem State)
    (S : Finset ℤ) (n : ℕ) (σ : State) (t : FrequencyTree S n) :
    (transferNodeList sys n σ (frequencyTreeMap Subtype.val n t)).map
      ReconstructedTransferNode.frequencies = singleFrequencySplitList S n t := by
  induction n generalizing σ with
  | zero => rfl
  | succ n ih =>
    simp only [transferNodeList, frequencyTreeMap, frequencyRoot_map, List.map_cons,
      List.map_append, ih, singleFrequencySplitList, ReconstructedTransferNode.frequencies]

theorem transferNodeArray_frequencies {State : Type*} (sys : TransferHistorySystem State)
    (S : Finset ℤ) (n : ℕ) (σ : State) (t : FrequencyTree S n) (j : Fin (2 ^ n - 1)) :
    (transferNodeArray sys n σ (frequencyTreeMap Subtype.val n t) j).frequencies =
      singleTreeNodeFrequencies S n t j.val := by
  have he := congrArg (fun L => L.getD j.val emptyNodeFrequencies)
    (transferNodeList_frequencies sys S n σ t)
  have hm := List.getD_map (transferNodeList sys n σ (frequencyTreeMap Subtype.val n t))
    ⟨σ, 0, 0, 0⟩ ReconstructedTransferNode.frequencies (n := j.val)
  exact hm.symm.trans he


theorem scheduledNodeValues_valid {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (S : Finset ℤ) (n : ℕ) (C : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree S n)
    (hv : ValidTransferHistory (scheduleAtomSystem role childBound pivotBound) n ⟨n, C⟩
      (frequencyTreeMap Subtype.val n t)) (j : Fin (2 ^ n - 1)) :
    let p := transferPivotArray (scheduleAtomSystem role childBound pivotBound) n ⟨n, C⟩
      (frequencyTreeMap Subtype.val n t)
    let f := singleTreeNodeFrequencies S n t j.val
    ValidTransferNode (scheduleAtomSystem role childBound pivotBound)
      ⟨scheduledNodeLevel n j + 1, scheduledNodeValues role n j C p⟩
      f.root f.left f.right (p j) := by
  dsimp only
  have hh := transferNodeArray_valid (scheduleAtomSystem role childBound pivotBound) n ⟨n, C⟩
    (frequencyTreeMap Subtype.val n t) hv j
  have hf := transferNodeArray_frequencies (scheduleAtomSystem role childBound pivotBound) S n ⟨n, C⟩ t j
  have hs := scheduledNodeValues_actual role childBound pivotBound n C
    (frequencyTreeMap Subtype.val n t) j
  rw [ReconstructedTransferNode.Valid, hs] at hh
  have hroot := congrArg NodeFrequencies.root hf
  have hleft := congrArg NodeFrequencies.left hf
  have hright := congrArg NodeFrequencies.right hf
  exact hroot ▸ hleft ▸ hright ▸ hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledNodeUnits.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def ScheduleNodeUnits {I : Type*} (role : I → CopyScheduleRole)
    (node : ReconstructedTransferNode (ScheduleAtomState role)) : Prop :=
  ∀ v : CopyScheduleAtoms role node.state.1, (node.state.2 v).Coprime node.root.natAbs

theorem scheduleAtomUnitsValid_nodeList {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (n : ℕ) (C : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n)
    (hu : scheduleAtomUnitsValid role childBound pivotBound (totalAtomUnitRanges role) n C t) :
    ∀ node ∈ transferNodeList (scheduleAtomSystem role childBound pivotBound) n ⟨n, C⟩ t,
      ScheduleNodeUnits role node := by
  induction n with
  | zero => simp [transferNodeList]
  | succ n ih =>
    intro node hn
    simp only [transferNodeList, List.mem_cons, List.mem_append] at hn
    rcases hn with rfl | hn | hn
    · exact (totalAtomUnitRanges_iff role (n + 1) C t.1).mp hu.1
    · exact ih _ _ hu.2.1 _ hn
    · exact ih _ _ hu.2.2 _ hn

theorem scheduledNodeValues_units {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (S : Finset ℤ) (n : ℕ) (C : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree S n)
    (hu : scheduleAtomUnitsValid role childBound pivotBound (totalAtomUnitRanges role) n C
      (frequencyTreeMap Subtype.val n t)) (j : Fin (2 ^ n - 1)) :
    let p := transferPivotArray (scheduleAtomSystem role childBound pivotBound) n ⟨n, C⟩
      (frequencyTreeMap Subtype.val n t)
    ∀ v, (scheduledNodeValues role n j C p v).Coprime
      (singleTreeNodeFrequencies S n t j.val).root.natAbs := by
  have hn : transferNodeArray (scheduleAtomSystem role childBound pivotBound) n ⟨n, C⟩
      (frequencyTreeMap Subtype.val n t) j ∈
      transferNodeList (scheduleAtomSystem role childBound pivotBound) n ⟨n, C⟩
        (frequencyTreeMap Subtype.val n t) := by
    unfold transferNodeArray
    rw [List.getD_eq_getElem _ _ (by rw [transferNodeList_length]; exact j.isLt)]
    exact List.getElem_mem _
  have h := scheduleAtomUnitsValid_nodeList role childBound pivotBound n C
    (frequencyTreeMap Subtype.val n t) hu _ hn
  have hs := scheduledNodeValues_actual role childBound pivotBound n C
    (frequencyTreeMap Subtype.val n t) j
  have hf := congrArg NodeFrequencies.root
    (transferNodeArray_frequencies (scheduleAtomSystem role childBound pivotBound) S n ⟨n, C⟩ t j)
  unfold ScheduleNodeUnits at h
  rw [hs] at h
  exact hf ▸ h


theorem fullAtomTransferWeight_valid_units {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (n : ℕ)
    (C : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n)
    (hw : fullAtomTransferWeight role childBound pivotBound ranges leaf n C t ≠ 0) :
    ValidTransferHistory (scheduleAtomSystem role childBound pivotBound) n ⟨n, C⟩ t ∧
      scheduleAtomUnitsValid role childBound pivotBound (totalAtomUnitRanges role) n C t := by
  unfold fullAtomTransferWeight at hw
  split_ifs at hw with hg
  · exact ⟨recursiveTransferWeight_nonzero_valid _ _ _ _ _ _ hw, hg.2.1⟩
  · exact False.elim (hw rfl)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentWords.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

abbrev SurvivingConstituent {I : Type*} (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ) :=
  {v : CopyScheduleVertex (Σ i, Fin (size i)) n // CopyScheduleSurvives (role ∘ Sigma.fst) n v}

noncomputable def scheduleConstituentWord {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) (v : CopyScheduleAtoms role n) :
    List (SurvivingConstituent role size n) :=
  List.ofFn (fun k : Fin (size (copyScheduleOrigin n v.val)) =>
    (survivingConstituentEquiv role size n).symm ⟨v, k⟩)

theorem scheduleConstituentWord_length {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) (v : CopyScheduleAtoms role n) :
    (scheduleConstituentWord role size n v).length = size (copyScheduleOrigin n v.val) := by
  exact List.length_ofFn

theorem scheduleConstituentWord_nodup {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) (v : CopyScheduleAtoms role n) :
    (scheduleConstituentWord role size n v).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro k l he
  have h := (survivingConstituentEquiv role size n).symm.injective he
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

theorem scheduleConstituentWord_disjoint {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) (v w : CopyScheduleAtoms role n) (hvw : v ≠ w) :
    List.Disjoint (scheduleConstituentWord role size n v) (scheduleConstituentWord role size n w) := by
  intro i hi hj
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp hi
  obtain ⟨l, hl⟩ := List.mem_ofFn.mp hj
  apply hvw
  exact congrArg Sigma.fst ((survivingConstituentEquiv role size n).symm.injective (hk.trans hl.symm))

theorem scheduleConstituentWord_prod {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) (v : CopyScheduleAtoms role n)
    (q : SurvivingConstituent role size n → ℕ) :
    ((scheduleConstituentWord role size n v).map q).prod =
      ∏ k : Fin (size (copyScheduleOrigin n v.val)), q ((survivingConstituentEquiv role size n).symm ⟨v, k⟩) := by
  rw [scheduleConstituentWord, List.map_ofFn, List.prod_ofFn]
  rfl


theorem scheduleConstituentWord_total_prod {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (q : SurvivingConstituent role size n → ℕ) :
    (∏ v : CopyScheduleAtoms role n, ((scheduleConstituentWord role size n v).map q).prod) = ∏ i, q i := by
  simp only [scheduleConstituentWord_prod]
  rw [← Fintype.prod_sigma (fun z => q ((survivingConstituentEquiv role size n).symm z))]
  exact (survivingConstituentEquiv role size n).symm.prod_comp q


theorem scheduleConstituentWord_pairwise {I : Type*}
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (q : SurvivingConstituent role size n → ℕ)
    (hq : Pairwise (fun i j => (q i).Coprime (q j))) :
    Pairwise (fun v w : CopyScheduleAtoms role n =>
      ((scheduleConstituentWord role size n v).map q).prod.Coprime
        ((scheduleConstituentWord role size n w).map q).prod) := by
  intro v w hvw
  rw [scheduleConstituentWord_prod, scheduleConstituentWord_prod]
  apply Nat.coprime_fintype_prod_left_iff.mpr
  intro k
  apply Nat.coprime_fintype_prod_right_iff.mpr
  intro l
  apply hq
  intro he
  apply hvw
  exact congrArg Sigma.fst ((survivingConstituentEquiv role size n).symm.injective he)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentCopyEntries.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem constituent_copy_entry {I : Type*} (role : I → CopyScheduleRole) (size : I → ℕ)
    (n : ℕ) (b : Bool) (v : CopyScheduleH role n)
    (k : Fin (size (copyScheduleOrigin n v.val))) :
    ((survivingConstituentEquiv role size (n + 1)).symm
      ⟨scheduledOutputVertex role n (.inl (b, v)), k⟩).val =
    Sum.inl (b, ((survivingConstituentEquiv role size n).symm
      ⟨⟨v.val, v.property.1⟩, k⟩).val) := rfl

theorem constituent_retained_entry {I : Type*} (role : I → CopyScheduleRole) (size : I → ℕ)
    (n : ℕ) (v : CopyScheduleY role n)
    (k : Fin (size (copyScheduleOrigin n v.val))) :
    ((survivingConstituentEquiv role size (n + 1)).symm
      ⟨scheduledOutputVertex role n (.inr v), k⟩).val =
    Sum.inr ((survivingConstituentEquiv role size n).symm
      ⟨⟨v.val, v.property.1⟩, k⟩).val := rfl


theorem constituent_copy_product {I : Type*} (role : I → CopyScheduleRole) (size : I → ℕ)
    (n : ℕ) (b : Bool) (v : CopyScheduleH role n)
    (q : CopyScheduleVertex (Σ i, Fin (size i)) (n + 1) → ℕ) :
    ((scheduleConstituentWord role size (n + 1) (scheduledOutputVertex role n (.inl (b, v)))).map
        (fun i => q i.val)).prod =
    ∏ k : Fin (size (copyScheduleOrigin n v.val)),
      q (.inl (b, ((survivingConstituentEquiv role size n).symm
        ⟨⟨v.val, v.property.1⟩, k⟩).val)) := by
  rw [scheduleConstituentWord_prod]
  rfl

theorem constituent_retained_product {I : Type*} (role : I → CopyScheduleRole) (size : I → ℕ)
    (n : ℕ) (v : CopyScheduleY role n)
    (q : CopyScheduleVertex (Σ i, Fin (size i)) (n + 1) → ℕ) :
    ((scheduleConstituentWord role size (n + 1) (scheduledOutputVertex role n (.inr v))).map
        (fun i => q i.val)).prod =
    ∏ k : Fin (size (copyScheduleOrigin n v.val)),
      q (.inr ((survivingConstituentEquiv role size n).symm
        ⟨⟨v.val, v.property.1⟩, k⟩).val) := by
  rw [scheduleConstituentWord_prod]
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentCopiedAssignment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem constituent_inverse_atom {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) (v : CopyScheduleAtoms role n)
    (k : Fin (size (copyScheduleOrigin n v.val))) :
    copyScheduleMap Sigma.fst n
      ((survivingConstituentEquiv role size n).symm ⟨v, k⟩).val = v.val := by
  rw [← copyConstituentEquiv_atom]
  exact congrArg Sigma.fst ((copyConstituentEquiv size n).apply_symm_apply ⟨v.val, k⟩)

noncomputable def constituentH {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) (v : CopyScheduleH role n)
    (k : Fin (size (copyScheduleOrigin n v.val))) : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n :=
  let j := (survivingConstituentEquiv role size n).symm ⟨⟨v.val, v.property.1⟩, k⟩
  ⟨j.val, j.property, by
    have he := constituent_inverse_atom role size n ⟨v.val, v.property.1⟩ k
    have hr := copyScheduleRole_map Sigma.fst role n j.val
    rw [he] at hr
    exact hr ▸ v.property.2⟩

noncomputable def constituentY {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) (v : CopyScheduleY role n)
    (k : Fin (size (copyScheduleOrigin n v.val))) : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n :=
  let j := (survivingConstituentEquiv role size n).symm ⟨⟨v.val, v.property.1⟩, k⟩
  ⟨j.val, j.property, by
    have he := constituent_inverse_atom role size n ⟨v.val, v.property.1⟩ k
    have hr := copyScheduleRole_map Sigma.fst role n j.val
    rw [he] at hr
    exact hr ▸ v.property.2⟩

theorem constituentH_output {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) (b : Bool) (v : CopyScheduleH role n)
    (k : Fin (size (copyScheduleOrigin n v.val))) :
    (survivingConstituentEquiv role size (n + 1)).symm
        ⟨scheduledOutputVertex role n (.inl (b, v)), k⟩ =
      scheduledOutputVertex (fun i : Σ a, Fin (size a) => role i.1) n (.inl (b, constituentH role size n v k)) := by
  apply Subtype.ext
  rfl

theorem constituentY_output {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) (v : CopyScheduleY role n)
    (k : Fin (size (copyScheduleOrigin n v.val))) :
    (survivingConstituentEquiv role size (n + 1)).symm
        ⟨scheduledOutputVertex role n (.inr v), k⟩ =
      scheduledOutputVertex (fun i : Σ a, Fin (size a) => role i.1) n (.inr (constituentY role size n v k)) := by
  apply Subtype.ext
  rfl

theorem constituent_copied_assignment_word {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → ℕ)
    (l r : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → ℕ) (b : Bool) (v : CopyScheduleH role n) :
    ((scheduleConstituentWord role size (n + 1)
        (scheduledOutputVertex role n (.inl (b, v)))).map
      (scheduledCopiedAssignment (fun i : Σ a, Fin (size a) => role i.1) n u l r)).prod =
      ∏ k : Fin (size (copyScheduleOrigin n v.val)),
        (if b then l else r) (constituentH role size n v k) := by
  rw [scheduleConstituentWord_prod]
  apply Finset.prod_congr rfl
  intro k _
  change Fin (size (copyScheduleOrigin n v.val)) at k
  rw [constituentH_output role size n b v k]
  cases b
  · exact scheduledCopiedAssignment_right _ _ _ _ _ _
  · exact scheduledCopiedAssignment_left _ _ _ _ _ _

theorem constituent_retained_assignment_word {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → ℕ)
    (l r : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → ℕ) (v : CopyScheduleY role n) :
    ((scheduleConstituentWord role size (n + 1)
        (scheduledOutputVertex role n (.inr v))).map
      (scheduledCopiedAssignment (fun i : Σ a, Fin (size a) => role i.1) n u l r)).prod =
      ∏ k : Fin (size (copyScheduleOrigin n v.val)), u (constituentY role size n v k) := by
  rw [scheduleConstituentWord_prod]
  apply Finset.prod_congr rfl
  intro k _
  change Fin (size (copyScheduleOrigin n v.val)) at k
  rw [constituentY_output role size n v k]
  exact scheduledCopiedAssignment_outside _ _ _ _ _ _


theorem constituent_copied_assignment {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → ℕ)
    (l r : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → ℕ) :
    (fun v => ((scheduleConstituentWord role size (n + 1) v).map
        (scheduledCopiedAssignment (fun i : Σ a, Fin (size a) => role i.1) n u l r)).prod) =
      scheduledCopiedAssignment role n
        (fun y => ∏ k, u (constituentY role size n y k))
        (fun h => ∏ k, l (constituentH role size n h k))
        (fun h => ∏ k, r (constituentH role size n h k)) := by
  funext v
  obtain ⟨j, rfl⟩ := (copyScheduleSurvivorEquiv role n).symm.surjective v
  rcases j with ⟨b, h⟩ | y
  · cases b
    · exact (constituent_copied_assignment_word role size n u l r false h).trans
        (scheduledCopiedAssignment_right role n
          (fun y => ∏ k, u (constituentY role size n y k))
          (fun h => ∏ k, l (constituentH role size n h k))
          (fun h => ∏ k, r (constituentH role size n h k)) h).symm
    · exact (constituent_copied_assignment_word role size n u l r true h).trans
        (scheduledCopiedAssignment_left role n
          (fun y => ∏ k, u (constituentY role size n y k))
          (fun h => ∏ k, l (constituentH role size n h k))
          (fun h => ∏ k, r (constituentH role size n h k)) h).symm
  · exact (constituent_retained_assignment_word role size n u l r y).trans
      (scheduledCopiedAssignment_outside role n
        (fun y => ∏ k, u (constituentY role size n y k))
        (fun h => ∏ k, l (constituentH role size n h k))
        (fun h => ∏ k, r (constituentH role size n h k)) y).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentPivotEnumeration.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


noncomputable def pivotConstituentEquiv {I : Type*}
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ) (p : I)
    (hp : role p = .pivot n) (hu : ∀ i, role i = .pivot n → i = p) :
    Fin (size p) ≃ CurrentPivotConstituent (fun i : Σ a, Fin (size a) => role i.1) n :=
  Equiv.ofBijective (fun k => ⟨⟨p, k⟩, hp⟩) (by
    constructor
    · intro i j he
      have he' : (⟨p, i⟩ : Σ a, Fin (size a)) = ⟨p, j⟩ := congrArg Subtype.val he
      exact eq_of_heq (Sigma.mk.inj_iff.mp he').2
    · rintro ⟨⟨i, k⟩, hi⟩
      have he : i = p := hu i hi
      subst i
      exact ⟨k, rfl⟩)


def constituentPivot {I : Type*} (size : I → ℕ) (pivot : ℕ → I)
    (hsize : ∀ n, 0 < size (pivot n)) (n : ℕ) : Σ i, Fin (size i) :=
  ⟨pivot n, ⟨0, hsize n⟩⟩

theorem constituentPivot_role {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (pivot : ℕ → I) (hsize : ∀ n, 0 < size (pivot n))
    (hpivot : ∀ n, role (pivot n) = .pivot n) (n : ℕ) :
    (role ∘ Sigma.fst) (constituentPivot size pivot hsize n) = .pivot n := hpivot n

theorem currentPivotConstituent_card {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ) (p : I)
    (hp : role p = .pivot n) (hu : ∀ i, role i = .pivot n → i = p) :
    Nat.card (CurrentPivotConstituent (fun i : Σ a, Fin (size a) => role i.1) n) = size p := by
  rw [← Nat.card_congr (pivotConstituentEquiv role size n p hp hu)]
  exact Nat.card_fin _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentPartitionAssignment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem copyConstituentEquiv_positive_inverse {I : Type*} (size : I → ℕ)
    (n : ℕ) (p : I) (k : Fin (size (copyScheduleOrigin n (copySchedulePositive n p)))) :
    (copyConstituentEquiv size n).symm ⟨copySchedulePositive n p, k⟩ =
      copySchedulePositive n ⟨p, ⟨k.val, by
        simpa only [copyScheduleOrigin_positive] using k.isLt⟩⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun j => Sum.inl (true, j)) (ih k)

theorem constituent_pivot_entry {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) (p : I) (hp : role p = .pivot n)
    (hu : ∀ i, role i = .pivot n → i = p)
    (k : Fin (size (copyScheduleOrigin n (copySchedulePositive n p)))) :
    (survivingConstituentEquiv role size n).symm
        ⟨scheduledPartitionEquiv role n (.inl ⟨p, hp⟩), k⟩ =
      enumeratedPartitionEquiv (fun i : Σ a, Fin (size a) => role i.1) n (size p)
        (pivotConstituentEquiv role size n p hp hu)
        (.inl ⟨k.val, by simpa only [copyScheduleOrigin_positive] using k.isLt⟩) := by
  apply Subtype.ext
  exact copyConstituentEquiv_positive_inverse size n p k


theorem constituent_partition_assignment {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) (p : I) (hp : role p = .pivot n)
    (hu : ∀ i, role i = .pivot n → i = p)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → ℕ)
    (x : Fin (size p) → ℕ)
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → ℕ) :
    (fun v => ((scheduleConstituentWord role size n v).map
        (scheduledPartitionAssignment (fun i : Σ a, Fin (size a) => role i.1)
          n (size p) (pivotConstituentEquiv role size n p hp hu) u x l)).prod) =
      scheduledInsertedAtoms role n (∏ k, x k)
        (fun h => ∏ k, l (constituentH role size n h k))
        (fun y => ∏ k, u (constituentY role size n y k)) := by
  funext v
  obtain ⟨j, rfl⟩ := (scheduledPartitionEquiv role n).surjective v
  rcases j with q | h | y
  · obtain ⟨a, ha⟩ := q
    have he : a = p := hu a ha
    subst a
    rw [scheduledInsertedAtoms_pivot, scheduleConstituentWord_prod]
    apply Fintype.prod_equiv (finCongr (congrArg size (copyScheduleOrigin_positive n p)))
    intro k
    rw [constituent_pivot_entry role size n p hp hu k]
    exact scheduledPartitionAssignment_apply _ _ _ _ _ _ _ (.inl _)
  · rw [scheduleConstituentWord_prod]
    change _ = scheduledInsertedAtoms role n (∏ k, x k)
      (fun h => ∏ k, l (constituentH role size n h k))
      (fun y => ∏ k, u (constituentY role size n y k)) ⟨h.val, h.property.1⟩
    rw [scheduledInsertedAtoms_H]
    apply Finset.prod_congr rfl
    intro k _
    exact scheduledPartitionAssignment_apply _ _ _ _ _ _ _ (.inr (.inl (constituentH role size n h k)))
  · rw [scheduleConstituentWord_prod]
    change _ = scheduledInsertedAtoms role n (∏ k, x k)
      (fun h => ∏ k, l (constituentH role size n h k))
      (fun y => ∏ k, u (constituentY role size n y k)) ⟨y.val, y.property.1⟩
    rw [scheduledInsertedAtoms_Y]
    apply Finset.prod_congr rfl
    intro k _
    exact scheduledPartitionAssignment_apply _ _ _ _ _ _ _ (.inr (.inr (constituentY role size n y k)))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentPriorAssembly.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem scheduledPartitionAssignment_map {I A B : Type*}
    (role : I → CopyScheduleRole) (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n)
    (f : A → B) (u : CopyScheduleY role n → A) (x : Fin r → A) (l : CopyScheduleH role n → A) :
    (fun i => f (scheduledPartitionAssignment role n r e u x l i)) =
      scheduledPartitionAssignment role n r e (f ∘ u) (f ∘ x) (f ∘ l) := by
  funext i
  obtain ⟨j, rfl⟩ := (enumeratedPartitionEquiv role n r e).surjective i
  simp only [scheduledPartitionAssignment_apply]
  rcases j with k | h | y <;> rfl


set_option maxHeartbeats 700000 in
theorem constituent_weighted_prior_fubini {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ) (p : I)
    (hp : role p = .pivot n) (hu : ∀ i, role i = .pivot n → i = p)
    (P : Finset ℕ) (μ : SurvivingConstituent role size n → P → ℝ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (phase : (SurvivingConstituent role size n → P) → D → ℂ) :
    (∑ q : SurvivingConstituent role size n → P, ((∏ i, μ i (q i) : ℝ) : ℂ) *
      ∑ d, fullAtomTransferWeight role childBound pivotBound ranges leaf n
        (fun v => ((scheduleConstituentWord role size n v).map (fun i => (q i : ℕ))).prod)
        (hist d) * phase q d) =
    let e := pivotConstituentEquiv role size n p hp hu
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    ∑ u : CopyScheduleY ρ n → P,
      ((∏ y, μ (enumeratedPartitionEquiv ρ n (size p) e (.inr (.inr y))) (u y) : ℝ) : ℂ) *
      ∑ x : Fin (size p) → P,
        ((∏ k, μ (enumeratedPartitionEquiv ρ n (size p) e (.inl k)) (x k) : ℝ) : ℂ) *
        ∑ l : CopyScheduleH ρ n → P,
          ((∏ h, μ (enumeratedPartitionEquiv ρ n (size p) e (.inr (.inl h))) (l h) : ℝ) : ℂ) *
          ∑ d, fullAtomTransferWeight role childBound pivotBound ranges leaf n
            (scheduledInsertedAtoms role n (∏ k, (x k : ℕ))
              (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
              (fun y => ∏ k, (u (constituentY role size n y k) : ℕ)))
            (hist d) * phase (scheduledPartitionAssignment ρ n (size p) e u x l) d := by
  dsimp only
  have hF := scheduled_prior_fubini (fun i : Σ a, Fin (size a) => role i.1)
    n (size p) (pivotConstituentEquiv role size n p hp hu) μ
    (fun q => ∑ d, fullAtomTransferWeight role childBound pivotBound ranges leaf n
      (fun v => ((scheduleConstituentWord role size n v).map (fun i => (q i : ℕ))).prod)
      (hist d) * phase q d)
  refine hF.trans ?_
  let e := pivotConstituentEquiv role size n p hp hu
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  apply Finset.sum_congr rfl
  intro u _
  refine congrArg (fun t : ℂ =>
    ((∏ y, μ (enumeratedPartitionEquiv ρ n (size p) e (.inr (.inr y))) (u y) : ℝ) : ℂ) * t) ?_
  apply Finset.sum_congr rfl
  intro x _
  refine congrArg (fun t : ℂ =>
    ((∏ k, μ (enumeratedPartitionEquiv ρ n (size p) e (.inl k)) (x k) : ℝ) : ℂ) * t) ?_
  apply Finset.sum_congr rfl
  intro l _
  refine congrArg (fun t : ℂ =>
    ((∏ h, μ (enumeratedPartitionEquiv ρ n (size p) e (.inr (.inl h))) (l h) : ℝ) : ℂ) * t) ?_
  have hmap := scheduledPartitionAssignment_map ρ n (size p) e (fun q : P => (q : ℕ)) u x l
  have hg := constituent_partition_assignment role size n p hp hu
    (fun y => (u y : ℕ)) (fun k => (x k : ℕ)) (fun h => (l h : ℕ))
  have hq : (fun v => ((scheduleConstituentWord role size n v).map
      (fun i => ((scheduledPartitionAssignment ρ n (size p) e u x l i : P) : ℕ))).prod) =
      scheduledInsertedAtoms role n (∏ k, (x k : ℕ))
        (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
        (fun y => ∏ k, (u (constituentY role size n y k) : ℕ)) :=
    (congrArg (fun g : SurvivingConstituent role size n → ℕ =>
      fun v => ((scheduleConstituentWord role size n v).map g).prod) hmap).trans hg
  have hl : (∑ d, fullAtomTransferWeight role childBound pivotBound ranges leaf n
        (fun v => ((scheduleConstituentWord role size n v).map
          (fun i => ((scheduledPartitionAssignment ρ n (size p) e u x l i : P) : ℕ))).prod)
        (hist d) * phase (scheduledPartitionAssignment ρ n (size p) e u x l) d) =
      (∑ d, fullAtomTransferWeight role childBound pivotBound ranges leaf n
        (scheduledInsertedAtoms role n (∏ k, (x k : ℕ))
          (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
          (fun y => ∏ k, (u (constituentY role size n y k) : ℕ)))
        (hist d) * phase (scheduledPartitionAssignment ρ n (size p) e u x l) d) := by
    apply Finset.sum_congr rfl
    intro d _
    exact congrArg (fun F : CopyScheduleAtoms role n → ℕ =>
      fullAtomTransferWeight role childBound pivotBound ranges leaf n F (hist d) *
        phase (scheduledPartitionAssignment ρ n (size p) e u x l) d) hq
  exact hl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ExternalSquareFibers.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def externalSquareFiberEquiv (p : ℕ) [Fact p.Prime]
    (z : ZMod p × (ZMod p)ˣ) :
    {w : ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ //
      externalResidueReduction (dvd_pow_self p (by decide : 2 ≠ 0)) w = z} ≃
      SquareLiftPairs p z.1 (z.2 : ZMod p) where
  toFun w :=
    (⟨w.1.1, congrArg Prod.fst w.2⟩,
      ⟨w.1.2, congrArg (fun t : ZMod p × (ZMod p)ˣ => (t.2 : ZMod p)) w.2⟩)
  invFun v := by
    have hred : squareReduction p (v.2 : ZMod (p ^ 2)) ≠ 0 := by
      rw [v.2.property]
      exact Units.ne_zero z.2
    let hu := (isUnit_square_iff (v.2 : ZMod (p ^ 2))).mpr hred
    refine ⟨(v.1, hu.unit), ?_⟩
    apply Prod.ext
    · exact v.1.property
    · apply Units.ext
      change squareReduction p (hu.unit : ZMod (p ^ 2)) = (z.2 : ZMod p)
      rw [IsUnit.unit_spec]
      exact v.2.property
  left_inv w := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Units.ext
      exact IsUnit.unit_spec _
  right_inv v := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp only
      exact IsUnit.unit_spec _

noncomputable def externalSquareDecompose (p : ℕ) [Fact p.Prime] :
    (ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ) ≃
      Σ z : ZMod p × (ZMod p)ˣ, SquareLiftPairs p z.1 (z.2 : ZMod p) :=
  (Equiv.sigmaFiberEquiv (externalResidueReduction (dvd_pow_self p (by decide : 2 ≠ 0)))).symm.trans
    (Equiv.sigmaCongrRight (externalSquareFiberEquiv p))


theorem externalSquare_average (p : ℕ) [Fact p.Prime]
    (F : ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ → ℂ) :
    (Fintype.card (ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ) : ℂ)⁻¹ * (∑ z, F z) =
      (Fintype.card (ZMod p × (ZMod p)ˣ) : ℂ)⁻¹ *
        ∑ z : ZMod p × (ZMod p)ˣ, ((p : ℂ) ^ 2)⁻¹ *
          ∑ v : SquareLiftPairs p z.1 (z.2 : ZMod p),
            F ((externalSquareDecompose p).symm ⟨z, v⟩) := by
  let e := externalSquareDecompose p
  have hc : Fintype.card (ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ) =
      Fintype.card (ZMod p × (ZMod p)ˣ) * p ^ 2 := by
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp only [squareLiftPairs_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hs := e.symm.sum_comp F
  rw [Fintype.sum_sigma] at hs
  rw [← hs, hc, Nat.cast_mul, Nat.cast_pow, mul_inv_rev, ← Finset.mul_sum]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ExternalSquareCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem externalSquareFiberEquiv_symm_values (p : ℕ) [Fact p.Prime]
    (z : ZMod p × (ZMod p)ˣ) (v : SquareLiftPairs p z.1 (z.2 : ZMod p)) :
    (((externalSquareFiberEquiv p z).symm v).val.1,
      (((externalSquareFiberEquiv p z).symm v).val.2 : ZMod (p ^ 2))) =
      (v.1.val, v.2.val) := by
  exact congrArg (fun w : SquareLiftPairs p z.1 (z.2 : ZMod p) => (w.1.val, w.2.val))
    ((externalSquareFiberEquiv p z).apply_symm_apply v)

theorem externalSquareDecompose_symm_values (p : ℕ) [Fact p.Prime]
    (z : ZMod p × (ZMod p)ˣ) (v : SquareLiftPairs p z.1 (z.2 : ZMod p)) :
    (((externalSquareDecompose p).symm ⟨z, v⟩).1,
      (((externalSquareDecompose p).symm ⟨z, v⟩).2 : ZMod (p ^ 2))) =
      (v.1.val, v.2.val) :=
  externalSquareFiberEquiv_symm_values p z v

theorem externalSquare_raw_average (p : ℕ) [Fact p.Prime]
    (F : ZMod (p ^ 2) → ZMod (p ^ 2) → ℂ) :
    (Fintype.card (ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ) : ℂ)⁻¹ *
        (∑ z : ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ, F z.1 z.2) =
      (Fintype.card (ZMod p × (ZMod p)ˣ) : ℂ)⁻¹ *
        ∑ z : ZMod p × (ZMod p)ˣ, ((p : ℂ) ^ 2)⁻¹ *
          ∑ v : SquareLiftPairs p z.1 (z.2 : ZMod p), F v.1.val v.2.val := by
  have h := externalSquare_average p
    (fun z : ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ => F z.1 z.2)
  have he (z : ZMod p × (ZMod p)ˣ) (v : SquareLiftPairs p z.1 (z.2 : ZMod p)) :
      F ((externalSquareDecompose p).symm ⟨z, v⟩).1
          ((externalSquareDecompose p).symm ⟨z, v⟩).2 = F v.1.val v.2.val :=
    congrArg (fun a : ZMod (p ^ 2) × ZMod (p ^ 2) => F a.1 a.2)
      (externalSquareDecompose_symm_values p z v)
  simpa only [he] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ArrangementUniformLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def arrangementProductMap {L G : Type*} [Fintype L] [CommGroup G]
    {m : ℕ} (e : Equiv.Perm (L × Fin m)) :
    (L × Fin m → G) →* ((L → G) × (L → G)) where
  toFun x := (bulkBlockProduct x, bulkBlockProduct (x ∘ e.symm))
  map_one' := by ext <;> simp [bulkBlockProduct]
  map_mul' x y := by
    ext <;> simp [bulkBlockProduct, Function.comp_apply, Finset.prod_mul_distrib]

theorem mem_arrangementProductMap_range {L G : Type*} [Fintype L] [CommGroup G]
    {m : ℕ} (hm : 0 < m) (e : Equiv.Perm (L × Fin m)) (ab : (L → G) × (L → G)) :
    ab ∈ (arrangementProductMap (G := G) e).range ↔
      partitionProduct (arrangementLeft e) ab.1 = partitionProduct (arrangementRight e) ab.2 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact arrangement_partition_products e x
  · intro h
    obtain ⟨x, hx, hy⟩ := arrangement_leaf_products_surjective hm e ab.1 ab.2 h
    exact ⟨x, Prod.ext hx hy⟩

noncomputable def arrangementRangeEquiv {L G : Type*} [Fintype L] [CommGroup G]
    {m : ℕ} (hm : 0 < m) (e : Equiv.Perm (L × Fin m)) :
    (arrangementProductMap (G := G) e).range ≃
      {ab : (L → G) × (L → G) //
        partitionProduct (arrangementLeft e) ab.1 = partitionProduct (arrangementRight e) ab.2} where
  toFun x := ⟨x.val, (mem_arrangementProductMap_range hm e x.val).mp x.property⟩
  invFun x := ⟨x.val, (mem_arrangementProductMap_range hm e x.val).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem arrangementProductMap_range_card {L G : Type*} [Fintype L] [CommGroup G]
    [Fintype G] {m : ℕ} (hm : 0 < m) (e : Equiv.Perm (L × Fin m)) :
    Fintype.card (arrangementProductMap (G := G) e).range =
      Fintype.card (L → G) * Fintype.card G ^
        (Fintype.card L - Fintype.card (arrangementGraph m e).ConnectedComponent) := by
  choose pivot hpivot using arrangementRight_surjective hm e
  rw [Fintype.card_congr (arrangementRangeEquiv (G := G) hm e)]
  exact (Fintype.card_subtype _).trans (card_pairedPartitions
    (arrangementLeft e) (arrangementRight e) (fun c => ⟨pivot c, hpivot c⟩))

theorem pairedPartitionCorrelation_fintype {L C G : Type*} [Finite L] [Finite C] [Finite G]
    [CommGroup G] (fL : Fintype L) (fC : Fintype C) (fG : Fintype G)
    (dL : DecidableEq L) (dC : DecidableEq C) (dG : DecidableEq G)
    (a b : L → C) (F H : (L → G) → ℂ) :
    @pairedPartitionCorrelation L C G fL fC dL dC _ fG dG a b F H =
      @pairedPartitionCorrelation L C G (Fintype.ofFinite L) (Fintype.ofFinite C)
        (Classical.decEq L) (Classical.decEq C) _ (Fintype.ofFinite G) (Classical.decEq G) a b F H := by
  cases Subsingleton.elim fL (Fintype.ofFinite L)
  cases Subsingleton.elim fC (Fintype.ofFinite C)
  cases Subsingleton.elim fG (Fintype.ofFinite G)
  cases Subsingleton.elim dL (Classical.decEq L)
  cases Subsingleton.elim dC (Classical.decEq C)
  cases Subsingleton.elim dG (Classical.decEq G)
  rfl

noncomputable def bulkPairCorrelation {L G : Type*} [Fintype L] [Fintype G] [CommGroup G]
    {m : ℕ} (e : Equiv.Perm (L × Fin m)) (F H : (L → G) → ℂ) : ℂ :=
  (Fintype.card (L × Fin m → G) : ℂ)⁻¹ *
    ∑ x : L × Fin m → G, F (bulkBlockProduct x) * conj (H (bulkBlockProduct (x ∘ e.symm)))

theorem arrangement_uniform_correlation {L G : Type*} [Fintype L] [CommGroup G]
    [Fintype G] {m : ℕ} (hm : 0 < m) (e : Equiv.Perm (L × Fin m))
    (F H : (L → G) → ℂ) :
    (Fintype.card (L × Fin m → G) : ℂ)⁻¹ *
      (∑ x : L × Fin m → G, F (bulkBlockProduct x) * conj (H (bulkBlockProduct (x ∘ e.symm)))) =
      pairedPartitionCorrelation (arrangementLeft e) (arrangementRight e) F H := by
  have hu := uniform_hom_average (arrangementProductMap (G := G) e).rangeRestrict
    (arrangementProductMap (G := G) e).rangeRestrict_surjective
    (fun y => F y.val.1 * conj (H y.val.2))
  change _ = (Fintype.card (arrangementProductMap (G := G) e).range : ℂ)⁻¹ * _ at hu
  rw [arrangementProductMap_range_card hm e] at hu
  apply hu.trans
  unfold pairedPartitionCorrelation
  push_cast
  congr 1
  rw [← (arrangementRangeEquiv (G := G) hm e).symm.sum_comp
    (fun y => F y.val.1 * conj (H y.val.2))]
  change (∑ y : {ab : (L → G) × (L → G) //
    partitionProduct (arrangementLeft e) ab.1 = partitionProduct (arrangementRight e) ab.2},
    F y.val.1 * conj (H y.val.2)) = _
  rw [← Finset.sum_subtype (Finset.univ.filter (fun ab : (L → G) × (L → G) =>
    partitionProduct (arrangementLeft e) ab.1 = partitionProduct (arrangementRight e) ab.2))
    (by simp) (fun ab => F ab.1 * conj (H ab.2))]
  rw [Finset.sum_filter, Fintype.sum_prod_type]

theorem arrangement_uniform_norm_sq_le {L G : Type*} [Fintype L] [CommGroup G]
    [Fintype G] {m : ℕ} (hm : 0 < m) (e : Equiv.Perm (L × Fin m))
    (F H : (L → G) → ℂ) (B : ℝ)
    (h : ‖pairedPartitionCorrelation (arrangementLeft e) (arrangementRight e) F H‖ ^ 2 ≤ B) :
    ‖bulkPairCorrelation e F H‖ ^ 2 ≤ B := by
  unfold bulkPairCorrelation
  rw [arrangement_uniform_correlation hm e F H]
  exact h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HarmonicPriorCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem harmonic_prior_product_cost (n : ℕ) (S : TreeLeafIndex n → Finset ℕ)
    (J : TreeLeafIndex n → ℕ) (a C L : ℝ) (ha : 0 < a)
    (hmass : ∀ i, a ≤ ∑ p ∈ S i, (p : ℝ)⁻¹)
    (hJ : ∀ i, (J i : ℝ) ≤ Real.exp (C * L)) :
    (∏ i, (∑ p ∈ S i, (p : ℝ)⁻¹)⁻¹ * (3 * J i)) ≤
      Real.exp ((2 ^ n : ℕ) * (Real.log (3 / a) + C * L)) := by
  have he : (3 / a) * Real.exp (C * L) = Real.exp (Real.log (3 / a) + C * L) := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
  calc
    _ ≤ ∏ _i : TreeLeafIndex n, ((3 / a) * Real.exp (C * L)) := by
      apply Finset.prod_le_prod₀ (fun i _ => by positivity)
      intro i _
      have hi : (∑ p ∈ S i, (p : ℝ)⁻¹)⁻¹ ≤ a⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le ha (hmass i)
      calc
        _ ≤ a⁻¹ * (3 * Real.exp (C * L)) :=
          mul_le_mul hi (mul_le_mul_of_nonneg_left (hJ i) (by norm_num))
            (by positivity) (by positivity)
        _ = _ := by ring
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, card_treeLeafIndex, he, ← Real.exp_nat_mul]


theorem harmonic_prior_product_cost_linear (n : ℕ) (S : TreeLeafIndex n → Finset ℕ)
    (J : TreeLeafIndex n → ℕ) (a C L : ℝ) (ha : 0 < a) (hL : 1 ≤ L)
    (hmass : ∀ i, a ≤ ∑ p ∈ S i, (p : ℝ)⁻¹)
    (hJ : ∀ i, (J i : ℝ) ≤ Real.exp (C * L)) :
    (∏ i, (∑ p ∈ S i, (p : ℝ)⁻¹)⁻¹ * (3 * J i)) ≤
      Real.exp ((C + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L) := by
  apply (harmonic_prior_product_cost n S J a C L ha hmass hJ).trans
  apply Real.exp_le_exp.mpr
  have hlog : Real.log (3 / a) ≤ max (Real.log (3 / a)) 0 * L := by
    have hh := mul_le_mul_of_nonneg_left hL (le_max_right (Real.log (3 / a)) 0)
    linarith [le_max_left (Real.log (3 / a)) 0]
  have hh := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ (2 ^ n : ℕ) by positivity)
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentAtomSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem scheduleConstituentWord_coprime_left {I : Type*}
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (q : SurvivingConstituent role size n → ℕ) (M : ℕ)
    (hM : ∀ i, M.Coprime (q i)) (v : CopyScheduleAtoms role n) :
    M.Coprime ((scheduleConstituentWord role size n v).map q).prod := by
  rw [scheduleConstituentWord_prod]
  exact Nat.coprime_fintype_prod_right_iff.mpr fun _ => hM _

theorem scheduleConstituentWord_coprime_right {I : Type*}
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (q : SurvivingConstituent role size n → ℕ) (M : ℕ)
    (hM : ∀ i, (q i).Coprime M) (v : CopyScheduleAtoms role n) :
    ((scheduleConstituentWord role size n v).map q).prod.Coprime M := by
  exact (scheduleConstituentWord_coprime_left role size n q M (fun i => (hM i).symm) v).symm


theorem constituent_fullAtomRootGuard {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j)) (n : ℕ)
    (q : SurvivingConstituent role size (n + 1) → ℕ) (M : ℕ) (s : ℤ)
    (hq : Pairwise (fun i j => (q i).Coprime (q j)))
    (hM : ∀ i, M.Coprime (q i)) (hs : ∀ i, (q i).Coprime s.natAbs)
    (hrange : ∀ r ∈ ranges (n + 1), r.Holds
      (fun v => ((scheduleConstituentWord role size (n + 1) v).map q).prod)) :
    fullAtomRootGuard role ranges n
      (fun v => ((scheduleConstituentWord role size (n + 1) v).map q).prod) M s := by
  exact ⟨scheduleConstituentWord_pairwise role size (n + 1) q hq,
    scheduleConstituentWord_coprime_left role size (n + 1) q M hM,
    scheduleConstituentWord_coprime_right role size (n + 1) q s.natAbs hs, hrange⟩

end Ostmann

end OAI

end
