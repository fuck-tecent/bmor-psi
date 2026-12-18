import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentAtomSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootCellPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCoordinatePrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CopiedAmplitudeFubini
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRecursiveSupport
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkSymmetrization
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmallKernelScales
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPolynomialRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkIntegrands

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingGiantAncestorValues.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def movingNodeGiant {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (node : ReconstructedTransferNode (MovingSlotState σ)) : ℕ :=
  node.pivot (movingSlotSystem value childBound pivotBound) / node.state.compensation value

noncomputable def movingGiantArray {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (n : ℕ) (x : MovingSlotState σ)
    (t : FrequencyTree ℤ n) (j : Fin (2 ^ n - 1)) : ℤ :=
  movingNodeGiant value childBound pivotBound
    (transferNodeArray (movingSlotSystem value childBound pivotBound) n x t j)


theorem movingNodeAtPath_giants {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (n : ℕ) (T : MovingSlotData σ n)
    (t : FrequencyTree ℤ n) (XL XR : ℕ) (path : List Bool) (hp : path.length < n)
    (d : ℕ) (p : ℕ → ℤ)
    (hanc : ∀ k < path.length, p (d + k) =
      (movingNodeGiant value childBound pivotBound
        (transferNodeAtPath (movingSlotSystem value childBound pivotBound) n
          ⟨n, T, XL, XR⟩ t (path.take k)) : ℤ)) :
    let z := (transferNodeAtPath (movingSlotSystem value childBound pivotBound) n
      ⟨n, T, XL, XR⟩ t path).state
    ((z.leftGiant : ℤ), (z.rightGiant : ℤ)) =
      evolveGiantValues p d (XL, XR) path := by
  induction n generalizing XL XR path d with
  | zero => simp at hp
  | succ n ih =>
    cases T with
    | node s CL CR u left right =>
      cases path with
      | nil => rfl
      | cons b path =>
        have hp' : path.length < n := by simpa using hp
        let sys := movingSlotSystem value childBound pivotBound
        let x : MovingSlotState σ := ⟨n + 1, .node s CL CR u left right, XL, XR⟩
        let Q := historyPivot sys x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
        let g := Q / MovingSlotReversal.naturalProduct value u
        have hg : p d = (g : ℤ) := by
          simpa only [Nat.add_zero, List.take_zero, transferNodeAtPath,
            movingNodeGiant, ReconstructedTransferNode.pivot,
            MovingSlotState.compensation] using hanc 0 (by simp)
        cases b
        · change (((transferNodeAtPath sys n ⟨n, left, g, XL⟩ t.2.1 path).state.leftGiant : ℤ),
              ((transferNodeAtPath sys n ⟨n, left, g, XL⟩ t.2.1 path).state.rightGiant : ℤ)) = _
          rw [evolveGiantValues, hg]
          apply ih left t.2.1 g XL path hp' (d + 1)
          intro k hk
          have h := hanc (k + 1) (by simpa using Nat.add_lt_add_right hk 1)
          simpa only [Nat.add_assoc, Nat.add_comm 1 k, List.take_succ_cons,
            transferNodeAtPath, Bool.false_eq_true, ite_false, movingSlotSystem,
            MovingSlotState.child, sys, x, g, Q, ite_true] using h
        · change (((transferNodeAtPath sys n ⟨n, right, g, XR⟩ t.2.2 path).state.leftGiant : ℤ),
              ((transferNodeAtPath sys n ⟨n, right, g, XR⟩ t.2.2 path).state.rightGiant : ℤ)) = _
          rw [evolveGiantValues, hg]
          apply ih right t.2.2 g XR path hp' (d + 1)
          intro k hk
          have h := hanc (k + 1) (by simpa using Nat.add_lt_add_right hk 1)
          simpa only [Nat.add_assoc, Nat.add_comm 1 k, List.take_succ_cons,
            transferNodeAtPath, ite_true, movingSlotSystem, MovingSlotState.child,
            sys, x, g, Q, Bool.false_eq_true, ite_false] using h


theorem movingGiantArray_sources {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (n : ℕ) (T : MovingSlotData σ n)
    (t : FrequencyTree ℤ n) (XL XR : ℕ) (j : Fin (2 ^ n - 1)) :
    let p := movingGiantArray value childBound pivotBound n ⟨n, T, XL, XR⟩ t
    let z := (transferNodeArray (movingSlotSystem value childBound pivotBound) n
      ⟨n, T, XL, XR⟩ t j).state
    ((z.leftGiant : ℤ), (z.rightGiant : ℤ)) =
      ((historyGiantSources XL XR (preorderNodePath n j)).1.nodeValue n j p
        (historyGiantSources_known XL XR _).1,
       (historyGiantSources XL XR (preorderNodePath n j)).2.nodeValue n j p
        (historyGiantSources_known XL XR _).2) := by
  dsimp only
  rw [transferNodeArray_path]
  let p := movingGiantArray value childBound pivotBound n ⟨n, T, XL, XR⟩ t
  let q := fun k => if hk : k < (preorderNodePath n j).length then
    p (ancestorNodeIndex n j ⟨k, hk⟩) else 0
  have h := movingNodeAtPath_giants value childBound pivotBound n T t XL XR
    (preorderNodePath n j) (preorderNodePath_length n j) 0 q (by
      intro k hk
      simp only [Nat.zero_add, q, dite_eq_left hk, p, movingGiantArray,
        transferNodeArray_path, ancestorNodeIndex_path])
  have heval := evolveGiantSources_eval q 0 (.fixed (XL : ℤ), .fixed (XR : ℤ))
    (preorderNodePath n j)
  change _ = evolveGiantValues q 0 (XL, XR) (preorderNodePath n j) at heval
  rw [← heval] at h
  change _ = ((historyGiantSources XL XR (preorderNodePath n j)).1.eval q,
    (historyGiantSources XL XR (preorderNodePath n j)).2.eval q) at h
  rw [h]
  have he (s : HistoryGiantSource) (hs : s.knownBefore (preorderNodePath n j).length) :
      s.eval q = s.nodeValue n j p hs := by
    cases s with
    | fixed c => rfl
    | ancestor i =>
      change (if hi : i < (preorderNodePath n j).length then
        p (ancestorNodeIndex n j ⟨i, hi⟩) else 0) = _
      change i < (preorderNodePath n j).length at hs
      rw [dite_eq_left hs]
      rfl
  exact Prod.ext (he _ (historyGiantSources_known XL XR _).1)
    (he _ (historyGiantSources_known XL XR _).2)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingBulkFrames.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

structure MovingFrameConstants where
  leftSmall : ℕ
  rightSmall : ℕ
  compensation : ℕ


def movingFrameConstants {σ : Type*} (value : σ → ℕ) :
    (n : ℕ) → TreeLeafTuple (List σ) n → MovingSampleSlots σ n →
      List Bool → MovingFrameConstants
  | 0, _, .leaf, _ => ⟨1, 1, 1⟩
  | n + 1, small, .node a l r, path =>
      let u := movingCompensationSlots n a
      match path with
      | [] => ⟨MovingSlotReversal.naturalProduct value (flattenMovingSlots n small.1),
          MovingSlotReversal.naturalProduct value (flattenMovingSlots n small.2),
          MovingSlotReversal.naturalProduct value (flattenMovingSlots n u)⟩
      | false :: path => movingFrameConstants value n (appendMovingSlotLeaves n u small.1) l path
      | true :: path => movingFrameConstants value n (appendMovingSlotLeaves n u small.2) r path

def movingBulkProducts {σ : Type*} (value : σ → ℕ) :
    (n : ℕ) → TreeLeafTuple (List σ) n → List Bool → ℕ × ℕ
  | 0, _, _ => (1, 1)
  | n + 1, bulk, [] =>
      (MovingSlotReversal.naturalProduct value (flattenMovingSlots n bulk.1),
        MovingSlotReversal.naturalProduct value (flattenMovingSlots n bulk.2))
  | n + 1, bulk, false :: path => movingBulkProducts value n bulk.1 path
  | n + 1, bulk, true :: path => movingBulkProducts value n bulk.2 path


theorem movingNodeAtPath_products {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (n : ℕ) (t : FrequencyTree ℤ n)
    (small bulk : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n)
    (XL XR : ℕ) (path : List Bool) (hp : path.length < n) :
    let z := (transferNodeAtPath (movingSlotSystem value childBound pivotBound) n
      ⟨n, buildMovingSlotData n t small bulk a, XL, XR⟩ t path).state
    let c := movingFrameConstants value n small a path
    let b := movingBulkProducts value n bulk path
    z.compensation value = c.compensation ∧
      z.leftProduct value = z.leftGiant * c.leftSmall * b.1 ∧
      z.rightProduct value = z.rightGiant * c.rightSmall * b.2 := by
  induction n generalizing XL XR path with
  | zero => simp at hp
  | succ n ih =>
    cases a with
    | node a l r =>
      cases path with
      | nil =>
        simp only [transferNodeAtPath, buildMovingSlotData, movingFrameConstants,
          movingBulkProducts, MovingSlotState.compensation, MovingSlotState.leftProduct,
          MovingSlotState.rightProduct, movingNaturalProduct_append, Nat.mul_assoc, and_self]
      | cons b path =>
        have hp' : path.length < n := by simpa using hp
        let sys := movingSlotSystem value childBound pivotBound
        let u := movingCompensationSlots n a
        let x : MovingSlotState σ :=
          ⟨n + 1, buildMovingSlotData (n + 1) t small bulk (.node a l r), XL, XR⟩
        let p := historyPivot sys x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) /
          MovingSlotReversal.naturalProduct value (flattenMovingSlots n u)
        cases b
        · exact ih t.2.1 (appendMovingSlotLeaves n u small.1) bulk.1 l p XL path hp'
        · exact ih t.2.2 (appendMovingSlotLeaves n u small.2) bulk.2 r p XR path hp'

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingBulkPreorder.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingBulkProducts_get_path {σ : Type*} (value : σ → ℕ) (n : ℕ)
    (bulk : TreeLeafTuple (List σ) n) (path : List Bool) (hp : path.length < n) :
    movingBulkProducts value n bulk path =
      (actualChildProducts n (movingSlotValues value n bulk)).getD
        (nodePathIndex n path) (1, 1) := by
  induction n generalizing path with
  | zero => simp at hp
  | succ n ih =>
    cases path with
    | nil =>
      simp only [movingBulkProducts, nodePathIndex, movingSlotValues, actualChildProducts,
        List.getD_cons_zero, movingSlotValues_flatten]
    | cons b path =>
      have hp' : path.length < n := by simpa using hp
      have hidx := nodePathIndex_lt n path hp'
      have hpow := Nat.one_le_two_pow (n := n)
      cases b
      · simp only [movingBulkProducts, nodePathIndex, Bool.false_eq_true, ite_false,
          movingSlotValues, actualChildProducts]
        rw [show 1 + nodePathIndex n path = nodePathIndex n path + 1 by omega,
          List.getD_cons_succ, List.getD_append _ _ _ _ (by
            rw [actualChildProducts_length]; exact hidx)]
        exact ih bulk.1 path hp'
      · simp only [movingBulkProducts, nodePathIndex, ite_true,
          movingSlotValues, actualChildProducts]
        rw [show 2 ^ n + nodePathIndex n path = (2 ^ n - 1 + nodePathIndex n path) + 1 by omega,
          List.getD_cons_succ, List.getD_append_right _ _ _ _ (by
            rw [actualChildProducts_length]; omega), actualChildProducts_length]
        rw [show 2 ^ n - 1 + nodePathIndex n path - (2 ^ n - 1) = nodePathIndex n path by omega]
        exact ih bulk.2 path hp'

theorem movingBulkProducts_preorder {σ : Type*} (value : σ → ℕ) (n : ℕ)
    (bulk : TreeLeafTuple (List σ) n) (j : Fin (2 ^ n - 1)) :
    movingBulkProducts value n bulk (preorderNodePath n j) =
      (actualChildProducts n (movingSlotValues value n bulk)).getD j.val (1, 1) := by
  rw [movingBulkProducts_get_path value n bulk _ (preorderNodePath_length n j),
    nodePathIndex_preorderNodePath]

theorem treeLeafProduct_intCast (n : ℕ) (x : TreeLeafTuple ℕ n) :
    treeLeafProduct n (treeLeafMap (fun a : ℕ => (a : ℤ)) n x) =
      ((treeLeafProduct n x : ℕ) : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [treeLeafProduct, treeLeafMap, ih, Nat.cast_mul]

theorem actualChildProducts_intCast (n : ℕ) (x : TreeLeafTuple ℕ n) :
    actualChildProducts n (treeLeafMap (fun a : ℕ => (a : ℤ)) n x) =
      (actualChildProducts n x).map (fun a => ((a.1 : ℤ), (a.2 : ℤ))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [treeLeafMap, actualChildProducts, treeLeafProduct_intCast, ih,
      List.map_cons, List.map_append]

theorem movingBulkProducts_preorder_intCast {σ : Type*} (value : σ → ℕ) (n : ℕ)
    (bulk : TreeLeafTuple (List σ) n) (j : Fin (2 ^ n - 1)) :
    let b := movingBulkProducts value n bulk (preorderNodePath n j)
    ((b.1 : ℤ), (b.2 : ℤ)) =
      (actualChildProducts n (treeLeafMap (fun a : ℕ => (a : ℤ)) n
        (movingSlotValues value n bulk))).getD j.val (1, 1) := by
  rw [actualChildProducts_intCast, movingBulkProducts_preorder]
  exact (List.getD_map _ (1, 1) (fun a : ℕ × ℕ => ((a.1 : ℤ), (a.2 : ℤ)))).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingNodeDivisibility.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem recursiveTransferWeight_node_cutoff_ne_zero {State : Type*}
    (sys : TransferHistorySystem State) (F : State → ℤ → ℂ)
    (E : State → ℤ → ℤ → ℤ → ℝ) (n : ℕ) (x : State) (t : FrequencyTree ℤ n)
    (hw : recursiveTransferWeight sys F E n x t ≠ 0) :
    ∀ z ∈ transferNodeList sys n x t, E z.state z.root z.left z.right ≠ 0 := by
  induction n generalizing x with
  | zero => simp [transferNodeList]
  | succ n ih =>
    let P := historyPivot sys x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
    have hv := recursiveTransferWeight_nonzero_valid sys F E (n + 1) x t hw
    have hroot := (validTransferHistory_reconstructed_iff sys n x t).mp hv
    rw [recursiveTransferWeight_node sys F E n x t P hroot.1] at hw
    have hleft : recursiveTransferWeight sys F E n (sys.leftState x P) t.2.1 ≠ 0 := by
      intro hz
      simp only [hz, mul_zero, zero_mul, ne_eq, not_true_eq_false] at hw
    have hright : recursiveTransferWeight sys F E n (sys.rightState x P) t.2.2 ≠ 0 := by
      intro hz
      simp only [hz, star_zero, mul_zero, ne_eq, not_true_eq_false] at hw
    have hc : E x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) ≠ 0 := by
      intro hz
      simp only [hz, Complex.ofReal_zero, zero_mul, ne_eq, not_true_eq_false] at hw
    intro z hz
    rcases List.mem_cons.mp hz with hz | hz
    · subst z
      exact hc
    · rcases List.mem_append.mp hz with hz | hz
      · exact ih _ _ hleft z hz
      · exact ih _ _ hright z hz

theorem movingSlotWeight_node_divisible {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ) (n : ℕ) (x : MovingSlotState σ)
    (t : FrequencyTree ℤ n)
    (hw : recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
      (movingSlotCutoff value childBound pivotBound E) n x t ≠ 0)
    (j : Fin (2 ^ n - 1)) :
    let z := transferNodeArray (movingSlotSystem value childBound pivotBound) n x t j
    0 < z.state.compensation value ∧
      z.state.compensation value ∣ z.pivot (movingSlotSystem value childBound pivotBound) := by
  let sys := movingSlotSystem value childBound pivotBound
  let z := transferNodeArray sys n x t j
  have hz : z ∈ transferNodeList sys n x t := by
    unfold z transferNodeArray
    rw [List.getD_eq_getElem _ _ (by rw [transferNodeList_length]; exact j.isLt)]
    exact List.getElem_mem _
  have hc := recursiveTransferWeight_node_cutoff_ne_zero sys F
    (movingSlotCutoff value childBound pivotBound E) n x t hw z hz
  by_contra h
  apply hc
  exact ite_eq_right h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingCompensatedEquations.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

noncomputable def movingSampleAncestorScheme {σ : Type*} (value : σ → ℕ)
    (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (small : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) (XL XR : ℕ) :
    PivotDependencyScheme (2 ^ n - 1) :=
  forwardTreeAncestorScheme S n t XL XR
    (fun path => (movingFrameConstants value n small a path).leftSmall)
    (fun path => (movingFrameConstants value n small a path).rightSmall)

def movingSampleCompensation {σ : Type*} (value : σ → ℕ) (n : ℕ)
    (small : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n)
    (j : Fin (2 ^ n - 1)) : ℤ :=
  (movingFrameConstants value n small a (preorderNodePath n j)).compensation

theorem movingSampleNode_products {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (small bulk : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n)
    (XL XR : ℕ) (j : Fin (2 ^ n - 1)) :
    let tz := frequencyTreeMap Subtype.val n t
    let x : MovingSlotState σ := ⟨n, buildMovingSlotData n tz small bulk a, XL, XR⟩
    let p := movingGiantArray value childBound pivotBound n x tz
    let D := movingSampleAncestorScheme value S n t small a XL XR
    let z := transferNodeArray (movingSlotSystem value childBound pivotBound) n x tz j
    let b := (actualChildProducts n (treeLeafMap (fun q : ℕ => (q : ℤ)) n
      (movingSlotValues value n bulk))).getD j.val (1, 1)
    (z.state.compensation value : ℤ) = movingSampleCompensation value n small a j ∧
      (z.state.leftProduct value : ℤ) = D.rightCoefficient p j * b.1 ∧
      (z.state.rightProduct value : ℤ) = D.leftCoefficient p j * b.2 := by
  dsimp only
  let tz := frequencyTreeMap Subtype.val n t
  let T := buildMovingSlotData n tz small bulk a
  let x : MovingSlotState σ := ⟨n, T, XL, XR⟩
  let z := transferNodeArray (movingSlotSystem value childBound pivotBound) n x tz j
  let p := movingGiantArray value childBound pivotBound n x tz
  have hf := movingNodeAtPath_products value childBound pivotBound n tz small bulk a XL XR
    (preorderNodePath n j) (preorderNodePath_length n j)
  rw [← transferNodeArray_path] at hf
  have hg := movingGiantArray_sources value childBound pivotBound n T tz XL XR j
  have hb := movingBulkProducts_preorder_intCast value n bulk j
  have hl := congrArg Prod.fst hg
  have hr := congrArg Prod.snd hg
  have hbl := congrArg Prod.fst hb
  have hbr := congrArg Prod.snd hb
  dsimp only at hl hr hbl hbr
  refine ⟨congrArg (fun q : ℕ => (q : ℤ)) hf.1, ?_, ?_⟩
  · change (z.state.leftProduct value : ℤ) = _
    rw [hf.2.1, Nat.cast_mul, Nat.cast_mul]
    change _ = (forwardTreeAncestorScheme S n t XL XR _ _).rightCoefficient p j * _
    rw [forwardTreeAncestorScheme_right, ← hl, ← hbl]
    ring
  · change (z.state.rightProduct value : ℤ) = _
    rw [hf.2.2, Nat.cast_mul, Nat.cast_mul]
    change _ = (forwardTreeAncestorScheme S n t XL XR _ _).leftCoefficient p j * _
    rw [forwardTreeAncestorScheme_left, ← hr, ← hbr]
    ring


theorem movingSample_compensatedEquations {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (small bulk : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) (XL XR : ℕ)
    (hw : recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
      (movingSlotCutoff value childBound pivotBound E) n
      ⟨n, buildMovingSlotData n (frequencyTreeMap Subtype.val n t) small bulk a, XL, XR⟩
      (frequencyTreeMap Subtype.val n t) ≠ 0) :
    let tz := frequencyTreeMap Subtype.val n t
    let x : MovingSlotState σ := ⟨n, buildMovingSlotData n tz small bulk a, XL, XR⟩
    let b := actualChildProducts n (treeLeafMap (fun q : ℕ => (q : ℤ)) n
      (movingSlotValues value n bulk))
    (movingSampleAncestorScheme value S n t small a XL XR).compensatedEquations
      (movingSampleCompensation value n small a)
      (fun j => (b.getD j.val (1, 1)).1) (fun j => (b.getD j.val (1, 1)).2)
      (movingGiantArray value childBound pivotBound n x tz) := by
  dsimp only
  intro j
  let sys := movingSlotSystem value childBound pivotBound
  let tz := frequencyTreeMap Subtype.val n t
  let x : MovingSlotState σ := ⟨n, buildMovingSlotData n tz small bulk a, XL, XR⟩
  let z := transferNodeArray sys n x tz j
  have hv := recursiveTransferWeight_nonzero_valid sys F
    (movingSlotCutoff value childBound pivotBound E) n x tz hw
  have hz := transferNodeArray_valid sys n x tz hv j
  have hd := movingSlotWeight_node_divisible value childBound pivotBound F E n x tz hw j
  have hf := transferNodeArray_frequencies sys S n x t j
  have hp := movingSampleNode_products value childBound pivotBound S n t small bulk a XL XR j
  have he : (z.pivot sys : ℤ) = (z.state.compensation value : ℤ) *
      movingGiantArray value childBound pivotBound n x tz j := by
    dsimp only [movingGiantArray, movingNodeGiant]
    exact_mod_cast (Nat.mul_div_cancel' hd.2).symm
  have hroot := congrArg NodeFrequencies.root hf
  have hleft := congrArg NodeFrequencies.left hf
  have hright := congrArg NodeFrequencies.right hf
  have h := hz.relation
  change z.left * (z.state.rightProduct value : ℤ) -
    z.right * (z.state.leftProduct value : ℤ) = z.root * (z.pivot sys : ℤ) at h
  dsimp only [ReconstructedTransferNode.frequencies] at hroot hleft hright
  rw [he, hp.1, hp.2.1, hp.2.2, hroot, hleft, hright] at h
  simpa only [movingSampleAncestorScheme, forwardTreeAncestorScheme, treeAncestorScheme,
    mul_assoc] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingNodeUnits.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingNodeAtPath_root {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (t : FrequencyTree ℤ n) (hT : T.Follows t) (XL XR : ℕ) (path : List Bool) :
    let z := transferNodeAtPath (movingSlotSystem value childBound pivotBound) n
      ⟨n, T, XL, XR⟩ t path
    z.state.data.frequency = z.root := by
  induction T generalizing XL XR path with
  | leaf s C => exact hT
  | node s CL CR U l r ihL ihR =>
    cases path with
    | nil => exact hT.1
    | cons b path =>
      cases b
      · exact ihL t.2.1 hT.2.1 _ XL path
      · exact ihR t.2.2 hT.2.2 _ XR path

theorem MovingSlotData.frequency_dvd_product {σ : Type*} {n : ℕ} (T : MovingSlotData σ n) :
    T.frequency ∣ T.frequencyProduct := by
  cases T with
  | leaf => exact dvd_refl _
  | node => exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem movingLocalSupport_products_units {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) (x : MovingSlotState σ) (s : ℤ)
    (hs : x.data.frequency = s) (hsmall : ∀ i, IsCoprime (value i : ℤ) s)
    (hx : movingLocalSupport value outside x) :
    IsCoprime (x.leftProduct value : ℤ) s ∧ IsCoprime (x.rightProduct value : ℤ) s := by
  have hL : IsCoprime (x.leftGiant : ℤ) s :=
    hs ▸ hx.2.1.of_isCoprime_of_dvd_right x.data.frequency_dvd_product
  have hR : IsCoprime (x.rightGiant : ℤ) s :=
    hs ▸ hx.2.2.1.of_isCoprime_of_dvd_right x.data.frequency_dvd_product
  rcases x with ⟨n, T, XL, XR⟩
  cases T with
  | leaf => exact ⟨isCoprime_one_left, isCoprime_one_left⟩
  | node f CL CR U l r =>
    constructor
    · exact_mod_cast hL.mul_left (movingNaturalProduct_coprime value CL s (fun i _ => hsmall i))
    · exact_mod_cast hR.mul_left (movingNaturalProduct_coprime value CR s (fun i _ => hsmall i))

theorem movingSlotWeight_node_localSupport {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (x : MovingSlotState σ) (t : FrequencyTree ℤ n)
    (hw : recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
      (movingSlotCutoff value childBound pivotBound (movingGuardedExtra value outside E)) n x t ≠ 0)
    (j : Fin (2 ^ n - 1)) :
    movingLocalSupport value outside
      (transferNodeArray (movingSlotSystem value childBound pivotBound) n x t j).state := by
  let sys := movingSlotSystem value childBound pivotBound
  let z := transferNodeArray sys n x t j
  have hz : z ∈ transferNodeList sys n x t := by
    unfold z transferNodeArray
    rw [List.getD_eq_getElem _ _ (by rw [transferNodeList_length]; exact j.isLt)]
    exact List.getElem_mem _
  have hc := recursiveTransferWeight_node_cutoff_ne_zero sys F
    (movingSlotCutoff value childBound pivotBound (movingGuardedExtra value outside E))
    n x t hw z hz
  rw [movingSlotCutoff_guarded] at hc
  by_contra hn
  exact hc (ite_eq_right hn)

theorem movingSample_coefficient_units {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (small bulk : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) (XL XR : ℕ)
    (hsmall : ∀ i s, s ∈ S → IsCoprime (value i : ℤ) s)
    (hw : recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
      (movingSlotCutoff value childBound pivotBound (movingGuardedExtra value outside E)) n
      ⟨n, buildMovingSlotData n (frequencyTreeMap Subtype.val n t) small bulk a, XL, XR⟩
      (frequencyTreeMap Subtype.val n t) ≠ 0) (j : Fin (2 ^ n - 1)) :
    let D := movingSampleAncestorScheme value S n t small a XL XR
    let tz := frequencyTreeMap Subtype.val n t
    let p := movingGiantArray value childBound pivotBound n
      ⟨n, buildMovingSlotData n tz small bulk a, XL, XR⟩ tz
    IsCoprime (D.leftCoefficient p j) (D.frequencies j).root ∧
      IsCoprime (D.rightCoefficient p j) (D.frequencies j).root := by
  dsimp only
  let sys := movingSlotSystem value childBound pivotBound
  let tz := frequencyTreeMap Subtype.val n t
  let T := buildMovingSlotData n tz small bulk a
  let x : MovingSlotState σ := ⟨n, T, XL, XR⟩
  let z := transferNodeArray sys n x tz j
  have hlocal := movingSlotWeight_node_localSupport value outside childBound pivotBound F E n x tz hw j
  have hf := transferNodeArray_frequencies sys S n x t j
  have hroot := congrArg NodeFrequencies.root hf
  dsimp only [ReconstructedTransferNode.frequencies] at hroot
  have hr := movingNodeAtPath_root value childBound pivotBound T tz
    (buildMovingSlotData_follows n tz small bulk a) XL XR (preorderNodePath n j)
  rw [← transferNodeArray_path] at hr
  have hu := movingLocalSupport_products_units value outside z.state z.root hr
    (fun i => hroot.symm ▸ hsmall i _ (singleTreeNodeFrequencies_root_mem S n t j.val j.isLt)) hlocal
  have hp := movingSampleNode_products value childBound pivotBound S n t small bulk a XL XR j
  rw [hp.2.1, hp.2.2, hroot] at hu
  exact ⟨hu.2.of_mul_left_left, hu.1.of_mul_left_left⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrequencyModelPaths.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

structure FrequencyModelState (σ : Type*) where
  level : ℕ
  data : MovingSlotData σ level
  leftGiant : ℤ
  rightGiant : ℤ

def FrequencyModelState.pivot {σ : Type*} (value : σ → ℕ) (R : ℤ) :
    FrequencyModelState σ → ℤ
  | ⟨0, _, _, _⟩ => 0
  | ⟨n + 1, .node s CL CR U l r, x, y⟩ =>
      (MovingSlotData.step s CL CR U l r false).frequencyPivot value R (n + 1) x y

def FrequencyModelState.frequencies {σ : Type*} : FrequencyModelState σ → NodeFrequencies
  | ⟨0, .leaf s _, _, _⟩ => ⟨s, s, s⟩
  | ⟨_ + 1, .node s _ _ _ l r, _, _⟩ => ⟨s, l.frequency, r.frequency⟩

def frequencyModelAtPath {σ : Type*} (value : σ → ℕ) (R : ℤ) :
    (n : ℕ) → MovingSlotData σ n → ℤ → ℤ → List Bool → FrequencyModelState σ
  | 0, T, x, y, _ => ⟨0, T, x, y⟩
  | n + 1, T@(.node s CL CR U l r), x, y, path =>
      match path with
      | [] => ⟨n + 1, T, x, y⟩
      | b :: path =>
          let p := (MovingSlotData.step s CL CR U l r false).frequencyPivot value R (n + 1) x y
          if b then frequencyModelAtPath value R n r p y path
          else frequencyModelAtPath value R n l p x path

theorem frequencyModelAtPath_level {σ : Type*} (value : σ → ℕ) (R : ℤ)
    (n : ℕ) (T : MovingSlotData σ n) (x y : ℤ) (path : List Bool) (hp : path.length < n) :
    (frequencyModelAtPath value R n T x y path).level + path.length = n := by
  induction n generalizing x y path with
  | zero => simp at hp
  | succ n ih =>
    cases T with
    | node s CL CR U l r =>
      cases path with
      | nil => rfl
      | cons b path =>
        have hp' : path.length < n := by simpa using hp
        cases b <;> simp only [frequencyModelAtPath, Bool.false_eq_true, ite_false, ite_true,
          List.length_cons]
        · have := ih l ((MovingSlotData.step s CL CR U l r false).frequencyPivot value R (n + 1) x y) x path hp'; omega
        · have := ih r ((MovingSlotData.step s CL CR U l r false).frequencyPivot value R (n + 1) x y) y path hp'; omega

theorem frequencyModelAtPath_gate {σ : Type*} (value : σ → ℕ) (R : ℤ)
    (n : ℕ) (T : MovingSlotData σ n) (x y : ℤ) (path : List Bool)
    (h : movingFrequencyGate value R T x y) :
    let z := frequencyModelAtPath value R n T x y path
    movingFrequencyGate value R z.data z.leftGiant z.rightGiant := by
  induction n generalizing x y path with
  | zero => cases T; exact h
  | succ n ih =>
    cases T with
    | node s CL CR U l r =>
      cases path with
      | nil => exact h
      | cons b path =>
        cases b
        · exact ih l _ x path h.2.2.1
        · exact ih r _ y path h.2.2.2

theorem frequencyModelAtPath_frequencies {σ : Type*} (value : σ → ℕ) (R : ℤ)
    (S : Finset ℤ) (n : ℕ) (T : MovingSlotData σ n) (t : FrequencyTree S n)
    (hT : T.Follows (frequencyTreeMap Subtype.val n t))
    (x y : ℤ) (path : List Bool) (hp : path.length < n) :
    (frequencyModelAtPath value R n T x y path).frequencies =
      singleTreeNodeFrequencies S n t (nodePathIndex n path) := by
  induction n generalizing x y path with
  | zero => simp at hp
  | succ n ih =>
    cases T with
    | node s CL CR U l r =>
      cases path with
      | nil =>
        change NodeFrequencies.mk s l.frequency r.frequency = _
        rw [hT.1, hT.2.1.root, hT.2.2.root]
        simp only [frequencyTreeMap, frequencyRoot_map, nodePathIndex,
          singleTreeNodeFrequencies, singleFrequencySplitList, List.getD_cons_zero]
      | cons b path =>
        have hp' : path.length < n := by simpa using hp
        have hidx := nodePathIndex_lt n path hp'
        have hlen := singleFrequencySplitList_length S n t.2.1
        cases b
        · change (frequencyModelAtPath value R n l _ x path).frequencies = _
          rw [ih l t.2.1 hT.2.1 _ x path hp']
          unfold singleTreeNodeFrequencies
          simp only [nodePathIndex, Bool.false_eq_true, ite_false, singleFrequencySplitList]
          rw [show 1 + nodePathIndex n path = nodePathIndex n path + 1 by omega,
            List.getD_cons_succ, List.getD_append _ _ _ _ (by simpa only [hlen] using hidx)]
        · change (frequencyModelAtPath value R n r _ y path).frequencies = _
          rw [ih r t.2.2 hT.2.2 _ y path hp']
          unfold singleTreeNodeFrequencies
          simp only [nodePathIndex, ite_true, singleFrequencySplitList]
          rw [show 2 ^ n + nodePathIndex n path = (2 ^ n - 1 + nodePathIndex n path) + 1 by
              have := Nat.one_le_two_pow (n := n); omega,
            List.getD_cons_succ, List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen]
          rw [show 2 ^ n - 1 + nodePathIndex n path - (2 ^ n - 1) = nodePathIndex n path by omega]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrequencyModelCoefficients.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def FrequencyModelState.leftProduct {σ : Type*} (value : σ → ℕ) : FrequencyModelState σ → ℤ
  | ⟨0, _, _, _⟩ => 1
  | ⟨_ + 1, .node _ CL _ _ _ _, x, _⟩ => x * (MovingSlotReversal.naturalProduct value CL : ℤ)

def FrequencyModelState.rightProduct {σ : Type*} (value : σ → ℕ) : FrequencyModelState σ → ℤ
  | ⟨0, _, _, _⟩ => 1
  | ⟨_ + 1, .node _ _ CR _ _ _, _, y⟩ => y * (MovingSlotReversal.naturalProduct value CR : ℤ)

def FrequencyModelState.compensation {σ : Type*} (value : σ → ℕ) : FrequencyModelState σ → ℤ
  | ⟨0, _, _, _⟩ => 1
  | ⟨_ + 1, .node _ _ _ U _ _, _, _⟩ => MovingSlotReversal.naturalProduct value U

def frequencyModelPivots {σ : Type*} (value : σ → ℕ) (R : ℤ)
    (n : ℕ) (T : MovingSlotData σ n) (x y : ℤ) (j : Fin (2 ^ n - 1)) : ℤ :=
  (frequencyModelAtPath value R n T x y (preorderNodePath n j)).pivot value R

theorem frequencyModelAtPath_giants {σ : Type*} (value : σ → ℕ) (R : ℤ)
    (n : ℕ) (T : MovingSlotData σ n) (x y : ℤ) (path : List Bool) (hp : path.length < n)
    (d : ℕ) (p : ℕ → ℤ)
    (hanc : ∀ k < path.length, p (d + k) =
      (frequencyModelAtPath value R n T x y (path.take k)).pivot value R) :
    let z := frequencyModelAtPath value R n T x y path
    (z.leftGiant, z.rightGiant) = evolveGiantValues p d (x, y) path := by
  induction n generalizing x y path d with
  | zero => simp at hp
  | succ n ih =>
    cases T with
    | node s CL CR U l r =>
      cases path with
      | nil => rfl
      | cons b path =>
        have hp' : path.length < n := by simpa using hp
        let q := (MovingSlotData.step s CL CR U l r false).frequencyPivot value R (n + 1) x y
        have hq : p d = q := by
          simpa only [Nat.add_zero, List.take_zero, frequencyModelAtPath,
            FrequencyModelState.pivot] using hanc 0 (by simp)
        cases b <;> simp only [frequencyModelAtPath, Bool.false_eq_true, ite_false, ite_true]
        · rw [evolveGiantValues, hq]
          apply ih l q x path hp' (d + 1)
          intro k hk
          have h := hanc (k + 1) (by simpa using Nat.add_lt_add_right hk 1)
          simpa only [Nat.add_assoc, Nat.add_comm 1 k, List.take_succ_cons,
            frequencyModelAtPath, Bool.false_eq_true, ite_false] using h
        · rw [evolveGiantValues, hq]
          apply ih r q y path hp' (d + 1)
          intro k hk
          have h := hanc (k + 1) (by simpa using Nat.add_lt_add_right hk 1)
          simpa only [Nat.add_assoc, Nat.add_comm 1 k, List.take_succ_cons,
            frequencyModelAtPath, ite_true] using h

theorem frequencyModelPivots_sources {σ : Type*} (value : σ → ℕ) (R : ℤ)
    (n : ℕ) (T : MovingSlotData σ n) (x y : ℤ) (j : Fin (2 ^ n - 1)) :
    let p := frequencyModelPivots value R n T x y
    let z := frequencyModelAtPath value R n T x y (preorderNodePath n j)
    (z.leftGiant, z.rightGiant) =
      ((historyGiantSources x y (preorderNodePath n j)).1.nodeValue n j p
        (historyGiantSources_known x y _).1,
       (historyGiantSources x y (preorderNodePath n j)).2.nodeValue n j p
        (historyGiantSources_known x y _).2) := by
  dsimp only
  let p := frequencyModelPivots value R n T x y
  let q := fun k => if hk : k < (preorderNodePath n j).length then
    p (ancestorNodeIndex n j ⟨k, hk⟩) else 0
  have h := frequencyModelAtPath_giants value R n T x y (preorderNodePath n j)
    (preorderNodePath_length n j) 0 q (by
      intro k hk
      simp only [Nat.zero_add, q, dite_eq_left hk, p, frequencyModelPivots, ancestorNodeIndex_path])
  have heval := evolveGiantSources_eval q 0 (.fixed x, .fixed y) (preorderNodePath n j)
  change _ = evolveGiantValues q 0 (x, y) (preorderNodePath n j) at heval
  rw [← heval] at h
  change _ = ((historyGiantSources x y (preorderNodePath n j)).1.eval q,
    (historyGiantSources x y (preorderNodePath n j)).2.eval q) at h
  rw [h]
  have he (s : HistoryGiantSource) (hs : s.knownBefore (preorderNodePath n j).length) :
      s.eval q = s.nodeValue n j p hs := by
    cases s with
    | fixed c => rfl
    | ancestor i =>
      change (if hi : i < (preorderNodePath n j).length then
        p (ancestorNodeIndex n j ⟨i, hi⟩) else 0) = _
      change i < (preorderNodePath n j).length at hs
      rw [dite_eq_left hs]
      rfl
  exact Prod.ext (he _ (historyGiantSources_known x y _).1)
    (he _ (historyGiantSources_known x y _).2)

theorem frequencyModelAtPath_products {σ : Type*} (value : σ → ℕ) (R : ℤ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (a : MovingSampleSlots σ n) (x y : ℤ) (path : List Bool) (hp : path.length < n) :
    let z := frequencyModelAtPath value R n (buildMovingSlotData n t small bulk a) x y path
    let c := movingFrameConstants value n small a path
    let b := movingBulkProducts value n bulk path
    z.compensation value = c.compensation ∧
      z.leftProduct value = z.leftGiant * c.leftSmall * b.1 ∧
      z.rightProduct value = z.rightGiant * c.rightSmall * b.2 := by
  induction n generalizing x y path with
  | zero => simp at hp
  | succ n ih =>
    cases a with
    | node a l r =>
      cases path with
      | nil =>
        simp only [frequencyModelAtPath, buildMovingSlotData, movingFrameConstants,
          movingBulkProducts, FrequencyModelState.compensation, FrequencyModelState.leftProduct,
          FrequencyModelState.rightProduct, movingNaturalProduct_append, Nat.cast_mul,
          mul_assoc, and_self]
      | cons b path =>
        have hp' : path.length < n := by simpa using hp
        cases b
        · exact ih t.2.1 (appendMovingSlotLeaves n (movingCompensationSlots n a) small.1)
            bulk.1 l _ x path hp'
        · exact ih t.2.2 (appendMovingSlotLeaves n (movingCompensationSlots n a) small.2)
            bulk.2 r _ y path hp'

noncomputable def frequencyModelAncestorScheme {σ : Type*} (value : σ → ℕ)
    (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (small : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) (x y : ℤ) :
    PivotDependencyScheme (2 ^ n - 1) :=
  forwardTreeAncestorScheme S n t x y
    (fun path => (movingFrameConstants value n small a path).leftSmall)
    (fun path => (movingFrameConstants value n small a path).rightSmall)

theorem frequencyModelNode_products {σ : Type*} (value : σ → ℕ) (R : ℤ)
    (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (small bulk : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n)
    (x y : ℤ) (j : Fin (2 ^ n - 1)) :
    let tz := frequencyTreeMap Subtype.val n t
    let T := buildMovingSlotData n tz small bulk a
    let p := frequencyModelPivots value R n T x y
    let D := frequencyModelAncestorScheme value S n t small a x y
    let z := frequencyModelAtPath value R n T x y (preorderNodePath n j)
    let b := (actualChildProducts n (treeLeafMap (fun q : ℕ => (q : ℤ)) n
      (movingSlotValues value n bulk))).getD j.val (1, 1)
    z.compensation value = movingSampleCompensation value n small a j ∧
      z.leftProduct value = D.rightCoefficient p j * b.1 ∧
      z.rightProduct value = D.leftCoefficient p j * b.2 := by
  dsimp only
  have hf := frequencyModelAtPath_products value R n (frequencyTreeMap Subtype.val n t)
    small bulk a x y (preorderNodePath n j) (preorderNodePath_length n j)
  have hg := frequencyModelPivots_sources value R n
    (buildMovingSlotData n (frequencyTreeMap Subtype.val n t) small bulk a) x y j
  have hb := movingBulkProducts_preorder_intCast value n bulk j
  have hl := congrArg Prod.fst hg
  have hr := congrArg Prod.snd hg
  have hbl := congrArg Prod.fst hb
  have hbr := congrArg Prod.snd hb
  dsimp only at hl hr hbl hbr
  refine ⟨hf.1, ?_, ?_⟩
  · rw [hf.2.1]
    change _ = (forwardTreeAncestorScheme S n t x y _ _).rightCoefficient _ j * _
    rw [forwardTreeAncestorScheme_right, ← hl, ← hbl]
    ring
  · rw [hf.2.2]
    change _ = (forwardTreeAncestorScheme S n t x y _ _).leftCoefficient _ j * _
    rw [forwardTreeAncestorScheme_left, ← hr, ← hbr]
    ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrequencyModelValidity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem FrequencyModelState.compensation_coprime {σ : Type*} (value : σ → ℕ) (R : ℤ)
    (hsmall : ∀ i, IsCoprime (value i : ℤ) R) (z : FrequencyModelState σ) :
    IsCoprime (z.compensation value) R := by
  rcases z with ⟨n, T, x, y⟩
  cases T with
  | leaf => exact isCoprime_one_left
  | node s CL CR U l r => exact movingNaturalProduct_coprime value U R (fun i _ => hsmall i)

theorem FrequencyModelState.relation {σ : Type*} (value : σ → ℕ) (R : ℤ)
    (z : FrequencyModelState σ)
    (hU : IsCoprime (z.compensation value) R)
    (hg : movingFrequencyGate value R z.data z.leftGiant z.rightGiant) :
    z.frequencies.left * z.rightProduct value - z.frequencies.right * z.leftProduct value ≡
      z.frequencies.root * z.compensation value * z.pivot value R [ZMOD R ^ z.level] := by
  rcases z with ⟨n, T, x, y⟩
  cases T with
  | leaf => simp [FrequencyModelState.frequencies, FrequencyModelState.leftProduct,
      FrequencyModelState.rightProduct, FrequencyModelState.pivot]
  | @node n s CL CR U l r =>
    let step := MovingSlotData.step s CL CR U l r false
    let N := step.signedNumerator value x y
    let u : ℤ := MovingSlotReversal.naturalProduct value U
    have hd : s ∣ N := hg.2.1
    have hu : IsCoprime u R := hU
    have hinv := coprime_bezout_inverse_modEq u R hu (n + 1)
    change N ≡ s * u * ((N / s) * Int.gcdA u (R ^ (n + 1))) [ZMOD R ^ (n + 1)]
    calc
      N = s * (N / s) := (Int.mul_ediv_cancel' hd).symm
      _ ≡ (s * (N / s)) * (u * Int.gcdA u (R ^ (n + 1))) [ZMOD R ^ (n + 1)] := by
        simpa only [mul_one] using hinv.symm.mul_left (s * (N / s))
      _ = _ := by ring

theorem FrequencyModelState.products_units {σ : Type*} (value : σ → ℕ)
    (R : ℤ) (z : FrequencyModelState σ)
    (hsmall : ∀ i, IsCoprime (value i : ℤ) z.frequencies.root)
    (hg : movingFrequencyGate value R z.data z.leftGiant z.rightGiant) :
    IsCoprime (z.leftProduct value) z.frequencies.root ∧
      IsCoprime (z.rightProduct value) z.frequencies.root := by
  have hlocal : movingFrequencyLocalUnits z.data z.leftGiant z.rightGiant := by
    rcases z with ⟨n, T, x, y⟩
    cases T
    · exact hg
    · exact hg.1
  rcases z with ⟨n, T, x, y⟩
  cases T with
  | leaf => exact ⟨isCoprime_one_left, isCoprime_one_left⟩
  | node s CL CR U l r =>
    have hl := hlocal.1.of_isCoprime_of_dvd_right
      (MovingSlotData.frequency_dvd_product (.node s CL CR U l r))
    have hr := hlocal.2.of_isCoprime_of_dvd_right
      (MovingSlotData.frequency_dvd_product (.node s CL CR U l r))
    exact ⟨hl.mul_left (movingNaturalProduct_coprime value CL s (fun i _ => hsmall i)),
      hr.mul_left (movingNaturalProduct_coprime value CR s (fun i _ => hsmall i))⟩

theorem frequencyModel_modularEquations {σ : Type*} (value : σ → ℕ) (R : ℕ)
    (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (small bulk : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) (x y : ℤ)
    (hsmall : ∀ i, IsCoprime (value i : ℤ) (R : ℤ))
    (hg : movingFrequencyGate value R
      (buildMovingSlotData n (frequencyTreeMap Subtype.val n t) small bulk a) x y) :
    let T := buildMovingSlotData n (frequencyTreeMap Subtype.val n t) small bulk a
    let b := actualChildProducts n (treeLeafMap (fun q : ℕ => (q : ℤ)) n
      (movingSlotValues value n bulk))
    (frequencyModelAncestorScheme value S n t small a x y).modularCompensatedEquations R (n - 1)
      (movingSampleCompensation value n small a)
      (fun j => (b.getD j.val (1, 1)).1) (fun j => (b.getD j.val (1, 1)).2)
      (frequencyModelPivots value R n T x y) := by
  dsimp only
  intro j
  let T := buildMovingSlotData n (frequencyTreeMap Subtype.val n t) small bulk a
  let z := frequencyModelAtPath value R n T x y (preorderNodePath n j)
  have hgate := frequencyModelAtPath_gate value R n T x y (preorderNodePath n j) hg
  have he := z.relation value R (z.compensation_coprime value R hsmall) hgate
  have hp := frequencyModelNode_products value R S n t small bulk a x y j
  have hf := frequencyModelAtPath_frequencies value R S n T t
    (buildMovingSlotData_follows n _ small bulk a) x y (preorderNodePath n j)
    (preorderNodePath_length n j)
  have hl := frequencyModelAtPath_level value R n T x y (preorderNodePath n j)
    (preorderNodePath_length n j)
  rw [nodePathIndex_preorderNodePath] at hf
  change z.level + (preorderNodePath n j).length = n at hl
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (preorderNodePath_length n j)
  have helevel : z.level = n - 1 + 1 - (preorderNodePath n j).length := by omega
  change z.frequencies.left * z.rightProduct value - z.frequencies.right * z.leftProduct value ≡
    z.frequencies.root * z.compensation value * z.pivot value R [ZMOD (R : ℤ) ^ z.level] at he
  rw [hp.1, hp.2.1, hp.2.2, hf, helevel] at he
  simpa only [frequencyModelAncestorScheme, forwardTreeAncestorScheme, treeAncestorScheme,
    frequencyModelPivots, mul_assoc] using he

theorem frequencyModel_coefficient_units {σ : Type*} (value : σ → ℕ) (R : ℕ)
    (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (small bulk : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) (x y : ℤ)
    (hsmall : ∀ i, IsCoprime (value i : ℤ) (R : ℤ))
    (hR : ∀ j : Fin (2 ^ n - 1), (singleTreeNodeFrequencies S n t j.val).root.natAbs ∣ R)
    (hg : movingFrequencyGate value R
      (buildMovingSlotData n (frequencyTreeMap Subtype.val n t) small bulk a) x y)
    (j : Fin (2 ^ n - 1)) :
    let T := buildMovingSlotData n (frequencyTreeMap Subtype.val n t) small bulk a
    let D := frequencyModelAncestorScheme value S n t small a x y
    let p := frequencyModelPivots value R n T x y
    IsCoprime (D.leftCoefficient p j) (D.frequencies j).root ∧
      IsCoprime (D.rightCoefficient p j) (D.frequencies j).root := by
  dsimp only
  let T := buildMovingSlotData n (frequencyTreeMap Subtype.val n t) small bulk a
  let z := frequencyModelAtPath value R n T x y (preorderNodePath n j)
  have hf := frequencyModelAtPath_frequencies value R S n T t
    (buildMovingSlotData_follows n _ small bulk a) x y (preorderNodePath n j)
    (preorderNodePath_length n j)
  rw [nodePathIndex_preorderNodePath] at hf
  have hroot := congrArg NodeFrequencies.root hf
  have hd : z.frequencies.root ∣ (R : ℤ) := by
    rw [hroot]
    exact Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr
      (hR j))
  have hu := z.products_units value R
    (fun i => (hsmall i).of_isCoprime_of_dvd_right hd)
    (frequencyModelAtPath_gate value R n T x y (preorderNodePath n j) hg)
  have hp := frequencyModelNode_products value R S n t small bulk a x y j
  rw [hp.2.1, hp.2.2, hroot] at hu
  exact ⟨hu.2.of_mul_left_left, hu.1.of_mul_left_left⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrequencyBudgetRates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem cubic_log_budget (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ Real.exp (C * m) →
      8 * (1 + Real.log N) ^ 3 ≤ Real.exp (ε * m) := by
  have he := ((isLittleO_pow_exp_pos_mul_atTop 3 hε).const_mul_left
    (8 * (1 + C) ^ 3)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with m hm hm1 N hN
  have hm0 : 0 ≤ m := by linarith
  have hlog : Real.log N ≤ C * m := by
    by_cases hn : N = 0
    · subst N
      simpa using mul_nonneg hC hm0
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr hN
  have hlog0 := Real.log_natCast_nonneg N
  have hlin : 1 + Real.log N ≤ (1 + C) * m := by nlinarith
  have hpoly : 8 * (1 + C) ^ 3 * m ^ 3 ≤ Real.exp (ε * m) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ 8 * (1 + C) ^ 3 * m ^ 3), abs_of_pos (Real.exp_pos _), one_mul] using hm
  calc
    _ ≤ 8 * ((1 + C) * m) ^ 3 := by gcongr
    _ = 8 * (1 + C) ^ 3 * m ^ 3 := by ring
    _ ≤ _ := hpoly


theorem frequency_budget_subexponential (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∃ D : ℝ, 0 ≤ D ∧
      (∀ n : ℕ, n ≠ 0 → (n : ℝ) ≤ Real.exp (2 * C * m) →
        (n.divisors.card : ℝ) ≤ D) ∧
      (∀ N : ℕ, (N : ℝ) ≤ Real.exp (C * m) →
        8 * D ^ 4 * (1 + Real.log N) ^ 3 ≤ Real.exp (ε * m)) := by
  obtain ⟨M, hM⟩ := divisors_subexponential_uniform (2 * C) (ε / 8)
    (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop M, cubic_log_budget C (ε / 2) hC (by positivity)]
    with m hm hpoly
  refine ⟨Real.exp ((ε / 8) * m), (Real.exp_pos _).le, hM m hm, fun N hN => ?_⟩
  have hexp : Real.exp ((ε / 8) * m) ^ 4 = Real.exp ((ε / 2) * m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  calc
    _ = Real.exp ((ε / 2) * m) * (8 * (1 + Real.log N) ^ 3) := by ring
    _ ≤ Real.exp ((ε / 2) * m) * Real.exp ((ε / 2) * m) :=
      mul_le_mul_of_nonneg_left (hpoly N hN) (Real.exp_pos _).le
    _ = Real.exp (ε * m) := by rw [← Real.exp_add]; congr 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SingleHistoryRates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter


theorem single_leaf_frequency_cancellation (r V : ℕ) (Δ m K : ℝ)
    (hV : (V : ℝ) ≤ Real.exp (Δ + Real.sqrt m)) :
    (2 * (V : ℝ)) ^ r * Real.exp (-(r : ℝ) * Δ + K) ≤
      Real.exp ((r : ℝ) * Real.sqrt m + r * Real.log 2 + K) := by
  calc
    _ ≤ (2 * Real.exp (Δ + Real.sqrt m)) ^ r * Real.exp (-(r : ℝ) * Δ + K) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (Real.exp_pos _).le
    _ = _ := by
      nth_rw 1 [show (2 : ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)]]
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

theorem single_leaf_frequency_budget_sublinear (r : ℕ) (K ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ m : ℝ, M ≤ m → ∀ Δ : ℝ, ∀ V : ℕ,
      (V : ℝ) ≤ Real.exp (Δ + Real.sqrt m) →
      (2 * (V : ℝ)) ^ r * Real.exp (-(r : ℝ) * Δ + K) ≤ Real.exp (ε * m) := by
  obtain ⟨M, hM⟩ := sqrt_cost_sublinear r (r * Real.log 2 + K) ε (by positivity) hε
  refine ⟨M, fun m hm Δ V hV => (single_leaf_frequency_cancellation r V Δ m K hV).trans ?_⟩
  apply Real.exp_le_exp.mpr
  linarith [hM m hm]

theorem single_frequency_budget_subexponential (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∃ D : ℝ, 1 ≤ D ∧
      (∀ n : ℕ, n ≠ 0 → (n : ℝ) ≤ Real.exp (2 * C * m) → (n.divisors.card : ℝ) ≤ D) ∧
      (∀ N : ℕ, (N : ℝ) ≤ Real.exp (C * m) →
        4 * D ^ 3 * (1 + Real.log N) ≤ Real.exp (ε * m)) := by
  filter_upwards [frequency_budget_subexponential C ε hC hε,
    eventually_ge_atTop (0 : ℝ)] with m hm hm0
  obtain ⟨D, hD, hdiv, hcost⟩ := hm
  have hD1 : 1 ≤ D := by
    have h1 := hdiv 1 (by norm_num) (by simpa using Real.one_le_exp (mul_nonneg (by positivity) hm0))
    simpa using h1
  refine ⟨D, hD1, hdiv, fun N hN => ?_⟩
  have hL : 1 ≤ 1 + Real.log N := by linarith [Real.log_natCast_nonneg N]
  have hpD : D ^ 3 ≤ D ^ 4 := pow_le_pow_right₀ hD1 (by norm_num)
  have hpL : 1 + Real.log N ≤ (1 + Real.log N) ^ 3 := by
    simpa using pow_le_pow_right₀ hL (show 1 ≤ 3 by norm_num)
  apply le_trans _ (hcost N hN)
  calc
    _ ≤ 8 * D ^ 3 * (1 + Real.log N) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hD 3)
    _ ≤ 8 * D ^ 4 * (1 + Real.log N) ^ 3 := by gcongr


theorem single_history_budget_parameters (n : ℕ) (K C ε : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∃ D : ℝ, 0 ≤ D ∧
      (∀ q : ℕ, q ≠ 0 → (q : ℝ) ≤ Real.exp (2 * C * m) → (q.divisors.card : ℝ) ≤ D) ∧
      (∀ N V : ℕ, ∀ Δ : ℝ, (N : ℝ) ≤ Real.exp (C * m) →
        (V : ℝ) ≤ Real.exp (Δ + Real.sqrt m) →
        Real.exp (-(2 ^ n : ℕ) * Δ + K) *
          ((4 * D ^ 3 * (1 + Real.log N)) ^ (2 ^ n - 1) * (2 * (V : ℝ)) ^ (2 ^ n)) ≤
            Real.exp (ε * m)) := by
  let r : ℕ := 2 ^ n
  let δ : ℝ := ε / (2 * r)
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.two_pow_pos n
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδr : δ * r = ε / 2 := by dsimp [δ]; field_simp
  obtain ⟨M, hM⟩ := single_leaf_frequency_budget_sublinear r K (ε / 2) (by positivity)
  filter_upwards [single_frequency_budget_subexponential C δ hC hδ,
    eventually_ge_atTop M, eventually_ge_atTop (0 : ℝ)] with m hrate hm hm0
  obtain ⟨D, hD, hdiv, hcost⟩ := hrate
  have hD0 : 0 ≤ D := le_trans (by norm_num) hD
  refine ⟨D, hD0, hdiv, fun N V Δ hN hV => ?_⟩
  have hnode : (4 * D ^ 3 * (1 + Real.log N)) ^ (r - 1) ≤ Real.exp ((ε / 2) * m) := by
    calc
      _ ≤ Real.exp (δ * m) ^ (r - 1) := pow_le_pow_left₀ (by
        have := Real.log_natCast_nonneg N
        positivity) (hcost N hN) _
      _ = Real.exp ((r - 1 : ℕ) * (δ * m)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hcount : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
        have hh := mul_le_mul_of_nonneg_right hcount (mul_nonneg hδ.le hm0)
        nlinarith [hδr]
  have hleaf := hM m hm Δ V hV
  calc
    _ = (4 * D ^ 3 * (1 + Real.log N)) ^ (r - 1) *
        ((2 * (V : ℝ)) ^ r * Real.exp (-(r : ℝ) * Δ + K)) := by ring
    _ ≤ Real.exp ((ε / 2) * m) * Real.exp ((ε / 2) * m) :=
      mul_le_mul hnode hleaf (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring


theorem single_arithmetic_support_rate {Q : ℕ} [NeZero Q]
    (n : ℕ) (K C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∀ N V : ℕ, ∀ Δ : ℝ, ∀ S : Finset ℤ,
      (N : ℝ) ≤ Real.exp (C * m) →
      (V : ℝ) ≤ Real.exp (Δ + Real.sqrt m) →
      (∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N) →
      ∀ data : FrequencyTree S n → (ZMod Q)ˣ → List (ZMod Q)ˣ → Option (ArithmeticSplitData Q),
      (∀ t P past d, data t P past = some d →
        d.hasFrequencies (singleTreeNodeFrequencies S n t past.length)) →
      Real.exp (-(2 ^ n : ℕ) * Δ + K) * singleArithmeticSupportSum S V n data ≤ Real.exp (ε * m) := by
  filter_upwards [single_history_budget_parameters n K C ε hC hε] with m hm
  obtain ⟨D, hD, hdiv, hbudget⟩ := hm
  intro N V Δ S hN hV hS data hmatch
  have hdivN (q : ℕ) (hq : q ≠ 0) (hqN : q ≤ N ^ 2) : (q.divisors.card : ℝ) ≤ D := by
    apply hdiv q hq
    calc
      (q : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hqN
      _ ≤ Real.exp (C * m) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
      _ = Real.exp (2 * C * m) := by rw [← Real.exp_nat_mul]; congr 1; ring
  exact (mul_le_mul_of_nonneg_left
    (single_arithmetic_support_sum_le S N V n D hD hS hdivN data hmatch)
      (Real.exp_pos _).le).trans (hbudget N V Δ hN hV)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/HarmonicHistoryRates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical


theorem harmonic_history_support_rate (n : ℕ) (K C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∀ N V : ℕ, ∀ Δ : ℝ, ∀ P : Finset ℕ, ∀ S : Finset ℤ,
      (N : ℝ) ≤ Real.exp (C * m) →
      (V : ℝ) ≤ Real.exp (Δ + Real.sqrt m) →
      (∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N) →
      ∀ Q : FrequencyTree S n → ℕ, ∀ [_hQ : ∀ t, NeZero (Q t)],
      ∀ T : TreeLeafIndex n → Finset ℕ, ∀ h J : TreeLeafIndex n → ℕ,
      ∀ hunit : ∀ t, ∀ p : P, (p : ℕ).Coprime (Q t),
      (∀ t i, Q t ≤ 2 ^ h i) →
      (∀ i p, p ∈ T i → 2 ^ h i ≤ p ∧ p < 2 ^ (h i + J i)) →
      ∀ a C₁ L : ℝ, 0 < a → 1 ≤ L →
      (∀ i, a ≤ ∑ p ∈ T i, (p : ℝ)⁻¹) →
      (∀ i, (J i : ℝ) ≤ Real.exp (C₁ * L)) →
      ∀ data : (t : FrequencyTree S n) → (ZMod (Q t))ˣ →
        List (ZMod (Q t))ˣ → Option (ArithmeticSplitData (Q t)),
      (∀ t R past d, data t R past = some d →
        d.hasFrequencies (singleTreeNodeFrequencies S n t past.length)) →
      Real.exp (-(2 ^ n : ℕ) * Δ + K) * harmonicHistorySupportSum P S V n Q T hunit data ≤
        Real.exp ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * m) := by
  filter_upwards [single_history_budget_parameters n K C ε hC hε] with m hm
  obtain ⟨D, hD, hdiv, hbudget⟩ := hm
  intro N V Δ P S hN hV hS Q _hQ T h J hunit hsmall hrange a C₁ L ha hL hmass hJ data hmatch
  have hdivN (q : ℕ) (hq : q ≠ 0) (hqN : q ≤ N ^ 2) : (q.divisors.card : ℝ) ≤ D := by
    apply hdiv q hq
    calc
      (q : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hqN
      _ ≤ Real.exp (C * m) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
      _ = Real.exp (2 * C * m) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hs := harmonic_history_support_le P S N V n D hD hS hdivN Q T h J hunit hsmall hrange data hmatch
  have hc := harmonic_prior_product_cost_linear n T J a C₁ L ha hL hmass hJ
  have hb := hbudget N V Δ hN hV
  unfold harmonicHistorySupportSum
  calc
    _ ≤ Real.exp (-(2 ^ n : ℕ) * Δ + K) *
        ((∏ i, (∑ p ∈ T i, (p : ℝ)⁻¹)⁻¹ * (3 * J i)) *
          ((4 * D ^ 3 * (1 + Real.log N)) ^ (2 ^ n - 1) * (2 * (V : ℝ)) ^ (2 ^ n))) :=
      mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
    _ = (∏ i, (∑ p ∈ T i, (p : ℝ)⁻¹)⁻¹ * (3 * J i)) *
        (Real.exp (-(2 ^ n : ℕ) * Δ + K) *
          ((4 * D ^ 3 * (1 + Real.log N)) ^ (2 ^ n - 1) * (2 * (V : ℝ)) ^ (2 ^ n))) := by ring
    _ ≤ Real.exp ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L) * Real.exp (ε * m) :=
      mul_le_mul hc hb (by
        have := Real.log_natCast_nonneg N
        positivity) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SampledHistoryRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

theorem adaptivePivotData_history_frequencies (S : Finset ℤ) (n R k : ℕ)
    (t : FrequencyTree S n) (D : PivotDependencyScheme (2 ^ n - 1))
    (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (hfreq : ∀ i, D.frequencies i = singleTreeNodeFrequencies S n t i.val)
    (total : (ZMod (R ^ (k + 2)))ˣ) (past : List (ZMod (R ^ (k + 2)))ˣ)
    (d : ArithmeticSplitData (R ^ (k + 2)))
    (hd : adaptivePivotData n R k D hs hsR total past = some d) :
    d.hasFrequencies (singleTreeNodeFrequencies S n t past.length) := by
  by_cases hj : past.length < 2 ^ n - 1
  · have h := adaptivePivotData_frequencies n R k D hs hsR total past hj d hd
    rwa [hfreq] at h
  · simp only [adaptivePivotData, hj, dite_false] at hd
    cases hd


theorem sampled_history_square_rate (n k : ℕ) (K C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∀ N V : ℕ, ∀ Δ : ℝ, ∀ P : Finset ℕ, ∀ S : Finset ℤ,
      (N : ℝ) ≤ Real.exp (C * m) →
      (V : ℝ) ≤ Real.exp (Δ + Real.sqrt m) →
      (∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N) →
      ∀ R : FrequencyTree S n → ℕ, ∀ [_hQ : ∀ t, NeZero (R t ^ (k + 2))],
      ∀ D : FrequencyTree S n → PivotDependencyScheme (2 ^ n - 1),
      (∀ t i, (D t).depth i ≤ k) →
      ∀ _hs : ∀ t i, ((D t).frequencies i).root ≠ 0,
      ∀ _hsR : ∀ t i, ((D t).frequencies i).root.natAbs ∣ R t,
      (∀ t i, (D t).frequencies i = singleTreeNodeFrequencies S n t i.val) →
      ∀ T : TreeLeafIndex n → Finset ℕ, ∀ h J : TreeLeafIndex n → ℕ,
      ∀ hunit : ∀ t, ∀ p : P, (p : ℕ).Coprime (R t ^ (k + 2)),
      (∀ t i, R t ^ (k + 2) ≤ 2 ^ h i) →
      (∀ i p, p ∈ T i → 2 ^ h i ≤ p ∧ p < 2 ^ (h i + J i)) →
      ∀ a C₁ L : ℝ, 0 < a → 1 ≤ L →
      (∀ i, a ≤ ∑ p ∈ T i, (p : ℝ)⁻¹) →
      (∀ i, (J i : ℝ) ≤ Real.exp (C₁ * L)) →
      ∀ pivots : FrequencyTree S n → (TreeLeafIndex n → P) → Fin (2 ^ n - 1) → ℤ,
      ∀ W : FrequencyTree S n → (TreeLeafIndex n → P) → ℂ,
      (∀ t x, ‖W t x‖ ^ 2 ≤ Real.exp (-(2 ^ n : ℕ) * Δ + K) *
        frequencyLeafWeight (singleFrequencyLeaf S V) n t) →
      (∀ t x, W t x ≠ 0 →
        (sampledPrimeHistory P (R t ^ (k + 2)) n (hunit t) x (pivots t x)).valid (D t)) →
      (∑ t, ∑ x, (∏ i, primeSubsetPrior P (T i) (x i)) * ‖W t x‖ ^ 2) ≤
        Real.exp ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * m) := by
  filter_upwards [harmonic_history_support_rate n K C ε hC hε] with m hm
  intro N V Δ P S hN hV hS R _hQ D hdepth hs hsR hfreq T h J hunit hsmall hrange
    a C₁ L ha hL hmass hJ pivots W hsize hvalid
  have hb := sampled_history_square_sum_le P S V n k R D hdepth hs hsR T hunit pivots W
    (Real.exp (-(2 ^ n : ℕ) * Δ + K)) (Real.exp_pos _).le hsize hvalid
  exact hb.trans (hm N V Δ P S hN hV hS (fun t => R t ^ (k + 2)) T h J hunit hsmall hrange
    a C₁ L ha hL hmass hJ (fun t => adaptivePivotData n (R t) k (D t) (hs t) (hsR t))
    (fun t => adaptivePivotData_history_frequencies S n (R t) k t (D t) (hs t) (hsR t) (hfreq t)))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ForwardHistorySupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

def forwardNodeGiants (n : ℕ) (XL XR : ℤ) (p : Fin (2 ^ n - 1) → ℤ)
    (j : Fin (2 ^ n - 1)) : ℤ × ℤ :=
  ((historyGiantSources XL XR (preorderNodePath n j)).1.nodeValue n j p
      (historyGiantSources_known XL XR _).1,
    (historyGiantSources XL XR (preorderNodePath n j)).2.nodeValue n j p
      (historyGiantSources_known XL XR _).2)


def forwardIntegerHistory (S : Finset ℤ) (n Q : ℕ) (t : FrequencyTree S n)
    (XL XR : ℤ) (CL CR : List Bool → ℤ) (a : SampledPivotHistory n Q) : Prop :=
  ∀ j : Fin (2 ^ n - 1),
    let f := singleTreeNodeFrequencies S n t j.val
    let path := preorderNodePath n j
    let g := forwardNodeGiants n XL XR a.pivots j
    f.left * (CR path * g.2) * a.rightProduct j -
      f.right * (CL path * g.1) * a.leftProduct j = f.root * a.pivots j ∧
    IsCoprime (CR path * g.2) f.root ∧ IsCoprime (CL path * g.1) f.root

theorem forwardIntegerHistory_valid (S : Finset ℤ) (n Q : ℕ) (t : FrequencyTree S n)
    (XL XR : ℤ) (CL CR : List Bool → ℤ) (a : SampledPivotHistory n Q)
    (ha : forwardIntegerHistory S n Q t XL XR CL CR a) :
    a.valid (forwardTreeAncestorScheme S n t XL XR CL CR) := by
  constructor
  · intro j
    rw [forwardTreeAncestorScheme_left, forwardTreeAncestorScheme_right]
    exact (ha j).1
  · intro j
    rw [forwardTreeAncestorScheme_left, forwardTreeAncestorScheme_right]
    exact (ha j).2

theorem forwardTreeAncestorScheme_depth (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (XL XR : ℤ) (CL CR : List Bool → ℤ) (j : Fin (2 ^ n - 1)) :
    (forwardTreeAncestorScheme S n t XL XR CL CR).depth j ≤ n :=
  (preorderNodePath_length n j).le

theorem forwardTreeAncestorScheme_root_ne_zero (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (XL XR : ℤ) (CL CR : List Bool → ℤ) (hS : ∀ s ∈ S, s ≠ 0)
    (j : Fin (2 ^ n - 1)) :
    ((forwardTreeAncestorScheme S n t XL XR CL CR).frequencies j).root ≠ 0 :=
  hS _ (singleTreeNodeFrequencies_root_mem S n t j.val j.isLt)

theorem forwardTreeAncestorScheme_frequency_dvd (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (XL XR : ℤ) (CL CR : List Bool → ℤ) (j : Fin (2 ^ n - 1)) :
    ((forwardTreeAncestorScheme S n t XL XR CL CR).frequencies j).root.natAbs ∣
      historyFrequencyProduct S n t := by
  apply history_node_dvd_frequencyProduct S n t
  change singleTreeNodeFrequencies S n t j.val ∈ singleFrequencySplitList S n t
  rw [singleTreeNodeFrequencies, List.getD_eq_getElem _ _ (by
    simpa only [singleFrequencySplitList_length] using j.isLt)]
  exact List.getElem_mem _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingAdaptiveSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def movingSampledPivotHistory {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (n Q : ℕ) (t : FrequencyTree ℤ n)
    (small bulk : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) (XL XR : ℕ)
    (y : TreeLeafTuple (ZMod Q)ˣ n)
    (hy : treeIntegerResidues Q n
      (treeLeafMap (fun q : ℕ => (q : ℤ)) n (movingSlotValues value n bulk)) y) :
    SampledPivotHistory n Q where
  bulk := treeLeafMap (fun q : ℕ => (q : ℤ)) n (movingSlotValues value n bulk)
  residue := y
  pivots := movingGiantArray value childBound pivotBound n
    ⟨n, buildMovingSlotData n t small bulk a, XL, XR⟩ t
  compatible := hy

theorem movingSampledPivotHistory_valid {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (S : Finset ℤ) (n Q : ℕ) (t : FrequencyTree S n)
    (small bulk : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) (XL XR : ℕ)
    (y : TreeLeafTuple (ZMod Q)ˣ n)
    (hy : treeIntegerResidues Q n
      (treeLeafMap (fun q : ℕ => (q : ℤ)) n (movingSlotValues value n bulk)) y)
    (hsmall : ∀ i s, s ∈ S → IsCoprime (value i : ℤ) s)
    (hw : recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
      (movingSlotCutoff value childBound pivotBound (movingGuardedExtra value outside E)) n
      ⟨n, buildMovingSlotData n (frequencyTreeMap Subtype.val n t) small bulk a, XL, XR⟩
      (frequencyTreeMap Subtype.val n t) ≠ 0) :
    (movingSampledPivotHistory value childBound pivotBound n Q
      (frequencyTreeMap Subtype.val n t) small bulk a XL XR y hy).compensatedValid
        (movingSampleAncestorScheme value S n t small a XL XR)
        (movingSampleCompensation value n small a) := by
  exact ⟨movingSample_compensatedEquations value childBound pivotBound F
    (movingGuardedExtra value outside E) S n t small bulk a XL XR hw,
    movingSample_coefficient_units value outside childBound pivotBound F E S n t
      small bulk a XL XR hsmall hw⟩

theorem movingFrameConstants_compensation_coprime {σ : Type*} (value : σ → ℕ)
    (R : ℤ) (hsmall : ∀ i, IsCoprime (value i : ℤ) R) (n : ℕ)
    (small : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) (path : List Bool) :
    IsCoprime ((movingFrameConstants value n small a path).compensation : ℤ) R := by
  induction n generalizing path with
  | zero =>
    cases a
    change IsCoprime (1 : ℤ) R
    exact isCoprime_one_left
  | succ n ih =>
    cases a with
    | node a l r =>
      cases path with
      | nil => exact movingNaturalProduct_coprime value _ R (fun i _ => hsmall i)
      | cons b path => cases b <;> apply ih


theorem movingSample_adaptive_support {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (S : Finset ℤ) (n R : ℕ) [NeZero (R ^ (n + 2))] (t : FrequencyTree S n)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ∣ R)
    (small bulk : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) (XL XR : ℕ)
    (hsmall : ∀ i, IsCoprime (value i : ℤ) (R : ℤ))
    (y : TreeLeafTuple (ZMod (R ^ (n + 2)))ˣ n)
    (hy : treeIntegerResidues (R ^ (n + 2)) n
      (treeLeafMap (fun q : ℕ => (q : ℤ)) n (movingSlotValues value n bulk)) y)
    (hw : recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
      (movingSlotCutoff value childBound pivotBound (movingGuardedExtra value outside E)) n
      ⟨n, buildMovingSlotData n (frequencyTreeMap Subtype.val n t) small bulk a, XL, XR⟩
      (frequencyTreeMap Subtype.val n t) ≠ 0) :
    let D := movingSampleAncestorScheme value S n t small a XL XR
    let hs : ∀ i, (D.frequencies i).root ≠ 0 :=
      fun i => (hS _ (singleTreeNodeFrequencies_root_mem S n t i.val i.isLt)).1
    let hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R :=
      fun i => (hS _ (singleTreeNodeFrequencies_root_mem S n t i.val i.isLt)).2
    singleArithmeticLeafSupport n
      (compensatedAdaptiveData n R n D (movingSampleCompensation value n small a) hs hsR) y = 1 := by
  dsimp only
  let hist := movingSampledPivotHistory value childBound pivotBound n (R ^ (n + 2))
    (frequencyTreeMap Subtype.val n t) small bulk a XL XR y hy
  have hs : ∀ i s, s ∈ S → IsCoprime (value i : ℤ) s := by
    intro i s hmem
    exact (hsmall i).of_isCoprime_of_dvd_right
      (Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr (hS s hmem).2))
  apply compensatedAdaptiveData_actual_support n R n
    (movingSampleAncestorScheme value S n t small a XL XR)
    (movingSampleCompensation value n small a)
    (fun i => movingFrameConstants_compensation_coprime value R hsmall n small a _)
    (fun i => (preorderNodePath_length n i).le)
    (fun i => (hS _ (singleTreeNodeFrequencies_root_mem S n t i.val i.isLt)).1)
    (fun i => (hS _ (singleTreeNodeFrequencies_root_mem S n t i.val i.isLt)).2)
    hist
  exact movingSampledPivotHistory_valid value outside childBound pivotBound F E S n _ t
    small bulk a XL XR y hy hs hw

end Ostmann

end OAI

end
