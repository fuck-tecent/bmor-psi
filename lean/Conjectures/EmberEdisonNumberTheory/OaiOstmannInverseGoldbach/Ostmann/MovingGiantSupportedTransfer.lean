import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalAveragedTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialStatistic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkIntegrands
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkBoxReassembly

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RecursiveLeafExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate SchwartzMap FourierTransform Classical

noncomputable def transferLeafList {State : Type*} (sys : TransferHistorySystem State) :
    (n : ℕ) → State → FrequencyTree ℤ n → List ((State × ℤ) × Bool)
  | 0, σ, v => [((σ, v), true)]
  | n + 1, σ, t =>
      let P := historyPivot sys σ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
      transferLeafList sys n (sys.leftState σ P) t.2.1 ++
        (transferLeafList sys n (sys.rightState σ P) t.2.2).map (fun z => (z.1, !z.2))

theorem transferLeafList_length {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) :
    (transferLeafList sys n σ t).length = 2 ^ n := by
  induction n generalizing σ with
  | zero => rfl
  | succ n ih =>
    simp only [transferLeafList, List.length_append, List.length_map, ih]
    rw [pow_succ]
    omega

noncomputable def signedLeafValue {State : Type*} (F : State → ℤ → ℂ)
    (z : (State × ℤ) × Bool) : ℂ :=
  if z.2 then F z.1.1 z.1.2 else conj (F z.1.1 z.1.2)

theorem signedLeafValue_flip {State : Type*} (F : State → ℤ → ℂ)
    (z : (State × ℤ) × Bool) :
    signedLeafValue F (z.1, !z.2) = conj (signedLeafValue F z) := by
  rcases z with ⟨⟨σ, v⟩, b⟩
  cases b <;> simp [signedLeafValue]

theorem signedLeafProduct_flip {State : Type*} (F : State → ℤ → ℂ)
    (l : List ((State × ℤ) × Bool)) :
    ((l.map (fun z => (z.1, !z.2))).map (signedLeafValue F)).prod =
      conj ((l.map (signedLeafValue F)).prod) := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.map_cons, List.prod_cons, signedLeafValue_flip, ih, map_mul]


noncomputable def recursiveSupportFactor {State : Type*} (sys : TransferHistorySystem State)
    (leafCutoff : State → ℤ → ℝ) (cutoff : State → ℤ → ℤ → ℤ → ℝ) :
    (n : ℕ) → State → FrequencyTree ℤ n → ℝ
  | 0, σ, v => leafCutoff σ v
  | n + 1, σ, t =>
      let v := frequencyRoot n t.2.1
      let w := frequencyRoot n t.2.2
      let P := historyPivot sys σ t.1 v w
      if ValidTransferNode sys σ t.1 v w P then
        cutoff σ t.1 v w * recursiveSupportFactor sys leafCutoff cutoff n (sys.leftState σ P) t.2.1 *
          recursiveSupportFactor sys leafCutoff cutoff n (sys.rightState σ P) t.2.2
      else 0


theorem recursiveTransferWeight_leaf_expansion {State : Type*}
    (sys : TransferHistorySystem State) (F : State → ℤ → ℂ)
    (leafCutoff : State → ℤ → ℝ) (cutoff : State → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) :
    recursiveTransferWeight sys (fun σ v => (leafCutoff σ v : ℂ) * F σ v) cutoff n σ t =
      (recursiveSupportFactor sys leafCutoff cutoff n σ t : ℂ) *
        ((transferLeafList sys n σ t).map (signedLeafValue F)).prod := by
  induction n generalizing σ with
  | zero => simp [recursiveTransferWeight, recursiveSupportFactor, transferLeafList, signedLeafValue]
  | succ n ih =>
    let v := frequencyRoot n t.2.1
    let w := frequencyRoot n t.2.2
    let P := historyPivot sys σ t.1 v w
    by_cases hp : ValidTransferNode sys σ t.1 v w P
    · rw [recursiveTransferWeight_node sys _ cutoff n σ t P hp]
      simp only [recursiveSupportFactor, transferLeafList, v, w, P, hp, ite_true,
        List.map_append, List.prod_append, signedLeafProduct_flip, ih, Complex.star_def, map_mul, Complex.conj_ofReal]
      push_cast
      ring
    · simp only [recursiveTransferWeight, recursiveSupportFactor, v, w, P, hp, ite_false,
        Complex.ofReal_zero, zero_mul]


theorem recursiveFourierWeight_leaf_expansion {State : Type*}
    (sys : TransferHistorySystem State) (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (scale : State → ℝ)
    (leafCutoff : State → ℤ → ℝ) (cutoff : State → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) :
    recursiveTransferWeight sys
      (fun σ v => (leafCutoff σ v : ℂ) * normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v (scale σ))
      cutoff n σ t =
      (recursiveSupportFactor sys leafCutoff cutoff n σ t : ℂ) *
        ((transferLeafList sys n σ t).map (fun z =>
          normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ))
            (if z.2 then (z.1.2 : ℝ) else -(z.1.2 : ℝ)) (scale z.1.1))).prod := by
  rw [recursiveTransferWeight_leaf_expansion]
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro z _
  rcases z with ⟨⟨τ, v⟩, b⟩
  cases b
  · exact normalizedFourierProfile_fourier_conj ψ hreal v (scale τ)
  · rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RecursiveNodeExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

structure ReconstructedTransferNode (State : Type*) where
  state : State
  root : ℤ
  left : ℤ
  right : ℤ

namespace ReconstructedTransferNode

noncomputable def pivot {State : Type*} (sys : TransferHistorySystem State)
    (node : ReconstructedTransferNode State) : ℕ :=
  historyPivot sys node.state node.root node.left node.right

def Valid {State : Type*} (sys : TransferHistorySystem State)
    (node : ReconstructedTransferNode State) : Prop :=
  ValidTransferNode sys node.state node.root node.left node.right (node.pivot sys)

end ReconstructedTransferNode

noncomputable def transferNodeList {State : Type*} (sys : TransferHistorySystem State) :
    (n : ℕ) → State → FrequencyTree ℤ n → List (ReconstructedTransferNode State)
  | 0, _, _ => []
  | n + 1, σ, t =>
      let node : ReconstructedTransferNode State :=
        ⟨σ, t.1, frequencyRoot n t.2.1, frequencyRoot n t.2.2⟩
      node :: (transferNodeList sys n (sys.leftState σ (node.pivot sys)) t.2.1 ++
        transferNodeList sys n (sys.rightState σ (node.pivot sys)) t.2.2)

theorem transferNodeList_length {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) :
    (transferNodeList sys n σ t).length = 2 ^ n - 1 := by
  induction n generalizing σ with
  | zero => rfl
  | succ n ih =>
    simp only [transferNodeList, List.length_cons, List.length_append, ih]
    have h := Nat.one_le_two_pow (n := n)
    rw [pow_succ]
    omega


theorem validTransferHistory_reconstructed_iff {State : Type*}
    (sys : TransferHistorySystem State) (n : ℕ) (σ : State) (t : FrequencyTree ℤ (n + 1)) :
    ValidTransferHistory sys (n + 1) σ t ↔
      let P := historyPivot sys σ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
      ValidTransferNode sys σ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) P ∧
        ValidTransferHistory sys n (sys.leftState σ P) t.2.1 ∧
        ValidTransferHistory sys n (sys.rightState σ P) t.2.2 := by
  constructor
  · rintro ⟨P, hp, hl, hr⟩
    rw [hp.historyPivot_eq]
    exact ⟨hp, hl, hr⟩
  · rintro ⟨hp, hl, hr⟩
    exact ⟨_, hp, hl, hr⟩


theorem validTransferHistory_nodeList_iff {State : Type*}
    (sys : TransferHistorySystem State) (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) :
    ValidTransferHistory sys n σ t ↔ ∀ node ∈ transferNodeList sys n σ t, node.Valid sys := by
  induction n generalizing σ with
  | zero => simp [ValidTransferHistory, transferNodeList]
  | succ n ih =>
    rw [validTransferHistory_reconstructed_iff]
    simp only [transferNodeList, List.mem_cons, List.mem_append, or_imp,
      forall_and, forall_eq, ← ih]
    rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RecursiveSupportExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def transferNodeCutoff {State : Type*}
    (cutoff : State → ℤ → ℤ → ℤ → ℝ) (node : ReconstructedTransferNode State) : ℝ :=
  cutoff node.state node.root node.left node.right

noncomputable def transferLeafCutoff {State : Type*}
    (cutoff : State → ℤ → ℝ) (leaf : (State × ℤ) × Bool) : ℝ :=
  cutoff leaf.1.1 leaf.1.2

theorem transferLeafCutoff_flip {State : Type*} (c : State → ℤ → ℝ)
    (l : List ((State × ℤ) × Bool)) :
    ((l.map (fun z => (z.1, !z.2))).map (transferLeafCutoff c)).prod =
      (l.map (transferLeafCutoff c)).prod := by
  simp only [List.map_map, Function.comp_def, transferLeafCutoff]
  rfl


theorem recursiveSupportFactor_product {State : Type*}
    (sys : TransferHistorySystem State) (leafCutoff : State → ℤ → ℝ)
    (cutoff : State → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) :
    recursiveSupportFactor sys leafCutoff cutoff n σ t =
      if ValidTransferHistory sys n σ t then
        ((transferNodeList sys n σ t).map (transferNodeCutoff cutoff)).prod *
          ((transferLeafList sys n σ t).map (transferLeafCutoff leafCutoff)).prod
      else 0 := by
  induction n generalizing σ with
  | zero => simp [recursiveSupportFactor, ValidTransferHistory, transferNodeList,
      transferLeafList, transferLeafCutoff]
  | succ n ih =>
    rw [validTransferHistory_reconstructed_iff]
    simp only [recursiveSupportFactor, transferNodeList, transferLeafList,
      List.map_cons, List.prod_cons, List.map_append, List.prod_append,
      transferLeafCutoff_flip, transferNodeCutoff, ReconstructedTransferNode.pivot, ih]
    split_ifs <;> simp_all
    ring


theorem recursiveSupportFactor_nodeList {State : Type*}
    (sys : TransferHistorySystem State) (leafCutoff : State → ℤ → ℝ)
    (cutoff : State → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) :
    recursiveSupportFactor sys leafCutoff cutoff n σ t =
      if ∀ node ∈ transferNodeList sys n σ t, node.Valid sys then
        ((transferNodeList sys n σ t).map (transferNodeCutoff cutoff)).prod *
          ((transferLeafList sys n σ t).map (transferLeafCutoff leafCutoff)).prod
      else 0 := by
  rw [recursiveSupportFactor_product, validTransferHistory_nodeList_iff]
  congr 1

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RecursiveFrequencySupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

def frequencyTreeMap {A B : Type} (f : A → B) : (n : ℕ) → FrequencyTree A n → FrequencyTree B n
  | 0, x => f x
  | n + 1, x => (f x.1, frequencyTreeMap f n x.2.1, frequencyTreeMap f n x.2.2)

theorem frequencyRoot_map {A B : Type} (f : A → B) (n : ℕ) (x : FrequencyTree A n) :
    frequencyRoot n (frequencyTreeMap f n x) = f (frequencyRoot n x) := by
  cases n <;> rfl

theorem frequencyLeafWeight_map {A B : Type} (f : A → B) (W : B → ℝ)
    (n : ℕ) (x : FrequencyTree A n) :
    frequencyLeafWeight W n (frequencyTreeMap f n x) = frequencyLeafWeight (fun a => W (f a)) n x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ (· * ·) (ih x.2.1) (ih x.2.2)

theorem recursiveTransferWeight_children_nonzero {State : Type*}
    (sys : TransferHistorySystem State) (leaf : State → ℤ → ℂ)
    (cutoff : State → ℤ → ℤ → ℤ → ℝ) (n : ℕ) (σ : State)
    (t : FrequencyTree ℤ (n + 1))
    (ht : recursiveTransferWeight sys leaf cutoff (n + 1) σ t ≠ 0) :
    let P := historyPivot sys σ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
    ValidTransferNode sys σ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) P ∧
      recursiveTransferWeight sys leaf cutoff n (sys.leftState σ P) t.2.1 ≠ 0 ∧
      recursiveTransferWeight sys leaf cutoff n (sys.rightState σ P) t.2.2 ≠ 0 := by
  let P := historyPivot sys σ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
  by_cases hP : ValidTransferNode sys σ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) P
  · rw [recursiveTransferWeight_node sys leaf cutoff n σ t P hP] at ht
    refine ⟨hP, ?_, ?_⟩
    · intro hz
      change recursiveTransferWeight sys leaf cutoff n (sys.leftState σ P) t.2.1 = 0 at hz
      exact ht (by rw [hz, mul_zero, zero_mul])
    · intro hz
      change recursiveTransferWeight sys leaf cutoff n (sys.rightState σ P) t.2.2 = 0 at hz
      exact ht (by rw [hz, star_zero, mul_zero])
  · exact False.elim (ht (by simp only [recursiveTransferWeight, P, hP, ite_false]))

theorem recursiveTransferWeight_leaf_cutoff {State : Type*}
    (sys : TransferHistorySystem State) (leaf : State → ℤ → ℂ)
    (cutoff : State → ℤ → ℤ → ℤ → ℝ) (V n : ℕ)
    (hleaf : ∀ σ v, leaf σ v ≠ 0 → v.natAbs ≤ V) (σ : State) (t : FrequencyTree ℤ n)
    (ht : recursiveTransferWeight sys leaf cutoff n σ t ≠ 0) :
    frequencyLeafWeight (fun v : ℤ => if v.natAbs ≤ V then (1 : ℝ) else 0) n t = 1 := by
  induction n generalizing σ with
  | zero => exact ite_eq_left (hleaf σ t ht)
  | succ n ih =>
    obtain ⟨_, hL, hR⟩ := recursiveTransferWeight_children_nonzero sys leaf cutoff n σ t ht
    change frequencyLeafWeight _ n t.2.1 * frequencyLeafWeight _ n t.2.2 = 1
    rw [ih _ _ hL, ih _ _ hR, mul_one]


theorem recursiveTransferWeight_square_with_leaf_cutoff {State : Type*}
    (sys : TransferHistorySystem State) (leaf : State → ℤ → ℂ)
    (cutoff : State → ℤ → ℤ → ℤ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hsize : ∀ σ v, ‖leaf σ v‖ ^ 2 ≤ B)
    (hcut : ∀ σ s v w, |cutoff σ s v w| ≤ 1)
    (V : ℕ) (hleaf : ∀ σ v, leaf σ v ≠ 0 → v.natAbs ≤ V)
    (S : Finset ℤ) (n : ℕ) (σ : State) (t : FrequencyTree S n) :
    ‖recursiveTransferWeight sys leaf cutoff n σ (frequencyTreeMap Subtype.val n t)‖ ^ 2 ≤
      B ^ (2 ^ n) * frequencyLeafWeight (singleFrequencyLeaf S V) n t := by
  by_cases ht : recursiveTransferWeight sys leaf cutoff n σ (frequencyTreeMap Subtype.val n t) = 0
  · simp only [ht, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (pow_nonneg hB _) (frequencyLeafWeight_nonneg _
      (fun _ => by unfold singleFrequencyLeaf; split_ifs <;> norm_num) n t)
  · have hl := recursiveTransferWeight_leaf_cutoff sys leaf cutoff V n hleaf σ
      (frequencyTreeMap Subtype.val n t) ht
    rw [frequencyLeafWeight_map] at hl
    change frequencyLeafWeight (singleFrequencyLeaf S V) n t = 1 at hl
    rw [hl, mul_one]
    exact recursiveTransferWeight_square_le sys leaf cutoff B hB hsize hcut n σ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeArithmeticTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate


noncomputable def movingGiantOffDiagonal {A : Type*} [Fintype A]
    (I : Finset ℕ) (V U : ℕ) (L : A → ℕ) (v : A → ℤ)
    (w : ℕ → ℝ) (c : ℕ → A → ℂ) : ℂ :=
  ∑ s ∈ transferFrequencyRange V, ∑ a, ∑ b,
    if validTransferredPivot I (v a * L b - v b * L a) (s * U) then
      let p := reconstructedPivot (v a * L b - v b * L a) (s * U)
      (w p : ℂ) * c p a * conj (c p b)
    else 0


theorem movingGiantOffDiagonal_eq {A : Type*} [Fintype A]
    (I : Finset ℕ) (hI : ∀ p ∈ I, 0 < p) (U : ℕ) (hU : 0 < U)
    (B H V : ℕ) (L : A → ℕ) (v : A → ℤ) (w : ℕ → ℝ) (c : ℕ → A → ℂ)
    (hv : ∀ p ∈ I, ∀ a, c p a ≠ 0 → (v a).natAbs ≤ B)
    (hL : ∀ p ∈ I, ∀ a, c p a ≠ 0 → L a ≤ H)
    (hscale : ∀ p ∈ I, 2 * B * H ≤ V * (p * U)) :
    (∑ p ∈ I, (w p : ℂ) * pivotOffDiagonal (p * U) L v (c p)) =
      movingGiantOffDiagonal I V U L v w c := by
  have hUnz : (U : ℤ) ≠ 0 := by exact_mod_cast hU.ne'
  have he (p : ℕ) (s : ℤ) (a b : A) :
      (s ≠ 0 ∧ v a * L b - v b * L a = s * ((p * U : ℕ) : ℤ)) ↔
      (s * (U : ℤ) ≠ 0 ∧ v a * L b - v b * L a = (s * U) * p) := by
    have hmul : s * ((p * U : ℕ) : ℤ) = (s * U) * p := by push_cast; ring
    rw [hmul]
    constructor
    · rintro ⟨hs, hh⟩
      exact ⟨mul_ne_zero hs hUnz, hh⟩
    · rintro ⟨hs, hh⟩
      exact ⟨left_ne_zero_of_mul hs, hh⟩
  calc
    _ = ∑ p ∈ I, ∑ s ∈ transferFrequencyRange V, ∑ a, ∑ b,
        if s * (U : ℤ) ≠ 0 ∧ v a * L b - v b * L a = (s * U) * p
        then (w p : ℂ) * c p a * conj (c p b) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [pivotOffDiagonal_frequency_on_support (p * U) B H V
        (Nat.mul_pos (hI p hp) hU) L v (c p) (hv p hp) (hL p hp) (hscale p hp)]
      simp only [Finset.mul_sum, mul_ite, mul_zero]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [he p s a b, mul_assoc]
    _ = movingGiantOffDiagonal I V U L v w c := by
      unfold movingGiantOffDiagonal
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      exact transferred_pivot_substitution I hI _ (s * U)
        (fun p => (w p : ℂ) * c p a * conj (c p b))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingGiantTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate


theorem moving_giant_transfer {Y A : Type*} [Fintype Y] [Fintype A]
    (P I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPI : P ⊆ I)
    (hI : ∀ p ∈ I, 0 < p)
    (μ : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y) (hμmass : ∑ y, μ y = 1)
    (w : ℕ → ℝ) (hw : ∀ p ∈ I, 0 ≤ w p) (Z : ℝ) (hZ : 0 ≤ Z)
    (hmass : ∑ p : P, Z * w p / (p : ℝ) = 1)
    (U : Y → ℕ) (hU : ∀ y, 0 < U y)
    (row : ∀ y, (p : P) → Fin ((p : ℕ) * U y) → ℂ)
    (hrow : ∀ y p, (∑ t, ‖row y p t‖ ^ 2) ≤ (p : ℕ) * (U y : ℝ))
    (L : Y → A → ℕ) (v : Y → A → ℤ) (c : Y → ℕ → A → ℂ)
    (hcoprime : ∀ y p, p ∈ I → ∀ a, c y p a ≠ 0 → (L y a).Coprime (p * U y))
    (N H V : ℕ)
    (hv : ∀ y p, p ∈ I → ∀ a, c y p a ≠ 0 → (v y a).natAbs ≤ N)
    (hL : ∀ y p, p ∈ I → ∀ a, c y p a ≠ 0 → L y a ≤ H)
    (hscale : ∀ y, μ y ≠ 0 → ∀ p, p ∈ I → 2 * N * H ≤ V * (p * U y)) :
    ‖∑ y, (μ y : ℂ) * ∑ p : P, ((Z * w p / (p : ℝ) : ℝ) : ℂ) *
      ∑ a, row y p (positiveIntegerPivotKey _
        (Nat.mul_pos (hP p p.property).pos (hU y)) (L y a) (v y a)) * c y p a‖ ^ 2 ≤
      Z * ((∑ y, μ y * (U y : ℝ) *
        ∑ p ∈ I, w p * (pivotDiagonal (L y) (v y) (c y p)).re) +
        (∑ y, ((μ y * (U y : ℝ) : ℝ) : ℂ) *
          movingGiantOffDiagonal I V (U y) (L y) (v y) w (c y)).re) := by
  let B : ∀ y p, Fin (p * U y) → ℂ := fun y p =>
    if hp : 0 < p * U y then
      groupedCoefficient (fun a => positiveIntegerPivotKey _ hp (L y a) (v y a)) (c y p)
    else fun _ => 0
  have ht := moving_prime_row_transfer P I hP hPI μ hμ hμmass w hw Z hZ hmass U row B hrow
  have hleft : (∑ y, (μ y : ℂ) * ∑ p : P, ((Z * w p / (p : ℝ) : ℝ) : ℂ) *
      ∑ t, row y p t * B y p t) =
      ∑ y, (μ y : ℂ) * ∑ p : P, ((Z * w p / (p : ℝ) : ℝ) : ℂ) *
      ∑ a, row y p (positiveIntegerPivotKey _
        (Nat.mul_pos (hP p p.property).pos (hU y)) (L y a) (v y a)) * c y p a := by
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    simp only [B, dite_eq_left (Nat.mul_pos (hP p p.property).pos (hU y))]
    exact (pivot_residue_grouping _ (row y p) (c y p)).symm
  rw [hleft] at ht
  apply ht.trans_eq
  congr 1
  have hs (y : Y) (hy : μ y ≠ 0) :
      (∑ p ∈ I, w p * ∑ t, ‖B y p t‖ ^ 2) =
        (∑ p ∈ I, w p * (pivotDiagonal (L y) (v y) (c y p)).re) +
          (movingGiantOffDiagonal I V (U y) (L y) (v y) w (c y)).re := by
    have hsplit (p : ℕ) (hp : p ∈ I) : (∑ t, ‖B y p t‖ ^ 2) =
        (pivotDiagonal (L y) (v y) (c y p)).re +
        (pivotOffDiagonal (p * U y) (L y) (v y) (c y p)).re := by
      have hpU := Nat.mul_pos (hI p hp) (hU y)
      let : NeZero (p * U y) := ⟨hpU.ne'⟩
      simpa only [B, dite_eq_left hpU, positiveIntegerPivotKey] using
        pivot_square_split_on_support (p * U y) (L y) (v y) (c y p) (hcoprime y p hp)
    calc
      _ = ∑ p ∈ I, w p * ((pivotDiagonal (L y) (v y) (c y p)).re +
          (pivotOffDiagonal (p * U y) (L y) (v y) (c y p)).re) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [hsplit p hp]
      _ = (∑ p ∈ I, w p * (pivotDiagonal (L y) (v y) (c y p)).re) +
          (∑ p ∈ I, (w p : ℂ) * pivotOffDiagonal (p * U y) (L y) (v y) (c y p)).re := by
        simp only [mul_add, Finset.sum_add_distrib, Complex.re_sum,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      _ = _ := by rw [movingGiantOffDiagonal_eq I hI (U y) (hU y) N H V
        (L y) (v y) w (c y) (hv y) (hL y) (hscale y hy)]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : μ y = 0
  · simp only [hy, zero_mul, zero_add]
  · rw [hs y hy, mul_add]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingGiantSupportedTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate


theorem moving_giant_transfer_on_prior {Y A : Type*} [Fintype Y] [Fintype A]
    (P I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPI : P ⊆ I)
    (hI : ∀ p ∈ I, 0 < p)
    (μ : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y) (hμmass : ∑ y, μ y = 1)
    (w : ℕ → ℝ) (hw : ∀ p ∈ I, 0 ≤ w p) (Z : ℝ) (hZ : 0 ≤ Z)
    (hmass : ∑ p : P, Z * w p / (p : ℝ) = 1)
    (U : Y → ℕ) (hU : ∀ y, 0 < U y)
    (row : ∀ y, (p : P) → Fin ((p : ℕ) * U y) → ℂ)
    (hrow : ∀ y p, (∑ t, ‖row y p t‖ ^ 2) ≤ (p : ℕ) * (U y : ℝ))
    (L : Y → A → ℕ) (v : Y → A → ℤ) (c : Y → ℕ → A → ℂ)
    (hcoprime : ∀ y p, p ∈ I → ∀ a, c y p a ≠ 0 → (L y a).Coprime (p * U y))
    (N H V : ℕ)
    (hv : ∀ y p, p ∈ I → ∀ a, c y p a ≠ 0 → (v y a).natAbs ≤ N)
    (hL : ∀ y, μ y ≠ 0 → ∀ p, p ∈ I → ∀ a, c y p a ≠ 0 → L y a ≤ H)
    (hscale : ∀ y, μ y ≠ 0 → ∀ p, p ∈ I → 2 * N * H ≤ V * (p * U y)) :
    ‖∑ y, (μ y : ℂ) * ∑ p : P, ((Z * w p / (p : ℝ) : ℝ) : ℂ) *
      ∑ a, row y p (positiveIntegerPivotKey _
        (Nat.mul_pos (hP p p.property).pos (hU y)) (L y a) (v y a)) * c y p a‖ ^ 2 ≤
      Z * ((∑ y, μ y * (U y : ℝ) *
        ∑ p ∈ I, w p * (pivotDiagonal (L y) (v y) (c y p)).re) +
        (∑ y, ((μ y * (U y : ℝ) : ℝ) : ℂ) *
          movingGiantOffDiagonal I V (U y) (L y) (v y) w (c y)).re) := by
  let B : ∀ y p, Fin (p * U y) → ℂ := fun y p =>
    if hp : 0 < p * U y then
      groupedCoefficient (fun a => positiveIntegerPivotKey _ hp (L y a) (v y a)) (c y p)
    else fun _ => 0
  have ht := moving_prime_row_transfer P I hP hPI μ hμ hμmass w hw Z hZ hmass U row B hrow
  have hleft : (∑ y, (μ y : ℂ) * ∑ p : P, ((Z * w p / (p : ℝ) : ℝ) : ℂ) *
      ∑ t, row y p t * B y p t) =
      ∑ y, (μ y : ℂ) * ∑ p : P, ((Z * w p / (p : ℝ) : ℝ) : ℂ) *
      ∑ a, row y p (positiveIntegerPivotKey _
        (Nat.mul_pos (hP p p.property).pos (hU y)) (L y a) (v y a)) * c y p a := by
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    simp only [B, dite_eq_left (Nat.mul_pos (hP p p.property).pos (hU y))]
    exact (pivot_residue_grouping _ (row y p) (c y p)).symm
  rw [hleft] at ht
  apply ht.trans_eq
  congr 1
  have hs (y : Y) (hy : μ y ≠ 0) :
      (∑ p ∈ I, w p * ∑ t, ‖B y p t‖ ^ 2) =
        (∑ p ∈ I, w p * (pivotDiagonal (L y) (v y) (c y p)).re) +
          (movingGiantOffDiagonal I V (U y) (L y) (v y) w (c y)).re := by
    have hsplit (p : ℕ) (hp : p ∈ I) : (∑ t, ‖B y p t‖ ^ 2) =
        (pivotDiagonal (L y) (v y) (c y p)).re +
        (pivotOffDiagonal (p * U y) (L y) (v y) (c y p)).re := by
      have hpU := Nat.mul_pos (hI p hp) (hU y)
      let : NeZero (p * U y) := ⟨hpU.ne'⟩
      simpa only [B, dite_eq_left hpU, positiveIntegerPivotKey] using
        pivot_square_split_on_support (p * U y) (L y) (v y) (c y p) (hcoprime y p hp)
    calc
      _ = ∑ p ∈ I, w p * ((pivotDiagonal (L y) (v y) (c y p)).re +
          (pivotOffDiagonal (p * U y) (L y) (v y) (c y p)).re) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [hsplit p hp]
      _ = (∑ p ∈ I, w p * (pivotDiagonal (L y) (v y) (c y p)).re) +
          (∑ p ∈ I, (w p : ℂ) * pivotOffDiagonal (p * U y) (L y) (v y) (c y p)).re := by
        simp only [mul_add, Finset.sum_add_distrib, Complex.re_sum,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      _ = _ := by rw [movingGiantOffDiagonal_eq I hI (U y) (hU y) N H V
        (L y) (v y) w (c y) (hv y) (hL y hy) (hscale y hy)]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : μ y = 0
  · simp only [hy, zero_mul, zero_add]
  · rw [hs y hy, mul_add]

end Ostmann

end OAI

end
