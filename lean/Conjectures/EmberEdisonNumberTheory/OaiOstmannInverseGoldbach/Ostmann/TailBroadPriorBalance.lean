import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSelectedPrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingIntegerRanges
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingTemplateSymmetrizedDiagonal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BalancedHalfInitialStatistic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalPairDecay
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialMovingAverage
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailPairDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.UniformTailStability
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.NaturalPrimeSupportSieve
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterLogDerivativeSeparated
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialHalfLogSlots.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem initialHalfBulkProduct_eq_prod {P : Type*} (value : P → ℕ)
    (b d : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (n : ℕ)
    (slot : TreeLeafIndex n × Fin (b + b) → P) :
    initialHalfBulkProduct value b d cb cd sl sr n slot =
      ∏ j : TreeLeafIndex n, initialHalfBulkWeight value b d cb cd sl sr (fun i => slot (j, i)) := by
  induction n with
  | zero =>
    change _ = ∏ j : Unit, initialHalfBulkWeight value b d cb cd sl sr (fun i => slot (j, i))
    simp only [Fintype.prod_unique, initialHalfBulkProduct]
  | succ n ih =>
    change initialHalfBulkProduct value b d cb cd sl sr n (fun j => slot (.inl j.1, j.2)) *
      initialHalfBulkProduct value b d cb cd sl sr n (fun j => slot (.inr j.1, j.2)) =
      ∏ j : TreeLeafIndex n ⊕ TreeLeafIndex n,
        initialHalfBulkWeight value b d cb cd sl sr (fun i => slot (j, i))
    rw [Fintype.prod_sum_type, ih, ih]

theorem initialLogSumWeight_eq_cutoff {P : Type*} (value : P → ℕ)
    (hvalue : ∀ p, 0 < value p) (b : ℕ) (cb : ℝ) (x : Fin b → P) :
    initialLogSumWeight value cb x =
      bulkLogCutoffWeight (fun p => (value p : ℝ)) cb (List.ofFn x) := by
  have hp : 0 < ∏ i, (value (x i) : ℝ) :=
    Finset.prod_pos (fun i _ => by exact_mod_cast hvalue (x i))
  unfold bulkLogCutoffWeight realSlotProduct
  rw [List.map_ofFn, List.prod_ofFn]
  unfold positiveLogCutoff
  simp only [Function.comp_def]
  rw [ite_eq_left hp, Real.log_prod (fun i _ => by exact_mod_cast (hvalue (x i)).ne')]
  rfl

noncomputable def initialHalfBulkLeaves {B : Type*} (n b : ℕ)
    (slot : TreeLeafIndex n × Fin (b + b) → B) (side : Bool) : TreeLeafTuple (List B) n :=
  bulkSlotLeaves n b (fun j => slot (j.1, if side then Fin.natAdd b j.2 else j.2.castAdd b))

noncomputable def initialHalfLogSlots {B : Type*} (n b : ℕ)
    (slot : TreeLeafIndex n × Fin (b + b) → B) : Fin (2 ^ n + 2 ^ n) → List B :=
  movingBulkPairedCutoffSlots n (initialHalfBulkLeaves n b slot)

theorem initialHalfLogSlots_length {B : Type*} (n b : ℕ)
    (slot : TreeLeafIndex n × Fin (b + b) → B) (j : Fin (2 ^ n + 2 ^ n)) :
    (initialHalfLogSlots n b slot j).length ≤ b :=
  movingBulkPairedCutoffSlots_length n b _ (fun _ => bulkSlotLeaves_length n b _) j

theorem initialHalfBulkProduct_log_slots {P : Type*} (value : P → ℕ)
    (hvalue : ∀ p, 0 < value p) (b d : ℕ) (cb cd : ℝ) (sl sr : Fin d → P)
    (n : ℕ) (slot : TreeLeafIndex n × Fin (b + b) → P) :
    initialHalfBulkProduct value b d cb cd sl sr n slot =
      (initialLogSumWeight value cd sl * initialLogSumWeight value cd sr) ^ (2 ^ n) *
      ∏ j, bulkLogCutoffWeight (fun p => (value p : ℝ)) cb (initialHalfLogSlots n b slot j) := by
  rw [initialHalfBulkProduct_eq_prod]
  unfold initialHalfLogSlots
  rw [movingBulkPairedCutoffSlots_product]
  simp only [initialHalfBulkLeaves, treeLeafProduct_eq_prod, treeLeafTupleEquiv_map,
    bulkSlotLeaves, Equiv.apply_symm_apply, Bool.false_eq_true, ↓reduceIte]
  simp_rw [← initialLogSumWeight_eq_cutoff value hvalue]
  simp only [initialHalfBulkWeight, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, card_treeLeafIndex, mul_pow]
  ring

noncomputable def initialPairedHalfLogSlots {B : Type*} (n b : ℕ)
    (slot : Bool → TreeLeafIndex n × Fin (b + b) → B) :
    Fin ((2 ^ n + 2 ^ n) + (2 ^ n + 2 ^ n)) → List B :=
  Fin.append (initialHalfLogSlots n b (slot false)) (initialHalfLogSlots n b (slot true))

theorem initialPairedHalfLogSlots_length {B : Type*} (n b : ℕ)
    (slot : Bool → TreeLeafIndex n × Fin (b + b) → B)
    (j : Fin ((2 ^ n + 2 ^ n) + (2 ^ n + 2 ^ n))) :
    (initialPairedHalfLogSlots n b slot j).length ≤ b := by
  refine Fin.addCases ?_ ?_ j <;> intro i
  · simpa only [initialPairedHalfLogSlots, Fin.append_left] using
      initialHalfLogSlots_length n b (slot false) i
  · simpa only [initialPairedHalfLogSlots, Fin.append_right] using
      initialHalfLogSlots_length n b (slot true) i

theorem initialHalfBulkProduct_pair_log_slots {P : Type*} (value : P → ℕ)
    (hvalue : ∀ p, 0 < value p) (b d : ℕ) (cb cd : ℝ) (sl sr : Fin d → P)
    (n : ℕ) (slot : Bool → TreeLeafIndex n × Fin (b + b) → P) :
    (initialHalfBulkProduct value b d cb cd sl sr n (slot false) : ℂ) *
      star (initialHalfBulkProduct value b d cb cd sl sr n (slot true) : ℂ) =
    ((initialLogSumWeight value cd sl * initialLogSumWeight value cd sr) ^
      (2 ^ n + 2 ^ n) : ℝ) *
      ((∏ j, bulkLogCutoffWeight (fun p => (value p : ℝ)) cb
        (initialPairedHalfLogSlots n b slot j) : ℝ) : ℂ) := by
  rw [initialHalfBulkProduct_log_slots value hvalue b d cb cd sl sr n (slot false),
    initialHalfBulkProduct_log_slots value hvalue b d cb cd sl sr n (slot true)]
  simp only [initialPairedHalfLogSlots, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Complex.ofReal_mul, Complex.star_def, map_mul, Complex.conj_ofReal, pow_add]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialHalfLogMap.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

theorem initialHalfBulkLeaves_map {B C : Type*} (g : B → C) (n b : ℕ)
    (slot : TreeLeafIndex n × Fin (b + b) → B) (side : Bool) :
    initialHalfBulkLeaves n b (g ∘ slot) side =
      treeLeafMap (List.map g) n (initialHalfBulkLeaves n b slot side) := by
  unfold initialHalfBulkLeaves
  rw [bulkSlotLeaves_map]
  rfl

theorem initialHalfLogSlots_map {B C : Type*} (g : B → C) (n b : ℕ)
    (slot : TreeLeafIndex n × Fin (b + b) → B) (j : Fin (2 ^ n + 2 ^ n)) :
    initialHalfLogSlots n b (g ∘ slot) j = (initialHalfLogSlots n b slot j).map g := by
  unfold initialHalfLogSlots
  have he : initialHalfBulkLeaves n b (g ∘ slot) =
      fun side => treeLeafMap (List.map g) n (initialHalfBulkLeaves n b slot side) := by
    funext side
    exact initialHalfBulkLeaves_map g n b slot side
  rw [he]
  exact movingBulkPairedCutoffSlots_map n (initialHalfBulkLeaves n b slot) g j

theorem initialPairedHalfLogSlots_map {B C : Type*} (g : B → C) (n b : ℕ)
    (slot : Bool → TreeLeafIndex n × Fin (b + b) → B)
    (j : Fin ((2 ^ n + 2 ^ n) + (2 ^ n + 2 ^ n))) :
    initialPairedHalfLogSlots n b (fun side => g ∘ slot side) j =
      (initialPairedHalfLogSlots n b slot j).map g := by
  refine Fin.addCases ?_ ?_ j <;> intro i
  · simpa only [initialPairedHalfLogSlots, Fin.append_left] using
      initialHalfLogSlots_map g n b (slot false) i
  · simpa only [initialPairedHalfLogSlots, Fin.append_right] using
      initialHalfLogSlots_map g n b (slot true) i

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingCoefficientPair.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingOriginalCoefficientPair_initial_halves {P J : Type} [Fintype P]
    (value : P → ℕ) (hvalue : ∀ p, 0 < value p)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (q : J → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset J) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n a : ℕ) (s : ℤ)
    (small : TreeLeafTuple (List P) n) (slot : Bool → TreeLeafIndex n × Fin (b + b) → P)
    (hsmall : MovingLeafLengthEq n small a) (hlen : a + 4 * n = r + r) (XL XR : ℕ) :
    let plain := fun side => movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (fun _ s => if s = 0 then 0 else 1) g Dq S ψ X lo hi)
      φ G n s small (bulkSlotLeaves n (b + b) (slot side)) XL XR
    let weighted := fun side => movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (initialMovingDataCutoff value b d r cb cd sl sr fallback)
        g Dq S ψ X lo hi) φ G n s small (bulkSlotLeaves n (b + b) (slot side)) XL XR
    weighted false * star (weighted true) =
      ((initialLogSumWeight value cd sl * initialLogSumWeight value cd sr) ^
        (2 ^ n + 2 ^ n) : ℝ) *
      ((∏ j, bulkLogCutoffWeight (fun p => (value p : ℝ)) cb
        (initialPairedHalfLogSlots n b slot j) : ℝ) : ℂ) *
      (plain false * star (plain true)) := by
  dsimp only
  rw [movingFrequencyCoefficient_original_initial_halves value b d r cb cd sl sr fallback
    q g Dq S ψ X lo hi outside μ childBound pivotBound V φ G n a s small (slot false) hsmall hlen XL XR,
    movingFrequencyCoefficient_original_initial_halves value b d r cb cd sl sr fallback
    q g Dq S ψ X lo hi outside μ childBound pivotBound V φ G n a s small (slot true) hsmall hlen XL XR,
    star_mul]
  have hp := initialHalfBulkProduct_pair_log_slots value hvalue b d cb cd sl sr n slot
  let C := fun side => movingFrequencyCoefficient value outside μ childBound pivotBound V
    (movingOriginalLeaf value q (fun _ s => if s = 0 then 0 else 1) g Dq S ψ X lo hi)
    φ G n s small (bulkSlotLeaves n (b + b) (slot side)) XL XR
  calc
    _ = ((initialHalfBulkProduct value b d cb cd sl sr n (slot false) : ℂ) *
        star (initialHalfBulkProduct value b d cb cd sl sr n (slot true) : ℂ)) *
        (C false * star (C true)) := by dsimp only [C]; ring
    _ = _ := by rw [hp]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedCompensationPrior.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def selectedCompensationPrior (A B : Set ℕ) (N : ℕ) (X : ℝ)
    (hi : ℕ) (D P : Finset ℕ) (centers : List ℕ) (n : ℕ) : P → ℝ :=
  primeSubsetPrior P (selectedTailCellPrimes A B N X hi D ((centers.drop n).headD 0))

noncomputable def selectedCompensationCenter (centers : List ℕ) (n : ℕ) : ℝ :=
  ((centers.drop n).headD 0 : ℕ) + 1

theorem selectedCompensationPrior_nonneg (A B : Set ℕ) (N : ℕ) (X : ℝ)
    (hi : ℕ) (D P : Finset ℕ) (centers : List ℕ) (n : ℕ) (q : P) :
    0 ≤ selectedCompensationPrior A B N X hi D P centers n q :=
  primeSubsetPrior_nonneg P _ q


theorem selectedCompensationPrior_lower (A B : Set ℕ) (N : ℕ) (X : ℝ)
    (hi : ℕ) (D P : Finset ℕ) (centers : List ℕ) (n : ℕ) (q : P)
    (hq : selectedCompensationPrior A B N X hi D P centers n q ≠ 0) :
    Real.exp (selectedCompensationCenter centers n - 1) ≤ (q : ℝ) := by
  have hp := primeSubsetPrior_support P _ q hq
  have hc := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  have hb := (mem_primeLogCellSet_iff.mp hc).2.2.1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (mem_primeLogCellSet_iff.mp hc).1.pos
  have he := (Real.lt_log_iff_exp_lt hq0).mp hb
  simpa only [selectedCompensationCenter, add_sub_cancel_right] using he.le

theorem selectedCompensationPrior_properties
    {A B : Set ℕ} {N hi : ℕ} {a C L X target : ℝ} {D P : Finset ℕ}
    {centers : List ℕ} {n : ℕ}
    (h : SelectedSmallTailCell A B N a C L X hi D target ((centers.drop n).headD 0))
    (hsub : selectedTailCellPrimes A B N X hi D ((centers.drop n).headD 0) ⊆ P) :
    (∑ q : P, selectedCompensationPrior A B N X hi D P centers n q) = 1 ∧
      (∀ q : P, (q : ℝ) * selectedCompensationPrior A B N X hi D P centers n q ≤ Real.exp (2 * L)) ∧
      (∀ q : P, selectedCompensationPrior A B N X hi D P centers n q ≠ 0 →
        (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N q) ∧
          residueDensity (tailDensityMask A N q) ≤ 2 / 3) := by
  have hh := h.prior_properties P hsub
  exact ⟨hh.1, hh.2.2.1, hh.2.2.2.2⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledCellSteps.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

theorem scheduledRegularPrior_restore {A : Type} (cell : ℕ → A → ℝ)
    (bulk : A → ℝ) (top c : ℕ) (cs : List ℕ) (n m : ℕ) :
    scheduledRegularPrior cell bulk top (c :: cs) n m =
      movingTemplateRestoredPrior n (scheduledSmallLength cs) m (cell c)
        (scheduledRegularPrior cell bulk top cs n m) := by
  funext i
  rcases i with ⟨j, i | i⟩
  · refine Fin.addCases (fun t => ?_) (fun t => ?_) i
    · simp only [scheduledRegularPrior, scheduledSmallCell, movingTemplateRestoredPrior,
        movingReverseTemplate, Equiv.coe_fn_symm_mk, Sum.elim_inl, Fin.addCases_left]
      exact congrArg cell (Fin.append_left _ _ t)
    · simp only [scheduledRegularPrior, scheduledSmallCell, movingTemplateRestoredPrior,
        movingReverseTemplate, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr,
        Fin.addCases_right]
      exact congrArg cell (Fin.append_right _ _ t)
  · rfl

theorem scheduledRegularPrior_doubled {A : Type} (cell : ℕ → A → ℝ)
    (bulk : A → ℝ) (top : ℕ) (cs : List ℕ) (n m : ℕ) :
    movingTemplateDoubledPrior n (scheduledSmallLength cs) m
      (scheduledRegularPrior cell bulk top cs n m) =
      scheduledRegularPrior cell bulk top cs (n + 1) m := rfl

theorem drop_eq_headD_cons {A : Type} (cs : List A) (fallback : A) (n : ℕ)
    (hn : n < cs.length) :
    cs.drop n = (cs.drop n).headD fallback :: cs.drop (n + 1) := by
  induction cs generalizing n with
  | nil => simp at hn
  | cons c cs ih =>
    cases n with
    | zero => simp
    | succ n =>
      simpa only [List.drop_succ_cons] using ih n (by simpa using hn)

theorem scheduledSmallLength_drop_step (cs : List ℕ) (n : ℕ) (hn : n < cs.length) :
    scheduledSmallLength (cs.drop n) = 4 + scheduledSmallLength (cs.drop (n + 1)) := by
  conv_lhs => rw [drop_eq_headD_cons cs 0 n hn]
  rfl

theorem initial_scheduled_length (top : ℕ) (cs : List ℕ) :
    (initialSmallCellList top cs).length + (initialSmallCellList top cs).length =
      scheduledSmallLength cs := by
  rw [initialSmallCellList_length, scheduledSmallLength_eq]
  omega

theorem scheduled_drop_length_balance (top : ℕ) (cs : List ℕ) (n : ℕ)
    (hn : n < cs.length) :
    4 + scheduledSmallLength (cs.drop (n + 1)) + 4 * n =
      (initialSmallCellList top cs).length + (initialSmallCellList top cs).length := by
  rw [scheduledSmallLength_eq, List.length_drop, initialSmallCellList_length]
  omega

theorem scheduled_selected_prior (A B : Set ℕ) (N : ℕ) (X : ℝ) (hi : ℕ)
    (D P : Finset ℕ) (Qb : Finset ℕ) (top : ℕ) (cs : List ℕ) (n m : ℕ)
    (hn : n < cs.length) :
    HEq (scheduledRegularPrior
      (fun j => primeSubsetPrior P (selectedTailCellPrimes A B N X hi D j))
      (primeSubsetPrior P Qb) top (cs.drop n) n m)
      (movingTemplateRestoredPrior n (scheduledSmallLength (cs.drop (n + 1))) m
          (selectedCompensationPrior A B N X hi D P cs n)
          (scheduledRegularPrior
            (fun j => primeSubsetPrior P (selectedTailCellPrimes A B N X hi D j))
            (primeSubsetPrior P Qb) top (cs.drop (n + 1)) n m)) := by
  unfold selectedCompensationPrior
  rw [drop_eq_headD_cons cs 0 n hn]
  simp only [List.headD_cons]
  exact heq_of_eq (scheduledRegularPrior_restore _ _ _ _ _ _ _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledCellGap.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def scheduledSmallLower (top : ℕ) (cs : List ℕ) (n : ℕ)
    (i : TreeLeafIndex n × Fin (scheduledSmallLength cs)) : ℝ :=
  (scheduledSmallCell top cs i.2 : ℝ) - 1

theorem scheduledSmallCell_lower_sum (top : ℕ) (cs : List ℕ) :
    (∑ i : Fin (scheduledSmallLength cs), ((scheduledSmallCell top cs i : ℝ) - 1)) =
      6 * ((top : ℝ) - 1) + 4 * (cs.map (fun c : ℕ => (c : ℝ) - 1)).sum := by
  induction cs with
  | nil =>
    change (∑ _ : Fin 6, ((top : ℝ) - 1)) = _
    norm_num [Fin.sum_univ_succ]
    ring
  | cons c cs ih =>
    change (∑ i : Fin (4 + scheduledSmallLength cs),
      (((Fin.append (fun _ : Fin 4 => c) (scheduledSmallCell top cs) i : ℕ) : ℝ) - 1)) = _
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ih, List.map_cons, List.sum_cons]
    push_cast
    ring

theorem scheduledSmallLower_sum (top : ℕ) (cs : List ℕ) (n : ℕ) :
    (∑ i, scheduledSmallLower top cs n i) =
      (2 ^ n : ℕ) * (6 * ((top : ℝ) - 1) +
        4 * (cs.map (fun c : ℕ => (c : ℝ) - 1)).sum) := by
  simp only [scheduledSmallLower, Fintype.sum_prod_type]
  rw [scheduledSmallCell_lower_sum]
  simp only [Finset.sum_const, Finset.card_univ, card_treeLeafIndex, nsmul_eq_mul]

theorem list_sum_sub_one (cs : List ℝ) :
    (cs.map (fun c => c - 1)).sum = cs.sum - cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp only [List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, ih]; ring

theorem sum_le_four_of_forall₂ {cs ts : List ℝ}
    (h : List.Forall₂ (fun c t => t ≤ 4 * c) cs ts) : ts.sum ≤ 4 * cs.sum := by
  induction h with
  | nil => simp
  | cons h hrest ih => simp only [List.sum_cons]; linarith

theorem scheduledSmallLower_sum_eq (top : ℕ) (cs : List ℕ) (n : ℕ) :
    (∑ i, scheduledSmallLower top cs n i) =
      ∑ i, movingCellLower n
        (movingSmallCellCenters (List.replicate 6 (top : ℝ))
          (cs.map (fun c : ℕ => (c : ℝ)))) i := by
  rw [scheduledSmallLower_sum, movingCellLower_sum, list_sum_sub_one,
    movingSmallCellCenters_sum, movingSmallCellCenters_length, List.sum_replicate,
    List.length_replicate, List.length_map]
  have hs : (cs.map (fun c : ℕ => (c : ℝ) - 1)).sum =
      (cs.map (fun c : ℕ => (c : ℝ))).sum - cs.length := by
    simpa only [List.map_map, Function.comp_def, List.length_map] using
      list_sum_sub_one (cs.map (fun c : ℕ => (c : ℝ)))
  rw [hs]
  push_cast
  ring

theorem selected_scheduled_cell_diagonal_gap
    {A B : Set ℕ} {N hi top pivot : ℕ} {a C L X J cb w cg BD Bz : ℝ}
    {D : Finset ℕ} {centers : List ℕ} {targets : List ℝ} (k n : ℕ)
    (hL : 1 ≤ L) (hX : 0 < X) (hXupper : X ≤ Real.exp L)
    (hk : 1024 * tailCellLinearRate a C + 52 ≤ (k : ℝ) ^ 4)
    (hcount : (7 + 4 * centers.length : ℕ) ≤ L)
    (hcg : cg ≤ (91 / 100 : ℝ) * L)
    (htop : SelectedSmallTailCell A B N a C L X hi D ((J - cb) / 6) top)
    (hpivot : SelectedSmallTailCell A B N a C L X hi D (w / 4) pivot)
    (hcenters : List.Forall₂
      (fun j t => SelectedSmallTailCell A B N a C L X hi D (t / 4) j) centers targets)
    (hbalance : (2 ^ n : ℕ) * w = (2 ^ n : ℕ) * (J + targets.sum) -
      spectatorStepGap BD Bz ((k : ℝ) ^ 4) (2 ^ n : ℕ) (spectatorBulkCount k L)) :
    2 * cg + 1 + ((2 ^ n : ℕ) * 4) * ((pivot : ℝ) + 1) -
        ((∑ i, scheduledSmallLower top centers n i) + (2 ^ n : ℕ) * (cb - 1)) ≤
      -spectatorStepGap (BD - 1) Bz ((k : ℝ) ^ 4) (2 ^ n : ℕ)
        (spectatorBulkCount k L) := by
  rw [scheduledSmallLower_sum_eq]
  exact selected_cell_diagonal_gap k n hL hX hXupper hk hcount hcg htop hpivot
    hcenters hbalance

theorem selected_scheduled_initial_diagonal_gap
    {A B : Set ℕ} {N hi top pivot : ℕ} {a C L X J cb w cg BD Bz : ℝ}
    {D : Finset ℕ} {centers : List ℕ} {targets : List ℝ} (k n : ℕ)
    (hL : 1 ≤ L) (hX : 0 < X) (hXupper : X ≤ Real.exp L)
    (hk : 1024 * tailCellLinearRate a C + 52 ≤ (k : ℝ) ^ 4)
    (hcount : (8 + 4 * centers.length : ℕ) ≤ L)
    (hcg : cg ≤ (91 / 100 : ℝ) * L)
    (htop : SelectedSmallTailCell A B N a C L X hi D ((J - 2 * cb) / 6) top)
    (hpivot : SelectedSmallTailCell A B N a C L X hi D (w / 4) pivot)
    (hcenters : List.Forall₂
      (fun j t => SelectedSmallTailCell A B N a C L X hi D (t / 4) j) centers targets)
    (hbalance : (2 ^ n : ℕ) * w = (2 ^ n : ℕ) * (J + targets.sum) -
      spectatorStepGap BD Bz ((k : ℝ) ^ 4) (2 ^ n : ℕ) (spectatorBulkCount k L)) :
    2 * cg + 1 + ((2 ^ n : ℕ) * 4) * ((pivot : ℝ) + 1) -
        ((∑ i, scheduledSmallLower top centers n i) + (2 ^ n : ℕ) * (2 * cb - 2)) ≤
      -spectatorStepGap (BD - 1) Bz ((k : ℝ) ^ 4) (2 ^ n : ℕ)
        (spectatorBulkCount k L) := by
  have hr : (0 : ℝ) ≤ (2 ^ n : ℕ) := Nat.cast_nonneg _
  have ht : J ≤ 6 * (top : ℝ) + 2 * cb := by linarith [htop.1]
  have hc : targets.sum ≤ 4 * (centers.map (fun j : ℕ => (j : ℝ))).sum := by
    exact sum_le_four_of_forall₂ (selected_centers_lower hcenters)
  have hlower : (2 ^ n : ℕ) * (J + targets.sum) -
      (8 + 4 * centers.length : ℕ) * (2 ^ n : ℕ) ≤
      (∑ i, scheduledSmallLower top centers n i) + (2 ^ n : ℕ) * (2 * cb - 2) := by
    rw [scheduledSmallLower_sum]
    have hs := list_sum_sub_one (centers.map (fun j : ℕ => (j : ℝ)))
    simp only [List.map_map, Function.comp_def, List.length_map] at hs
    rw [hs]
    have htr := mul_le_mul_of_nonneg_left ht hr
    have hcr := mul_le_mul_of_nonneg_left hc hr
    push_cast at htr hcr ⊢
    nlinarith only [htr, hcr]
  have hcost : 2 * cg + 1 +
      (256 * tailDefectBudget a C X + 8 + (8 + 4 * centers.length : ℕ)) * (2 ^ n : ℕ) ≤
      (2 ^ n : ℕ) * (spectatorBulkCount k L : ℝ) := by
    apply moving_linear_cell_error_budget k n (256 * tailCellLinearRate a C + 9) L cg
      (256 * tailDefectBudget a C X + 8) (8 + 4 * centers.length : ℕ)
      (by linarith [tailCellLinearRate_nonneg a C]) (by linarith) hL hcg
    have he := tailDefectBudget_linear a C L X hL hX hXupper
    nlinarith only [he, hcount, hL]
  have he := moving_cell_diagonal_gap BD Bz ((k : ℝ) ^ 4) (2 ^ n : ℕ)
    (spectatorBulkCount k L) J targets.sum w ((pivot : ℝ) + 1) (2 * cb - 1)
    (∑ i, scheduledSmallLower top centers n i) cg
    (256 * tailDefectBudget a C X + 8) (8 + 4 * centers.length : ℕ)
    hr hbalance (by simpa only [add_assoc] using hpivot.compensation_upper)
    (by convert hlower using 1; ring) hcost
  convert he using 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialAmplitudeAlphabet.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingTemplatePrimeAmplitude_initial_alphabet {A B I : Type}
    [Fintype A] [Fintype B]
    (e : B ↪ A) (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : A → ℕ) (outside : List ℕ) (μ : ℕ → A → ℝ)
    (childBound pivotBound V : ℕ → ℕ)
    (b d rinit : ℕ) (cb cd : ℝ) (sl sr : Fin d → B) (fallback : B)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n r m : ℕ) (Pg : Finset ℕ) (ρ : Pg → ℝ)
    (ν : MovingRegularSlot n r m → A → ℝ)
    (hμ : ∀ j a, j < n → μ j a ≠ 0 → a ∈ Set.range e)
    (hν : ∀ i a, ν i a ≠ 0 → a ∈ Set.range e)
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (favorable : ℕ → Bool) :
    movingTemplatePrimeAmplitude value outside μ childBound pivotBound V
      (movingOriginalLeaf value q
        (initialMovingDataCutoff value b d rinit cb cd (e ∘ sl) (e ∘ sr) (e fallback))
        g Dq S ψ X lo hi) φ G n r m Pg ρ ν greg ggiant favorable =
    movingTemplatePrimeAmplitude (value ∘ e) outside (fun j a => μ j (e a))
      childBound pivotBound V
      (movingOriginalLeaf (value ∘ e) q
        (initialMovingDataCutoff (value ∘ e) b d rinit cb cd sl sr fallback)
        g Dq S ψ X lo hi)
      φ G n r m Pg ρ (fun i a => ν i (e a)) greg ggiant favorable := by
  have hF : (fun {n} (T : MovingSlotData B n) s =>
      initialMovingDataCutoff value b d rinit cb cd (e ∘ sl) (e ∘ sr) (e fallback)
        (T.map e) s) =
      (fun {n} (T : MovingSlotData B n) s =>
        initialMovingDataCutoff (value ∘ e) b d rinit cb cd sl sr fallback T s) := by
    funext n T s
    exact initialMovingDataCutoff_map e value b d rinit cb cd sl sr fallback T s
  have he := movingTemplatePrimeAmplitude_original_alphabet e q value outside μ childBound pivotBound V
      (initialMovingDataCutoff value b d rinit cb cd (e ∘ sl) (e ∘ sr) (e fallback))
      g Dq S ψ X lo hi φ G n r m Pg ρ ν hμ hν greg ggiant favorable
  rw [hF] at he
  exact he

theorem movingTemplatePrimeAmplitude_initial_prime_alphabet {I : Type}
    (P Q : Finset ℕ) (hQP : Q ⊆ P) (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (outside : List ℕ) (Qμ : ℕ → Finset ℕ) (childBound pivotBound V : ℕ → ℕ)
    (b d rinit : ℕ) (cb cd : ℝ) (sl sr : Fin d → Q) (fallback : Q)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n r m : ℕ) (Pg : Finset ℕ) (ρ : Pg → ℝ)
    (Qν : MovingRegularSlot n r m → Finset ℕ)
    (hμ : ∀ j, j < n → Qμ j ⊆ Q) (hν : ∀ i, Qν i ⊆ Q)
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (favorable : ℕ → Bool) :
    movingTemplatePrimeAmplitude Subtype.val outside (fun j => primeSubsetPrior P (Qμ j))
      childBound pivotBound V
      (movingOriginalLeaf Subtype.val q
        (initialMovingDataCutoff Subtype.val b d rinit cb cd
          (primeAlphabetEmbedding hQP ∘ sl) (primeAlphabetEmbedding hQP ∘ sr)
          (primeAlphabetEmbedding hQP fallback)) g Dq S ψ X lo hi)
      φ G n r m Pg ρ (fun i => primeSubsetPrior P (Qν i)) greg ggiant favorable =
    movingTemplatePrimeAmplitude Subtype.val outside (fun j => primeSubsetPrior Q (Qμ j))
      childBound pivotBound V
      (movingOriginalLeaf Subtype.val q
        (initialMovingDataCutoff Subtype.val b d rinit cb cd sl sr fallback)
        g Dq S ψ X lo hi)
      φ G n r m Pg ρ (fun i => primeSubsetPrior Q (Qν i)) greg ggiant favorable := by
  exact movingTemplatePrimeAmplitude_initial_alphabet (primeAlphabetEmbedding hQP) q
    Subtype.val outside (fun j => primeSubsetPrior P (Qμ j)) childBound pivotBound V
    b d rinit cb cd sl sr fallback g Dq S ψ X lo hi φ G n r m Pg ρ
    (fun i => primeSubsetPrior P (Qν i))
    (fun j a hj ha => primeSubsetPrior_alphabet_support hQP (hμ j hj) a ha)
    (fun i a ha => primeSubsetPrior_alphabet_support hQP (hν i) a ha)
    greg ggiant favorable

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedInitialAlphabet.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

theorem list_headD_drop_get {α : Type*} (xs : List α) (fallback : α)
    (j : ℕ) (hj : j < xs.length) :
    (xs.drop j).headD fallback = xs.get ⟨j, hj⟩ := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons c cs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simpa only [List.drop_succ_cons, List.get_cons_succ] using ih j (by simpa using hj)

theorem initialMovingRegularPrior_support {P : Type*} (b r : ℕ)
    (μb : Fin b → P → ℝ) (μc : Fin r → P → ℝ) (S : Set P)
    (hb : ∀ i p, μb i p ≠ 0 → p ∈ S)
    (hc : ∀ i p, μc i p ≠ 0 → p ∈ S)
    (i : MovingRegularSlot 0 (r + r) (b + b)) (p : P)
    (hp : initialMovingRegularPrior b r μb μc i p ≠ 0) : p ∈ S := by
  rcases i with ⟨u, i | i⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i hp
    · simpa only [initialMovingRegularPrior, Sum.elim_inl, Fin.append_left] using hc j p
    · simpa only [initialMovingRegularPrior, Sum.elim_inl, Fin.append_right] using hc j p
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i hp
    · simpa only [initialMovingRegularPrior, Sum.elim_inr, Fin.append_left] using hb j p
    · simpa only [initialMovingRegularPrior, Sum.elim_inr, Fin.append_right] using hb j p

theorem selected_initial_regular_alphabet
    {A B : Set ℕ} {N hi top : ℕ} {a C L Y target : ℝ} {D Qb : Finset ℕ}
    {centers : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L Y hi D target top)
    (hcenters : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j) centers targets)
    (P : Finset ℕ) (hsmall : initialRegularPrimeRange L ⊆ P)
    (hbulk : Qb ⊆ initialRegularPrimeRange L) (b : ℕ) :
    let cells := initialSmallCellList top centers
    let μb := fun _ : Fin b => primeSubsetPrior P Qb
    let μc := fun i : Fin cells.length => primeSubsetPrior P
      (selectedTailCellPrimes A B N Y hi D (cells.get i))
    ∀ i p, initialMovingRegularPrior b cells.length μb μc i p ≠ 0 →
      p ∈ Set.range (primeAlphabetEmbedding hsmall) := by
  intro cells μb μc
  apply initialMovingRegularPrior_support
  · intro i p hp
    exact primeSubsetPrior_alphabet_support hsmall hbulk p hp
  · intro i p hp
    obtain ⟨t, ht⟩ := initial_selected_cells_valid htop hcenters _ (List.get_mem cells i)
    exact primeSubsetPrior_alphabet_support hsmall ht.subset_initialRegularPrimeRange p hp

theorem selected_compensation_alphabet
    {A B : Set ℕ} {N hi : ℕ} {a C L Y : ℝ} {D : Finset ℕ}
    {centers : List ℕ} {targets : List ℝ}
    (hcenters : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j) centers targets)
    (P : Finset ℕ) (hsmall : initialRegularPrimeRange L ⊆ P)
    (j : ℕ) (hj : j < centers.length) (p : P)
    (hp : selectedCompensationPrior A B N Y hi D P centers j p ≠ 0) :
    p ∈ Set.range (primeAlphabetEmbedding hsmall) := by
  have hdrop := list_headD_drop_get centers 0 j hj
  have hj' : j < targets.length := hcenters.length_eq ▸ hj
  have hc := hcenters.get hj hj'
  apply primeSubsetPrior_alphabet_support
    (S := selectedTailCellPrimes A B N Y hi D ((centers.drop j).headD 0)) hsmall
  · rw [hdrop]
    exact hc.subset_initialRegularPrimeRange
  · exact hp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledSelectedGaps.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem movingCompensationTargets_drop_gap (J : ℝ) (ds : List ℝ) (n : ℕ)
    (hn : n < ds.length) :
    J + ((movingCompensationTargets J ds).drop (n + 1)).sum -
      ((movingCompensationTargets J ds).drop n).headD 0 = (ds.drop n).headD 0 := by
  induction ds generalizing n with
  | nil => simp at hn
  | cons d ds ih =>
    cases n with
    | zero =>
      simp only [movingCompensationTargets, List.drop_zero, List.drop_succ_cons,
        List.headD_cons]
      ring
    | succ n =>
      simpa only [movingCompensationTargets, List.drop_succ_cons] using ih n (by simpa using hn)

theorem movingCompensationGaps_at (k n : ℕ) (BD Bz L : ℝ) (hn : n < k) :
    ((movingCompensationGaps k BD Bz L).drop n).headD 0 =
      spectatorStepGap BD Bz ((k : ℝ) ^ 4) (2 ^ n : ℕ) (spectatorBulkCount k L) /
        (2 ^ n : ℕ) := by
  rw [list_headD_drop_get _ _ _ (by simpa using hn)]
  simp only [movingCompensationGaps, List.get_ofFn, Fin.val_cast, Nat.cast_pow,
    Nat.cast_ofNat]

theorem movingCompensationTargets_drop_balance (J BD Bz L : ℝ) (k n : ℕ)
    (hn : n < k) :
    let ws := movingCompensationTargets J (movingCompensationGaps k BD Bz L)
    (2 ^ n : ℕ) * (ws.drop n).headD 0 =
      (2 ^ n : ℕ) * (J + (ws.drop (n + 1)).sum) -
        spectatorStepGap BD Bz ((k : ℝ) ^ 4) (2 ^ n : ℕ) (spectatorBulkCount k L) := by
  intro ws
  have hh := movingCompensationTargets_drop_gap J (movingCompensationGaps k BD Bz L)
    n (by simpa using hn)
  rw [movingCompensationGaps_at k n BD Bz L hn] at hh
  have hr : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have he := (eq_div_iff hr.ne').mp hh
  dsimp only [ws]
  nlinarith only [he]

theorem forall₂_headD_drop {R : ℕ → ℝ → Prop} {cs : List ℕ} {ws : List ℝ}
    (h : List.Forall₂ R cs ws) (n : ℕ) (hn : n < cs.length) :
    R ((cs.drop n).headD 0) ((ws.drop n).headD 0) := by
  induction h generalizing n with
  | nil => simp at hn
  | cons h hrest ih =>
    cases n with
    | zero => exact h
    | succ n => simpa only [List.drop_succ_cons] using ih n (by simpa using hn)

theorem selected_scheduled_drop_diagonal_gap
    {A B : Set ℕ} {N hi top : ℕ} {a C L X J cb cg BD Bz : ℝ}
    {D : Finset ℕ} {centers : List ℕ} (k n : ℕ) (hn : n < k)
    (hL : 1 ≤ L) (hX : 0 < X) (hXupper : X ≤ Real.exp L)
    (hk : 1024 * tailCellLinearRate a C + 52 ≤ (k : ℝ) ^ 4)
    (hcount : (8 + 4 * centers.length : ℕ) ≤ L)
    (hcg : cg ≤ (91 / 100 : ℝ) * L)
    (htop : SelectedSmallTailCell A B N a C L X hi D ((J - 2 * cb) / 6) top)
    (hcenters : List.Forall₂
      (fun j t => SelectedSmallTailCell A B N a C L X hi D (t / 4) j)
      centers (movingCompensationTargets J (movingCompensationGaps k BD Bz L))) :
    2 * cg + 1 + ((2 ^ n : ℕ) * 4) * (((centers.drop n).headD 0 : ℝ) + 1) -
        ((∑ i, scheduledSmallLower top (centers.drop (n + 1)) n i) +
          (2 ^ n : ℕ) * (2 * cb - 2)) ≤
      -spectatorStepGap (BD - 1) Bz ((k : ℝ) ^ 4) (2 ^ n : ℕ)
        (spectatorBulkCount k L) := by
  have hlen : centers.length = k := by
    simpa only [movingCompensationTargets_length, movingCompensationGaps_length] using
      hcenters.length_eq
  have hpivot := forall₂_headD_drop hcenters n (by omega)
  have htail := List.forall₂_drop (n + 1) hcenters
  have hcount' : (8 + 4 * (centers.drop (n + 1)).length : ℕ) ≤ L := by
    apply le_trans _ hcount
    exact_mod_cast (show 8 + 4 * (centers.drop (n + 1)).length ≤ 8 + 4 * centers.length by
      simp only [List.length_drop]; omega)
  exact selected_scheduled_initial_diagonal_gap k n hL hX hXupper hk hcount' hcg htop
    hpivot htail (movingCompensationTargets_drop_balance J BD Bz L k n hn)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedScheduledProduct.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem nat_cell_drop_sum (cs : List ℕ) (n : ℕ) :
    ((cs.drop n).map (fun j : ℕ => (j : ℝ))).sum =
      ((cs.drop n).headD 0 : ℝ) + ((cs.drop (n + 1)).map (fun j : ℕ => (j : ℝ))).sum := by
  induction cs generalizing n with
  | nil => simp
  | cons c cs ih =>
    cases n with
    | zero => simp
    | succ n => simpa only [List.drop_succ_cons] using ih n

theorem selected_cell_pivot_exponent (G : ℝ) (cs : List ℕ) (n : ℕ) :
    movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs) n =
      G - 1 + (2 : ℝ) ^ n * 4 * ((cs.drop n).headD 0 : ℝ) := by
  simp only [movingCellPivotExponent, selectedCompensationCenter, add_sub_cancel_right,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem selectedProductExponent_eq (G Y cb cd width Dlog : ℝ) (top : ℕ) (cs : List ℕ) (n : ℕ) :
    movingProductExponent (movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs))
      (Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog) n =
    2 * (G - 1) + (2 : ℝ) ^ n *
      (2 * cb + 2 * cd - Dlog + 6 * top +
        4 * ((cs.drop n).map (fun j : ℕ => (j : ℝ))).sum + width + 2) := by
  induction n with
  | zero =>
    simp only [movingProductExponent, pow_zero, one_mul, List.drop_zero,
      selectedInitialLogCenter]
    ring
  | succ n ih =>
    rw [movingProductExponent, ih, selected_cell_pivot_exponent, nat_cell_drop_sum cs n,
      pow_succ]
    ring

theorem selectedProductExponent_gap (G Y cb cd width Dlog : ℝ) (top : ℕ) (cs : List ℕ) (n : ℕ) :
    movingProductExponent (movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs))
        (Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog) n -
      2 * movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs) n =
    (2 : ℝ) ^ n * (2 * cb + 2 * cd - Dlog + 6 * top + width + 2 +
      4 * ((cs.drop (n + 1)).map (fun j : ℕ => (j : ℝ))).sum -
      4 * ((cs.drop n).headD 0 : ℝ)) := by
  rw [selectedProductExponent_eq, selected_cell_pivot_exponent, nat_cell_drop_sum cs n]
  ring

theorem selectedProductExponent_gap_from_diagonal
    (G Y cb cd width Dlog : ℝ) (top : ℕ) (cs : List ℕ) (n : ℕ)
    (hD : Dlog ≤ 2 * cd + 2) (hwidth : 0 ≤ width)
    (hgap : 1 + ((2 ^ n : ℕ) * 4) * (((cs.drop n).headD 0 : ℝ) + 1) -
      ((∑ i, scheduledSmallLower top (cs.drop (n + 1)) n i) +
        (2 ^ n : ℕ) * (2 * cb - 2)) ≤ 0) :
    2 * movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs) n ≤
      movingProductExponent (movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs))
        (Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog) n := by
  have he := selectedProductExponent_gap G Y cb cd width Dlog top cs n
  rw [scheduledSmallLower_sum] at hgap
  have hs := list_sum_sub_one ((cs.drop (n + 1)).map (fun j : ℕ => (j : ℝ)))
  simp only [List.map_map, Function.comp_def, List.length_map] at hs
  rw [hs] at hgap
  push_cast at hgap
  have hr : 0 ≤ (2 : ℝ) ^ n := by positivity
  have hd := mul_nonneg hr (show 0 ≤ 2 * cd - Dlog + 2 by linarith only [hD])
  have hw := mul_nonneg hr hwidth
  have hl := mul_nonneg hr (Nat.cast_nonneg (cs.drop (n + 1)).length (α := ℝ))
  nlinarith only [he, hgap, hd, hw, hl, hr]

theorem selectedProductExponent_budget
    (G Y cb cd width Dlog : ℝ) (top : ℕ) (cs : List ℕ)
    (hcb : 0 ≤ cb) (hD : Dlog ≤ 2 * cd + 2) (hwidth : 0 ≤ width)
    (hgap : ∀ n < cs.length,
      1 + ((2 ^ n : ℕ) * 4) * (((cs.drop n).headD 0 : ℝ) + 1) -
        ((∑ i, scheduledSmallLower top (cs.drop (n + 1)) n i) +
          (2 ^ n : ℕ) * (2 * cb - 2)) ≤ 0) :
    ∀ n, 2 * movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs) n ≤
      movingProductExponent (movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs))
        (Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog) n := by
  intro n
  by_cases hn : n < cs.length
  · exact selectedProductExponent_gap_from_diagonal G Y cb cd width Dlog top cs n hD hwidth (hgap n hn)
  · have he := selectedProductExponent_gap G Y cb cd width Dlog top cs n
    have hdrop : cs.drop n = [] := List.drop_eq_nil_of_le (by omega)
    have hdrop' : cs.drop (n + 1) = [] := List.drop_eq_nil_of_le (by omega)
    simp only [hdrop, hdrop', List.map_nil, List.sum_nil, List.headD_nil, Nat.cast_zero,
      mul_zero, add_zero, sub_zero] at he
    have hterm : 0 ≤ 2 * cb + 2 * cd - Dlog + 6 * top + width + 2 := by
      nlinarith only [hD, hcb, hwidth, Nat.cast_nonneg top (α := ℝ)]
    have hnonneg := mul_nonneg (show 0 ≤ (2 : ℝ) ^ n by positivity) hterm
    linarith only [he, hnonneg]

theorem selectedProductExponent_budget_of_cells
    {A B : Set ℕ} {N hi top : ℕ} {a C L X J G Y cb cd width Dlog BD Bz : ℝ}
    {D : Finset ℕ} {cs : List ℕ} (k : ℕ)
    (hk0 : 1 ≤ k) (hL : 1 ≤ L) (hX : 0 < X) (hXupper : X ≤ Real.exp L)
    (hk : 1024 * tailCellLinearRate a C + 52 ≤ (k : ℝ) ^ 4)
    (hcount : (8 + 4 * cs.length : ℕ) ≤ L)
    (hcb : 0 ≤ cb) (hD : Dlog ≤ 2 * cd + 2) (hwidth : 0 ≤ width)
    (hBD : 1 ≤ BD) (hBz : 0 ≤ Bz)
    (htop : SelectedSmallTailCell A B N a C L X hi D ((J - 2 * cb) / 6) top)
    (hcs : List.Forall₂
      (fun j t => SelectedSmallTailCell A B N a C L X hi D (t / 4) j)
      cs (movingCompensationTargets J (movingCompensationGaps k BD Bz L))) :
    ∀ n, 2 * movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs) n ≤
      movingProductExponent (movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs))
        (Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog) n := by
  apply selectedProductExponent_budget G Y cb cd width Dlog top cs hcb hD hwidth
  intro n hn
  have hlen : cs.length = k := by
    simpa only [movingCompensationTargets_length, movingCompensationGaps_length] using
      hcs.length_eq
  have h := selected_scheduled_drop_diagonal_gap k n (by omega) hL hX hXupper hk
    hcount (cg := 0) (by linarith) htop hcs
  have hz : 0 ≤ Real.log ((k : ℝ) ^ 4) :=
    Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hk0))
  have hr : 0 ≤ Real.log (2 ^ n : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ))))
  have hm : 0 ≤ (spectatorBulkCount k L : ℝ) := Nat.cast_nonneg _
  have hstep : 0 ≤ spectatorStepGap (BD - 1) Bz ((k : ℝ) ^ 4)
      (2 ^ n : ℕ) (spectatorBulkCount k L) := by
    unfold spectatorStepGap
    have hBD' : 0 ≤ BD - 1 := by linarith
    positivity
  simpa only [mul_zero, zero_add] using h.trans (neg_nonpos.mpr hstep)

theorem selected_cell_pivot_nonneg (G : ℝ) (hG : 1 ≤ G) (cs : List ℕ) (n : ℕ) :
    0 ≤ movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs) n := by
  rw [selected_cell_pivot_exponent]
  have hg : 0 ≤ G - 1 := by linarith
  positivity

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedProductFrequency.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem selectedProductExponent_gap_upper
    {A B : Set ℕ} {N hi top : ℕ} {a C L X J G Y cb cd width Dlog BD Bz : ℝ}
    {D : Finset ℕ} {cs : List ℕ} (k n : ℕ) (hn : n < k)
    (hD : 2 * cd - 2 ≤ Dlog)
    (htop : SelectedSmallTailCell A B N a C L X hi D ((J - 2 * cb) / 6) top)
    (hcs : List.Forall₂
      (fun j t => SelectedSmallTailCell A B N a C L X hi D (t / 4) j)
      cs (movingCompensationTargets J (movingCompensationGaps k BD Bz L))) :
    movingProductExponent (movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs))
        (Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog) n -
      2 * movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs) n ≤
    spectatorStepGap BD Bz ((k : ℝ) ^ 4) (2 ^ n : ℕ) (spectatorBulkCount k L) +
      (2 : ℝ) ^ n * ((6 + 4 * (cs.drop (n + 1)).length) *
        (64 * tailDefectBudget a C X + 1) + width + 4) := by
  have hlen : cs.length = k := by
    simpa only [movingCompensationTargets_length, movingCompensationGaps_length] using
      hcs.length_eq
  have hpivot := (forall₂_headD_drop hcs n (by omega)).1
  have htail := (selected_compensation_centers_sum_bounds
    (List.forall₂_drop (n + 1) hcs)).2
  have htop' := htop.2.1
  have hbalance := movingCompensationTargets_drop_balance J BD Bz L k n hn
  dsimp only at hbalance
  have he := selectedProductExponent_gap G Y cb cd width Dlog top cs n
  have hr : 0 ≤ (2 : ℝ) ^ n := by positivity
  have hp := mul_le_mul_of_nonneg_left hpivot (show 0 ≤ (2 : ℝ) ^ n * 4 by positivity)
  have ht := mul_le_mul_of_nonneg_left htail hr
  have hu := mul_le_mul_of_nonneg_left htop' (show 0 ≤ (2 : ℝ) ^ n * 6 by positivity)
  have hd := mul_le_mul_of_nonneg_left hD hr
  push_cast at hp ht hu hd hbalance ⊢
  nlinarith only [he, hp, ht, hu, hd, hbalance]

theorem selectedProductExponent_gap_budget
    {A B : Set ℕ} {N hi top : ℕ} {a C L X J G Y cb cd width Dlog BD Bz R : ℝ}
    {D : Finset ℕ} {cs : List ℕ} (k n : ℕ) (hk : 2 ≤ k) (hn : n < k)
    (hL : 1 ≤ L) (hR : 0 ≤ R) (hdef0 : 0 ≤ tailDefectBudget a C X)
    (hdef : tailDefectBudget a C X ≤ R * L)
    (hlarge : 14 * (64 * R + 3) ≤ (k : ℝ) ^ 3)
    (hscale : 4 ≤ (k : ℝ) ^ 4 * L)
    (hm : 4 ≤ (spectatorBulkCount k L : ℝ))
    (hwidth : width = 2 * ((initialSmallCellList top cs).length + 3))
    (hD : 2 * cd - 2 ≤ Dlog)
    (htop : SelectedSmallTailCell A B N a C L X hi D ((J - 2 * cb) / 6) top)
    (hcs : List.Forall₂
      (fun j t => SelectedSmallTailCell A B N a C L X hi D (t / 4) j)
      cs (movingCompensationTargets J (movingCompensationGaps k BD Bz L))) :
    movingProductExponent (movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs))
        (Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog) n -
      2 * movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs) n ≤
    spectatorStepGap (BD + 2) Bz ((k : ℝ) ^ 4) (2 ^ n : ℕ) (spectatorBulkCount k L) := by
  have hlen : cs.length = k := by
    simpa only [movingCompensationTargets_length, movingCompensationGaps_length] using
      hcs.length_eq
  have hround := initial_cell_rounding_budget k R (tailDefectBudget a C X) L
    hk hR hL hdef hlarge hscale
  have hdrop : ((cs.drop (n + 1)).length : ℝ) ≤ k := by
    exact_mod_cast (show (cs.drop (n + 1)).length ≤ k by simp only [List.length_drop, hlen]; omega)
  have hwidth' : width = 2 * ((3 + 2 * k : ℕ) + 3) := by
    rw [hwidth, initialSmallCellList_length, hlen]
  have hsmall : (6 + 4 * (cs.drop (n + 1)).length) *
      (64 * tailDefectBudget a C X + 1) + width + 4 ≤ 2 * spectatorBulkCount k L := by
    rw [hwidth']
    nlinarith only [hround, hm, mul_le_mul_of_nonneg_right hdrop
      (show 0 ≤ 4 * (64 * tailDefectBudget a C X + 1) by positivity)]
  have hu := selectedProductExponent_gap_upper (G := G) (Y := Y) (width := width) k n hn hD htop hcs
  have hh := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ (2 : ℝ) ^ n by positivity)
  unfold spectatorStepGap at hu ⊢
  push_cast at hu ⊢
  nlinarith only [hu, hh]

theorem movingProductFrequency_le_movingCutoff (T : ℕ → ℝ) (W Y Bs BD Bz z m : ℝ)
    (k : ℕ) (hzero : W - Y ≤ spectatorBaseGap Bs z m)
    (hsteps : ∀ j < k, movingProductExponent T W j - 2 * T j ≤
      spectatorStepGap BD Bz z ((2 : ℝ) ^ j) m) :
    ∀ n ≤ k, movingProductFrequencyExponent T W Y (m / 4) n ≤
      movingCutoffExponent Bs BD Bz z m n := by
  have hs : Real.sqrt (4 * (m / 4)) ≤ Real.sqrt (4 * m) := by
    rw [show 4 * (m / 4) = m by ring]
    by_cases hm : 0 ≤ m
    · exact Real.sqrt_le_sqrt (by linarith)
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hm),
        Real.sqrt_eq_zero_of_nonpos (by linarith)]
  intro n hn
  induction n with
  | zero =>
    rw [movingCutoffExponent_zero]
    simp only [movingProductFrequencyExponent, movingProductExponent, pow_zero, one_mul]
    linarith
  | succ n ih =>
    have hi := ih (by omega)
    have hj := hsteps n (by omega)
    have he := movingProductFrequency_reserve T W Y (m / 4) n
    have hr := mul_le_mul_of_nonneg_left hs (show 0 ≤ (2 : ℝ) ^ n by positivity)
    rw [movingCutoffExponent_succ]
    linarith only [hi, hj, he, hr]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailBandBalance.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem EventuallyPrimeSumset.eventual_unbalanced_band_mass
    (hsize : PublishedSummandSizeBound) {C : ℝ} (hM : MertensLowerBound C)
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (α β ε : ℝ) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ, P ⊆ closedLogLogPrimeBand α β L →
      (∑ p ∈ P.filter (fun p => ¬((1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
        residueDensity (tailDensityMask A N p) ≤ 2 / 3)), (p : ℝ)⁻¹) ≤ ε * L := by
  classical
  obtain ⟨a, ha, hcounts⟩ := exists_large_summand_tails hsize hA hB h
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (hcounts.and ((eventual_tailCollisionCutoff N).and eventual_endpointTestCutoff_quarter))
  have herr := eventual_endpoint_test_error_small α (β + 1) (Real.log 1000)
    (C + Real.log 4 / (2 * a)) 1 ε hα (by norm_num) hε
  filter_upwards [eventual_rounded_tail_scale β hβ T₀, herr, eventually_ge_atTop (1 : ℝ)]
    with L hround herr hL P hP
  obtain ⟨X, T, hT, hX, hlogT, hrange⟩ := hround
  obtain ⟨hcounts, hcut, hquarter⟩ := hT₀ T hT
  obtain ⟨hEA, hEB, _, _, _⟩ := hcounts X hX
  let EA := summandTail A (summandTailCutoff T) X
  let EB := summandTail B (summandTailCutoff T) X
  let S := tailSupport A N
  let V := fun p => Finset.range p \ S p
  let μ := fun p => residueMass EA (fun _ => 1 / (EA.card : ℝ)) p
  let ν := fun p => fiberMass EB (fun _ => 1 / (EB.card : ℝ)) (negativeResidue p)
  let D := 20 * Real.log T + 4 * C + 4 * Real.log 2 + 2 * Real.log 4 / a
  have hprime (p : ℕ) (hp : p ∈ P) : p.Prime :=
    ((mem_closedLogLogPrimeBand_iff α β L p).mp (hP hp)).1
  have hPcut : P ⊆ Nat.primesLE (tailCollisionCutoff T) := by
    intro p hp
    have hpband := (mem_closedLogLogPrimeBand_iff α β L p).mp (hP hp)
    have hpupper := prime_of_loglog_upper p hpband.1 _ hpband.2.2
    have hcutupper : Real.exp (Real.exp (β * L)) ≤ tailCollisionCutoff T :=
      (Real.exp_le_exp.mpr hrange).trans (hquarter.trans (by exact_mod_cast
        (endpointTestCutoff_le_tailCollisionCutoff T hcut.1)))
    exact Nat.mem_primesLE.mpr ⟨by exact_mod_cast hpupper.trans hcutupper, hpband.1⟩
  have hS (p : ℕ) (hp : p ∈ P) : (S p).Nonempty := tailSupport_nonempty hA N p (hprime p hp).pos
  have hV (p : ℕ) (hp : p ∈ P) : (V p).Nonempty :=
    tailSupport_complement_nonempty hB (hprime p hp).pos (hN p (hprime p hp))
  have hcard (p : ℕ) : (S p).card + (V p).card = p := tailSupport_card_add_complement A N p
  have hbudget : (∑ p ∈ P, Real.log (p : ℝ) * collisionDefect p (S p) (V p) (μ p) (ν p)) ≤ D := by
    have hh := uniform_tail_collision_bound hA hB N (summandTailCutoff T) X a T C ha hcut.1
      hcut.2.1 hX hcut.2.2 (fun p hp => hN p (Nat.prime_of_mem_primesLE hp))
      (by simpa only [positiveSummandTail_card] using hEA)
      (by simpa only [negativeSummandTail_card] using hEB) hM
    apply le_trans _ hh
    exact Finset.sum_le_sum_of_subset_of_nonneg hPcut (fun p hp _ =>
      mul_nonneg (Real.log_natCast_nonneg p)
        (collisionDefect_nonneg _ _ _ _
          (tailSupport_nonempty hA N p (Nat.prime_of_mem_primesLE hp).pos)
          (tailSupport_complement_nonempty hB (Nat.prime_of_mem_primesLE hp).pos
            (hN p (Nat.prime_of_mem_primesLE hp))) (hcard p).le))
  let E := collisionExceptionalPrimes P S V μ ν
  let Bad := P.filter (fun p => ¬((1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
    residueDensity (tailDensityMask A N p) ≤ 2 / 3))
  have hBad : Bad ⊆ E := by
    intro p hp
    obtain ⟨hpP, hnot⟩ := Finset.mem_filter.mp hp
    by_contra hpE
    have hbal := collision_retained_prime_balanced P S V μ ν hS hV (fun p _ => hcard p) p
      (Finset.mem_sdiff.mpr ⟨hpP, hpE⟩)
    exact hnot ((tailDensityMask_balanced_iff A N p (hprime p hpP).pos).mpr hbal)
  have hmass : (∑ p ∈ Bad, (p : ℝ)⁻¹) ≤ 4 * D / Real.exp (α * L) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    have hlogmass := collisionExceptionalPrimes_log_mass P S V μ ν D hprime hS hV
      (fun p _ => (hcard p).le) hbudget
    calc
      _ = ∑ p ∈ Bad, Real.exp (α * L) * (p : ℝ)⁻¹ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intros
        ring
      _ ≤ ∑ p ∈ Bad, Real.log (p : ℝ) / p := by
        apply Finset.sum_le_sum
        intro p hp
        have hb := (mem_closedLogLogPrimeBand_iff α β L p).mp
          (hP (Finset.mem_filter.mp hp).1)
        have hp1 : 1 < (p : ℝ) := by exact_mod_cast hb.1.one_lt
        have hh := (Real.le_log_iff_exp_le (Real.log_pos hp1)).mp hb.2.1
        simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (p : ℝ)⁻¹)
      _ ≤ ∑ p ∈ E, Real.log (p : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hBad (fun p _ _ =>
          div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
      _ ≤ _ := hlogmass
  have hD : D ≤ 48 * Real.log T + 4 * (C + Real.log 4 / (2 * a)) +
      4 * Real.log 2 + 2 * Real.log 4 := by
    have hlog0 := Real.log_nonneg hcut.1
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    dsimp only [D]
    have he : 4 * (Real.log 4 / (2 * a)) = 2 * Real.log 4 / a := by ring
    rw [mul_add, he]
    linarith only [hlog0, hlog4]
  have he := herr T hlogT
  norm_num only [one_pow, one_mul] at he
  have hfinal : 4 * D / Real.exp (α * L) < ε := by
    have hh := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hD (Real.exp_nonneg (α * L))) (show (0 : ℝ) ≤ 4 by norm_num)
    calc
      _ = 4 * (D / Real.exp (α * L)) := by ring
      _ ≤ _ := hh
      _ < ε := he
  exact hmass.trans (hfinal.le.trans (le_mul_of_one_le_right hε.le hL))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/BalancedEndpointRate.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter


theorem eventual_balanced_endpoint_rate (r : ℕ) (a c δ A : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ (L Y X E : ℝ) (n : ℕ),
      L ≤ m → 0 < Y → Y ≤ Real.exp L → 0 ≤ X → n ≤ m + r →
      a * Real.sqrt X / Y ^ 3 ≤ E →
      Real.sqrt X * Real.exp (-(2 * A + 2 * Real.log 2 + 4) * m) ≤
        E * (c * (Real.exp (-A * m) * (1 / 2 : ℝ) ^ n * δ) ^ 2) := by
  have hfixed : 0 < a * c * δ ^ 2 * Real.exp (-(2 * Real.log 2) * r) := by positivity
  have hf := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_le_const hfixed
  filter_upwards [hf] with m hm L Y X E n hL hY hYL _hX hn hE
  change Real.exp (-(m : ℝ)) ≤ a * c * δ ^ 2 * Real.exp (-(2 * Real.log 2) * r) at hm
  have hn' : (n : ℝ) ≤ (m : ℝ) + r := by exact_mod_cast hn
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hYupper : Y ^ 3 ≤ Real.exp (3 * (m : ℝ)) := by
    calc
      _ ≤ (Real.exp L) ^ 3 := pow_le_pow_left₀ hY.le hYL 3
      _ = Real.exp (3 * L) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hYinv : Real.exp (-3 * (m : ℝ)) ≤ (Y ^ 3)⁻¹ := by
    have hi := inv_anti₀ (pow_pos hY 3) hYupper
    simpa only [Real.exp_neg, neg_mul] using hi
  have hElower : a * Real.sqrt X * Real.exp (-3 * (m : ℝ)) ≤ E := by
    apply le_trans _ hE
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hYinv (by positivity)
  have hhalf : ((1 / 2 : ℝ) ^ n) ^ 2 = Real.exp (-(2 * Real.log 2) * n) := by
    have he : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [he, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hpow : (Real.exp (-A * (m : ℝ))) ^ 2 = Real.exp (-(2 * A) * m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hcoef : Real.exp (-(2 * A + 2 * Real.log 2 + 4) * (m : ℝ)) ≤
      a * c * δ ^ 2 * Real.exp (-3 * (m : ℝ)) * Real.exp (-(2 * A) * m) *
        Real.exp (-(2 * Real.log 2) * n) := by
    calc
      _ = Real.exp (-(m : ℝ)) * Real.exp (-(3 + 2 * A + 2 * Real.log 2) * m) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ (a * c * δ ^ 2 * Real.exp (-(2 * Real.log 2) * r)) *
          Real.exp (-(3 + 2 * A + 2 * Real.log 2) * m) :=
        mul_le_mul_of_nonneg_right hm (Real.exp_nonneg _)
      _ = a * c * δ ^ 2 * Real.exp (-3 * (m : ℝ)) * Real.exp (-(2 * A) * m) *
          Real.exp (-(2 * Real.log 2) * ((m : ℝ) + r)) := by
        simp only [mul_assoc, ← Real.exp_add]
        congr 2
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith only [hn', hlog2])) (by positivity)
  calc
    _ ≤ Real.sqrt X * (a * c * δ ^ 2 * Real.exp (-3 * (m : ℝ)) *
        Real.exp (-(2 * A) * m) * Real.exp (-(2 * Real.log 2) * n)) :=
      mul_le_mul_of_nonneg_left hcoef (Real.sqrt_nonneg X)
    _ = (a * Real.sqrt X * Real.exp (-3 * (m : ℝ))) *
        (c * (Real.exp (-A * m) * (1 / 2 : ℝ) ^ n * δ) ^ 2) := by
      rw [mul_pow, mul_pow, hpow, hhalf]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hElower (by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialAmplitudeErrorBudget.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem eventual_initial_amplitude_error_budget (r : ℕ)
    (z K A B Bs a c δ A₀ : ℝ)
    (hz : 1 ≤ z) (ha : 0 < a) (hc : 0 < c) (hδ : 0 < δ)
    (hBs : 2 * (A + B + 2 * Real.log 4 + (2 * A₀ + 2 * Real.log 2 + 4) + 3) ≤ Bs) :
    ∀ᶠ m : ℕ in atTop, ∀ (L Y X E C H Δ : ℝ) (n : ℕ),
      0 < L → L ≤ m → (m : ℝ) ≤ z * L →
      0 < Y → Y ≤ Real.exp L → 0 ≤ X → n ≤ m + r →
      a * Real.sqrt X / Y ^ 3 ≤ E →
      0 ≤ C → C * L ^ (2 * m) ≤ Real.exp (A * m) → H ≤ B * m →
      (Bs + 8 * Real.log z) * m ≤ Δ →
      Real.sqrt X * (Real.exp (-(2 * A₀ + 2 * Real.log 2 + 5) * m) +
        K * C * ((2 * (m + (r + 1)) : ℕ) : ℝ) ^ (2 * (m + (r + 1))) *
          Real.exp (H - Δ / 2)) ≤
        E * (c * (Real.exp (-A₀ * m) * (1 / 2 : ℝ) ^ n * δ) ^ 2) := by
  let Q := 2 * A₀ + 2 * Real.log 2 + 4
  have herr := eventual_initial_repeated_error (r + 1) z K A B Bs Q hz hBs
  have hend := eventual_balanced_endpoint_rate r a c δ A₀ ha hc hδ
  have htwo : ∀ᶠ m : ℕ in atTop, Real.log 2 ≤ (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [herr, hend, htwo] with m herr hend htwo
    L Y X E C H Δ n hL hLm hmL hY hYL hX hn hE hC hnorm hH hgap
  have he := herr L C H Δ hL hmL hC hnorm hH hgap
  have hs := hend L Y X E n hLm hY hYL hX hn hE
  have hfactor : 2 * Real.exp (-(m : ℝ)) ≤ 1 := by
    calc
      _ ≤ 2 * Real.exp (-Real.log 2) := by gcongr
      _ = 1 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hsum : Real.exp (-(Q + 1) * m) + Real.exp (-(Q + 1) * m) ≤ Real.exp (-Q * m) := by
    calc
      _ = Real.exp (-Q * m) * (2 * Real.exp (-(m : ℝ))) := by
        rw [show -(Q + 1) * (m : ℝ) = -Q * m + -(m : ℝ) by ring, Real.exp_add]
        ring
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hfactor (Real.exp_nonneg (-Q * m))
  apply le_trans _ hs
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg X)
  have ht := (add_le_add_left he (Real.exp (-(Q + 1) * m))).trans hsum
  rw [show Q + 1 = 2 * A₀ + 2 * Real.log 2 + 5 by dsimp [Q]; ring] at ht
  dsimp only [Q] at ht
  linarith only [ht]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/CollisionBalancedPrior.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem primeSubsetPrior_real_mean (P Q : Finset ℕ) (hQP : Q ⊆ P) (f : ℕ → ℝ) :
    (∑ p : P, primeSubsetPrior P Q p * f p) =
      (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * ∑ q ∈ Q, (q : ℝ)⁻¹ * f q := by
  have h := congrArg Complex.re (primeSubsetPrior_mean P Q hQP (fun p => (f p : ℂ)))
  simpa only [← Complex.ofReal_inv, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero] using h

theorem primeSubsetPrior_balanced_mass (P Q R : Finset ℕ) (hQP : Q ⊆ P) (hRQ : R ⊆ Q)
    (good : ℕ → Prop) [DecidablePred good] (hgood : ∀ p ∈ R, good p)
    (hM : 0 < ∑ p ∈ Q, (p : ℝ)⁻¹)
    (hR : (∑ p ∈ Q, (p : ℝ)⁻¹) / 2 ≤ ∑ p ∈ R, (p : ℝ)⁻¹) :
    (1 / 2 : ℝ) ≤ ∑ p : P, if good p then primeSubsetPrior P Q p else 0 := by
  have he := primeSubsetPrior_real_mean P Q hQP (fun p => if p ∈ R then 1 else 0)
  have hfilter : Q.filter (fun p => p ∈ R) = R := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hRQ h, h⟩⟩
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hfilter] at he
  rw [Finset.sum_filter] at he
  have hnorm : (1 / 2 : ℝ) ≤ (∑ p ∈ Q, (p : ℝ)⁻¹)⁻¹ * ∑ p ∈ R, (p : ℝ)⁻¹ := by
    rw [← div_eq_inv_mul, le_div_iff₀ hM]
    linarith
  apply (hnorm.trans_eq he.symm).trans
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : (p : ℕ) ∈ R
  · simpa only [hp, ite_true, hgood p hp] using (le_rfl : primeSubsetPrior P Q p ≤ primeSubsetPrior P Q p)
  · simp only [hp, ite_false]
    split_ifs
    · exact primeSubsetPrior_nonneg P Q p
    · exact le_rfl

theorem collision_harmonic_prior_balanced_mass (P Q ambient : Finset ℕ)
    (hQP : Q ⊆ P) (hQA : Q ⊆ ambient)
    (S T : ℕ → Finset ℕ) (μ ν : ℕ → ℕ → ℝ) (D G : ℝ) (hG : 0 < G)
    (hprime : ∀ p ∈ ambient, p.Prime)
    (hS : ∀ p ∈ ambient, (S p).Nonempty) (hT : ∀ p ∈ ambient, (T p).Nonempty)
    (hcard : ∀ p ∈ ambient, (S p).card + (T p).card = p)
    (hlog : ∀ p ∈ ambient, G ≤ Real.log (p : ℝ))
    (hbudget : (∑ p ∈ ambient, Real.log (p : ℝ) *
      collisionDefect p (S p) (T p) (μ p) (ν p)) ≤ D)
    (hM : 0 < ∑ p ∈ Q, (p : ℝ)⁻¹)
    (hsmall : 4 * D / G ≤ (∑ p ∈ Q, (p : ℝ)⁻¹) / 2) :
    (1 / 2 : ℝ) ≤ ∑ p : P, if (p : ℝ) / 3 ≤ (S p).card ∧
      ((S p).card : ℝ) ≤ 2 * p / 3 then primeSubsetPrior P Q p else 0 := by
  let E := collisionExceptionalPrimes ambient S T μ ν
  have hEA : E ⊆ ambient := Finset.filter_subset _ _
  have hbad := collisionExceptionalPrimes_log_mass ambient S T μ ν D hprime hS hT
    (fun p hp => (hcard p hp).le) hbudget
  have hbadmass : (∑ p ∈ E, (p : ℝ)⁻¹) ≤ 4 * D / G := by
    apply (le_div_iff₀ hG).mpr
    calc
      _ = ∑ p ∈ E, G * (p : ℝ)⁻¹ := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
      _ ≤ ∑ p ∈ E, Real.log (p : ℝ) / p := by
        apply Finset.sum_le_sum
        intro p hp
        simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right
          (hlog p (hEA hp)) (by positivity : 0 ≤ (p : ℝ)⁻¹)
      _ ≤ _ := hbad
  have hint : (∑ p ∈ Q ∩ E, (p : ℝ)⁻¹) ≤ ∑ p ∈ E, (p : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => by positivity)
  apply primeSubsetPrior_balanced_mass P Q (Q \ E) hQP Finset.sdiff_subset
    (fun p : ℕ => (p : ℝ) / 3 ≤ (S p).card ∧ ((S p).card : ℝ) ≤ 2 * p / 3) ?_ hM ?_
  · intro p hp
    have hh := Finset.mem_sdiff.mp hp
    exact collision_retained_prime_balanced ambient S T μ ν hS hT hcard p
      (Finset.mem_sdiff.mpr ⟨hQA hh.1, hh.2⟩)
  · have he := Finset.sum_inter_add_sum_sdiff Q E (fun p : ℕ => (p : ℝ)⁻¹)
    linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailBroadPriorBalance.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem EventuallyPrimeSumset.tail_broad_prior_balance
    (hsize : PublishedSummandSizeBound) {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (C : ℝ) (hM : MertensEstimate C) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℝ in atTop,
      ∀ Y : ℝ, Real.exp ((4 / 100 : ℝ) * L) ≤ Y → Y ≤ Real.exp L →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp Y →
      ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
      let Q := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
        (Real.exp ((6 / 1000 : ℝ) * L)) \ D
      ∀ P : Finset ℕ, Q ⊆ P →
      (1 / 2 : ℝ) ≤ ∑ p : P,
        if (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
            residueDensity (tailDensityMask A N p) ≤ 2 / 3
        then primeSubsetPrior P Q p else 0 := by
  obtain ⟨a, ha, hlarge⟩ := exists_large_summand_tails hsize hA hB h
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (hlarge.and (eventual_tailCollisionCutoff N))
  have ht (b : ℝ) (hb : 0 < b) : Tendsto (fun L : ℝ => Real.exp (b * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb)
  refine ⟨a, ha, ?_⟩
  filter_upwards [whole_shell_retained_linear_mass hM 1 (by norm_num),
    eventual_tail_cell_window a C 0,
    (ht (4 / 100) (by norm_num)).eventually (eventually_ge_atTop Y₀),
    (ht (4 / 1000) (by norm_num)).eventually
      (eventually_ge_atTop (128000 * tailCellLinearRate a C)),
    eventually_ge_atTop (1 : ℝ)] with L hmass hwindow hlargeY hratio hL
  intro Y hYlo hYhi hi hhi D hD Q P hQP
  have hYp : 0 < Y := (Real.exp_pos _).trans_le hYlo
  obtain ⟨hlarge, hcut⟩ := hY₀ Y (hlargeY.trans hYlo)
  obtain ⟨hsa, hsb, _, _, _⟩ := hlarge hi hhi
  let ambient := Nat.primesLE (tailCollisionCutoff Y)
  let S := tailSupport A N
  let T := fun p => Finset.range p \ S p
  let μ := fun p => residueMass (summandTail A (summandTailCutoff Y) hi)
    (fun _ => 1 / ((summandTail A (summandTailCutoff Y) hi).card : ℝ)) p
  let ν := fun p => fiberMass (summandTail B (summandTailCutoff Y) hi)
    (fun _ => 1 / ((summandTail B (summandTailCutoff Y) hi).card : ℝ)) (negativeResidue p)
  have hprime (p) (hp : p ∈ ambient) := Nat.prime_of_mem_primesLE hp
  have hS (p) (hp : p ∈ ambient) : (S p).Nonempty := tailSupport_nonempty hA N p (hprime p hp).pos
  have hT (p) (hp : p ∈ ambient) : (T p).Nonempty :=
    tailSupport_complement_nonempty hB (hprime p hp).pos (hN p (hprime p hp))
  have hcard (p) : (S p).card + (T p).card = p := tailSupport_card_add_complement A N p
  have hnon (p) (hp : p ∈ ambient) : 0 ≤ Real.log (p : ℝ) * collisionDefect p (S p) (T p) (μ p) (ν p) :=
    mul_nonneg (Real.log_natCast_nonneg p) (collisionDefect_nonneg _ _ _ _ (hS p hp) (hT p hp) (hcard p).le)
  have hbudget : (∑ p ∈ ambient, Real.log (p : ℝ) * collisionDefect p (S p) (T p) (μ p) (ν p)) ≤
      tailDefectBudget a C Y := by
    apply uniform_tail_collision_bound hA hB N (summandTailCutoff Y) hi a Y C ha
      hcut.1 hcut.2.1 hhi hcut.2.2 (fun p hp => hN p (Nat.prime_of_mem_primesLE hp))
    · simpa only [positiveSummandTail_card] using hsa
    · simpa only [negativeSummandTail_card] using hsb
    · exact hM.lower
  have hD0 : 0 ≤ tailDefectBudget a C Y := (Finset.sum_nonneg hnon).trans hbudget
  obtain ⟨_, hcellcut, _⟩ := hwindow Y (Real.exp ((1 / 100 : ℝ) * L)) hYlo hYhi le_rfl
    (Real.exp_le_exp.mpr (by linarith))
  have hQA : Q ⊆ ambient := by
    intro p hp
    obtain ⟨hpp, _, _, hupper⟩ := mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp hp).1
    have hlog : Real.log (p : ℝ) ≤ Real.log (tailCollisionCutoff Y : ℝ) := by
      have hh : Real.exp ((6 / 1000 : ℝ) * L) ≤ Real.exp ((1 / 100 : ℝ) * L) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have hQpos : (0 : ℝ) < tailCollisionCutoff Y := by
      exact_mod_cast (tailCollisionCutoff_bounds Y hcut.1 hcut.2.1).1
    exact Nat.mem_primesLE.mpr ⟨by exact_mod_cast (Real.log_le_log_iff
      (by exact_mod_cast hpp.pos) hQpos).mp hlog, hpp⟩
  have hMQ : L / 16000 ≤ ∑ p ∈ Q, (p : ℝ)⁻¹ := hmass D (by simpa only [one_mul] using hD)
  have hsmall : 4 * tailDefectBudget a C Y / Real.exp ((4 / 1000 : ℝ) * L) ≤
      (∑ p ∈ Q, (p : ℝ)⁻¹) / 2 := by
    have hb := tailDefectBudget_linear a C L Y hL hYp hYhi
    have hK := tailCellLinearRate_nonneg a C
    have hprod := mul_le_mul_of_nonneg_right hratio (show 0 ≤ L by linarith)
    apply le_trans _ (show L / 32000 ≤ (∑ p ∈ Q, (p : ℝ)⁻¹) / 2 by linarith)
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    nlinarith
  have hbal := collision_harmonic_prior_balanced_mass P Q Q hQP (fun _ hp => hp) S T μ ν
    (tailDefectBudget a C Y) (Real.exp ((4 / 1000 : ℝ) * L)) (Real.exp_pos _)
    (fun p hp => hprime p (hQA hp)) (fun p hp => hS p (hQA hp)) (fun p hp => hT p (hQA hp))
    (fun p _ => hcard p)
    (fun p hp => (mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp hp).1).2.2.1.le)
    ((Finset.sum_le_sum_of_subset_of_nonneg hQA (fun p hp _ => hnon p hp)).trans hbudget)
    ((by linarith : 0 < L / 16000).trans_le hMQ) hsmall
  have he (p : P) := tailDensityMask_balanced_iff A N p
  apply hbal.trans_eq
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : (p : ℕ) ∈ Q
  · have hb := (he p (hprime p (hQA hp)).pos)
    simp only [hb, S]
  · have hz : primeSubsetPrior P Q p = 0 := by simp only [primeSubsetPrior, hp, ite_false]
    simp only [hz, ite_self]

end Ostmann

end OAI

end
