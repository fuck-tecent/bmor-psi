import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootCellPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCoordinatePrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityKernelPacking
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.GroupedPhaseFactorization
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetTreeData
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantSamples
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholeShellGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialStatistic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSlotSpectator.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def movingSlotModulus {σ : Type*} (value : σ → ℕ) (x : MovingSlotState σ) : ℕ :=
  match x with
  | ⟨0, .leaf _ regular, XL, XR⟩ => XL * XR * MovingSlotReversal.naturalProduct value regular
  | ⟨_ + 1, .node _ CL CR _ _ _, XL, XR⟩ =>
      XL * XR * MovingSlotReversal.naturalProduct value (CL ++ CR)

noncomputable def movingSlotSpectator {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (g : ZMod q → ℂ) (D : (ZMod q)ˣ) :
    {n : ℕ} → MovingSlotData σ n → ℕ → ℕ → ℂ
  | _, .leaf s regular, XL, XR =>
      g ((s : ZMod q) / ((D : ZMod q) *
        ((XL * XR * MovingSlotReversal.naturalProduct value regular : ℕ) : ZMod q)))
  | _, .node s CL CR u left right, XL, XR =>
      let p := (MovingSlotData.step s CL CR u left right false).naturalPivot value XL XR
      if (p : ZMod q) = 0 then 0 else
        movingSlotSpectator value g D left p XL * star (movingSlotSpectator value g D right p XR)


theorem movingSlotWeight_spectator {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ)
    (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (hextra : ∀ x s v w, extra x s v w ≠ 0 →
      (historyPivot (movingSlotSystem value childBound pivotBound) x s v w : ZMod q) ≠ 0)
    (g : ZMod q → ℂ) (D : (ZMod q)ˣ)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (XL XR : ℕ) :
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
        (fun x s => F x s * spectatorHistoryLeaf (movingSlotModulus value) g D x s)
        (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, XL, XR⟩ t =
      recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
        (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, XL, XR⟩ t *
      movingSlotSpectator value g D T XL XR := by
  let sys := movingSlotSystem value childBound pivotBound
  let cutoff := movingSlotCutoff value childBound pivotBound extra
  induction T generalizing XL XR with
  | leaf s regular =>
    have hs : s = t := hT
    simp only [recursiveTransferWeight, spectatorHistoryLeaf, movingSlotModulus,
      movingSlotSpectator, hs]
  | @node n s CL CR u left right ihL ihR =>
    let x : MovingSlotState σ := ⟨n + 1, .node s CL CR u left right, XL, XR⟩
    by_cases hw : recursiveTransferWeight sys F cutoff (n + 1) x t = 0
    · rw [recursiveTransferWeight_mul_leaf]
      change recursiveTransferWeight sys F cutoff (n + 1) x t * _ =
        recursiveTransferWeight sys F cutoff (n + 1) x t * _
      rw [hw, zero_mul, zero_mul]
    · obtain ⟨P, hvalid, _, _⟩ := recursiveTransferWeight_nonzero_valid sys F cutoff _ x t hw
      have hnode := recursiveTransferWeight_node sys F cutoff n x t P hvalid
      have hcut : cutoff x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) ≠ 0 := by
        intro hz
        apply hw
        rw [hnode, hz, Complex.ofReal_zero, zero_mul, zero_mul]
      have hinfo : (0 < MovingSlotReversal.naturalProduct value u ∧
          MovingSlotReversal.naturalProduct value u ∣ P) ∧
          extra x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) ≠ 0 := by
        change (if 0 < MovingSlotReversal.naturalProduct value u ∧
          MovingSlotReversal.naturalProduct value u ∣ historyPivot sys x t.1
            (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
          then extra x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) else 0) ≠ 0 at hcut
        rw [hvalid.historyPivot_eq] at hcut
        split_ifs at hcut with hd
        · exact ⟨hd, hcut⟩
        · exact False.elim (hcut rfl)
      let p := P / MovingSlotReversal.naturalProduct value u
      have hP : P = MovingSlotReversal.naturalProduct value u * p :=
        (Nat.mul_div_cancel' hinfo.1.2).symm
      have hPq : (P : ZMod q) ≠ 0 := by
        have h := hextra x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) hinfo.2
        rwa [hvalid.historyPivot_eq] at h
      have hpq : (p : ZMod q) ≠ 0 := by
        intro hp
        apply hPq
        rw [hP, Nat.cast_mul, hp, mul_zero]
      have hrel : left.frequency * ((XR * MovingSlotReversal.naturalProduct value CR : ℕ) : ℤ) -
          right.frequency * ((XL * MovingSlotReversal.naturalProduct value CL : ℕ) : ℤ) =
          s * ((MovingSlotReversal.naturalProduct value u * p : ℕ) : ℤ) := by
        simpa only [sys, movingSlotSystem, MovingSlotState.leftProduct, MovingSlotState.rightProduct,
          x, ← hT.1, ← hT.2.1.root, ← hT.2.2.root, hP, Int.cast_natCast] using hvalid.relation
      have hnat : (MovingSlotData.step s CL CR u left right false).naturalPivot value XL XR = p := by
        unfold MovingSlotReversal.naturalPivot movingGiantPivot
        simp only [MovingSlotData.step, Nat.mul_one]
        rw [reconstructedPivot_of_eq _ _ (by simpa only [← hT.1] using hvalid.root_ne_zero)
          (MovingSlotReversal.naturalProduct value u * p) hrel]
        exact Nat.mul_div_cancel_left p hinfo.1.1
      rw [recursiveTransferWeight_node _ _ _ _ _ _ P hvalid, hnode]
      change (cutoff x t.1 _ _ : ℂ) *
          recursiveTransferWeight sys (fun x s => F x s * spectatorHistoryLeaf (movingSlotModulus value) g D x s)
            cutoff n ⟨n, left, p, XL⟩ t.2.1 *
          star (recursiveTransferWeight sys (fun x s => F x s * spectatorHistoryLeaf (movingSlotModulus value) g D x s)
            cutoff n ⟨n, right, p, XR⟩ t.2.2) =
        ((cutoff x t.1 _ _ : ℂ) * recursiveTransferWeight sys F cutoff n ⟨n, left, p, XL⟩ t.2.1 *
          star (recursiveTransferWeight sys F cutoff n ⟨n, right, p, XR⟩ t.2.2)) * _
      rw [ihL t.2.1 hT.2.1 p XL, ihR t.2.2 hT.2.2 p XR]
      rw [movingSlotSpectator, hnat, ite_eq_right hpq]
      simp only [star_mul]
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSampleSpectator.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

@[simp] theorem MovingGiantTree.castConstant_amplitude {q : ℕ} [Fact q.Prime]
    (g : ZMod q → ℂ) (D : (ZMod q)ˣ) {n C E : ℕ} (h : C = E)
    (T : MovingGiantTree n C) (XL XR : ℕ) (bulk : TreeLeafTuple ℕ n) :
    movingGiantAmplitude g D (T.castConstant h) XL XR bulk =
      movingGiantAmplitude g D T XL XR bulk := by
  subst E
  rfl

theorem buildMovingSlotData_spectator {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (g : ZMod q → ℂ) (D : (ZMod q)ˣ) (n : ℕ)
    (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n) (XL XR : ℕ) :
    movingSlotSpectator value g D (buildMovingSlotData n t small bulk samples) XL XR =
      movingGiantAmplitude g D
        (buildMovingGiantTree n t (movingSlotValues value n small) (samples.values value))
        XL XR (movingSlotValues value n bulk) := by
  induction samples generalizing XL XR with
  | leaf =>
    simp only [buildMovingSlotData, movingSlotSpectator, MovingSampleSlots.values,
      buildMovingGiantTree, movingGiantAmplitude, movingSlotValues, treeLeafProduct,
      flattenMovingSlots, movingNaturalProduct_append, Nat.mul_assoc]
  | @node n samples left right ihL ihR =>
    let u := movingCompensationSlots n samples
    let L := buildMovingSlotData n t.2.1 (appendMovingSlotLeaves n u small.1) bulk.1 left
    let R := buildMovingSlotData n t.2.2 (appendMovingSlotLeaves n u small.2) bulk.2 right
    let p := (MovingSlotData.step t.1
      (flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1)
      (flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2)
      (flattenMovingSlots n u) L R false).naturalPivot value XL XR
    have hp : p = movingGiantPivot t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
        (treeLeafProduct n (movingSlotValues value n small.1))
        (treeLeafProduct n (movingSlotValues value n small.2))
        (treeLeafProduct n (compensationLeafProducts n (movingCompensationValues value n samples)))
        XL XR (treeLeafProduct n (movingSlotValues value n bulk.1))
        (treeLeafProduct n (movingSlotValues value n bulk.2)) := by
      simp only [p, L, R, MovingSlotReversal.naturalPivot, MovingSlotData.step,
        buildMovingSlotData_frequency, movingNaturalProduct_append, movingSlotValues_flatten,
        movingGiantPivot, Nat.mul_one, Nat.mul_assoc]
      rw [← movingCompensationValues_product]
    have hL := ihL t.2.1 (appendMovingSlotLeaves n u small.1) bulk.1 p XL
    have hR := ihR t.2.2 (appendMovingSlotLeaves n u small.2) bulk.2 p XR
    change (if (p : ZMod q) = 0 then 0 else
      movingSlotSpectator value g D L p XL * star (movingSlotSpectator value g D R p XR)) = _
    rw [hL, hR]
    simp only [buildMovingGiantTree, MovingSampleSlots.values, movingSlotValues,
      movingGiantAmplitude, MovingGiantTree.castConstant_frequency,
      buildMovingGiantTree_frequency, MovingGiantTree.castConstant_amplitude]
    rw [← hp]
    dsimp only [u]
    rw [movingSlotValues_append, movingSlotValues_append, movingCompensationValues_product]
    rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFullSpectator.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical


theorem moving_full_coefficient_spectator_diagram {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ)
    (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (hextra : ∀ x s v w, extra x s v w ≠ 0 →
      (historyPivot (movingSlotSystem value childBound pivotBound) x s v w : ZMod q) ≠ 0)
    (n : ℕ) (t : FrequencyTree ℤ n) (small : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n)
    (hfreq : movingGiantFrequencyUnits q n t)
    (hsmall : ((treeLeafProduct n (movingSlotValues value n small) : ℕ) : ZMod q) ≠ 0)
    (hsamples : (samples.values value).UnitsAt q) :
    ∃ (C : (ZMod q)ˣ) (R : RationalTreeData (ZMod q)ˣ n C),
      ∀ (g : ZMod q → ℂ) (D : (ZMod q)ˣ) (bulk : TreeLeafTuple (List σ) n)
        (bulkResidue : TreeLeafTuple (ZMod q)ˣ n) (XL XR : ℕ) (A B : (ZMod q)ˣ),
        (XL : ZMod q) = A → (XR : ZMod q) = B →
        TreeNaturalLift n (movingSlotValues value n bulk) bulkResidue →
        let state : MovingSlotState σ := ⟨n, buildMovingSlotData n t small bulk samples, XL, XR⟩
        recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
          (fun x s => F x s * spectatorHistoryLeaf (movingSlotModulus value) g D x s)
          (movingSlotCutoff value childBound pivotBound extra) n state t =
        recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
          (movingSlotCutoff value childBound pivotBound extra) n state t *
          rationalTreeAmplitude g D R A B (transferConjugations n false) bulkResidue := by
  let T := buildMovingGiantTree n t (movingSlotValues value n small) (samples.values value)
  have hT : T.UnitsAt q := buildMovingGiantTree_units t _ _ hfreq hsmall hsamples
  obtain ⟨C, R, _, _, hR⟩ := T.exists_residue_diagram hT
  refine ⟨C, R, ?_⟩
  intro g D bulk bulkResidue XL XR A B hA hB hbulk
  dsimp only
  let state : MovingSlotState σ := ⟨n, buildMovingSlotData n t small bulk samples, XL, XR⟩
  let W := recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
    (movingSlotCutoff value childBound pivotBound extra) n state t
  rw [movingSlotWeight_spectator value childBound pivotBound F extra hextra g D _ t
    (buildMovingSlotData_follows n t small bulk samples) XL XR,
    buildMovingSlotData_spectator]
  by_cases hW : W = 0
  · change W * _ = W * _
    rw [hW, zero_mul, zero_mul]
  · have hi := movingSlotWeight_nonzero_integral value childBound pivotBound F extra
      (buildMovingSlotData n t small bulk samples) t (buildMovingSlotData_follows n t small bulk samples)
      XL XR hW
    have hi' := (buildMovingSlotData_integral value n t small bulk samples XL XR).mp hi
    have he := hR g D XL XR A B (movingSlotValues value n bulk) bulkResidue hA hB hbulk hi' false
    change W * _ = W * _
    exact congrArg (fun z : ℂ => W * z) he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSpectatorProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical


theorem movingSlotWeight_spectator_product {σ I : Type*}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ)
    (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (hextra : ∀ i x s v w, extra x s v w ≠ 0 →
      (historyPivot (movingSlotSystem value childBound pivotBound) x s v w : ZMod (q i)) ≠ 0)
    (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (XL XR : ℕ) :
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
        (fun x s => F x s * ∏ i ∈ S, spectatorHistoryLeaf (movingSlotModulus value) (g i) (D i) x s)
        (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, XL, XR⟩ t =
      recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
        (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, XL, XR⟩ t *
        ∏ i ∈ S, movingSlotSpectator value (g i) (D i) T XL XR := by
  induction S using Finset.induction_on generalizing F with
  | empty => simp only [Finset.prod_empty, mul_one]
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    have he : (fun x s => F x s * (spectatorHistoryLeaf (movingSlotModulus value) (g i) (D i) x s *
        ∏ j ∈ S, spectatorHistoryLeaf (movingSlotModulus value) (g j) (D j) x s)) =
        (fun x s => (F x s * ∏ j ∈ S, spectatorHistoryLeaf (movingSlotModulus value) (g j) (D j) x s) *
          spectatorHistoryLeaf (movingSlotModulus value) (g i) (D i) x s) := by
      funext x s
      ring
    rw [he, movingSlotWeight_spectator value childBound pivotBound _ extra (hextra i)
      (g i) (D i) T t hT XL XR, ih]
    ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RootCellErrorRates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped BigOperators
open MeasureTheory

theorem weighted_giant_atom_rate (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ u B : ℝ,
      Real.exp ((49 / 1000 : ℝ) * L) ≤ u →
      B ≤ Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      B * Real.exp (-u) ≤ Real.exp (-Real.exp ((13 / 1000 : ℝ) * L)) := by
  filter_upwards [arithmetic_error_absorption (12 / 1000) (49 / 1000) (13 / 1000) C 1 d
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)] with L hL
  intro u B hu hB
  calc
    _ ≤ Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le
    _ ≤ Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) *
        Real.exp (-Real.exp ((49 / 1000 : ℝ) * L)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hu)) (Real.exp_pos _).le
    _ ≤ _ := by simpa only [one_mul, neg_mul] using hL


theorem PublishedProgressionInput.root_cell_error_rate (P : PublishedProgressionInput)
    (C : ℝ) (d K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ Q : ℕ, 2 ≤ Q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ N : ℕ, N ≤ K → ∀ s V B : ℕ → ℝ,
      (∀ j < N, Real.exp ((49 / 1000 : ℝ) * L) ≤ s j) →
      (∀ j < N, V j ≤ Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L))) →
      (∀ j < N, B j ≤ Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L))) →
      (∑ j ∈ Finset.range N,
        (V j * (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt (s j)) +
          Real.exp (-P.kappa * s j / Real.log (4 * (Q : ℝ)))) + B j * Real.exp (-(s j)))) ≤
        Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) := by
  filter_upwards [P.weighted_giant_budget_rate C d, weighted_giant_atom_rate C d,
    constant_mul_double_exp_le (2 * (K : ℝ)) 1 (13 / 1000) (125 / 10000)
      (by positivity) (by norm_num) (by norm_num) (by norm_num)] with L hP hA hK
  intro Q hQ hlog N hNK s V B hs hV hB
  calc
    _ ≤ ∑ _j ∈ Finset.range N, 2 * Real.exp (-Real.exp ((13 / 1000 : ℝ) * L)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjN := Finset.mem_range.mp hj
      linarith [hP Q hQ hlog (s j) (V j) (hs j hjN) (hV j hjN),
        hA (s j) (B j) (hs j hjN) (hB j hjN)]
    _ = 2 * (N : ℝ) * Real.exp (-Real.exp ((13 / 1000 : ℝ) * L)) := by simp; ring
    _ ≤ 2 * (K : ℝ) * Real.exp (-Real.exp ((13 / 1000 : ℝ) * L)) := by
      gcongr
    _ ≤ _ := by simpa only [one_mul, neg_mul] using hK


theorem PublishedProgressionInput.root_cell_prime_rate (P : PublishedProgressionInput)
    (C : ℝ) (d K k : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ Q q a : ℕ, 2 ≤ Q → 1 ≤ q → q ≤ Q → a.Coprime q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ u v : ℝ, Real.exp ((49 / 1000 : ℝ) * L) ≤ u → u ≤ v → v ≤ u + 1 →
      ∀ (F : Fin k → ClippedPolynomialFactor) (S : Finset ℝ), S.card + 1 ≤ K →
      (∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S) →
      ∀ (c : (S → Ordering) → ℂ) (B : ℝ), 0 ≤ B → (∀ code, ‖c code‖ ≤ B) →
      2 * B * smoothPolynomialBudget F ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      ∃ (s : ℕ → ℝ) (N : ℕ) (b : ℕ → ℂ),
        Monotone s ∧ s 0 = u ∧ s N = v ∧ N ≤ S.card + 1 ∧ (∀ j, ‖b j‖ ≤ B) ∧
        ‖complexPrimeInterval q a u v
            (fun y => c (rootCellCode S (Real.exp y)) * smoothPolynomialWeight F (Real.exp y)) -
          ∑ j ∈ Finset.range N, ∫ y in Set.Ioc (s j) (s (j + 1)),
            b j * smoothPolynomialWeight F (Real.exp y) *
              (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
            Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) := by
  filter_upwards [P.root_cell_error_rate C d K, eventually_ge_atTop (0 : ℝ)] with L hL hL0
  intro Q q a hQ hq hqQ ha hlog u v hu huv hshort F S hSK hroots c B hB hc hbudget
  have hu1 : 1 ≤ u := (Real.one_le_exp (by positivity)).trans hu
  obtain ⟨s, N, b, hs, hs0, hsN, hN, hb, herr⟩ := P.root_cell_prime_comparison
    hQ hq hqQ ha u v hu1 huv hshort F S hroots c B hB hc
  refine ⟨s, N, b, hs, hs0, hsN, hN, hb, herr.trans ?_⟩
  apply hL Q hQ hlog N (hN.trans hSK) s
    (fun j => ‖b j‖ * smoothPolynomialBudget F)
    (fun _ => 2 * B * smoothPolynomialBudget F)
  · intro j _
    exact hu.trans (by rw [← hs0]; exact hs (Nat.zero_le _))
  · intro j _
    have hbF := mul_le_mul_of_nonneg_right (hb j) (smoothPolynomialBudget_nonneg F)
    have hBF : 0 ≤ B * smoothPolynomialBudget F := mul_nonneg hB (smoothPolynomialBudget_nonneg F)
    nlinarith
  · intro j _
    exact hbudget

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/PrimeTupleResidueRow.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def primeTupleResidueRow (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {n : ℕ} (χ : Fin n → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : Fin n → P → ℂ) (t : ∀ p : ℕ, ZMod p) (Y : ℕ) (ε : Fin n → ℤ)
    (x : Fin n → P) (u : Fin (∏ i, (x i : ℕ))) : ℂ := by
  letI : ∀ i, Fact (x i : ℕ).Prime := fun i => ⟨hP (x i) (x i).property⟩
  exact groupedResidueRow (fun i => (x i : ℕ)) (fun i => χ i (x i))
    (fun i => κ i (x i)) (fun i => t (x i)) Y ε u

theorem primeTupleResidueRow_norm_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {n : ℕ} (χ : Fin n → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : Fin n → P → ℂ) (hκ : ∀ i p, ‖κ i p‖ ≤ 1) (t : ∀ p : ℕ, ZMod p)
    (Y : ℕ) (ε : Fin n → ℤ) (x : Fin n → P) (u : Fin (∏ i, (x i : ℕ))) :
    ‖primeTupleResidueRow P hP χ κ t Y ε x u‖ ≤ 1 := by
  let : ∀ i, Fact (x i : ℕ).Prime := fun i => ⟨hP (x i) (x i).property⟩
  exact groupedResidueRow_norm_le_one (fun i => (x i : ℕ)) (fun i => χ i (x i))
    (fun i => κ i (x i)) (fun i => hκ i (x i)) (fun i => t (x i)) Y ε u

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSamplePrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

def movingSampleNodeEquiv (A : Type*) (n : ℕ) :
    TreeLeafTuple (Fin 4 → A) n × MovingSampleSlots A n × MovingSampleSlots A n ≃
      MovingSampleSlots A (n + 1) where
  toFun x := .node x.1 x.2.1 x.2.2
  invFun x := match x with | .node a l r => (a, l, r)
  left_inv _ := rfl
  right_inv x := by cases x; rfl

def movingSampleZeroEquiv (A : Type*) : Unit ≃ MovingSampleSlots A 0 where
  toFun _ := .leaf
  invFun _ := ()
  left_inv _ := rfl
  right_inv x := by cases x; rfl

noncomputable instance movingSampleSlotsFintype (A : Type*) [Fintype A] :
    (n : ℕ) → Fintype (MovingSampleSlots A n)
  | 0 => Fintype.ofEquiv Unit (movingSampleZeroEquiv A)
  | n + 1 => @Fintype.ofEquiv _ _
      (@instFintypeProd _ _ (treeLeafTupleFintype (Fin 4 → A) n)
        (@instFintypeProd _ _ (movingSampleSlotsFintype A n) (movingSampleSlotsFintype A n)))
      (movingSampleNodeEquiv A n)

noncomputable def movingCompensationPrior {A : Type*} (μ : A → ℝ) :
    (n : ℕ) → TreeLeafTuple (Fin 4 → A) n → ℝ
  | 0, a => ∏ i : Fin 4, μ (a i)
  | n + 1, a => movingCompensationPrior μ n a.1 * movingCompensationPrior μ n a.2

noncomputable def movingSamplesPrior {A : Type*} (μ : ℕ → A → ℝ) :
    {n : ℕ} → MovingSampleSlots A n → ℝ
  | _, .leaf => 1
  | n + 1, .node a l r =>
      movingCompensationPrior (μ n) n a * movingSamplesPrior μ l * movingSamplesPrior μ r

theorem movingCompensationPrior_nonneg {A : Type*} (μ : A → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (n : ℕ) (a : TreeLeafTuple (Fin 4 → A) n) :
    0 ≤ movingCompensationPrior μ n a := by
  induction n with
  | zero => exact Finset.prod_nonneg (fun i _ => hμ (a i))
  | succ n ih => exact mul_nonneg (ih a.1) (ih a.2)

theorem movingSamplesPrior_nonneg {A : Type*} (μ : ℕ → A → ℝ)
    (hμ : ∀ n a, 0 ≤ μ n a) {n : ℕ} (a : MovingSampleSlots A n) :
    0 ≤ movingSamplesPrior μ a := by
  induction a with
  | leaf => exact zero_le_one
  | node a l r hl hr =>
      exact mul_nonneg (mul_nonneg (movingCompensationPrior_nonneg _ (hμ _) _ a) hl) hr

theorem movingCompensationPrior_mass {A : Type*} [Fintype A] (μ : A → ℝ)
    (hμ : ∑ a, μ a = 1) (n : ℕ) :
    ∑ a : TreeLeafTuple (Fin 4 → A) n, movingCompensationPrior μ n a = 1 := by
  induction n with
  | zero =>
      change (∑ a : Fin 4 → A, ∏ i : Fin 4, μ (a i)) = 1
      rw [← Fintype.prod_sum]
      simp only [hμ, Finset.prod_const_one]
  | succ n ih =>
      change (∑ a : TreeLeafTuple (Fin 4 → A) n × TreeLeafTuple (Fin 4 → A) n,
        movingCompensationPrior μ n a.1 * movingCompensationPrior μ n a.2) = 1
      rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, ih, one_mul]

theorem sum_movingSample_node {A M : Type*} [Fintype A] [AddCommMonoid M]
    (n : ℕ) (f : MovingSampleSlots A (n + 1) → M) :
    (∑ a, f a) = ∑ u : TreeLeafTuple (Fin 4 → A) n,
      ∑ l : MovingSampleSlots A n, ∑ r : MovingSampleSlots A n, f (.node u l r) := by
  have h := (movingSampleNodeEquiv A n).sum_comp f
  simp only [finite_univ_canonical] at h ⊢
  rw [← h]
  have h₁ := Fintype.sum_prod_type (fun x : TreeLeafTuple (Fin 4 → A) n ×
      MovingSampleSlots A n × MovingSampleSlots A n => f ((movingSampleNodeEquiv A n) x))
  simp only [finite_univ_canonical] at h₁
  rw [h₁]
  apply Finset.sum_congr rfl
  intro u _
  have h₂ := Fintype.sum_prod_type (fun x : MovingSampleSlots A n × MovingSampleSlots A n =>
    f (.node u x.1 x.2))
  simp only [finite_univ_canonical] at h₂
  refine Eq.trans ?_ h₂
  apply Finset.sum_congr rfl
  intro x _
  rfl

theorem movingSamplesPrior_mass {A : Type*} [Fintype A] (μ : ℕ → A → ℝ)
    (hμ : ∀ n, ∑ a, μ n a = 1) (n : ℕ) :
    ∑ a : MovingSampleSlots A n, movingSamplesPrior μ a = 1 := by
  induction n with
  | zero =>
      have h := (movingSampleZeroEquiv A).sum_comp (movingSamplesPrior μ)
      simpa only [movingSampleZeroEquiv, Equiv.coe_fn_mk, movingSamplesPrior,
        Finset.univ_unique, Finset.sum_singleton] using h.symm
  | succ n ih =>
      rw [sum_movingSample_node]
      simp only [movingSamplesPrior, ← Finset.mul_sum, ih, mul_one,
        movingCompensationPrior_mass _ (hμ n)]


theorem movingSamplesPrior_node_product {A : Type*} [Fintype A]
    (μ : ℕ → A → ℝ) (n : ℕ)
    (c : TreeLeafTuple (Fin 4 → A) n → ℂ)
    (L R : TreeLeafTuple (Fin 4 → A) n → MovingSampleSlots A n → ℂ) :
    (∑ a : MovingSampleSlots A (n + 1), (movingSamplesPrior μ a : ℂ) *
      (match a with | .node u l r => c u * L u l * star (R u r))) =
      ∑ u : TreeLeafTuple (Fin 4 → A) n, (movingCompensationPrior (μ n) n u : ℂ) * c u *
        (∑ l : MovingSampleSlots A n, (movingSamplesPrior μ l : ℂ) * L u l) *
          star (∑ r : MovingSampleSlots A n, (movingSamplesPrior μ r : ℂ) * R u r) := by
  rw [sum_movingSample_node]
  apply Finset.sum_congr rfl
  intro u _
  simp only [movingSamplesPrior, Complex.ofReal_mul, star_sum, star_mul,
    Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSampleCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

def MovingSampleIndex : ℕ → Type
  | 0 => Empty
  | n + 1 => (TreeLeafIndex n × Fin 4) ⊕ (Bool × MovingSampleIndex n)

instance movingSampleIndexFintype : (n : ℕ) → Fintype (MovingSampleIndex n)
  | 0 => inferInstanceAs (Fintype Empty)
  | n + 1 => @instFintypeSum _ _ inferInstance
      (@instFintypeProd _ _ inferInstance (movingSampleIndexFintype n))

def movingSampleTier : {n : ℕ} → MovingSampleIndex n → ℕ
  | n + 1, .inl _ => n
  | _ + 1, .inr (_, i) => movingSampleTier i

theorem movingSampleTier_lt {n : ℕ} (i : MovingSampleIndex n) : movingSampleTier i < n := by
  induction n with
  | zero => exact Empty.elim i
  | succ n ih =>
      rcases i with i | ⟨b, i⟩
      · exact Nat.lt_succ_self n
      · exact (ih i).trans (Nat.lt_succ_self n)

theorem card_movingSampleIndex (n : ℕ) : Fintype.card (MovingSampleIndex n) = 2 * n * 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Fintype.card ((TreeLeafIndex n × Fin 4) ⊕ (Bool × MovingSampleIndex n)) = _
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, card_treeLeafIndex, ih, pow_succ]
      ring

def movingSampleCoordinates (A : Type*) : (n : ℕ) →
    MovingSampleSlots A n ≃ (MovingSampleIndex n → A)
  | 0 =>
      { toFun := fun _ i => Empty.elim i
        invFun := fun _ => .leaf
        left_inv := fun a => by cases a; rfl
        right_inv := fun a => by funext i; exact Empty.elim i }
  | n + 1 =>
      { toFun := fun a => match a with
          | .node u l r => fun i => match i with
              | .inl (t, j) => treeLeafTupleEquiv (Fin 4 → A) n u t j
              | .inr (true, i) => movingSampleCoordinates A n l i
              | .inr (false, i) => movingSampleCoordinates A n r i
        invFun := fun a => .node
          ((treeLeafTupleEquiv (Fin 4 → A) n).symm (fun t j => a (.inl (t, j))))
          ((movingSampleCoordinates A n).symm (fun i => a (.inr (true, i))))
          ((movingSampleCoordinates A n).symm (fun i => a (.inr (false, i))))
        left_inv := by
          intro a
          cases a with
          | node u l r =>
              simp only [Equiv.symm_apply_apply]
        right_inv := by
          intro a
          funext i
          rcases i with ⟨t, j⟩ | ⟨b, i⟩
          · exact congrFun (congrFun ((treeLeafTupleEquiv (Fin 4 → A) n).apply_symm_apply
                (fun t j => a (.inl (t, j)))) t) j
          · cases b <;> exact congrFun ((movingSampleCoordinates A n).apply_symm_apply _) i }

theorem movingCompensationPrior_indexed {A : Type*} (μ : A → ℝ) (n : ℕ)
    (a : TreeLeafTuple (Fin 4 → A) n) :
    movingCompensationPrior μ n a =
      ∏ t : TreeLeafIndex n, ∏ j : Fin 4, μ (treeLeafTupleEquiv (Fin 4 → A) n a t j) := by
  induction n with
  | zero =>
      change (∏ j : Fin 4, μ (a j)) = ∏ _t : Unit, ∏ j : Fin 4, μ (a j)
      simp only [Fintype.prod_unique]
  | succ n ih =>
      change movingCompensationPrior μ n a.1 * movingCompensationPrior μ n a.2 =
        ∏ t : TreeLeafIndex n ⊕ TreeLeafIndex n,
          ∏ j : Fin 4, μ (treeLeafTupleEquiv (Fin 4 → A) (n + 1) a t j)
      rw [Fintype.prod_sum_type, ih, ih]
      rfl


theorem movingSamplesPrior_coordinates {A : Type*} (μ : ℕ → A → ℝ) (n : ℕ)
    (a : MovingSampleSlots A n) :
    movingSamplesPrior μ a =
      ∏ i : MovingSampleIndex n, μ (movingSampleTier i) (movingSampleCoordinates A n a i) := by
  induction a with
  | leaf => rfl
  | @node n u l r hl hr =>
      change movingCompensationPrior (μ n) n u * movingSamplesPrior μ l * movingSamplesPrior μ r =
        ∏ i : (TreeLeafIndex n × Fin 4) ⊕ (Bool × MovingSampleIndex n), _
      rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type, Fintype.prod_bool,
        movingCompensationPrior_indexed, hl, hr]
      simp only [movingSampleTier, movingSampleCoordinates, Equiv.coe_fn_mk]
      ring

theorem movingSamplesPrior_reindex {A : Type*} [Fintype A] (μ : ℕ → A → ℝ)
    (n : ℕ) (F : MovingSampleSlots A n → ℂ) :
    (∑ a : MovingSampleSlots A n, (movingSamplesPrior μ a : ℂ) * F a) =
      ∑ x : MovingSampleIndex n → A,
        ((∏ i, μ (movingSampleTier i) (x i) : ℝ) : ℂ) *
          F ((movingSampleCoordinates A n).symm x) := by
  have h := (movingSampleCoordinates A n).symm.sum_comp
    (fun a => (movingSamplesPrior μ a : ℂ) * F a)
  rw [← h]
  apply Finset.sum_congr rfl
  intro x _
  rw [movingSamplesPrior_coordinates, Equiv.apply_symm_apply]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSampleCoordinateLevels.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingCompensationSlots_forall {A : Type*} (n : ℕ)
    (a : TreeLeafTuple (Fin 4 → A) n) (P : A → Prop)
    (h : ∀ t j, P (treeLeafTupleEquiv (Fin 4 → A) n a t j)) :
    ∀ i ∈ flattenMovingSlots n (movingCompensationSlots n a), P i := by
  induction n with
  | zero =>
      intro i hi
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
      exact h () j
  | succ n ih =>
      intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact ih a.1 (fun t j => h (.inl t) j) i hi
      · exact ih a.2 (fun t j => h (.inr t) j) i hi


theorem movingSampleCoordinates_levels {A : Type*} (tier : A → ℕ)
    (n : ℕ) (x : MovingSampleIndex n → A)
    (hx : ∀ i, tier (x i) = movingSampleTier i) :
    ((movingSampleCoordinates A n).symm x).Levels tier := by
  induction n with
  | zero => trivial
  | succ n ih =>
      let u := (treeLeafTupleEquiv (Fin 4 → A) n).symm (fun t j => x (.inl (t, j)))
      change (∀ i ∈ flattenMovingSlots n (movingCompensationSlots n u), tier i = n) ∧ _ ∧ _
      refine ⟨movingCompensationSlots_forall n u _ ?_, ?_, ?_⟩
      · intro t j
        have hu := congrFun (congrFun
          ((treeLeafTupleEquiv (Fin 4 → A) n).apply_symm_apply
            (fun t j => x (.inl (t, j)))) t) j
        change tier (treeLeafTupleEquiv (Fin 4 → A) n u t j) = n
        rw [hu]
        exact hx (.inl (t, j))
      · exact ih (fun i => x (.inr (true, i))) (fun i => hx (.inr (true, i)))
      · exact ih (fun i => x (.inr (false, i))) (fun i => hx (.inr (false, i)))

def canonicalMovingSamples (n : ℕ) : MovingSampleSlots (MovingSampleIndex n) n :=
  (movingSampleCoordinates (MovingSampleIndex n) n).symm id

theorem canonicalMovingSamples_levels (n : ℕ) :
    (canonicalMovingSamples n).Levels movingSampleTier :=
  movingSampleCoordinates_levels movingSampleTier n id (fun _ => rfl)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSampledRecursion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

def MovingSlotData.frequencyTree {σ : Type*} : {n : ℕ} →
    MovingSlotData σ n → FrequencyTree ℤ n
  | _, .leaf s _ => s
  | _, .node s _ _ _ l r => (s, l.frequencyTree, r.frequencyTree)

theorem buildMovingSlotData_frequencyTree {σ : Type*} (n : ℕ) (t : FrequencyTree ℤ n)
    (small bulk : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) :
    (buildMovingSlotData n t small bulk a).frequencyTree = t := by
  induction a with
  | leaf => rfl
  | node a l r hl hr =>
      exact Prod.ext rfl (Prod.ext (hl _ _ _) (hr _ _ _))


def movingFrequencySkeleton (σ : Type*) : (n : ℕ) → FrequencyTree ℤ n → MovingSlotData σ n
  | 0, t => .leaf t []
  | n + 1, t => .node t.1 [] [] []
      (movingFrequencySkeleton σ n t.2.1) (movingFrequencySkeleton σ n t.2.2)

def MovingSlotData.rootData {σ : Type*} : {n : ℕ} → MovingSlotData σ n → MovingSlotData σ n
  | _, .leaf s regular => .leaf s regular
  | n + 1, .node s CL CR u l r => .node s CL CR u
      (movingFrequencySkeleton σ n l.frequencyTree) (movingFrequencySkeleton σ n r.frequencyTree)

def movingRootState {σ : Type*} (n : ℕ) (t : FrequencyTree ℤ (n + 1))
    (CL CR u : List σ) (XL XR : ℕ) : MovingSlotState σ :=
  ⟨n + 1, .node t.1 CL CR u
    (movingFrequencySkeleton σ n t.2.1) (movingFrequencySkeleton σ n t.2.2), XL, XR⟩


noncomputable def movingLocalExtra {σ : Type*}
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (x : MovingSlotState σ) (s v w : ℤ) : ℝ :=
  E ⟨x.depth, x.data.rootData, x.leftGiant, x.rightGiant⟩ s v w

noncomputable def movingSampleRootFactor {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ (n + 1)) (CL CR u : List σ) (XL XR : ℕ) : ℂ :=
  let x := movingRootState n t CL CR u XL XR
  let sys := movingSlotSystem value childBound pivotBound
  let v := frequencyRoot n t.2.1
  let w := frequencyRoot n t.2.2
  let P := historyPivot sys x t.1 v w
  if ValidTransferNode sys x t.1 v w P then
    (movingSlotCutoff value childBound pivotBound E x t.1 v w : ℂ) else 0


theorem movingSample_weight_node {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ (n + 1))
    (small bulk : TreeLeafTuple (List σ) (n + 1))
    (a : TreeLeafTuple (Fin 4 → σ) n) (l r : MovingSampleSlots σ n) (XL XR : ℕ) :
    let u := movingCompensationSlots n a
    let CL := flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1
    let CR := flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2
    let p := historyPivot (movingSlotSystem value childBound pivotBound)
      (movingRootState n t CL CR (flattenMovingSlots n u) XL XR) t.1
        (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) /
          MovingSlotReversal.naturalProduct value (flattenMovingSlots n u)
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
      (movingSlotCutoff value childBound pivotBound (movingLocalExtra E)) (n + 1)
      ⟨n + 1, buildMovingSlotData (n + 1) t small bulk (.node a l r), XL, XR⟩ t =
        movingSampleRootFactor value childBound pivotBound E n t CL CR (flattenMovingSlots n u) XL XR *
          recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
            (movingSlotCutoff value childBound pivotBound (movingLocalExtra E)) n
            ⟨n, buildMovingSlotData n t.2.1 (appendMovingSlotLeaves n u small.1) bulk.1 l, p, XL⟩ t.2.1 *
          star (recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
            (movingSlotCutoff value childBound pivotBound (movingLocalExtra E)) n
            ⟨n, buildMovingSlotData n t.2.2 (appendMovingSlotLeaves n u small.2) bulk.2 r, p, XR⟩ t.2.2) := by
  dsimp only
  let u := movingCompensationSlots n a
  let CL := flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1
  let CR := flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2
  let x : MovingSlotState σ :=
    ⟨n + 1, buildMovingSlotData (n + 1) t small bulk (.node a l r), XL, XR⟩
  let y := movingRootState n t CL CR (flattenMovingSlots n u) XL XR
  let sys := movingSlotSystem value childBound pivotBound
  let P := historyPivot sys y t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
  have hp : historyPivot sys x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) = P := rfl
  have hv : ValidTransferNode sys x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) P ↔
      ValidTransferNode sys y t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) P := by
    constructor <;> intro h <;>
      exact ⟨h.root_ne_zero, h.root_unit, h.relation, h.pivot_pos, h.pivot_bound,
        h.left_bound, h.right_bound, h.range_gap, h.pivot_unit⟩
  have hc : movingSlotCutoff value childBound pivotBound (movingLocalExtra E) x t.1
        (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) =
      movingSlotCutoff value childBound pivotBound E y t.1
        (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) := by
    unfold movingSlotCutoff
    have he : movingLocalExtra E x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) =
        E y t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) := by
      simp only [movingLocalExtra, x, buildMovingSlotData, MovingSlotData.rootData,
        buildMovingSlotData_frequencyTree]
      rfl
    rw [he]
    rfl
  change recursiveTransferWeight sys F _ (n + 1) x t = _
  rw [recursiveTransferWeight]
  simp only [hp]
  rw [hv, hc]
  by_cases h : ValidTransferNode sys y t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) P
  · simp only [h, ite_true]
    change _ = (if ValidTransferNode sys y t.1 _ _ P then _ else 0) * _ * _
    rw [ite_eq_left h]
    rfl
  · simp only [h, ite_false]
    change 0 = (if ValidTransferNode sys y t.1 _ _ P then _ else 0) * _ * _
    rw [ite_eq_right h, zero_mul, zero_mul]

noncomputable def movingSampledWeight {σ : Type*} [Fintype σ] (value : σ → ℕ)
    (μ : ℕ → σ → ℝ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n) (XL XR : ℕ) : ℂ :=
  ∑ a : MovingSampleSlots σ n, (movingSamplesPrior μ a : ℂ) *
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
      (movingSlotCutoff value childBound pivotBound (movingLocalExtra E)) n
      ⟨n, buildMovingSlotData n t small bulk a, XL, XR⟩ t

theorem movingSampledWeight_node {σ : Type*} [Fintype σ] (value : σ → ℕ)
    (μ : ℕ → σ → ℝ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ (n + 1))
    (small bulk : TreeLeafTuple (List σ) (n + 1)) (XL XR : ℕ) :
    movingSampledWeight value μ childBound pivotBound F E (n + 1) t small bulk XL XR =
      ∑ a : TreeLeafTuple (Fin 4 → σ) n,
        let u := movingCompensationSlots n a
        let CL := flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1
        let CR := flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2
        let p := historyPivot (movingSlotSystem value childBound pivotBound)
          (movingRootState n t CL CR (flattenMovingSlots n u) XL XR) t.1
            (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) /
              MovingSlotReversal.naturalProduct value (flattenMovingSlots n u)
        (movingCompensationPrior (μ n) n a : ℂ) *
          movingSampleRootFactor value childBound pivotBound E n t CL CR (flattenMovingSlots n u) XL XR *
          movingSampledWeight value μ childBound pivotBound F E n t.2.1
            (appendMovingSlotLeaves n u small.1) bulk.1 p XL *
          star (movingSampledWeight value μ childBound pivotBound F E n t.2.2
            (appendMovingSlotLeaves n u small.2) bulk.2 p XR) := by
  unfold movingSampledWeight
  rw [sum_movingSample_node]
  simp_rw [movingSample_weight_node]
  simp only [movingSamplesPrior, Complex.ofReal_mul, star_sum, star_mul,
    Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFieldGiant.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical ComplexConjugate

noncomputable def movingFieldGiantAmplitude {q : ℕ} [Fact q.Prime]
    (g : ZMod q → ℂ) (D : (ZMod q)ˣ) :
    {n C : ℕ} → MovingGiantTree n C → ZMod q → ZMod q →
      TreeLeafTuple (ZMod q)ˣ n → ℂ
  | _, _, .leaf s C, x, y, z =>
      g ((s : ZMod q) / ((D : ZMod q) * x * y * C * (show (ZMod q)ˣ from z)))
  | n + 1, _, .node s CL CR u left right, x, y, z =>
      let v := reconstructedEntry (s : ZMod q) (left.frequency : ZMod q)
        (right.frequency : ZMod q) (u : ZMod q)
        (x * CL * (treeLeafProduct n z.1 : (ZMod q)ˣ))
        (y * CR * (treeLeafProduct n z.2 : (ZMod q)ˣ))
      if v = 0 then 0 else
        movingFieldGiantAmplitude g D left v x z.1 *
          conj (movingFieldGiantAmplitude g D right v y z.2)


theorem MovingGiantTree.exists_field_diagram {q : ℕ} [Fact q.Prime]
    {n C : ℕ} (T : MovingGiantTree n C) (hT : T.UnitsAt q) :
    ∃ (U : (ZMod q)ˣ) (R : RationalTreeData (ZMod q)ˣ n U),
      (C : ZMod q) = U ∧ (T.frequency : ZMod q) = R.frequency ∧
      ∀ (g : ZMod q → ℂ) (D A B : (ZMod q)ˣ)
        (z : TreeLeafTuple (ZMod q)ˣ n) (b : Bool),
        (if b then conj (movingFieldGiantAmplitude g D T A B z)
          else movingFieldGiantAmplitude g D T A B z) =
          rationalTreeAmplitude g D R A B (transferConjugations n b) z := by
  induction T with
  | leaf s C =>
    let S : (ZMod q)ˣ := Units.mk0 (s : ZMod q) hT.1
    let U : (ZMod q)ˣ := Units.mk0 (C : ZMod q) hT.2
    refine ⟨U, .leaf S U, rfl, rfl, ?_⟩
    intro g D A B z b
    have he : (s : ZMod q) / ((D : ZMod q) * A * B * C * (show (ZMod q)ˣ from z)) =
        (rationalTreeArgument S U D A B z : ZMod q) := by
      simp only [rationalTreeArgument, Units.val_div_eq_div_val, Units.val_mul,
        S, U, Units.val_mk0]
    cases b <;> simp only [movingFieldGiantAmplitude, he, rationalTreeAmplitude,
      transferConjugations, Bool.false_eq_true, ↓reduceIte, Complex.star_def]
  | @node n s CL CR u left right ihL ihR =>
    obtain ⟨hs, hCL, hCR, hu, hl, hr⟩ := hT
    let S : (ZMod q)ˣ := Units.mk0 (s : ZMod q) hs
    let A₀ : (ZMod q)ˣ := Units.mk0 (CL : ZMod q) hCL
    let B₀ : (ZMod q)ˣ := Units.mk0 (CR : ZMod q) hCR
    let U₀ : (ZMod q)ˣ := Units.mk0 (u : ZMod q) hu
    obtain ⟨UL, L, hUL, hfL, hL⟩ := ihL hl
    obtain ⟨UR, R, hUR, hfR, hR⟩ := ihR hr
    have eL : UL = U₀ * A₀ := by
      apply Units.ext
      simpa only [U₀, A₀, Units.val_mul, Units.val_mk0, Nat.cast_mul] using hUL.symm
    have eR : UR = U₀ * B₀ := by
      apply Units.ext
      simpa only [U₀, B₀, Units.val_mul, Units.val_mk0, Nat.cast_mul] using hUR.symm
    subst UL
    subst UR
    refine ⟨A₀ * B₀, .node S A₀ B₀ U₀ L R, ?_, rfl, ?_⟩
    · simp only [Nat.cast_mul, Units.val_mul, Units.val_mk0, A₀, B₀]
    intro g D A B z b
    let v := reconstructedEntry (s : ZMod q) (left.frequency : ZMod q)
      (right.frequency : ZMod q) (u : ZMod q)
      ((A : ZMod q) * CL * (treeLeafProduct n z.1 : (ZMod q)ˣ))
      ((B : ZMod q) * CR * (treeLeafProduct n z.2 : (ZMod q)ˣ))
    have hrec : reconstructedEntry (S : ZMod q) L.frequency R.frequency U₀
        ((A * A₀ * treeLeafProduct n z.1 : (ZMod q)ˣ) : ZMod q)
        ((B * B₀ * treeLeafProduct n z.2 : (ZMod q)ˣ) : ZMod q) = v := by
      simp only [v, hfL, hfR, S, U₀, A₀, B₀, Units.val_mul, Units.val_mk0]
    by_cases hv : v = 0
    · cases b <;> simp only [movingFieldGiantAmplitude, show
        reconstructedEntry (s : ZMod q) (left.frequency : ZMod q) (right.frequency : ZMod q)
          (u : ZMod q) ((A : ZMod q) * CL * (treeLeafProduct n z.1 : (ZMod q)ˣ))
          ((B : ZMod q) * CR * (treeLeafProduct n z.2 : (ZMod q)ˣ)) = 0 from hv,
        ↓reduceIte, map_zero, rationalTreeAmplitude, hrec, hv, Bool.false_eq_true, dite_true]
    · let V : (ZMod q)ˣ := Units.mk0 v hv
      have hleft := hL g D V A z.1 b
      have hright := hR g D V B z.2 (!b)
      have hV : Units.mk0
          (reconstructedEntry (S : ZMod q) L.frequency R.frequency U₀
            ((A * A₀ * treeLeafProduct n z.1 : (ZMod q)ˣ) : ZMod q)
            ((B * B₀ * treeLeafProduct n z.2 : (ZMod q)ˣ) : ZMod q))
          (by rw [hrec]; exact hv) = V := Units.ext hrec
      simp only [movingFieldGiantAmplitude, show
        reconstructedEntry (s : ZMod q) (left.frequency : ZMod q) (right.frequency : ZMod q)
          (u : ZMod q) ((A : ZMod q) * CL * (treeLeafProduct n z.1 : (ZMod q)ˣ))
          ((B : ZMod q) * CR * (treeLeafProduct n z.2 : (ZMod q)ˣ)) ≠ 0 from hv,
        ↓reduceIte, rationalTreeAmplitude, transferConjugations]
      rw [dite_eq_right (by rw [hrec]; exact hv), hV, ← hleft, ← hright]
      cases b <;> simp [V, v]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingLineIntegration.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

noncomputable def movingSlotLineProbability {A J : Type*} {n : ℕ}
    (value : A → ℤ) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (path : J → List (MovingSlotReversal (Fin n)))
    (current : J → MovingSlotReversal (Fin n)) (external : Bool)
    (x : Fin n → A) (a : A) : ℝ :=
  let _ : Fact (prime a).Prime := ⟨hprime a⟩
  let φ := integerLineReduction value x (prime a)
  internalLineProbability external
    (fun j => ((movingSlotLine (path j) (current j)).normalized φ).1)
    (fun j => ((movingSlotLine (path j) (current j)).normalized φ).2)

theorem movingSlotLineProbability_eq_flags {A J : Type*} {n : ℕ}
    (value : A → ℤ) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (path : J → List (MovingSlotReversal (Fin n)))
    (current : J → MovingSlotReversal (Fin n)) (base : J) (external : Bool)
    (x : Fin n → A) (a : A)
    (hpath : ∀ j s, s ∈ path j →
      let φ := integerLineReduction value x (prime a)
      φ s.polynomial.v ≠ 0 ∧ φ s.polynomial.w ≠ 0 ∧ φ s.polynomial.u ≠ 0)
    (hcurrent : let φ := integerLineReduction value x (prime a)
      φ (current base).polynomial.v ≠ 0 ∧ φ (current base).polynomial.w ≠ 0) :
    movingSlotLineProbability value prime hprime path current external x a =
      internalLineFlagWeight external (prime a) (fun s => arithmeticTestFlag
        (prime a ∣ (integerTestValue value
          (lineTestPolynomials (fun j => movingSlotLine (path j) (current j)) base s) x).natAbs)) := by
  let : Fact (prime a).Prime := ⟨hprime a⟩
  let φ := integerLineReduction value x (prime a)
  have hsteps (j : J) : ∀ s ∈ (path j).map MovingSlotReversal.polynomial,
      φ s.v ≠ 0 ∧ φ s.w ≠ 0 ∧ φ s.u ≠ 0 := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact hpath j t ht
  have hd (j : J) : φ (movingSlotLine (path j) (current j)).denominator ≠ 0 :=
    movingPolynomialAncestors_denominator _ φ (fun s hs => (hsteps j s hs).2.2)
  have hr := movingHistoryLine_nonzero _ _ _ φ (hsteps base) hcurrent.1 hcurrent.2
  have hz := (movingSlotLine (path base) (current base)).normalized_zero_iff φ (hd base)
  have hr' : ((movingSlotLine (path base) (current base)).normalized φ).1 ≠ 0 ∨
      ((movingSlotLine (path base) (current base)).normalized φ).2 ≠ 0 :=
    hr.imp (fun h h₀ => h (hz.1.mp h₀)) (fun h h₀ => h (hz.2.mp h₀))
  unfold movingSlotLineProbability
  rw [internalLineProbability_eq_flags external _ base φ hd hr']
  change internalLineFlagWeight external (prime a) (fun s => arithmeticTestFlag
    (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod (prime a)))
      (fun i => (value (x i) : ZMod (prime a)))
      (lineTestPolynomials (fun j => movingSlotLine (path j) (current j)) base s) = 0)) = _
  rw [line_divisibility_flags_eq]

theorem internalLineFlagWeight_le_scalar {J : Type*} (external : Bool) (p : ℕ)
    (flags : Bool ⊕ J → Bool) :
    internalLineFlagWeight external p flags ≤ internalLineScalar external p := by
  unfold internalLineFlagWeight
  split_ifs
  · rfl
  · exact internalLineScalar_nonneg external p


theorem line_product_multiplier_bound {A J O : Type*} [Fintype J]
    (prime : A → ℕ) (external : J → Bool) (representative : J → A)
    (weight : ℂ) (B : ℝ)
    (h : ‖weight‖ * ∏ j, internalLineScalar (external j) (prime (representative j)) ≤ B)
    (flags : J × (Bool ⊕ O) → Bool) :
    ‖weight * ∏ j, (internalLineFlagWeight (external j) (prime (representative j))
      (fun s => flags (j, s)) : ℂ)‖ ≤ B := by
  rw [norm_mul, norm_prod]
  have he (j : J) : ‖(internalLineFlagWeight (external j) (prime (representative j))
      (fun s => flags (j, s)) : ℂ)‖ =
      internalLineFlagWeight (external j) (prime (representative j)) (fun s => flags (j, s)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (internalLineFlagWeight_nonneg _ _ _)]
  simp_rw [he]
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg weight)
  exact Finset.prod_le_prod₀ (fun _ _ => internalLineFlagWeight_nonneg _ _ _)
    (fun _ _ => internalLineFlagWeight_le_scalar _ _ _)


theorem moving_line_product_on_support {A J O : Type*} [Fintype J] {n : ℕ}
    (value : A → ℤ) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (path : J → O → List (MovingSlotReversal (Fin n)))
    (current : J → O → MovingSlotReversal (Fin n)) (base : J → O)
    (external : J → Bool) (representative : J → A) (x : Fin n → A) (weight : ℂ)
    (hpath : weight ≠ 0 → ∀ j o s, s ∈ path j o →
      let φ := integerLineReduction value x (prime (representative j))
      φ s.polynomial.v ≠ 0 ∧ φ s.polynomial.w ≠ 0 ∧ φ s.polynomial.u ≠ 0)
    (hcurrent : weight ≠ 0 → ∀ j,
      let φ := integerLineReduction value x (prime (representative j))
      φ (current j (base j)).polynomial.v ≠ 0 ∧ φ (current j (base j)).polynomial.w ≠ 0) :
    weight * ∏ j, (movingSlotLineProbability value prime hprime (path j) (current j)
        (external j) x (representative j) : ℂ) =
      weight * ∏ j, (internalLineFlagWeight (external j) (prime (representative j))
        (fun s => arithmeticTestFlag (prime (representative j) ∣
          (integerTestValue value (lineTestPolynomials
            (fun o => movingSlotLine (path j o) (current j o)) (base j) s) x).natAbs)) : ℂ) := by
  by_cases hw : weight = 0
  · simp only [hw, zero_mul]
  · congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact congrArg (fun r : ℝ => (r : ℂ))
      (movingSlotLineProbability_eq_flags value prime hprime (path j) (current j) (base j)
        (external j) x (representative j) (hpath hw j) (hcurrent hw j))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingLineProductComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical


theorem moving_slot_line_product_comparison {A J O : Type*}
    [Fintype A] [Nonempty A] [Fintype J] [Fintype O] {n : ℕ}
    (value : A → ℤ) (hinj : Function.Injective value)
    (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (path : J → O → List (MovingSlotReversal (Fin (n + 1))))
    (current : J → O → MovingSlotReversal (Fin (n + 1)))
    (base : J → O) (coordinate : J → Fin (n + 1)) (external : J → Bool)
    (k d : ℕ) (F T : ℝ) (hF : 1 ≤ F) (hT : 1 ≤ T)
    (hlen : ∀ j o, (path j o).length ≤ k)
    (hd : ∀ j o, (∀ s ∈ path j o, s.lengthLE d ∧ s.frequencyLE F) ∧
      (current j o).lengthLE d ∧ (current j o).frequencyLE F)
    (habsent : ∀ j o,
      (∀ s ∈ path j o, coordinate j ∉ s.leftSlots ∧ coordinate j ∉ s.rightSlots ∧
        coordinate j ∉ s.compensationSlots) ∧
      coordinate j ∉ (current j o).leftSlots ∧ coordinate j ∉ (current j o).rightSlots)
    (hvalues : ∀ a, |(value a : ℝ)| ≤ T)
    (μ : Fin (n + 1) → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hmass : ∀ i, ∑ a, μ i a = 1)
    (α β V : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hV : 0 < V)
    (hmax : ∀ i a, μ i a ≤ α) (hpmax : ∀ j a, μ (coordinate j) a ≤ β)
    (hsize : ∀ j a, μ (coordinate j) a ≠ 0 → V ≤ Real.log (prime a : ℝ))
    (weight : (Fin (n + 1) → A) → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hweight : ∀ x, ‖weight x‖ *
      ∏ j, internalLineScalar (external j) (prime (x (coordinate j))) ≤ B)
    (hpath : ∀ x, weight x ≠ 0 → ∀ j o s, s ∈ path j o →
      let φ := integerLineReduction value x (prime (x (coordinate j)))
      φ s.polynomial.v ≠ 0 ∧ φ s.polynomial.w ≠ 0 ∧ φ s.polynomial.u ≠ 0)
    (hcurrent : ∀ x, weight x ≠ 0 → ∀ j,
      let φ := integerLineReduction value x (prime (x (coordinate j)))
      φ (current j (base j)).polynomial.v ≠ 0 ∧ φ (current j (base j)).polynomial.w ≠ 0) :
    ‖∑ x, (productPrior μ x : ℂ) * weight x *
      ((∏ j, (movingSlotLineProbability value prime hprime (path j) (current j)
          (external j) x (x (coordinate j)) : ℂ)) -
       ∏ j, (internalLineFlagWeight (external j) (prime (x (coordinate j)))
          (fun s => arithmeticTestFlag (lineTestPolynomials
            (fun o => movingSlotLine (path j o) (current j o)) (base j) s = 0)) : ℂ))‖ ≤
      2 * B * (Fintype.card J * (2 + Fintype.card O)) *
        ((2 * ((k + 1) * d) : ℕ) * α +
          (Real.log (2 * ((2 * (F * T ^ d)) ^ (k + 1)) ^ 2) / V) * β) := by
  let Ψ := fun (x : Fin (n + 1) → A) (flags : J × (Bool ⊕ O) → Bool) =>
    weight x * ∏ j, (internalLineFlagWeight (external j) (prime (x (coordinate j)))
      (fun s => flags (j, s)) : ℂ)
  have hΨ (x : Fin (n + 1) → A) (flags : J × (Bool ⊕ O) → Bool) : ‖Ψ x flags‖ ≤ B :=
    line_product_multiplier_bound prime external (fun j => x (coordinate j)) (weight x) B
      (hweight x) flags
  have h := moving_slot_joint_symbolic_comparison value hinj prime hpInj hprime
    path current base coordinate k d F T hF hT hlen hd habsent hvalues μ hμ hmass
    α β V hα hβ hV hmax hpmax hsize Ψ B hB hΨ
  have he (x : Fin (n + 1) → A) := moving_line_product_on_support value prime hprime
    path current base external (fun j => x (coordinate j)) x (weight x) (hpath x) (hcurrent x)
  convert h using 1
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [Ψ]
  rw [mul_sub, mul_assoc, he, ← mul_sub]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrozenMovingSamples.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingSlotValues_congr {σ : Type*} (v w : σ → ℕ) (n : ℕ)
    (small : TreeLeafTuple (List σ) n)
    (h : ∀ i ∈ flattenMovingSlots n small, v i = w i) :
    movingSlotValues v n small = movingSlotValues w n small := by
  induction n with
  | zero =>
    unfold movingSlotValues MovingSlotReversal.naturalProduct
    congr 1
    exact List.map_congr_left h
  | succ n ih =>
    exact Prod.ext
      (ih small.1 (fun i hi => h i (List.mem_append_left _ hi)))
      (ih small.2 (fun i hi => h i (List.mem_append_right _ hi)))

theorem movingCompensationValues_congr {σ : Type*} (v w : σ → ℕ) (n : ℕ)
    (samples : TreeLeafTuple (Fin 4 → σ) n)
    (h : ∀ i ∈ flattenMovingSlots n (movingCompensationSlots n samples), v i = w i) :
    movingCompensationValues v n samples = movingCompensationValues w n samples := by
  induction n with
  | zero =>
    funext i
    apply h
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  | succ n ih =>
    exact Prod.ext
      (ih samples.1 (fun i hi => h i (List.mem_append_left _ hi)))
      (ih samples.2 (fun i hi => h i (List.mem_append_right _ hi)))


theorem MovingSampleSlots.values_eq_of_levels {σ : Type*} (tier : σ → ℕ)
    (v w : σ → ℕ) (k : ℕ) (heq : ∀ i, tier i < k → v i = w i)
    {n : ℕ} (samples : MovingSampleSlots σ n) (hn : n ≤ k)
    (hlevels : samples.Levels tier) : samples.values v = samples.values w := by
  induction samples with
  | leaf => rfl
  | @node n s left right ihL ihR =>
    change MovingGiantSamples.node (movingCompensationValues v n s) (left.values v) (right.values v) =
      MovingGiantSamples.node (movingCompensationValues w n s) (left.values w) (right.values w)
    congr 1
    · apply movingCompensationValues_congr
      intro i hi
      apply heq
      rw [hlevels.1 i hi]
      omega
    · exact ihL (by omega) hlevels.2.1
    · exact ihR (by omega) hlevels.2.2


theorem frozenMoving_nonbulk_values {σ J : Type*} (tier : σ → ℕ)
    (base value : σ → ℕ) (e : J ↪ σ) (n : ℕ)
    (he : ∀ j, n ≤ tier (e j))
    (hv : ∀ i ∉ Set.range e, value i = base i)
    (small : TreeLeafTuple (List σ) n) (samples : MovingSampleSlots σ n)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, i ∉ Set.range e)
    (hsamples : samples.Levels tier) :
    movingSlotValues value n small = movingSlotValues base n small ∧
      samples.values value = samples.values base := by
  refine ⟨movingSlotValues_congr value base n small (fun i hi => hv i (hsmall i hi)), ?_⟩
  apply samples.values_eq_of_levels tier value base n _ (le_refl _) hsamples
  intro i hi
  apply hv
  rintro ⟨j, rfl⟩
  exact (not_lt_of_ge (he j)) hi

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/IndexedBulkDistinctness.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem bulk_distinctness_removal_indexed {J A : Type*} [Fintype J] [Fintype A]
    (μ : J → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hmass : ∀ i, ∑ a, μ i a = 1) (α : ℝ) (hα : 0 ≤ α)
    (hmax : ∀ i a, μ i a ≤ α) (F : (J → A) → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hF : ∀ x, ‖F x‖ ≤ B) :
    ‖(∑ x : J → A, ((∏ i, μ i (x i) : ℝ) : ℂ) * (if Function.Injective x then F x else 0)) -
      ∑ x : J → A, ((∏ i, μ i (x i) : ℝ) : ℂ) * F x‖ ≤ B * (Fintype.card J : ℝ) ^ 2 * α := by
  let e := (Fintype.equivFin J).symm
  have hi (x : Fin (Fintype.card J) → A) :
      Function.Injective (x ∘ e.symm) ↔ Function.Injective x := by
    constructor
    · intro h
      simpa only [Function.comp_def, Equiv.symm_apply_apply] using h.comp e.injective
    · intro h
      exact h.comp e.symm.injective
  have he₁ := finite_prior_reindex e μ (fun x => if Function.Injective x then F x else 0)
  simp_rw [hi] at he₁
  have he₂ := finite_prior_reindex e μ F
  have h := bulk_distinctness_removal (fun i => μ (e i))
    (fun i => hμ (e i)) (fun i => hmass (e i)) α hα (fun i => hmax (e i))
    (fun x => F (x ∘ e.symm)) B hB (fun x => hF (x ∘ e.symm))
  change ‖(∑ x, ((∏ i, μ (e i) (x i) : ℝ) : ℂ) *
      (if Function.Injective x then F (x ∘ e.symm) else 0)) -
    ∑ x, ((∏ i, μ (e i) (x i) : ℝ) : ℂ) * F (x ∘ e.symm)‖ ≤ _ at h
  simp only [finite_univ_canonical] at he₁ he₂ h ⊢
  rw [he₁, he₂] at h
  exact h

theorem original_bulk_distinctness_removal_indexed {J : Type*} [Fintype J]
    (P : Finset ℕ) (Q : J → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQ : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (H T : ℝ) (hmass : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹ ≤ Real.exp H)
    (hlow : ∀ i p, p ∈ Q i → Real.exp T ≤ (p : ℝ))
    (F : (J → P) → ℂ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ x, ‖F x‖ ≤ B) :
    ‖(∑ x : J → P, ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
        (if Function.Injective x then F x else 0)) -
      ∑ x : J → P, ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) * F x‖ ≤
      B * (Fintype.card J : ℝ) ^ 2 * Real.exp (H - T) := by
  have hmax (i : J) (p : P) : primeSubsetPrior P (Q i) p ≤ Real.exp (H - T) := by
    by_cases hp : (p : ℕ) ∈ Q i
    · exact primeSubsetPrior_le_exp P (Q i) p H T (hmass i) (hlow i p hp)
    · simpa only [primeSubsetPrior, hp, ite_false] using Real.exp_nonneg (H - T)
  have h := bulk_distinctness_removal_indexed (fun i => primeSubsetPrior P (Q i))
    (fun i p => primeSubsetPrior_nonneg P (Q i) p)
    (fun i => primeSubsetPrior_mass P (Q i) (hQP i) (hQ i))
    (Real.exp (H - T)) (Real.exp_nonneg _) hmax F B hB hF
  simp only [finite_univ_canonical] at h ⊢
  convert h using 1
  congr 2
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  split_ifs <;> rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MatchedPriorCorrelation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def counterpartRoleUnary {n : ℕ} (Q : Fin n → Finset ℕ)
    (e : Equiv.Perm (Fin n)) (ν : Fin n → ℕ → ℂ) (i : Fin n) (p : ℕ) : ℂ :=
  (if p ∈ Q (e.symm i) then 1 else 0) * ν i p

theorem counterpartRoleUnary_norm {n : ℕ} (Q : Fin n → Finset ℕ)
    (e : Equiv.Perm (Fin n)) (ν : Fin n → ℕ → ℂ)
    (hν : ∀ i p, ‖ν i p‖ ≤ 1) (i : Fin n) (p : ℕ) :
    ‖counterpartRoleUnary Q e ν i p‖ ≤ 1 := by
  unfold counterpartRoleUnary
  split_ifs
  · simpa only [one_mul] using hν i p
  · simp only [zero_mul, norm_zero, zero_le_one]

theorem counterpartRole_finiteEdgeWeight {n : ℕ} (P : Finset ℕ)
    (Q : Fin n → Finset ℕ) (e : Equiv.Perm (Fin n))
    (E : Fin n → Fin n → ℕ → ℕ → ℂ) (ν : Fin n → ℕ → ℂ) (x : Fin n → P) :
    ((∏ i, counterpartRoleFactor P Q e i (x i) : ℝ) : ℂ) *
        finiteEdgeWeight E ν (fun i => (x i : ℕ)) =
      finiteEdgeWeight E (counterpartRoleUnary Q e ν) (fun i => (x i : ℕ)) := by
  simp only [Complex.ofReal_prod, finiteEdgeWeight, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [counterpartRoleFactor, counterpartRoleUnary]
  split_ifs <;> simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul]


theorem matched_harmonic_correlation_eq {n : ℕ} (P : Finset ℕ)
    (Q : Fin n → Finset ℕ) (e : Equiv.Perm (Fin n))
    (μ : (Fin n → P) → ℝ) (G : (Fin n → P) → ℂ)
    (X : ℝ) (hX : X ≠ 0) :
    (∑ x, (μ x : ℂ) *
      (productPrior (fun i => primeSubsetPrior P (Q i)) (fun i => x (e i)) : ℂ) * G x) =
      (((∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * X⁻¹ : ℝ) : ℂ) *
        ∑ x, (μ x : ℂ) * ((X / (∏ i, (x i : ℝ)) : ℝ) : ℂ) *
          ((∏ i, counterpartRoleFactor P Q e i (x i) : ℝ) : ℂ) * G x := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [matched_harmonic_prior]
  have he (C H R : ℝ) : C * H⁻¹ * R = (C * X⁻¹) * (X / H) * R := by
    rw [div_eq_mul_inv]
    calc
      _ = C * (X⁻¹ * X) * H⁻¹ * R := by rw [inv_mul_cancel₀ hX]; ring
      _ = _ := by ring
  rw [he]
  push_cast
  ring


theorem matched_harmonic_correlation_bound {n : ℕ} (P : Finset ℕ)
    (Q : Fin n → Finset ℕ) (e : Equiv.Perm (Fin n))
    (μ : (Fin n → P) → ℝ) (G : (Fin n → P) → ℂ)
    (X δ : ℝ) (hX : 0 < X)
    (hbound : ‖∑ x, (μ x : ℂ) * ((X / (∏ i, (x i : ℝ)) : ℝ) : ℂ) *
      ((∏ i, counterpartRoleFactor P Q e i (x i) : ℝ) : ℂ) * G x‖ ≤ δ) :
    ‖∑ x, (μ x : ℂ) *
      (productPrior (fun i => primeSubsetPrior P (Q i)) (fun i => x (e i)) : ℂ) * G x‖ ≤
      (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * X⁻¹ * δ := by
  rw [matched_harmonic_correlation_eq P Q e μ G X hX.ne', norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

end Ostmann

end OAI

end
