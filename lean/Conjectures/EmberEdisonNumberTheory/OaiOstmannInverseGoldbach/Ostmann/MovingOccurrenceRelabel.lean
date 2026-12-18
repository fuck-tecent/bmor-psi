import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkIntegrands
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingAdaptiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AnchorMatchingCount
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedAverages
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ArithmeticSplitData
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRecursiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGatedPrimeRoots
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AdaptivePivotCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPolynomialRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkBoxReassembly
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPairSquareLoss

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticSupportRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical
open Filter

noncomputable def arithmeticHistorySupportSum {Q : ℕ} [NeZero Q]
    (S : Finset ℤ) (V n : ℕ) (P : FrequencyTree (S × S) n → (ZMod Q)ˣ)
    (data : FrequencyTree (S × S) n → List (ZMod Q)ˣ →
      Option (ArithmeticSplitData Q × ArithmeticSplitData Q)) : ℝ :=
  ∑ t : FrequencyTree (S × S) n,
    frequencyLeafWeight (pairedFrequencyLeaf S V) n t *
      ((Fintype.card (TreeLeafFiber (ZMod Q)ˣ n (P t)) : ℝ)⁻¹ *
        ∑ x : TreeLeafFiber (ZMod Q)ˣ n (P t),
          sequentialSupport (fun past y => arithmeticPairSplitTest (data t past) y) []
            (2 ^ n - 1) (treeLeafSplitEquiv n (P t) x))

theorem arithmetic_history_support_rate {Q : ℕ} [NeZero Q]
    (n : ℕ) (K C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∀ N V : ℕ, ∀ Δ : ℝ, ∀ S : Finset ℤ,
      (N : ℝ) ≤ Real.exp (C * m) →
      (V : ℝ) ≤ Real.exp (Δ + Real.sqrt m) →
      (∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N) →
      ∀ P : FrequencyTree (S × S) n → (ZMod Q)ˣ,
      ∀ data : FrequencyTree (S × S) n → List (ZMod Q)ˣ →
        Option (ArithmeticSplitData Q × ArithmeticSplitData Q),
      (∀ t past d e, data t past = some (d, e) →
        d.hasFrequencies (treeNodeFrequencies S n t past.length).1 ∧
          e.hasFrequencies (treeNodeFrequencies S n t past.length).2) →
      Real.exp (-(2 ^ n : ℕ) * Δ + K) * arithmeticHistorySupportSum S V n P data ≤
        Real.exp ((2 ^ n : ℕ) * Δ + ε * m) := by
  let r : ℕ := 2 ^ n
  have hr : (0 : ℝ) < r := by exact_mod_cast (Nat.two_pow_pos n)
  let δ : ℝ := ε / (2 * r)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδr : δ * r = ε / 2 := by dsimp [δ]; field_simp
  obtain ⟨M, hM⟩ := leaf_frequency_budget_sublinear r K (ε / 2) (by positivity)
  filter_upwards [frequency_budget_subexponential C δ hC hδ,
    eventually_ge_atTop M, eventually_ge_atTop (0 : ℝ)] with m hrate hm hm0
  intro N V Δ S hN hV hS P data hmatch
  obtain ⟨D, hD, hdiv, hcost⟩ := hrate
  have hdivN (q : ℕ) (hq : q ≠ 0) (hqN : q ≤ N ^ 2) : (q.divisors.card : ℝ) ≤ D := by
    apply hdiv q hq
    calc
      (q : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hqN
      _ ≤ Real.exp (C * m) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
      _ = Real.exp (2 * C * m) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hsum := arithmetic_history_support_sum_le S N V n D hD hS hdivN P data hmatch
  change arithmeticHistorySupportSum S V n P data ≤
    (8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (r - 1) * (2 * (V : ℝ)) ^ (2 * r) at hsum
  have hC0 : 0 ≤ 8 * D ^ 4 * (1 + Real.log N) ^ 3 := by
    have hlog := Real.log_natCast_nonneg N
    positivity
  have hnode : (8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (r - 1) ≤
      Real.exp ((ε / 2) * m) := by
    calc
      _ ≤ Real.exp (δ * m) ^ (r - 1) := pow_le_pow_left₀ hC0 (hcost N hN) _
      _ = Real.exp ((r - 1 : ℕ) * (δ * m)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hcount : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
        have h := mul_le_mul_of_nonneg_right hcount (mul_nonneg hδ.le hm0)
        nlinarith [hδr]
  have hleaf := hM m hm Δ V hV
  change Real.exp (-(r : ℝ) * Δ + K) * arithmeticHistorySupportSum S V n P data ≤ _
  calc
    _ ≤ Real.exp (-(r : ℝ) * Δ + K) *
        ((8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (r - 1) * (2 * (V : ℝ)) ^ (2 * r)) :=
      mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = (8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (r - 1) *
        ((2 * (V : ℝ)) ^ (2 * r) * Real.exp (-(r : ℝ) * Δ + K)) := by ring
    _ ≤ Real.exp ((ε / 2) * m) * Real.exp ((r : ℝ) * Δ + (ε / 2) * m) :=
      mul_le_mul hnode hleaf (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((2 ^ n : ℕ) * Δ + ε * m) := by
      rw [← Real.exp_add]
      dsimp [r]
      congr 1
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticProductSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical
open Filter

noncomputable def arithmeticProductSupportSum {Q : ℕ} [NeZero Q]
    (S : Finset ℤ) (V n : ℕ)
    (data : FrequencyTree (S × S) n → (ZMod Q)ˣ → List (ZMod Q)ˣ →
      Option (ArithmeticSplitData Q × ArithmeticSplitData Q)) : ℝ :=
  ∑ t : FrequencyTree (S × S) n,
    frequencyLeafWeight (pairedFrequencyLeaf S V) n t *
      ((Fintype.card (TreeLeafTuple (ZMod Q)ˣ n) : ℝ)⁻¹ *
        ∑ x : TreeLeafTuple (ZMod Q)ˣ n,
          sequentialSupport
            (fun past y => arithmeticPairSplitTest (data t (treeLeafProduct n x) past) y) []
            (2 ^ n - 1) (treeLeafSplitEquiv n (treeLeafProduct n x) ⟨x, rfl⟩))

set_option maxHeartbeats 1500000 in
theorem arithmeticProductSupportSum_eq {Q : ℕ} [NeZero Q]
    (S : Finset ℤ) (V n : ℕ)
    (data : FrequencyTree (S × S) n → (ZMod Q)ˣ → List (ZMod Q)ˣ →
      Option (ArithmeticSplitData Q × ArithmeticSplitData Q)) :
    arithmeticProductSupportSum S V n data =
      (Fintype.card (ZMod Q)ˣ : ℝ)⁻¹ * ∑ P : (ZMod Q)ˣ,
        arithmeticHistorySupportSum S V n (fun _ => P) (fun t => data t P) := by
  unfold arithmeticProductSupportSum
  calc
    _ = ∑ t : FrequencyTree (S × S) n,
        frequencyLeafWeight (pairedFrequencyLeaf S V) n t *
          ((Fintype.card (ZMod Q)ˣ : ℝ)⁻¹ * ∑ P : (ZMod Q)ˣ,
            (Fintype.card (TreeLeafFiber (ZMod Q)ˣ n P) : ℝ)⁻¹ *
              ∑ x : TreeLeafFiber (ZMod Q)ˣ n P,
                sequentialSupport (fun past y => arithmeticPairSplitTest (data t P past) y) []
                  (2 ^ n - 1) (treeLeafSplitEquiv n P x)) := by
      apply Finset.sum_congr rfl
      intro t _
      let F (P : (ZMod Q)ˣ) (x : TreeLeafFiber (ZMod Q)ˣ n P) : ℝ :=
        sequentialSupport (fun past y => arithmeticPairSplitTest (data t P past) y) []
          (2 ^ n - 1) (treeLeafSplitEquiv n P x)
      have havg := treeLeaf_average_by_product (G := (ZMod Q)ˣ) n F
      exact congrArg (fun z : ℝ => frequencyLeafWeight (pairedFrequencyLeaf S V) n t * z) havg
    _ = _ := by
      unfold arithmeticHistorySupportSum
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro P _
      apply Finset.sum_congr rfl
      intro t _
      ring_nf


theorem arithmetic_product_support_rate {Q : ℕ} [NeZero Q]
    (n : ℕ) (K C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∀ N V : ℕ, ∀ Δ : ℝ, ∀ S : Finset ℤ,
      (N : ℝ) ≤ Real.exp (C * m) →
      (V : ℝ) ≤ Real.exp (Δ + Real.sqrt m) →
      (∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N) →
      ∀ data : FrequencyTree (S × S) n → (ZMod Q)ˣ → List (ZMod Q)ˣ →
        Option (ArithmeticSplitData Q × ArithmeticSplitData Q),
      (∀ t P past d e, data t P past = some (d, e) →
        d.hasFrequencies (treeNodeFrequencies S n t past.length).1 ∧
          e.hasFrequencies (treeNodeFrequencies S n t past.length).2) →
      Real.exp (-(2 ^ n : ℕ) * Δ + K) * arithmeticProductSupportSum S V n data ≤
        Real.exp ((2 ^ n : ℕ) * Δ + ε * m) := by
  filter_upwards [arithmetic_history_support_rate (Q := Q) n K C ε hC hε] with m hm
  intro N V Δ S hN hV hS data hmatch
  rw [arithmeticProductSupportSum_eq]
  calc
    _ = (Fintype.card (ZMod Q)ˣ : ℝ)⁻¹ * ∑ P : (ZMod Q)ˣ,
        Real.exp (-(2 ^ n : ℕ) * Δ + K) *
          arithmeticHistorySupportSum S V n (fun _ => P) (fun t => data t P) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro P _
      ring
    _ ≤ (Fintype.card (ZMod Q)ˣ : ℝ)⁻¹ * ∑ _P : (ZMod Q)ˣ,
        Real.exp ((2 ^ n : ℕ) * Δ + ε * m) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact Finset.sum_le_sum fun P _ => hm N V Δ S hN hV hS _ _ (fun t => hmatch t P)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/WeightedArithmeticSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def arithmeticLeafSupport {Q : ℕ} [NeZero Q]
    (n : ℕ) (data : (ZMod Q)ˣ → List (ZMod Q)ˣ →
      Option (ArithmeticSplitData Q × ArithmeticSplitData Q))
    (x : TreeLeafTuple (ZMod Q)ˣ n) : ℝ :=
  sequentialSupport
    (fun past y => arithmeticPairSplitTest (data (treeLeafProduct n x) past) y) []
    (2 ^ n - 1) (treeLeafSplitEquiv n (treeLeafProduct n x) ⟨x, rfl⟩)

theorem arithmeticLeafSupport_nonneg {Q : ℕ} [NeZero Q]
    (n : ℕ) (data : (ZMod Q)ˣ → List (ZMod Q)ˣ →
      Option (ArithmeticSplitData Q × ArithmeticSplitData Q))
    (x : TreeLeafTuple (ZMod Q)ˣ n) : 0 ≤ arithmeticLeafSupport n data x :=
  sequentialSupport_nonneg _ _ _ _

noncomputable def arithmeticWeightedSupportSum {Q : ℕ} [NeZero Q]
    (S : Finset ℤ) (V n : ℕ)
    (data : FrequencyTree (S × S) n → (ZMod Q)ˣ → List (ZMod Q)ˣ →
      Option (ArithmeticSplitData Q × ArithmeticSplitData Q))
    (F : FrequencyTree (S × S) n → TreeLeafTuple (ZMod Q)ˣ n → ℝ) : ℝ :=
  ∑ t : FrequencyTree (S × S) n,
    frequencyLeafWeight (pairedFrequencyLeaf S V) n t *
      ((Fintype.card (TreeLeafTuple (ZMod Q)ˣ n) : ℝ)⁻¹ *
        ∑ x : TreeLeafTuple (ZMod Q)ˣ n, arithmeticLeafSupport n (data t) x * F t x)

theorem arithmeticWeightedSupportSum_le {Q : ℕ} [NeZero Q]
    (S : Finset ℤ) (V n : ℕ)
    (data : FrequencyTree (S × S) n → (ZMod Q)ˣ → List (ZMod Q)ˣ →
      Option (ArithmeticSplitData Q × ArithmeticSplitData Q))
    (F : FrequencyTree (S × S) n → TreeLeafTuple (ZMod Q)ˣ n → ℝ)
    (B : ℝ) (hF : ∀ t x, F t x ≤ B) :
    arithmeticWeightedSupportSum S V n data F ≤ B * arithmeticProductSupportSum S V n data := by
  unfold arithmeticWeightedSupportSum
  calc
    _ ≤ ∑ t : FrequencyTree (S × S) n,
        frequencyLeafWeight (pairedFrequencyLeaf S V) n t *
          ((Fintype.card (TreeLeafTuple (ZMod Q)ˣ n) : ℝ)⁻¹ *
            ∑ x : TreeLeafTuple (ZMod Q)ˣ n, arithmeticLeafSupport n (data t) x * B) := by
      apply Finset.sum_le_sum
      intro t _
      apply mul_le_mul_of_nonneg_left _ (frequencyLeafWeight_nonneg _
        (fun _ => by unfold pairedFrequencyLeaf; split_ifs <;> norm_num) n t)
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hF t x)
        (arithmeticLeafSupport_nonneg n (data t) x)
    _ = _ := by
      unfold arithmeticProductSupportSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.sum_mul]
      unfold arithmeticLeafSupport
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/CompensatedPairSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def pairArithmeticData {Q : ℕ} (d e : Option (ArithmeticSplitData Q)) :
    Option (ArithmeticSplitData Q × ArithmeticSplitData Q) :=
  match d, e with
  | some d, some e => some (d, e)
  | _, _ => none

theorem pairArithmeticData_test {Q : ℕ} (d e : Option (ArithmeticSplitData Q))
    (x : (ZMod Q)ˣ) :
    arithmeticPairSplitTest (pairArithmeticData d e) x ↔
      singleArithmeticSplitTest d x ∧ singleArithmeticSplitTest e x := by
  cases d <;> cases e <;> simp [pairArithmeticData, arithmeticPairSplitTest, singleArithmeticSplitTest]

theorem sequentialSupport_and {A : Type} (p q : List A → A → Prop)
    (past : List A) (n : ℕ) (x : SplitSamples A n) :
    sequentialSupport (fun past y => p past y ∧ q past y) past n x =
      sequentialSupport p past n x * sequentialSupport q past n x := by
  induction n generalizing past with
  | zero => simp [sequentialSupport]
  | succ n ih =>
    simp only [sequentialSupport]
    by_cases hp : p past x.1 <;> by_cases hq : q past x.1 <;>
      simp only [hp, hq, and_self, and_true, and_false,
        ite_true, ite_false, zero_mul, mul_zero, ih]

theorem arithmeticLeafSupport_pair {Q : ℕ} [NeZero Q] (n : ℕ)
    (d e : (ZMod Q)ˣ → List (ZMod Q)ˣ → Option (ArithmeticSplitData Q))
    (x : TreeLeafTuple (ZMod Q)ˣ n) :
    arithmeticLeafSupport n (fun total past => pairArithmeticData (d total past) (e total past)) x =
      singleArithmeticLeafSupport n d x * singleArithmeticLeafSupport n e x := by
  unfold arithmeticLeafSupport singleArithmeticLeafSupport
  simp only [pairArithmeticData_test]
  exact sequentialSupport_and _ _ _ _ _

noncomputable def compensatedPairData (n R k : ℕ)
    (D E : PivotDependencyScheme (2 ^ n - 1)) (U V : Fin (2 ^ n - 1) → ℤ)
    (hD : ∀ i, (D.frequencies i).root ≠ 0) (hE : ∀ i, (E.frequencies i).root ≠ 0)
    (hDR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (hER : ∀ i, (E.frequencies i).root.natAbs ∣ R)
    (total : (ZMod (R ^ (k + 2)))ˣ) (past : List (ZMod (R ^ (k + 2)))ˣ) :
    Option (ArithmeticSplitData (R ^ (k + 2)) × ArithmeticSplitData (R ^ (k + 2))) :=
  pairArithmeticData (compensatedAdaptiveData n R k D U hD hDR total past)
    (compensatedAdaptiveData n R k E V hE hER total past)

theorem compensatedPairData_frequencies (n R k : ℕ)
    (D E : PivotDependencyScheme (2 ^ n - 1)) (U V : Fin (2 ^ n - 1) → ℤ)
    (hD : ∀ i, (D.frequencies i).root ≠ 0) (hE : ∀ i, (E.frequencies i).root ≠ 0)
    (hDR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (hER : ∀ i, (E.frequencies i).root.natAbs ∣ R)
    (total : (ZMod (R ^ (k + 2)))ˣ) (past : List (ZMod (R ^ (k + 2)))ˣ)
    (hj : past.length < 2 ^ n - 1) (d e : ArithmeticSplitData (R ^ (k + 2)))
    (hde : compensatedPairData n R k D E U V hD hE hDR hER total past = some (d, e)) :
    d.hasFrequencies (D.frequencies ⟨past.length, hj⟩) ∧
      e.hasFrequencies (E.frequencies ⟨past.length, hj⟩) := by
  cases hd : compensatedAdaptiveData n R k D U hD hDR total past with
  | none => simp [compensatedPairData, pairArithmeticData, hd] at hde
  | some d' =>
    cases he : compensatedAdaptiveData n R k E V hE hER total past with
    | none => simp [compensatedPairData, pairArithmeticData, he] at hde
    | some e' =>
      have h : d' = d ∧ e' = e := by
        simpa only [compensatedPairData, pairArithmeticData, hd, he,
          Option.some.injEq, Prod.mk.injEq] using hde
      rcases h with ⟨rfl, rfl⟩
      exact ⟨compensatedAdaptiveData_frequencies n R k D U hD hDR total past hj d' hd,
        compensatedAdaptiveData_frequencies n R k E V hE hER total past hj e' he⟩


theorem compensatedPairData_actual_support (n R k : ℕ) [NeZero (R ^ (k + 2))]
    (D E : PivotDependencyScheme (2 ^ n - 1)) (U V : Fin (2 ^ n - 1) → ℤ)
    (hU : ∀ i, IsCoprime (U i) (R : ℤ)) (hV : ∀ i, IsCoprime (V i) (R : ℤ))
    (hdepthD : ∀ i, D.depth i ≤ k) (hdepthE : ∀ i, E.depth i ≤ k)
    (hD : ∀ i, (D.frequencies i).root ≠ 0) (hE : ∀ i, (E.frequencies i).root ≠ 0)
    (hDR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (hER : ∀ i, (E.frequencies i).root.natAbs ∣ R)
    (a b : SampledPivotHistory n (R ^ (k + 2)))
    (ha : a.compensatedValid D U) (hb : b.compensatedValid E V) (hab : a.residue = b.residue) :
    arithmeticLeafSupport n (compensatedPairData n R k D E U V hD hE hDR hER) a.residue = 1 := by
  change arithmeticLeafSupport n
    (fun total past => pairArithmeticData
      (compensatedAdaptiveData n R k D U hD hDR total past)
      (compensatedAdaptiveData n R k E V hE hER total past)) a.residue = 1
  rw [arithmeticLeafSupport_pair,
    compensatedAdaptiveData_actual_support n R k D U hU hdepthD hD hDR a ha,
    hab, compensatedAdaptiveData_actual_support n R k E V hV hdepthE hE hER b hb, one_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/VariableModulusSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped BigOperators Classical

noncomputable def variableModulusSupportSum (S : Finset ℤ) (V n : ℕ)
    (Q : FrequencyTree (S × S) n → ℕ) [∀ t, NeZero (Q t)]
    (data : (t : FrequencyTree (S × S) n) → (ZMod (Q t))ˣ →
      List (ZMod (Q t))ˣ → Option (ArithmeticSplitData (Q t) × ArithmeticSplitData (Q t))) : ℝ :=
  ∑ t, frequencyLeafWeight (pairedFrequencyLeaf S V) n t *
    ((Fintype.card (TreeLeafTuple (ZMod (Q t))ˣ n) : ℝ)⁻¹ *
      ∑ y : TreeLeafTuple (ZMod (Q t))ˣ n, arithmeticLeafSupport n (data t) y)

theorem variableModulusSupportSum_le (S : Finset ℤ) (N V n : ℕ)
    (D : ℝ) (hD : 0 ≤ D) (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D)
    (Q : FrequencyTree (S × S) n → ℕ) [∀ t, NeZero (Q t)]
    (data : (t : FrequencyTree (S × S) n) → (ZMod (Q t))ˣ →
      List (ZMod (Q t))ˣ → Option (ArithmeticSplitData (Q t) × ArithmeticSplitData (Q t)))
    (hmatch : ∀ t P past d e, data t P past = some (d, e) →
      d.hasFrequencies (treeNodeFrequencies S n t past.length).1 ∧
        e.hasFrequencies (treeNodeFrequencies S n t past.length).2) :
    variableModulusSupportSum S V n Q data ≤
      (8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (2 ^ n - 1) * (2 * (V : ℝ)) ^ (2 * 2 ^ n) := by
  have hlocal (t : FrequencyTree (S × S) n) :
      (Fintype.card (TreeLeafTuple (ZMod (Q t))ˣ n) : ℝ)⁻¹ *
          (∑ y : TreeLeafTuple (ZMod (Q t))ˣ n, arithmeticLeafSupport n (data t) y) ≤
        ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod := by
    have hprod : (∏ j ∈ Finset.range (2 ^ n - 1),
        pairFrequencySupportBound D (treeNodeFrequencies S n t j)) =
        ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod := by
      rw [← frequencySplitList_length S n t]
      exact prod_range_list_getD _ _ _
    unfold arithmeticLeafSupport
    apply treeLeaf_average_le (G := (ZMod (Q t))ˣ) n
      (fun P x => sequentialSupport (fun past y => arithmeticPairSplitTest (data t P past) y)
        [] (2 ^ n - 1) (treeLeafSplitEquiv n P x)) _
    intro P
    exact (arithmetic_leaf_support_fixed_frequencies (data t P) (treeNodeFrequencies S n t)
      D hD (hmatch t P) (treeNodeFrequencies_divisor_bound S N D hD hS hdiv n t) n P).trans_eq hprod
  apply le_trans _ (arithmetic_frequency_tree_sum_le S N V D hD hS
    (gcd_frequency_divisor_bound S N D hS hdiv) n)
  unfold variableModulusSupportSum
  apply Finset.sum_le_sum
  intro t _
  calc
    _ ≤ frequencyLeafWeight (pairedFrequencyLeaf S V) n t *
        ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod :=
      mul_le_mul_of_nonneg_left (hlocal t) (frequencyLeafWeight_nonneg _
        (fun _ => by unfold pairedFrequencyLeaf; split_ifs <;> norm_num) n t)
    _ = _ := by rw [frequencyTreeWeight_eq_splitList]; ring


theorem variableModulusSupportSum_rate (n : ℕ) (K C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∀ N V : ℕ, ∀ Δ : ℝ, ∀ S : Finset ℤ,
      (N : ℝ) ≤ Real.exp (C * m) →
      (V : ℝ) ≤ Real.exp (Δ + Real.sqrt m) →
      (∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N) →
      ∀ Q : FrequencyTree (S × S) n → ℕ, ∀ [_hQ : ∀ t, NeZero (Q t)],
      ∀ data : (t : FrequencyTree (S × S) n) → (ZMod (Q t))ˣ →
        List (ZMod (Q t))ˣ → Option (ArithmeticSplitData (Q t) × ArithmeticSplitData (Q t)),
      (∀ t P past d e, data t P past = some (d, e) →
        d.hasFrequencies (treeNodeFrequencies S n t past.length).1 ∧
          e.hasFrequencies (treeNodeFrequencies S n t past.length).2) →
      Real.exp (-(2 ^ n : ℕ) * Δ + K) * variableModulusSupportSum S V n Q data ≤
        Real.exp ((2 ^ n : ℕ) * Δ + ε * m) := by
  let r : ℕ := 2 ^ n
  have hr : (0 : ℝ) < r := by exact_mod_cast (Nat.two_pow_pos n)
  let δ : ℝ := ε / (2 * r)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδr : δ * r = ε / 2 := by dsimp [δ]; field_simp
  obtain ⟨M, hM⟩ := leaf_frequency_budget_sublinear r K (ε / 2) (by positivity)
  filter_upwards [frequency_budget_subexponential C δ hC hδ,
    eventually_ge_atTop M, eventually_ge_atTop (0 : ℝ)] with m hrate hm hm0
  intro N V Δ S hN hV hS Q _hQ data hmatch
  obtain ⟨D, hD, hdiv, hcost⟩ := hrate
  have hdivN (q : ℕ) (hq : q ≠ 0) (hqN : q ≤ N ^ 2) : (q.divisors.card : ℝ) ≤ D := by
    apply hdiv q hq
    calc
      (q : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hqN
      _ ≤ Real.exp (C * m) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
      _ = Real.exp (2 * C * m) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hsum := variableModulusSupportSum_le S N V n D hD hS hdivN Q data hmatch
  have hC0 : 0 ≤ 8 * D ^ 4 * (1 + Real.log N) ^ 3 := by
    have hlog := Real.log_natCast_nonneg N
    positivity
  have hnode : (8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (r - 1) ≤
      Real.exp ((ε / 2) * m) := by
    calc
      _ ≤ Real.exp (δ * m) ^ (r - 1) := pow_le_pow_left₀ hC0 (hcost N hN) _
      _ = Real.exp ((r - 1 : ℕ) * (δ * m)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hcount : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
        have h := mul_le_mul_of_nonneg_right hcount (mul_nonneg hδ.le hm0)
        nlinarith [hδr]
  have hleaf := hM m hm Δ V hV
  calc
    _ ≤ Real.exp (-(r : ℝ) * Δ + K) *
        ((8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (r - 1) * (2 * (V : ℝ)) ^ (2 * r)) :=
      mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = (8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (r - 1) *
        ((2 * (V : ℝ)) ^ (2 * r) * Real.exp (-(r : ℝ) * Δ + K)) := by ring
    _ ≤ Real.exp ((ε / 2) * m) * Real.exp ((r : ℝ) * Δ + (ε / 2) * m) :=
      mul_le_mul hnode hleaf (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((2 ^ n : ℕ) * Δ + ε * m) := by
      rw [← Real.exp_add]
      dsimp [r]
      congr 1
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticNormRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter


theorem arithmetic_frequency_budget_rate (n : ℕ) (K C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∃ D : ℝ, 0 ≤ D ∧
      (∀ q : ℕ, q ≠ 0 → (q : ℝ) ≤ Real.exp (2 * C * m) → (q.divisors.card : ℝ) ≤ D) ∧
      ∀ N V : ℕ, ∀ Δ : ℝ, (N : ℝ) ≤ Real.exp (C * m) →
      (V : ℝ) ≤ Real.exp (Δ + Real.sqrt (4 * m)) →
      Real.exp (-(2 ^ n : ℕ) * Δ + K) *
        ((8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (2 ^ n - 1) *
          (2 * (V : ℝ)) ^ (2 * 2 ^ n)) ≤
        Real.exp ((2 ^ n : ℕ) * Δ + ε * m) := by
  let r : ℕ := 2 ^ n
  have hr : (0 : ℝ) < r := by exact_mod_cast (Nat.two_pow_pos n)
  let δ : ℝ := ε / (2 * r)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδr : δ * r = ε / 2 := by dsimp [δ]; field_simp
  obtain ⟨M, hM⟩ := leaf_frequency_budget_sublinear r K (ε / 8) (by positivity)
  filter_upwards [frequency_budget_subexponential C δ hC hδ,
    eventually_ge_atTop (M / 4), eventually_ge_atTop (0 : ℝ)] with m hrate hm hm0
  obtain ⟨D, hD, hdiv, hcost⟩ := hrate
  refine ⟨D, hD, hdiv, ?_⟩
  intro N V Δ hN hV
  have hC0 : 0 ≤ 8 * D ^ 4 * (1 + Real.log N) ^ 3 := by
    have := Real.log_natCast_nonneg N
    positivity
  have hnode : (8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (r - 1) ≤
      Real.exp ((ε / 2) * m) := by
    calc
      _ ≤ Real.exp (δ * m) ^ (r - 1) := pow_le_pow_left₀ hC0 (hcost N hN) _
      _ = Real.exp ((r - 1 : ℕ) * (δ * m)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hcount : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
        have h := mul_le_mul_of_nonneg_right hcount (mul_nonneg hδ.le hm0)
        nlinarith [hδr]
  have hleaf : (2 * (V : ℝ)) ^ (2 * r) * Real.exp (-(r : ℝ) * Δ + K) ≤
      Real.exp ((r : ℝ) * Δ + (ε / 2) * m) := by
    convert hM (4 * m) (by linarith) Δ V hV using 1
    congr 1
    ring
  calc
    _ = (8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (r - 1) *
        ((2 * (V : ℝ)) ^ (2 * r) * Real.exp (-(r : ℝ) * Δ + K)) := by ring
    _ ≤ Real.exp ((ε / 2) * m) * Real.exp ((r : ℝ) * Δ + (ε / 2) * m) :=
      mul_le_mul hnode hleaf (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; dsimp [r]; congr 1; ring


theorem arithmetic_norm_page_spectator_cost (n m : ℕ) :
    (2 : ℝ) ^ (2 ^ n * m) * 2 * 3 ^ (2 ^ n * m) =
      2 * Real.exp (Real.log 6 * (2 ^ n : ℕ) * m) := by
  rw [mul_right_comm _ 2, ← mul_pow, show (2 : ℝ) * 3 = 6 by norm_num, mul_comm _ 2]
  congr 1
  rw [show Real.log 6 * (2 ^ n : ℕ) * m = ((2 ^ n * m : ℕ) : ℝ) * Real.log 6 by
    push_cast
    ring, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 6)]


theorem arithmetic_norm_budget_rate (n : ℕ) (A C ε : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∃ D : ℝ, 0 ≤ D ∧
      (∀ q : ℕ, q ≠ 0 → (q : ℝ) ≤ Real.exp (2 * C * m) → (q.divisors.card : ℝ) ≤ D) ∧
      ∀ N V : ℕ, ∀ Δ : ℝ, (N : ℝ) ≤ Real.exp (C * m) →
      (V : ℝ) ≤ Real.exp (Δ + Real.sqrt (4 * m)) →
      (A * Real.exp (-(2 ^ n : ℕ) * Δ)) *
        ((2 * Real.exp (Real.log 6 * (2 ^ n : ℕ) * m)) *
          ((8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (2 ^ n - 1) *
            (2 * (V : ℝ)) ^ (2 * 2 ^ n))) ≤
        Real.exp ((2 ^ n : ℕ) * Δ + Real.log 6 * (2 ^ n : ℕ) * m + ε * m) := by
  let K := Real.log (2 * A + 1)
  have hK : 2 * A ≤ Real.exp K := by
    dsimp only [K]
    rw [Real.exp_log (by positivity : 0 < 2 * A + 1)]
    linarith
  filter_upwards [arithmetic_frequency_budget_rate n K C ε hC hε] with m hm
  obtain ⟨D, hD, hdiv, hcost⟩ := hm
  refine ⟨D, hD, hdiv, ?_⟩
  intro N V Δ hN hV
  have hb : 0 ≤ (8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (2 ^ n - 1) *
      (2 * (V : ℝ)) ^ (2 * 2 ^ n) := by
    have := Real.log_natCast_nonneg N
    positivity
  calc
    _ = Real.exp (Real.log 6 * (2 ^ n : ℕ) * m) *
        ((2 * A) * Real.exp (-(2 ^ n : ℕ) * Δ) *
          ((8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (2 ^ n - 1) *
            (2 * (V : ℝ)) ^ (2 * 2 ^ n))) := by ring
    _ ≤ Real.exp (Real.log 6 * (2 ^ n : ℕ) * m) *
        (Real.exp (-(2 ^ n : ℕ) * Δ + K) *
          ((8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (2 ^ n - 1) *
            (2 * (V : ℝ)) ^ (2 * 2 ^ n))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le).trans_eq (mul_comm _ _)) hb
    _ ≤ Real.exp (Real.log 6 * (2 ^ n : ℕ) * m) *
        Real.exp ((2 ^ n : ℕ) * Δ + ε * m) :=
      mul_le_mul_of_nonneg_left (hcost N V Δ hN hV) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSamplePatternBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingPairCompensatedMass {A : Type*} (μ : ℕ → A → ℝ)
    (prime : A → ℕ) {n : ℕ} (a : MovingSampleSlots A n × MovingSampleSlots A n) : ℝ :=
  ((movingSampleProduct prime a.1 : ℝ) * movingSamplesPrior μ a.1) *
    ((movingSampleProduct prime a.2 : ℝ) * movingSamplesPrior μ a.2)

theorem movingPairCompensatedMass_pattern {A C : Type*} (μ : ℕ → A → ℝ)
    (prime : A → ℕ) (n : ℕ) (pattern : Bool × MovingSampleIndex n → C) (x : C → A) :
    movingPairCompensatedMass μ prime ((movingSamplePairCoordinates A n).symm (x ∘ pattern)) =
      internalPatternWeight pattern (fun i => μ (movingSampleTier i.2)) prime x := by
  rw [movingPairCompensatedMass, movingSamplePair_compensated_prior]
  rfl


theorem movingPairCompensatedMass_pattern_bound {A C : Type*} [Fintype C]
    (μ : ℕ → A → ℝ) (prime : A → ℕ) (n : ℕ)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) (E : ℝ)
    (hprime : ∀ a, (prime a).Prime) (hμ : ∀ j a, 0 ≤ μ j a)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (G : (C → A) → ℂ) (B : ℝ) (hB : 0 ≤ B) (hG : ∀ x, ‖G x‖ ≤ B) (x : C → A) :
    ‖(movingPairCompensatedMass μ prime
        ((movingSamplePairCoordinates A n).symm (x ∘ pattern)) : ℂ) * G x‖ *
      (∏ c, (prime (x c) : ℝ)⁻¹) ≤
        (B * ((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C))) *
          ∏ c, μ (movingSampleTier (rep c).val.2) (x c) := by
  rw [movingPairCompensatedMass_pattern]
  have h := internalPatternWeight_complex_bound pattern rep
    (fun i => μ (movingSampleTier i.2)) prime E hprime
    (fun i a => hμ _ a) (fun i a => hbound _ a) G B hB hG x
  simpa only [card_movingSamplePairIndex] using h

theorem sampleEqualityPattern_count_le (I : Type*) [Fintype I] :
    let _ := sampleSetoidFintype I
    Fintype.card (Setoid I) ≤ 2 ^ (Fintype.card I) ^ 2 := by
  let _ := sampleSetoidFintype I
  have hi : Function.Injective (fun s : Setoid I => {p : I × I | s p.1 p.2}) := by
    intro s t h
    ext i j
    exact Set.ext_iff.mp h (i, j)
  have h := Fintype.card_le_of_injective _ hi
  simpa only [Fintype.card_set, Fintype.card_prod, pow_two] using h


theorem movingSamplePair_pattern_count (n : ℕ) :
    let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
    Fintype.card (Setoid (Bool × MovingSampleIndex n)) ≤ 2 ^ (4 * n * 2 ^ n) ^ 2 := by
  simpa only [card_movingSamplePairIndex] using
    sampleEqualityPattern_count_le (Bool × MovingSampleIndex n)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternExternalPrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingPattern_external_prior_bound {A B C : Type*} [Fintype B] [Fintype C]
    (μ : ℕ → A → ℝ) (ν : B → A → ℝ) (prime : A → ℕ) (n : ℕ)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) (E : ℝ)
    (hprime : ∀ a, (prime a).Prime) (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (G : (B ⊕ C → A) → ℂ) (D : ℝ) (hD : 0 ≤ D) (hG : ∀ x, ‖G x‖ ≤ D)
    (x : B ⊕ C → A) :
    ‖((∏ b, ν b (x (.inl b)) : ℝ) : ℂ) *
        (movingPairCompensatedMass μ prime ((movingSamplePairCoordinates A n).symm
          (fun i => x (.inr (pattern i)))) : ℂ) * G x‖ *
      (∏ c, (prime (x (.inr c)) : ℝ)⁻¹) ≤
    (D * ((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C))) *
      ∏ i : B ⊕ C,
        (Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) i) (x i) := by
  let ext : B → A := fun b => x (.inl b)
  let inside : C → A := fun c => x (.inr c)
  have hx : Sum.elim ext inside = x := by
    funext i
    cases i <;> rfl
  have h := movingPairCompensatedMass_pattern_bound μ prime n pattern rep E hprime hμ hbound
    (fun y => G (Sum.elim ext y)) D hD (fun y => hG _) inside
  rw [hx] at h
  have he : 0 ≤ ∏ b, ν b (ext b) := Finset.prod_nonneg (fun b _ => hν b _)
  have hh := mul_le_mul_of_nonneg_left h he
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg he]
  simp only [norm_mul] at hh
  convert hh using 1 <;> dsimp only [ext, inside, Function.comp_def] <;> ring


theorem movingPattern_fin_prior_bound {A B C : Type*} [Fintype B] [Fintype C]
    {N : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (μ : ℕ → A → ℝ) (ν : B → A → ℝ) (prime : A → ℕ) (n : ℕ)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) (E : ℝ)
    (hprime : ∀ a, (prime a).Prime) (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (G : (Fin (N + 1) → A) → ℂ) (D : ℝ) (hD : 0 ≤ D) (hG : ∀ x, ‖G x‖ ≤ D)
    (x : Fin (N + 1) → A) :
    ‖((∏ b, ν b (x (e.symm (.inl b))) : ℝ) : ℂ) *
        (movingPairCompensatedMass μ prime ((movingSamplePairCoordinates A n).symm
          (fun i => x (e.symm (.inr (pattern i))))) : ℂ) * G x‖ *
      (∏ c, internalLineScalar true (prime (x (e.symm (.inr c))))) ≤
    (D * ((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C))) *
      productPrior (fun i => Sum.elim ν
        (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x := by
  let y : B ⊕ C → A := x ∘ e.symm
  have hy : y ∘ e = x := by funext i; exact congrArg x (e.symm_apply_apply i)
  have h := movingPattern_external_prior_bound μ ν prime n pattern rep E hprime hμ hν hbound
    (fun z => G (z ∘ e)) D hD (fun z => hG _) y
  rw [hy] at h
  have hp := e.prod_comp (fun j =>
    (Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) j) (y j))
  simp only [y, Function.comp_apply, Equiv.symm_apply_apply] at hp
  dsimp only [y, Function.comp_apply] at h
  rw [← hp] at h
  simpa only [y, Function.comp_apply, internalLineScalar, ite_true, productPrior] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkFrequencyResidues.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def MovingSlotData.CompensationAgreement {σ : Type*} (v w : σ → ℕ) :
    {n : ℕ} → MovingSlotData σ n → Prop
  | _, .leaf _ _ => True
  | _, .node _ _ _ u left right =>
      MovingSlotReversal.naturalProduct v u = MovingSlotReversal.naturalProduct w u ∧
        left.CompensationAgreement v w ∧ right.CompensationAgreement v w

theorem MovingSlotData.compensationAgreement_of_eq_off {σ : Type*}
    (v w : σ → ℕ) (S : Set σ) {n : ℕ} (T : MovingSlotData σ n)
    (hT : ∀ i ∈ S, T.CompensationAbsent i) (hvalue : ∀ i ∉ S, v i = w i) :
    T.CompensationAgreement v w := by
  induction T with
  | leaf => trivial
  | node s CL CR u left right ihL ihR =>
    refine ⟨?_, ihL (fun i hi => (hT i hi).2.1), ihR (fun i hi => (hT i hi).2.2)⟩
    unfold MovingSlotReversal.naturalProduct
    congr 1
    apply List.map_congr_left
    intro i hi
    exact hvalue i (fun hS => (hT i hS).1 hi)

theorem naturalProduct_modEq_values {σ : Type*} (v w : σ → ℕ) (M : ℤ)
    (h : ∀ i, (v i : ℤ) ≡ (w i : ℤ) [ZMOD M]) (s : List σ) :
    (MovingSlotReversal.naturalProduct v s : ℤ) ≡
      (MovingSlotReversal.naturalProduct w s : ℤ) [ZMOD M] := by
  induction s with
  | nil => exact Int.ModEq.refl _
  | cons i s ih =>
    simpa only [MovingSlotReversal.naturalProduct, List.map_cons, List.prod_cons,
      Nat.cast_mul] using (h i).mul ih

theorem MovingSlotReversal.signedNumerator_values_modEq {σ : Type*}
    (s : MovingSlotReversal σ) (v w : σ → ℕ) (M XL XR YL YR : ℤ)
    (hv : ∀ i, (v i : ℤ) ≡ (w i : ℤ) [ZMOD M])
    (hL : XL ≡ YL [ZMOD M]) (hR : XR ≡ YR [ZMOD M]) :
    s.signedNumerator v XL XR ≡ s.signedNumerator w YL YR [ZMOD M] := by
  exact ((hR.mul (naturalProduct_modEq_values v w M hv s.rightSlots)).mul_left _).sub
    ((hL.mul (naturalProduct_modEq_values v w M hv s.leftSlots)).mul_left _)

theorem MovingSlotReversal.frequencyPivot_values_modEq {σ : Type*}
    (s : MovingSlotReversal σ) (v w : σ → ℕ) (R : ℤ) (k : ℕ)
    (hs : s.rootFrequency ≠ 0) (hsR : s.rootFrequency ∣ R)
    (hc : MovingSlotReversal.naturalProduct v s.compensationSlots =
      MovingSlotReversal.naturalProduct w s.compensationSlots)
    (XL XR YL YR : ℤ)
    (hv : ∀ i, (v i : ℤ) ≡ (w i : ℤ) [ZMOD R ^ (k + 1)])
    (hL : XL ≡ YL [ZMOD R ^ (k + 1)]) (hR : XR ≡ YR [ZMOD R ^ (k + 1)]) :
    s.frequencyPivot v R k XL XR ≡ s.frequencyPivot w R k YL YR [ZMOD R ^ k] := by
  have hd : s.rootFrequency * R ^ k ∣ R ^ (k + 1) := by
    simpa only [pow_succ, mul_comm] using mul_dvd_mul hsR (dvd_refl (R ^ k))
  have hn := s.signedNumerator_values_modEq v w _ XL XR YL YR hv hL hR
  unfold frequencyPivot
  rw [hc]
  exact (int_modEq_ediv _ _ _ _ hs (hn.of_dvd hd)).mul_right _


theorem movingFrequencyGate_values_modEq {σ : Type*} (v w : σ → ℕ) (R : ℤ)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0))
    (hcomp : T.CompensationAgreement v w) (hR : T.frequencyProduct ∣ R)
    (hv : ∀ i, (v i : ℤ) ≡ (w i : ℤ) [ZMOD R ^ (n + 1)])
    (XL XR YL YR : ℤ) (hL : XL ≡ YL [ZMOD R ^ (n + 1)])
    (hRight : XR ≡ YR [ZMOD R ^ (n + 1)]) :
    movingFrequencyGate v R T XL XR ↔ movingFrequencyGate w R T YL YR := by
  induction T generalizing XL XR YL YR with
  | leaf s regular =>
    exact movingFrequencyLocalUnits_modEq _ _ _ _ _ _ (by simpa using hR) hL hRight
  | @node n s CL CR u left right ihL ihR =>
    have hd := MovingSlotData.frequencyProduct_node_dvd s CL CR u left right R hR
    let step := MovingSlotData.step s CL CR u left right false
    have hp := step.frequencyPivot_values_modEq v w R (n + 1) hf.1 hd.1 hcomp.1
      XL XR YL YR hv hL hRight
    have hpow : R ∣ R ^ (n + 1 + 1) := dvd_pow_self R (by omega)
    have hn := step.signedNumerator_values_modEq v w _ XL XR YL YR hv hL hRight
    have hdiv := (hn.of_dvd (hd.1.trans hpow)).dvd_iff
    have hlocal := movingFrequencyLocalUnits_modEq
      (MovingSlotData.node s CL CR u left right) XL XR YL YR _ (hR.trans hpow) hL hRight
    have hdown : R ^ (n + 1) ∣ R ^ (n + 1 + 1) := pow_dvd_pow R (by omega)
    change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
    exact and_congr hlocal (and_congr hdiv (and_congr
      (ihL hf.2.1 hcomp.2.1 hd.2.1 (fun i => (hv i).of_dvd hdown)
        _ _ _ _ hp (hL.of_dvd hdown))
      (ihR hf.2.2 hcomp.2.2 hd.2.2 (fun i => (hv i).of_dvd hdown)
        _ _ _ _ hp (hRight.of_dvd hdown))))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkFrequencyFactor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical ComplexConjugate

noncomputable def movingFrequencyCore {σ : Type*} (value : σ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (R x y : ℤ) : ℂ :=
  if ∀ b, movingFrequencyGate value R (T b) x y then
    movingDataWeight (F false) (E false) (T false) *
      conj (movingDataWeight (F true) (E true) (T true)) else 0


theorem movingFrequencyPairFactor_core {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (R x y : ℤ) :
    movingFrequencyPairFactor value outside F E T nodes R x y =
      (if ∀ b, movingRegularOutsidePairwise value outside (T b) ∧
        (∀ f ∈ nodes b, f.guard.frequencyBounds) then (1 : ℂ) else 0) *
      movingFrequencyCore value F E T R x y := by
  have he : movingFrequencyPairSupport value outside T nodes R x y ↔
      (∀ b, movingRegularOutsidePairwise value outside (T b) ∧
        (∀ f ∈ nodes b, f.guard.frequencyBounds)) ∧
      (∀ b, movingFrequencyGate value R (T b) x y) := by
    simp only [movingFrequencyPairSupport, Bool.forall_bool]
    tauto
  unfold movingFrequencyPairFactor movingFrequencyCore
  rw [he]
  by_cases hs : ∀ b, movingRegularOutsidePairwise value outside (T b) ∧
      (∀ f ∈ nodes b, f.guard.frequencyBounds)
  · by_cases hc : ∀ b, movingFrequencyGate value R (T b) x y
    · rw [ite_eq_left ⟨hs, hc⟩, ite_eq_left hs, ite_eq_left hc, one_mul]
    · rw [ite_eq_right (fun h => hc h.2), ite_eq_left hs, ite_eq_right hc, mul_zero]
  · rw [ite_eq_right (fun h => hs h.1), ite_eq_right hs, zero_mul]


theorem movingFrequencyCore_values_modEq {σ : Type*} (v w : σ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (R : ℤ)
    (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (hcomp : ∀ b, (T b).CompensationAgreement v w)
    (hR : ∀ b, (T b).frequencyProduct ∣ R)
    (hv : ∀ i, (v i : ℤ) ≡ (w i : ℤ) [ZMOD R ^ (n + 1)])
    (XL XR YL YR : ℤ) (hL : XL ≡ YL [ZMOD R ^ (n + 1)])
    (hRight : XR ≡ YR [ZMOD R ^ (n + 1)]) :
    movingFrequencyCore v F E T R XL XR = movingFrequencyCore w F E T R YL YR := by
  have he : (∀ b, movingFrequencyGate v R (T b) XL XR) ↔
      (∀ b, movingFrequencyGate w R (T b) YL YR) :=
    forall_congr' fun b => movingFrequencyGate_values_modEq v w R (T b)
      (hf b) (hcomp b) (hR b) hv XL XR YL YR hL hRight
  simp only [movingFrequencyCore, he]

def MovingSlotData.FrequencyBounds {σ : Type*} (childBound : ℕ → ℕ) :
    {n : ℕ} → MovingSlotData σ n → Prop
  | _, .leaf _ _ => True
  | n + 1, .node _ _ _ _ left right =>
      left.frequency.natAbs ≤ childBound (n + 1) ∧
      right.frequency.natAbs ≤ childBound (n + 1) ∧
      left.FrequencyBounds childBound ∧ right.FrequencyBounds childBound

theorem MovingSlotData.formulaNodes_frequencyBounds {σ : Type*} (value : σ → ℕ)
    (hv : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0))
    (L R : HistoryFormula Bool) :
    (∀ f ∈ T.formulaNodes value hv childBound pivotBound hf L R,
      f.guard.frequencyBounds) ↔ T.FrequencyBounds childBound := by
  induction T generalizing L R with
  | leaf => simp [formulaNodes, FrequencyBounds]
  | node s CL CR u left right ihL ihR =>
    simp only [formulaNodes, List.mem_cons, List.mem_append,
      or_imp, forall_and, forall_eq, ihL, ihR, FrequencyBounds]
    change ((_ ∧ _) ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
    tauto

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkPrimeIntegrands.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem BulkIntegrand.average_prime {σ : Type*} [Fintype σ] (f : BulkIntegrand σ)
    (q a : ℕ) (u v : ℝ) (i : σ) (x : σ → ℝ) :
    f.average (primeLogCellMeasure q a u v) i x =
      ∑ p ∈ primeLogCellSet q a u v,
        f (Function.update x i (Real.log p)) * ((p : ℝ)⁻¹ : ℂ) := by
  change (∫ t, f (Function.update x i t) ∂primeLogCellMeasure q a u v) = _
  unfold primeLogCellMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro p _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity),
      Complex.real_smul, mul_comm]
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
  · intro p _
    exact f.slice_integrable _ i x

theorem BulkIntegrand.average_prime_eq_interval {σ : Type*} [Fintype σ] (f : BulkIntegrand σ)
    (q a : ℕ) (u v : ℝ) (i : σ) (x : σ → ℝ) (H : ℝ → ℂ)
    (hH : ∀ y, f (Function.update x i y) = H y) :
    f.average (primeLogCellMeasure q a u v) i x = complexPrimeInterval q a u v H := by
  rw [f.average_prime]
  unfold primeLogCellSet complexPrimeInterval
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime ∧ Nat.ModEq q p a
  · rw [ite_eq_left hp, ite_eq_left hp, hH]
  · rw [ite_eq_right hp, ite_eq_right hp]

theorem BulkIntegrand.average_page {σ : Type*} [Fintype σ] (f : BulkIntegrand σ)
    (P : PublishedProgressionInput) (Q q a : ℕ) (u v : ℝ) (hu : 0 < u)
    (i : σ) (x : σ → ℝ) :
    letI := finite_primeGiantMeasure P Q q a u v hu
    f.average (primeGiantMeasure P Q q a u v) i x =
      ∫ y in Set.Ioc u v, f (Function.update x i y) * (selectedPrimeLogDensity P Q q a y : ℂ) := by
  exact primeGiantMeasure_integral P Q q a u v hu.le _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RealBulkKernelPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap ComplexConjugate

theorem realValueKernelPair_nat {σ : Type*} (value : σ → ℕ) (hv : ∀ i, value i ≠ 0)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : Bool → MovingSlotData σ n)
    (hf : ∀ b, (T b).Frequencies (· ≠ 0)) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ) (L R : ℝ) :
    realValueKernelPair (fun i => (value i : ℝ)) childBound pivotBound T ψ X lo hi hlo hhi φ G L R =
      movingRealKernelPair value T
        (fun b => (T b).formulaNodes value hv childBound pivotBound (hf b) (.prime false) (.prime true))
        ψ X lo hi hlo hhi φ G L R := by
  rw [realValueKernelPair, realValueKernel_nat value hv childBound pivotBound (T false) (hf false),
    realValueKernel_nat value hv childBound pivotBound (T true) (hf true)]
  rfl

noncomputable def bulkLogKernelPairIntegrand {σ : Type*} [Fintype σ]
    (base : σ → ℝ) (S : Finset σ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hT : ∀ b i, i ∈ S → (T b).CompensationAbsent i)
    (i : σ) (hiS : i ∈ S) (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (hV : ∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V))
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (L R : ℝ) : BulkIntegrand σ where
  toFun x := realValueKernelPair (bulkLogValues base S x) childBound pivotBound T ψ X lo hi hlo hhi φ G L R
  measurable := (measurable_bulkLogKernel base S childBound pivotBound (T false) (hT false)
    ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout L R).mul
    (Complex.continuous_conj.measurable.comp (measurable_bulkLogKernel base S childBound pivotBound
      (T true) (hT true) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout L R))
  bounded := by
    let W := movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)
    have hb (b : Bool) (x : σ → ℝ) := realValueKernel_norm (bulkLogValues base S x) i childBound pivotBound
      (T b) (hT b i hiS) ψ X lo hi V hlo hhi (hV b) φ G B D hB hD hφ hlip hout L R
    have hW : 0 ≤ W := (norm_nonneg _).trans (hb false base)
    refine ⟨W ^ 2, sq_nonneg _, fun x => ?_⟩
    rw [realValueKernelPair, norm_mul, Complex.norm_conj, pow_two]
    exact mul_le_mul (hb false x) (hb true x) (norm_nonneg _) hW


theorem PublishedProgressionInput.bulk_kernel_log_slice_comparison
    (P : PublishedProgressionInput) {σ : Type*} [Fintype σ]
    (base : σ → ℝ) (S : Finset σ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (i : σ) (hiS : i ∈ S)
    (hT : ∀ b, (T b).CompensationAbsent i)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : ∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V))
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (d r : ℕ) (hsize : ∀ b, (T b).SizeLE d) (hregular : ∀ b, (T b).RegularLengthLE r)
    (L R : ℝ) (f : BulkIntegrand σ)
    (hf : ∀ x, f x = realValueKernelPair (bulkLogValues base S x) childBound pivotBound T ψ X lo hi hlo hhi φ G L R)
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1) (x : σ → ℝ) :
    letI := finite_primeGiantMeasure P Q q a u v (lt_of_lt_of_le zero_lt_one hu)
    ‖f.average (primeLogCellMeasure q a u v) i x - f.average (primeGiantMeasure P Q q a u v) i x‖ ≤
      bulkKernelPairComparisonBudget ψ V lo hi n d r 0 B D * bulkPrimeErrorFactor P Q u := by
  let _ := finite_primeGiantMeasure P Q q a u v (lt_of_lt_of_le zero_lt_one hu)
  let value := bulkLogValues base S x
  let H := fun y => realValueKernelPair (Function.update value i (Real.exp y)) childBound pivotBound T
    ψ X lo hi hlo hhi φ G L R
  have hH (y : ℝ) : f (Function.update x i y) = H y := by
    rw [hf, bulkLogValues_update base S x i hiS]
  rw [f.average_prime_eq_interval q a u v i x H hH,
    f.average_page P Q q a u v (lt_of_lt_of_le zero_lt_one hu) i x]
  simp_rw [hH]
  have h := P.bulk_kernel_pair_prime_comparison value i childBound pivotBound T hT (Polynomial.C L) (Polynomial.C R)
    ψ X lo hi V hlo hhi hV φ G B D hB hD hφ hlip hout d r 0 hsize hregular
    (by simp) (by simp) hQ hq hqQ ha u v hu huv hshort
  simpa only [Polynomial.eval_C] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkKernelJointComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap


theorem PublishedProgressionInput.bulk_kernel_log_joint_comparison
    (P : PublishedProgressionInput) {σ : Type*} [Fintype σ]
    (base : σ → ℝ) (childBound pivotBound : ℕ → ℕ) (order : List σ) (horder : order.Nodup)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hT : ∀ b i, i ∈ order → (T b).CompensationAbsent i)
    (i₀ : σ) (hi₀ : i₀ ∈ order) (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (hV : ∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V))
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (d r : ℕ) (hsize : ∀ b, (T b).SizeLE d) (hregular : ∀ b, (T b).RegularLengthLE r) (L R : ℝ)
    (Q : ℕ) (hQ : 2 ≤ Q) (q a : σ → ℕ) (u v : σ → ℝ)
    (hu : ∀ i, 1 ≤ u i) (hq : ∀ i ∈ order, 1 ≤ q i)
    (hqQ : ∀ i ∈ order, q i ≤ Q) (ha : ∀ i ∈ order, (a i).Coprime (q i))
    (huv : ∀ i ∈ order, u i ≤ v i) (hshort : ∀ i ∈ order, v i ≤ u i + 1)
    (hmass : ∀ i ∈ order, ∑ p ∈ primeLogCellSet (q i) (a i) (u i) (v i), (p : ℝ)⁻¹ ≤ 2) :
    let f := bulkLogKernelPairIntegrand base order.toFinset childBound pivotBound T
      (fun b i hi => hT b i (List.mem_toFinset.mp hi)) i₀ (List.mem_toFinset.mpr hi₀)
      ψ X lo hi V hlo hhi hV φ G B D hB hD hφ hlip hout L R
    let μ := fun i => primeLogCellMeasure (q i) (a i) (u i) (v i)
    let ν := fun i => primeGiantMeasure P Q (q i) (a i) (u i) (v i)
    letI : ∀ i, IsFiniteMeasure (ν i) := fun i =>
      finite_primeGiantMeasure P Q (q i) (a i) (u i) (v i) (lt_of_lt_of_le zero_lt_one (hu i))
    ∀ x, ‖f.averages μ order x - f.averages ν order x‖ ≤
      2 ^ order.length * (order.map (fun i =>
        bulkKernelPairComparisonBudget ψ V lo hi n d r 0 B D * bulkPrimeErrorFactor P Q (u i))).sum := by
  let f := bulkLogKernelPairIntegrand base order.toFinset childBound pivotBound T
    (fun b i hi => hT b i (List.mem_toFinset.mp hi)) i₀ (List.mem_toFinset.mpr hi₀)
    ψ X lo hi V hlo hhi hV φ G B D hB hD hφ hlip hout L R
  let μ := fun i => primeLogCellMeasure (q i) (a i) (u i) (v i)
  let ν := fun i => primeGiantMeasure P Q (q i) (a i) (u i) (v i)
  let _ : ∀ i, IsFiniteMeasure (ν i) := fun i =>
    finite_primeGiantMeasure P Q (q i) (a i) (u i) (v i) (lt_of_lt_of_le zero_lt_one (hu i))
  have hslices (i : σ) (hiMem : i ∈ order) (x : σ → ℝ) :
      ‖f.average (μ i) i x - f.average (ν i) i x‖ ≤
        bulkKernelPairComparisonBudget ψ V lo hi n d r 0 B D * bulkPrimeErrorFactor P Q (u i) := by
    exact P.bulk_kernel_log_slice_comparison base order.toFinset childBound pivotBound T i (List.mem_toFinset.mpr hiMem)
      (fun b => hT b i hiMem) ψ X lo hi V hlo hhi hV φ G B D hB hD hφ hlip hout d r hsize hregular L R f
      (fun _ => rfl) hQ (hq i hiMem) (hqQ i hiMem) (ha i hiMem) (u i) (v i) (hu i)
      (huv i hiMem) (hshort i hiMem) x
  have hμ : ∀ i ∈ order, (μ i).real Set.univ ≤ 2 := by
    intro i hiMem
    change (primeLogCellMeasure (q i) (a i) (u i) (v i)).real Set.univ ≤ 2
    rw [primeLogCellMeasure_mass]
    exact hmass i hiMem
  have hν : ∀ i ∈ order, (ν i).real Set.univ ≤ 2 := by
    intro i hiMem
    exact primeGiantMeasure_mass_le_two P Q (q i) (a i) (hq i hiMem) (u i) (v i)
      (hu i) (huv i hiMem) (hshort i hiMem)
  exact BulkIntegrand.averages_comparison μ ν order horder hμ hν f _
    (fun i hiMem => (norm_nonneg _).trans (hslices i hiMem base)) hslices

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkKernelIntegralComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem BulkIntegrand.integral_comparison {k : ℕ} (f : BulkIntegrand (Fin k))
    (μ ν : Fin k → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (hμ : ∀ i, (μ i).real Set.univ ≤ 2) (hν : ∀ i, (ν i).real Set.univ ≤ 2)
    (ε : Fin k → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (herr : ∀ i x, ‖f.average (μ i) i x - f.average (ν i) i x‖ ≤ ε i) :
    ‖(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi ν‖ ≤
      2 ^ k * ∑ i, ε i := by
  have h := f.averages_comparison μ ν (List.finRange k) (List.nodup_finRange k)
    (fun i _ => hμ i) (fun i _ => hν i) ε (fun i _ => hε i)
    (fun i _ => herr i) (fun _ => 0)
  rw [f.averages_finRange, f.averages_finRange] at h
  simpa only [List.length_finRange, ← List.ofFn_eq_map, List.sum_ofFn] using h


theorem PublishedProgressionInput.bulk_kernel_integral_comparison
    (P : PublishedProgressionInput) {σ : Type*} [Fintype σ] {k n : ℕ}
    (base : σ → ℝ) (S : Finset σ) (e : Fin k ↪ σ) (he : ∀ i, e i ∈ S)
    (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n)
    (hT : ∀ b i, (T b).CompensationAbsent (e i))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : ∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V))
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (d r : ℕ) (hsize : ∀ b, (T b).SizeLE d) (hregular : ∀ b, (T b).RegularLengthLE r)
    (L R : ℝ) (f : BulkIntegrand σ)
    (hf : ∀ x, f x = realValueKernelPair (bulkLogValues base S x)
      childBound pivotBound T ψ X lo hi hlo hhi φ G L R)
    {Q : ℕ} (hQ : 2 ≤ Q) (q a : Fin k → ℕ) (u v : Fin k → ℝ)
    (hq : ∀ i, 1 ≤ q i) (hqQ : ∀ i, q i ≤ Q) (ha : ∀ i, (a i).Coprime (q i))
    (hu : ∀ i, 1 ≤ u i) (huv : ∀ i, u i ≤ v i) (hshort : ∀ i, v i ≤ u i + 1)
    (hmass : ∀ i, ∑ p ∈ primeLogCellSet (q i) (a i) (u i) (v i), (p : ℝ)⁻¹ ≤ 2) :
    let μ := fun i => primeLogCellMeasure (q i) (a i) (u i) (v i)
    let ν := fun i => primeGiantMeasure P Q (q i) (a i) (u i) (v i)
    ‖(∫ y, f (bulkCoordinateInsert base e y) ∂Measure.pi μ) -
      ∫ y, f (bulkCoordinateInsert base e y) ∂Measure.pi ν‖ ≤
      2 ^ k * ∑ i, bulkKernelPairComparisonBudget ψ V lo hi n d r 0 B D *
        bulkPrimeErrorFactor P Q (u i) := by
  let μ := fun i => primeLogCellMeasure (q i) (a i) (u i) (v i)
  let ν := fun i => primeGiantMeasure P Q (q i) (a i) (u i) (v i)
  let _ : ∀ i, IsFiniteMeasure (ν i) := fun i =>
    finite_primeGiantMeasure P Q _ _ _ _ (lt_of_lt_of_le zero_lt_one (hu i))
  have hs (i : Fin k) (x : σ → ℝ) := P.bulk_kernel_log_slice_comparison
    base S childBound pivotBound T (e i) (he i) (fun b => hT b i)
    ψ X lo hi V hlo hhi hV φ G B D hB hD hφ hlip hout d r hsize hregular L R f hf
    hQ (hq i) (hqQ i) (ha i) (u i) (v i) (hu i) (huv i) (hshort i) x
  have hμ (i) : (μ i).real Set.univ ≤ 2 := by
    rw [primeLogCellMeasure_mass]
    exact hmass i
  have hν (i) : (ν i).real Set.univ ≤ 2 :=
    primeGiantMeasure_mass_le_two P Q _ _ (hq i) _ _ (hu i) (huv i) (hshort i)
  apply (f.pullBulk base e).integral_comparison μ ν hμ hν _
    (fun i => (norm_nonneg _).trans (hs i base))
  intro i y
  have h := hs i (bulkCoordinateInsert base e y)
  change ‖((f.average (μ i) (e i)).pullBulk base e) y -
    ((f.average (ν i) (e i)).pullBulk base e) y‖ ≤ _ at h
  simpa only [BulkIntegrand.pullBulk_average] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/IndexedBulkKernelComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem BulkIntegrand.averages_enum {J : Type*} [Fintype J] {k : ℕ}
    (f : BulkIntegrand J) (g : Fin k ≃ J)
    (μ : J → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (x : J → ℝ) :
    f.averages μ ((List.finRange k).map g) x = ∫ y, f y ∂Measure.pi μ := by
  have he (y : J → ℝ) : bulkCoordinateInsert (fun _ : J => (0 : ℝ)) (Function.Embedding.refl J) y = y := by
    funext j
    exact bulkCoordinateInsert_at _ (Function.Embedding.refl J) y j
  have h := f.selected_bulk_integral_enum (fun _ => 0) (Function.Embedding.refl J) g μ x
  simpa only [Function.Embedding.refl_apply, he] using h

theorem BulkIntegrand.integral_comparison_indexed {J : Type*} [Fintype J]
    (f : BulkIntegrand J) (μ ν : J → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (hμ : ∀ i, (μ i).real Set.univ ≤ 2) (hν : ∀ i, (ν i).real Set.univ ≤ 2)
    (ε : J → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (herr : ∀ i x, ‖f.average (μ i) i x - f.average (ν i) i x‖ ≤ ε i) :
    ‖(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi ν‖ ≤
      2 ^ Fintype.card J * ∑ i, ε i := by
  let g := (Fintype.equivFin J).symm
  have hn : ((List.finRange (Fintype.card J)).map g).Nodup :=
    (List.nodup_finRange _).map g.injective
  have h := f.averages_comparison μ ν _ hn (fun i _ => hμ i) (fun i _ => hν i)
    ε (fun i _ => hε i) (fun i _ => herr i) (fun _ => 0)
  rw [f.averages_enum g, f.averages_enum g] at h
  have hs : (((List.finRange (Fintype.card J)).map g).map ε).sum = ∑ i, ε i := by
    rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
    exact g.sum_comp ε
  simpa only [List.length_map, List.length_finRange, hs] using h

theorem PublishedProgressionInput.bulk_kernel_integral_comparison_indexed
    (P : PublishedProgressionInput) {σ J : Type*} [Fintype σ] [Fintype J] {n : ℕ}
    (base : σ → ℝ) (S : Finset σ) (e : J ↪ σ) (he : ∀ i, e i ∈ S)
    (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n)
    (hT : ∀ b i, (T b).CompensationAbsent (e i))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : ∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V))
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (d r : ℕ) (hsize : ∀ b, (T b).SizeLE d) (hregular : ∀ b, (T b).RegularLengthLE r)
    (L R : ℝ) (f : BulkIntegrand σ)
    (hf : ∀ x, f x = realValueKernelPair (bulkLogValues base S x)
      childBound pivotBound T ψ X lo hi hlo hhi φ G L R)
    {Q : ℕ} (hQ : 2 ≤ Q) (q a : J → ℕ) (u v : J → ℝ)
    (hq : ∀ i, 1 ≤ q i) (hqQ : ∀ i, q i ≤ Q) (ha : ∀ i, (a i).Coprime (q i))
    (hu : ∀ i, 1 ≤ u i) (huv : ∀ i, u i ≤ v i) (hshort : ∀ i, v i ≤ u i + 1)
    (hmass : ∀ i, ∑ p ∈ primeLogCellSet (q i) (a i) (u i) (v i), (p : ℝ)⁻¹ ≤ 2) :
    let μ := fun i => primeLogCellMeasure (q i) (a i) (u i) (v i)
    let ν := fun i => primeGiantMeasure P Q (q i) (a i) (u i) (v i)
    ‖(∫ y, f (bulkCoordinateInsert base e y) ∂Measure.pi μ) -
      ∫ y, f (bulkCoordinateInsert base e y) ∂Measure.pi ν‖ ≤
      2 ^ Fintype.card J * ∑ i, bulkKernelPairComparisonBudget ψ V lo hi n d r 0 B D *
        bulkPrimeErrorFactor P Q (u i) := by
  let μ := fun i => primeLogCellMeasure (q i) (a i) (u i) (v i)
  let ν := fun i => primeGiantMeasure P Q (q i) (a i) (u i) (v i)
  let _ : ∀ i, IsFiniteMeasure (ν i) := fun i =>
    finite_primeGiantMeasure P Q _ _ _ _ (lt_of_lt_of_le zero_lt_one (hu i))
  have hs (i : J) (x : σ → ℝ) := P.bulk_kernel_log_slice_comparison
    base S childBound pivotBound T (e i) (he i) (fun b => hT b i)
    ψ X lo hi V hlo hhi hV φ G B D hB hD hφ hlip hout d r hsize hregular L R f hf
    hQ (hq i) (hqQ i) (ha i) (u i) (v i) (hu i) (huv i) (hshort i) x
  have hμ (i : J) : (μ i).real Set.univ ≤ 2 := by
    rw [primeLogCellMeasure_mass]
    exact hmass i
  have hν (i : J) : (ν i).real Set.univ ≤ 2 :=
    primeGiantMeasure_mass_le_two P Q _ _ (hq i) _ _ (hu i) (huv i) (hshort i)
  apply (f.pullBulk base e).integral_comparison_indexed μ ν hμ hν _
    (fun i => (norm_nonneg _).trans (hs i base))
  intro i y
  have h := hs i (bulkCoordinateInsert base e y)
  change ‖((f.average (μ i) (e i)).pullBulk base e) y -
    ((f.average (ν i) (e i)).pullBulk base e) y‖ ≤ _ at h
  simpa only [BulkIntegrand.pullBulk_average] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOccurrenceRelabel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def MovingSlotOccurrence.map {σ τ : Type*} (f : σ → τ)
    (o : MovingSlotOccurrence σ) : MovingSlotOccurrence τ :=
  ⟨o.level, o.current.map f, o.path.map (MovingSlotReversal.map f)⟩

theorem MovingSlotOccurrence.map_extend {σ τ : Type*} (f : σ → τ)
    (o : MovingSlotOccurrence σ) (s : MovingSlotReversal σ) :
    (o.extend s).map f = (o.map f).extend (s.map f) := by
  simp only [map, extend, List.map_append, List.map_singleton]

theorem MovingSlotData.occurrences_map {σ τ : Type*} (f : σ → τ)
    {n : ℕ} (T : MovingSlotData σ n) :
    (T.map f).occurrences = T.occurrences.map (MovingSlotOccurrence.map f) := by
  induction T with
  | leaf => rfl
  | node s CL CR u left right ihL ihR =>
    simp only [MovingSlotData.map, occurrences, step_map, ihL, ihR,
      List.map_cons, List.map_append, List.map_map, Function.comp_def,
      MovingSlotOccurrence.map, MovingSlotOccurrence.extend, List.map_nil]


theorem movingPrimeLineSystem_iff {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) (x y : ZMod p) :
    (∀ j : MovingPrimeOccurrences value T p,
      let L := movingPrimeOccurrenceLine value T p j
      let φ := MovingSlotReversal.naturalReduction p value
      φ L.a * x + φ L.b * y = 0) ↔
    (∀ side o, o ∈ (T side).occurrences →
      ∀ i ∈ o.current.compensationSlots, value i = p →
      let L := movingSlotLine o.path o.current
      let φ := MovingSlotReversal.naturalReduction p value
      φ L.a * x + φ L.b * y = 0) := by
  constructor
  · intro h side o ho i hi hv
    obtain ⟨k, hk, hko⟩ := List.mem_iff_getElem.mp ho
    let j : MovingPrimeOccurrences value T p :=
      ⟨side, ⟨⟨k, hk⟩, by simpa only [List.get_eq_getElem, hko] using ⟨i, hi, hv⟩⟩⟩
    simpa only [movingPrimeOccurrenceLine, movingPrimeOccurrence, j, List.get_eq_getElem, hko] using h j
  · intro h j
    obtain ⟨i, hi, hv⟩ := j.2.property
    exact h j.1 _ (List.get_mem _ _) i hi hv

theorem movingSlotLine_natural_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (p : ℕ) (path : List (MovingSlotReversal σ))
    (current : MovingSlotReversal σ) :
    let L := movingSlotLine path current
    let L' := movingSlotLine (path.map (MovingSlotReversal.map f)) (current.map f)
    let φ := MovingSlotReversal.naturalReduction p (value ∘ f)
    let φ' := MovingSlotReversal.naturalReduction p value
    φ' L'.a = φ L.a ∧ φ' L'.b = φ L.b := by
  have h := movingSlotLine_map f path current
  dsimp only
  rw [h.1, h.2.1]
  simp only [MovingSlotReversal.naturalReduction, MvPolynomial.eval₂Hom_rename,
    Function.comp_def, and_self]

theorem movingPrimeLineSystem_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) {n : ℕ} (T : Bool → MovingSlotData σ n) (p : ℕ)
    (x y : ZMod p) :
    (∀ j : MovingPrimeOccurrences value (fun side => (T side).map f) p,
      let L := movingPrimeOccurrenceLine value (fun side => (T side).map f) p j
      let φ := MovingSlotReversal.naturalReduction p value
      φ L.a * x + φ L.b * y = 0) ↔
    (∀ j : MovingPrimeOccurrences (value ∘ f) T p,
      let L := movingPrimeOccurrenceLine (value ∘ f) T p j
      let φ := MovingSlotReversal.naturalReduction p (value ∘ f)
      φ L.a * x + φ L.b * y = 0) := by
  rw [movingPrimeLineSystem_iff, movingPrimeLineSystem_iff]
  constructor
  · intro h side o ho i hi hv
    have he := h side (o.map f) (by rw [MovingSlotData.occurrences_map]; exact List.mem_map.mpr ⟨o, ho, rfl⟩)
      (f i) (List.mem_map.mpr ⟨i, hi, rfl⟩) hv
    have hl := movingSlotLine_natural_map f value p o.path o.current
    change _ = 0 at he
    simpa only [MovingSlotOccurrence.map, hl.1, hl.2] using he
  · intro h side o ho i hi hv
    rw [MovingSlotData.occurrences_map] at ho
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi
    have he := h side o' ho' i' hi' hv
    have hl := movingSlotLine_natural_map f value p o'.path o'.current
    change _ = 0
    simpa only [MovingSlotOccurrence.map, hl.1, hl.2] using he

theorem movingInternalBaseProbability_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) {n : ℕ} (T : Bool → MovingSlotData σ n)
    (p : ℕ) [Fact p.Prime] :
    internalLineProbability true
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value (fun side => (T side).map f) p j).a)
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value (fun side => (T side).map f) p j).b) =
    internalLineProbability true
      (fun j => MovingSlotReversal.naturalReduction p (value ∘ f)
        (movingPrimeOccurrenceLine (value ∘ f) T p j).a)
      (fun j => MovingSlotReversal.naturalReduction p (value ∘ f)
        (movingPrimeOccurrenceLine (value ∘ f) T p j).b) := by
  unfold internalLineProbability
  simp only [ite_true, ← Nat.card_eq_fintype_card]
  apply congrArg (fun k : ℕ => (k : ℝ) / Nat.card (ZMod p × (ZMod p)ˣ))
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun z : ZMod p × (ZMod p)ˣ =>
    movingPrimeLineSystem_map f value T p z.1 z.2))

end Ostmann

end OAI

end
