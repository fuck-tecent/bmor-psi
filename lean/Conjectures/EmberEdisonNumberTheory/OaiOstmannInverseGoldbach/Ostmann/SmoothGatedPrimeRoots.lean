import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingCoprimeDescent
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Prime.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOriginalGiantWeight
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingLogLeaves
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPeriodBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootCellPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRegularSlots.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def MovingSlotData.regularSlots {σ : Type*} : {n : ℕ} → MovingSlotData σ n → List σ
  | _, .leaf _ regular => regular
  | _, .node _ CL CR _ _ _ => CL ++ CR


def MovingSlotData.RegularCoherent {σ : Type*} : {n : ℕ} → MovingSlotData σ n → Prop
  | _, .leaf _ _ => True
  | _, .node _ CL CR U left right =>
      left.regularSlots.Perm (U ++ CL) ∧ right.regularSlots.Perm (U ++ CR) ∧
        left.RegularCoherent ∧ right.RegularCoherent

theorem flattenMovingSlots_append_perm {σ : Type*} (n : ℕ)
    (x y : TreeLeafTuple (List σ) n) :
    (flattenMovingSlots n (appendMovingSlotLeaves n x y)).Perm
      (flattenMovingSlots n x ++ flattenMovingSlots n y) := by
  apply List.perm_iff_count.mpr
  intro a
  induction n with
  | zero => simp [flattenMovingSlots, appendMovingSlotLeaves]
  | succ n ih =>
    have hx := ih x.1 y.1
    have hy := ih x.2 y.2
    simpa only [flattenMovingSlots, appendMovingSlotLeaves, List.count_append,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using congrArg₂ (· + ·) hx hy

theorem buildMovingSlotData_regular_perm {σ : Type*} (n : ℕ) (t : FrequencyTree ℤ n)
    (small bulk : TreeLeafTuple (List σ) n) (samples : MovingSampleSlots σ n) :
    (buildMovingSlotData n t small bulk samples).regularSlots.Perm
      (flattenMovingSlots n small ++ flattenMovingSlots n bulk) := by
  cases samples with
  | leaf => exact List.Perm.refl _
  | @node n samples left right =>
    apply List.perm_iff_count.mpr
    intro a
    simp only [buildMovingSlotData, MovingSlotData.regularSlots, flattenMovingSlots,
      List.count_append]
    omega


theorem buildMovingSlotData_regular_coherent {σ : Type*} (n : ℕ) (t : FrequencyTree ℤ n)
    (small bulk : TreeLeafTuple (List σ) n) (samples : MovingSampleSlots σ n) :
    (buildMovingSlotData n t small bulk samples).RegularCoherent := by
  induction samples with
  | leaf => trivial
  | @node n samples left right ihL ihR =>
    let U := movingCompensationSlots n samples
    have hL := (buildMovingSlotData_regular_perm n t.2.1
      (appendMovingSlotLeaves n U small.1) bulk.1 left).trans
      ((flattenMovingSlots_append_perm n U small.1).append_right (flattenMovingSlots n bulk.1))
    have hR := (buildMovingSlotData_regular_perm n t.2.2
      (appendMovingSlotLeaves n U small.2) bulk.2 right).trans
      ((flattenMovingSlots_append_perm n U small.2).append_right (flattenMovingSlots n bulk.2))
    refine ⟨?_, ?_, ihL _ _ _, ihR _ _ _⟩
    · simpa only [List.append_assoc] using hL
    · simpa only [List.append_assoc] using hR

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkRegularSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem pairwise_split_bulk {α : Type*} (R : α → α → Prop)
    (bulk : α → Bool) (L : List α)
    (hcross : ∀ a ∈ L, ∀ b ∈ L, bulk a ≠ bulk b → R a b) :
    L.Pairwise R ↔ (L.filter bulk).Pairwise R ∧ (L.filter fun a => !(bulk a)).Pairwise R := by
  constructor
  · intro h
    exact ⟨h.filter bulk, h.filter (fun a => !(bulk a))⟩
  · induction L with
    | nil => simp
    | cons a L ih =>
      rintro ⟨hb, hs⟩
      have htail := ih (fun b hb c hc => hcross b (List.mem_cons_of_mem a hb)
        c (List.mem_cons_of_mem a hc))
      cases ha : bulk a with
      | false =>
        simp only [List.filter_cons, ha, Bool.not_false, Bool.false_eq_true, ite_false,
          ite_true, List.pairwise_cons] at hb hs
        refine List.pairwise_cons.mpr ⟨?_, htail ⟨hb, hs.2⟩⟩
        intro b hbL
        cases hbB : bulk b with
        | false => exact hs.1 b (List.mem_filter.mpr ⟨hbL, by simp [hbB]⟩)
        | true => exact hcross a List.mem_cons_self b (List.mem_cons_of_mem a hbL) (by simp [ha, hbB])
      | true =>
        simp only [List.filter_cons, ha, Bool.not_true, Bool.false_eq_true, ite_false,
          ite_true, List.pairwise_cons] at hb hs
        refine List.pairwise_cons.mpr ⟨?_, htail ⟨hb.2, hs⟩⟩
        intro b hbL
        cases hbB : bulk b with
        | false => exact hcross a List.mem_cons_self b (List.mem_cons_of_mem a hbL) (by simp [ha, hbB])
        | true => exact hb.1 b (List.mem_filter.mpr ⟨hbL, hbB⟩)


theorem prime_list_pairwise_iff_nonbulk {σ : Type*} (value : σ → ℕ)
    (bulk : σ → Bool) (L : List σ)
    (hprime : ∀ i ∈ L, (value i).Prime)
    (hnodup : (L.filter bulk).Nodup)
    (hinj : ∀ i j, bulk i = true → bulk j = true → value i = value j → i = j)
    (hcross : ∀ i ∈ L, ∀ j ∈ L, bulk i ≠ bulk j → value i ≠ value j) :
    (L.map value).Pairwise Nat.Coprime ↔
      ((L.filter fun i => !(bulk i)).map value).Pairwise Nat.Coprime := by
  rw [List.pairwise_map, List.pairwise_map]
  have hb : (L.filter bulk).Pairwise (fun i j => (value i).Coprime (value j)) := by
    apply hnodup.imp_of_mem
    intro i j hi hj hij
    obtain ⟨hiL, hiB⟩ := List.mem_filter.mp hi
    obtain ⟨hjL, hjB⟩ := List.mem_filter.mp hj
    exact (Nat.coprime_primes (hprime i hiL) (hprime j hjL)).mpr
      (fun h => hij (hinj i j hiB hjB h))
  rw [pairwise_split_bulk _ bulk L (fun i hi j hj h =>
    (Nat.coprime_primes (hprime i hi) (hprime j hj)).mpr (hcross i hi j hj h))]
  exact and_iff_right hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingKernelSlices.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingSmoothPolynomialFactors_root_data {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ)
    (hL : L.natDegree ≤ 1) (hR : R.natDegree ≤ 1) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hφ : ∀ x, |φ x| ≤ B)
    (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) :
    ∃ S : Finset ℝ, S.card ≤ 2 ^ n ∧ ∀ i r,
      r ∈ ((movingSmoothPolynomialFactors value T L R ψ X lo hi hlo hhi
        φ G B D hB hD hφ hlip i).polynomial.derivative).roots → r ∈ S := by
  let F := movingFourierPolynomialFactors value T L R ψ X lo hi hlo hhi
  let S := polynomialRootCuts (fun i => (F i).polynomial.derivative)
  have hdeg (i : Fin (2 ^ n)) : (F i).polynomial.derivative.natDegree ≤ 1 := by
    have h := movingFourierPolynomialFactors_degree value T L R ψ X lo hi hlo hhi hL hR i
    change (F i).polynomial.natDegree ≤ 2 at h
    exact (Polynomial.natDegree_derivative_le _).trans (by omega)
  refine ⟨S, ?_, ?_⟩
  · exact (polynomialRootCuts_card _).trans (by
      calc
        _ ≤ ∑ _i : Fin (2 ^ n), 1 := Finset.sum_le_sum (fun i _ => hdeg i)
        _ = _ := by simp)
  · intro i r
    refine Fin.addCases ?_ ?_ i
    · intro j hr
      simp only [movingSmoothPolynomialFactors, Fin.append_left] at hr
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Multiset.mem_toFinset.mpr hr⟩
    · intro j
      simp only [movingSmoothPolynomialFactors, Fin.append_right]
      rw [movingNodeCutoffFactors_no_derivative_roots value T L R hL hR φ G B D hB hD hφ hlip j]
      simp

theorem movingRealKernel_slice_polynomial {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (nodes : List MovingFormulaNode) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hφ : ∀ x, |φ x| ≤ B)
    (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (coord : Bool) (fixed z : ℝ) :
    movingRealKernel value T nodes ψ X lo hi hlo hhi φ G
      (movingRealPair coord fixed z false) (movingRealPair coord fixed z true) =
      movingRealGateWeight value T nodes X lo hi (movingRealPair coord fixed z) *
        smoothPolynomialWeight (movingSmoothPolynomialFactors value T
          (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
          ψ X lo hi hlo hhi φ G B D hB hD hφ hlip) z := by
  rw [movingSmoothPolynomialFactors_real value T _ _ ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout,
    (movingCoordinate_eval coord fixed z).1, (movingCoordinate_eval coord fixed z).2]
  unfold movingRealKernel
  congr 2
  funext b
  cases coord <;> cases b <;> rfl


theorem movingRealKernel_slice_root_data {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hφ : ∀ x, |φ x| ≤ B)
    (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (coord : Bool) (fixed : ℝ) :
    let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
    let W := movingSmoothPolynomialFactors value T
      (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
      ψ X lo hi hlo hhi φ G B D hB hD hφ hlip
    ∃ S : Finset ℝ,
      S.card ≤ (2 ^ n - 1) * (3 * (7 * 2 ^ n)) + 5 * 2 ^ n ∧
      (∀ i r, r ∈ (W i).polynomial.derivative.roots → r ∈ S) ∧
      (∀ x y, rootCellCode S x = rootCellCode S y →
        movingRealGateWeight value T nodes X lo hi (movingRealPair coord fixed x) =
        movingRealGateWeight value T nodes X lo hi (movingRealPair coord fixed y)) := by
  dsimp only
  let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
  obtain ⟨S, hS, hroot⟩ := movingSmoothPolynomialFactors_root_data value T
    (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
    (by cases coord <;> simp [movingCoordinateLeft])
    (by cases coord <;> simp [movingCoordinateRight]) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip
  refine ⟨movingRealRootCuts value T nodes X lo hi coord fixed ∪ S, ?_, ?_, ?_⟩
  · have ha := movingRealRootCuts_card value hvalue childBound pivotBound T hf X lo hi coord fixed
    exact (Finset.card_union_le _ _).trans (by dsimp only [nodes]; omega)
  · intro i r hr
    exact Finset.mem_union_right _ (hroot i r hr)
  · intro x y hcode
    exact movingRealGateWeight_rootCell value T nodes X lo hi coord fixed x y _
      Finset.subset_union_left hcode

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingKernelRates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

def movingKernelRootBudget (n : ℕ) : ℕ :=
  (2 ^ n - 1) * (3 * (7 * 2 ^ n)) + 5 * 2 ^ n + 1


theorem PublishedProgressionInput.moving_kernel_prime_rate (P : PublishedProgressionInput)
    {σ : Type*} (n : ℕ) (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
      (childBound pivotBound : ℕ → ℕ) (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0))
      (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
      (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
      (_hout : ∀ x, 1 ≤ |x| → φ x = 0) (coord : Bool) (fixed : ℝ)
      (Q q a : ℕ), 2 ≤ Q → 1 ≤ q → q ≤ Q → a.Coprime q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ u v : ℝ, Real.exp ((49 / 1000 : ℝ) * L) ≤ u → u ≤ v → v ≤ u + 1 →
      ∀ c : ℂ,
      let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
      let W := movingSmoothPolynomialFactors value T
        (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
        ψ X lo hi hlo hhi φ G B D hB hD hφ hlip
      2 * ‖c‖ * smoothPolynomialBudget W ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      ‖complexPrimeInterval q a u v (fun y => c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G
          (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) -
        ∫ y in Set.Ioc u v, (c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G
          (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) *
          (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
        Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) := by
  filter_upwards [P.root_integral_prime_rate C d (movingKernelRootBudget n)] with L hL
  intro value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout
    coord fixed Q q a hQ hq hqQ ha hlog u v hu huv hshort c
  dsimp only
  intro hbudget
  let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
  let W := movingSmoothPolynomialFactors value T (movingCoordinateLeft coord fixed)
    (movingCoordinateRight coord fixed) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip
  let w := fun x => c * movingRealGateWeight value T nodes X lo hi (movingRealPair coord fixed x)
  obtain ⟨S, hS, hroots, hconst⟩ := movingRealKernel_slice_root_data value hvalue childBound pivotBound
    T hf ψ X lo hi hlo hhi φ G B D hB hD hφ hlip coord fixed
  have hw (x : ℝ) : ‖w x‖ ≤ ‖c‖ := by
    change ‖c * _‖ ≤ ‖c‖
    rw [norm_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (movingRealGateWeight_norm value T nodes X lo hi _) (norm_nonneg c)
  have hc (x y : ℝ) (hcode : rootCellCode S x = rootCellCode S y) : w x = w y :=
    congrArg (c * ·) (hconst x y hcode)
  have he (z : ℝ) : w z * smoothPolynomialWeight W z =
      c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G
        (movingRealPair coord fixed z false) (movingRealPair coord fixed z true) := by
    rw [movingRealKernel_slice_polynomial value T nodes ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout]
    dsimp only [w, W]
    ring
  have h := hL Q q a hQ hq hqQ ha hlog u v hu huv hshort _ W S
    (by unfold movingKernelRootBudget; omega) hroots w ‖c‖ (norm_nonneg _) hw hc hbudget
  simpa only [he] using h

theorem moving_kernel_integer_bound {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (coord : Bool) (fixed : ℝ)
    (q a : ℕ) (hq : 0 < q) (u v J : ℝ) (huv : u ≤ v) (c : ℂ) :
    let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
    let W := movingSmoothPolynomialFactors value T
      (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
      ψ X lo hi hlo hhi φ G B D hB hD hφ hlip
    ‖complexIntegerInterval q a u v J (fun y => c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G
        (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) -
      ∫ y in Set.Ioc u v, (c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G
        (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) *
        (integerLogDensity q J y : ℂ)‖ ≤
      4 * (movingKernelRootBudget n : ℝ) * ‖c‖ * smoothPolynomialBudget W * Real.exp (-J) := by
  dsimp only
  let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
  let W := movingSmoothPolynomialFactors value T (movingCoordinateLeft coord fixed)
    (movingCoordinateRight coord fixed) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip
  let w := fun x => c * movingRealGateWeight value T nodes X lo hi (movingRealPair coord fixed x)
  obtain ⟨S, hS, hroots, hconst⟩ := movingRealKernel_slice_root_data value hvalue childBound pivotBound
    T hf ψ X lo hi hlo hhi φ G B D hB hD hφ hlip coord fixed
  have hw (x : ℝ) : ‖w x‖ ≤ ‖c‖ := by
    change ‖c * _‖ ≤ ‖c‖
    rw [norm_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (movingRealGateWeight_norm value T nodes X lo hi _) (norm_nonneg c)
  have hc (x y : ℝ) (hcode : rootCellCode S x = rootCellCode S y) : w x = w y :=
    congrArg (c * ·) (hconst x y hcode)
  have he (z : ℝ) : w z * smoothPolynomialWeight W z =
      c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G
        (movingRealPair coord fixed z false) (movingRealPair coord fixed z true) := by
    rw [movingRealKernel_slice_polynomial value T nodes ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout]
    dsimp only [w, W]
    ring
  have h := root_integral_integer_bound q a hq u v J huv W S hroots w ‖c‖ (norm_nonneg _) hw hc
  simp only [he] at h
  apply h.trans
  have hK : ((S.card + 1 : ℕ) : ℝ) ≤ movingKernelRootBudget n := by
    exact_mod_cast (show S.card + 1 ≤ movingKernelRootBudget n by unfold movingKernelRootBudget; omega)
  gcongr
  exact smoothPolynomialBudget_nonneg W

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingKernelPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped BigOperators Classical ComplexConjugate SchwartzMap

noncomputable def movingRealKernelPair {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ) (L R : ℝ) : ℂ :=
  movingRealKernel value (T false) (nodes false) ψ X lo hi hlo hhi φ G L R *
    conj (movingRealKernel value (T true) (nodes true) ψ X lo hi hlo hhi φ G L R)

theorem pairedPolynomialFactors_roots {n m : ℕ}
    (F : Fin n → ClippedPolynomialFactor) (G : Fin m → ClippedPolynomialFactor)
    (S U : Finset ℝ)
    (hS : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S)
    (hU : ∀ i r, r ∈ (G i).polynomial.derivative.roots → r ∈ U) :
    ∀ i r, r ∈ ((pairedPolynomialFactors F G) i).polynomial.derivative.roots → r ∈ S ∪ U := by
  intro i r
  refine Fin.addCases ?_ ?_ i
  · intro j hr
    simp only [pairedPolynomialFactors, Fin.append_left] at hr
    exact Finset.mem_union_left _ (hS j r hr)
  · intro j hr
    simp only [pairedPolynomialFactors, Fin.append_right, ClippedPolynomialFactor.conjugate] at hr
    exact Finset.mem_union_right _ (hU j r hr)

theorem movingPairedSmoothPolynomialFactors_budget {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : Bool → MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : ∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V))
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) :
    smoothPolynomialBudget (pairedPolynomialFactors
      (movingSmoothPolynomialFactors value (T false) L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip)
      (movingSmoothPolynomialFactors value (T true) L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip)) ≤
      (movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2 := by
  rw [pairedPolynomialFactors_budget, pow_two]
  have h0 := movingSmoothPolynomialFactors_budget value (T false) L R ψ X lo hi V hlo hhi
    (hV false) φ G B D hB hD hφ hlip
  have h1 := movingSmoothPolynomialFactors_budget value (T true) L R ψ X lo hi V hlo hhi
    (hV true) φ G B D hB hD hφ hlip
  exact mul_le_mul h0 h1 (smoothPolynomialBudget_nonneg _) ((smoothPolynomialBudget_nonneg _).trans h0)

theorem movingRealKernelPair_norm {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hφ : ∀ x, |φ x| ≤ B) (L R : ℝ) :
    ‖movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G L R‖ ≤
      ((SchwartzMap.seminorm ℝ 0 0 ψ) ^ (2 ^ n) * B ^ (2 ^ n - 1)) ^ 2 := by
  rw [movingRealKernelPair, norm_mul, Complex.norm_conj, pow_two]
  exact mul_le_mul
    (movingRealKernel_norm value (T false) (nodes false) ψ X lo hi hlo hhi φ G B hB hφ L R)
    (movingRealKernel_norm value (T true) (nodes true) ψ X lo hi hlo hhi φ G B hB hφ L R)
    (norm_nonneg _) (by positivity)

theorem measurable_movingRealKernelPair {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hφ : ∀ x, |φ x| ≤ B)
    (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (hout : ∀ x, 1 ≤ |x| → φ x = 0) :
    Measurable (fun z : ℝ × ℝ => movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G z.1 z.2) := by
  have h0 := measurable_movingRealKernel value (T false) (nodes false) ψ X lo hi hlo hhi φ G
    B D hB hD hφ hlip hout
  have h1 := measurable_movingRealKernel value (T true) (nodes true) ψ X lo hi hlo hhi φ G
    B D hB hD hφ hlip hout
  exact h0.mul (Complex.continuous_conj.measurable.comp h1)

theorem movingRealKernelPair_slice_polynomial {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hφ : ∀ x, |φ x| ≤ B)
    (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (coord : Bool) (fixed z : ℝ) :
    let W := fun b => movingSmoothPolynomialFactors value (T b)
      (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
      ψ X lo hi hlo hhi φ G B D hB hD hφ hlip
    movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G
      (movingRealPair coord fixed z false) (movingRealPair coord fixed z true) =
      (movingRealGateWeight value (T false) (nodes false) X lo hi (movingRealPair coord fixed z) *
        conj (movingRealGateWeight value (T true) (nodes true) X lo hi (movingRealPair coord fixed z))) *
        smoothPolynomialWeight (pairedPolynomialFactors (W false) (W true)) z := by
  dsimp only
  rw [movingRealKernelPair,
    movingRealKernel_slice_polynomial value (T false) (nodes false) ψ X lo hi hlo hhi
      φ G B D hB hD hφ hlip hout,
    movingRealKernel_slice_polynomial value (T true) (nodes true) ψ X lo hi hlo hhi
      φ G B D hB hD hφ hlip hout,
    pairedPolynomialFactors_weight, map_mul]
  ring

theorem movingRealKernelPair_slice_root_data {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0)) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hφ : ∀ x, |φ x| ≤ B)
    (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (coord : Bool) (fixed : ℝ) :
    let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
    let W := fun b => movingSmoothPolynomialFactors value (T b)
      (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
      ψ X lo hi hlo hhi φ G B D hB hD hφ hlip
    ∃ S : Finset ℝ, S.card + 1 ≤ 2 * movingKernelRootBudget n ∧
      (∀ i r, r ∈ ((pairedPolynomialFactors (W false) (W true)) i).polynomial.derivative.roots → r ∈ S) ∧
      (∀ x y, rootCellCode S x = rootCellCode S y →
        (movingRealGateWeight value (T false) (nodes false) X lo hi (movingRealPair coord fixed x) *
          conj (movingRealGateWeight value (T true) (nodes true) X lo hi (movingRealPair coord fixed x))) =
        (movingRealGateWeight value (T false) (nodes false) X lo hi (movingRealPair coord fixed y) *
          conj (movingRealGateWeight value (T true) (nodes true) X lo hi (movingRealPair coord fixed y)))) := by
  dsimp only
  obtain ⟨S, hS, hSr, hSc⟩ := movingRealKernel_slice_root_data value hvalue childBound pivotBound
    (T false) (hf false) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip coord fixed
  obtain ⟨U, hU, hUr, hUc⟩ := movingRealKernel_slice_root_data value hvalue childBound pivotBound
    (T true) (hf true) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip coord fixed
  refine ⟨S ∪ U, ?_, pairedPolynomialFactors_roots _ _ S U hSr hUr, ?_⟩
  · have hc := Finset.card_union_le S U
    unfold movingKernelRootBudget
    omega
  · intro x y hc
    rw [hSc x y (rootCellCode_eq_of_subset S (S ∪ U) Finset.subset_union_left x y hc),
      hUc x y (rootCellCode_eq_of_subset U (S ∪ U) Finset.subset_union_right x y hc)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingKernelPairRates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
universe u v
open Filter MeasureTheory
open scoped Classical BigOperators ComplexConjugate SchwartzMap


theorem PublishedProgressionInput.moving_kernelPair_prime_rate_uniform (P : PublishedProgressionInput)
    (n : ℕ) (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (σ : Type u) (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
      (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
      (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
      (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
      (_hout : ∀ x, 1 ≤ |x| → φ x = 0) (coord : Bool) (fixed : ℝ)
      (Q q a : ℕ), 2 ≤ Q → 1 ≤ q → q ≤ Q → a.Coprime q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ u v : ℝ, Real.exp ((49 / 1000 : ℝ) * L) ≤ u → u ≤ v → v ≤ u + 1 →
      ∀ c : ℂ,
      let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
      let W := pairedPolynomialFactors
        (movingSmoothPolynomialFactors value (T false) (movingCoordinateLeft coord fixed)
          (movingCoordinateRight coord fixed) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip)
        (movingSmoothPolynomialFactors value (T true) (movingCoordinateLeft coord fixed)
          (movingCoordinateRight coord fixed) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip)
      2 * ‖c‖ * smoothPolynomialBudget W ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      ‖complexPrimeInterval q a u v (fun y => c * movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G
          (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) -
        ∫ y in Set.Ioc u v, (c * movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G
          (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) *
          (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
        Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) := by
  filter_upwards [P.root_integral_prime_rate C d (2 * movingKernelRootBudget n)] with L hL
  intro σ value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout
    coord fixed Q q a hQ hq hqQ ha hlog u v hu huv hshort c
  dsimp only
  intro hbudget
  let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
  let W := pairedPolynomialFactors
    (movingSmoothPolynomialFactors value (T false) (movingCoordinateLeft coord fixed)
      (movingCoordinateRight coord fixed) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip)
    (movingSmoothPolynomialFactors value (T true) (movingCoordinateLeft coord fixed)
      (movingCoordinateRight coord fixed) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip)
  let gate := fun x => movingRealGateWeight value (T false) (nodes false) X lo hi (movingRealPair coord fixed x) *
    conj (movingRealGateWeight value (T true) (nodes true) X lo hi (movingRealPair coord fixed x))
  let w := fun x => c * gate x
  obtain ⟨S, hS, hroots, hconst⟩ := movingRealKernelPair_slice_root_data value hvalue childBound pivotBound
    T hf ψ X lo hi hlo hhi φ G B D hB hD hφ hlip coord fixed
  have hw (x : ℝ) : ‖w x‖ ≤ ‖c‖ := by
    change ‖c * _‖ ≤ ‖c‖
    rw [norm_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show ‖gate x‖ ≤ 1 from by
        dsimp only [gate]
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_mul
          (movingRealGateWeight_norm value (T false) (nodes false) X lo hi _)
          (movingRealGateWeight_norm value (T true) (nodes true) X lo hi _)
          (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)) (norm_nonneg c)
  have hc (x y : ℝ) (hcode : rootCellCode S x = rootCellCode S y) : w x = w y :=
    congrArg (c * ·) (hconst x y hcode)
  have he (z : ℝ) : w z * smoothPolynomialWeight W z =
      c * movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G
        (movingRealPair coord fixed z false) (movingRealPair coord fixed z true) := by
    rw [movingRealKernelPair_slice_polynomial value T nodes ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout]
    dsimp only [w, W, gate]
    ring
  have h := hL Q q a hQ hq hqQ ha hlog u v hu huv hshort _ W S
    hS hroots w ‖c‖ (norm_nonneg _) hw hc hbudget
  simpa only [he] using h

theorem PublishedProgressionInput.moving_kernelPair_prime_rate (P : PublishedProgressionInput)
    {σ : Type u} (n : ℕ) (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
      (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
      (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
      (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
      (_hout : ∀ x, 1 ≤ |x| → φ x = 0) (coord : Bool) (fixed : ℝ)
      (Q q a : ℕ), 2 ≤ Q → 1 ≤ q → q ≤ Q → a.Coprime q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ u v : ℝ, Real.exp ((49 / 1000 : ℝ) * L) ≤ u → u ≤ v → v ≤ u + 1 →
      ∀ c : ℂ,
      let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
      let W := pairedPolynomialFactors
        (movingSmoothPolynomialFactors value (T false) (movingCoordinateLeft coord fixed)
          (movingCoordinateRight coord fixed) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip)
        (movingSmoothPolynomialFactors value (T true) (movingCoordinateLeft coord fixed)
          (movingCoordinateRight coord fixed) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip)
      2 * ‖c‖ * smoothPolynomialBudget W ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      ‖complexPrimeInterval q a u v (fun y => c * movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G
          (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) -
        ∫ y in Set.Ioc u v, (c * movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G
          (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) *
          (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
        Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) := by
  filter_upwards [P.moving_kernelPair_prime_rate_uniform n C d] with L hL
  exact hL σ

theorem moving_kernelPair_integer_bound {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (coord : Bool) (fixed : ℝ)
    (q a : ℕ) (hq : 0 < q) (u v J : ℝ) (huv : u ≤ v) (c : ℂ) :
    let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
    let W := pairedPolynomialFactors
      (movingSmoothPolynomialFactors value (T false) (movingCoordinateLeft coord fixed)
        (movingCoordinateRight coord fixed) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip)
      (movingSmoothPolynomialFactors value (T true) (movingCoordinateLeft coord fixed)
        (movingCoordinateRight coord fixed) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip)
    ‖complexIntegerInterval q a u v J (fun y => c * movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G
        (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) -
      ∫ y in Set.Ioc u v, (c * movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G
        (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) *
        (integerLogDensity q J y : ℂ)‖ ≤
      4 * ((2 * movingKernelRootBudget n : ℕ) : ℝ) * ‖c‖ * smoothPolynomialBudget W * Real.exp (-J) := by
  dsimp only
  let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
  let W := pairedPolynomialFactors
    (movingSmoothPolynomialFactors value (T false) (movingCoordinateLeft coord fixed)
      (movingCoordinateRight coord fixed) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip)
    (movingSmoothPolynomialFactors value (T true) (movingCoordinateLeft coord fixed)
      (movingCoordinateRight coord fixed) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip)
  let gate := fun x => movingRealGateWeight value (T false) (nodes false) X lo hi (movingRealPair coord fixed x) *
    conj (movingRealGateWeight value (T true) (nodes true) X lo hi (movingRealPair coord fixed x))
  let w := fun x => c * gate x
  obtain ⟨S, hS, hroots, hconst⟩ := movingRealKernelPair_slice_root_data value hvalue childBound pivotBound
    T hf ψ X lo hi hlo hhi φ G B D hB hD hφ hlip coord fixed
  have hw (x : ℝ) : ‖w x‖ ≤ ‖c‖ := by
    change ‖c * _‖ ≤ ‖c‖
    rw [norm_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show ‖gate x‖ ≤ 1 from by
        dsimp only [gate]
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_mul
          (movingRealGateWeight_norm value (T false) (nodes false) X lo hi _)
          (movingRealGateWeight_norm value (T true) (nodes true) X lo hi _)
          (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)) (norm_nonneg c)
  have hc (x y : ℝ) (hcode : rootCellCode S x = rootCellCode S y) : w x = w y :=
    congrArg (c * ·) (hconst x y hcode)
  have he (z : ℝ) : w z * smoothPolynomialWeight W z =
      c * movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G
        (movingRealPair coord fixed z false) (movingRealPair coord fixed z true) := by
    rw [movingRealKernelPair_slice_polynomial value T nodes ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout]
    dsimp only [w, W, gate]
    ring
  have h := root_integral_integer_bound q a hq u v J huv W S hroots w ‖c‖ (norm_nonneg _) hw hc
  simp only [he] at h
  apply h.trans
  have hK : ((S.card + 1 : ℕ) : ℝ) ≤ 2 * movingKernelRootBudget n := by
    exact_mod_cast hS
  gcongr
  exact smoothPolynomialBudget_nonneg W

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingIntegerPairRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical SchwartzMap

theorem moving_pair_integer_error_rate (n : ℕ) (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ J A : ℝ,
      Real.exp ((49 / 1000 : ℝ) * L) ≤ J →
      A ≤ Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      4 * (movingKernelRootBudget n : ℝ) * A * Real.exp (-J) ≤
        Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) := by
  filter_upwards [weighted_giant_atom_rate C d,
    constant_mul_double_exp_le (4 * (movingKernelRootBudget n : ℝ)) 1
      (13 / 1000) (125 / 10000) (by positivity) (by norm_num) (by norm_num) (by norm_num)]
    with L hA hK
  intro J A hJ hbudget
  calc
    _ = 4 * (movingKernelRootBudget n : ℝ) * (A * Real.exp (-J)) := by ring
    _ ≤ 4 * (movingKernelRootBudget n : ℝ) * Real.exp (-Real.exp ((13 / 1000 : ℝ) * L)) :=
      mul_le_mul_of_nonneg_left (hA J A hJ hbudget) (by positivity)
    _ ≤ _ := by simpa only [one_mul, neg_mul] using hK

theorem moving_kernelPair_integer_rate {σ : Type*} (n : ℕ) (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
      (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
      (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
      (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
      (_hout : ∀ x, 1 ≤ |x| → φ x = 0) (coord : Bool) (fixed : ℝ)
      (q a : ℕ), 0 < q → ∀ u v J : ℝ, u ≤ v →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ J → ∀ c : ℂ,
      let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
      let W := pairedPolynomialFactors
        (movingSmoothPolynomialFactors value (T false) (movingCoordinateLeft coord fixed)
          (movingCoordinateRight coord fixed) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip)
        (movingSmoothPolynomialFactors value (T true) (movingCoordinateLeft coord fixed)
          (movingCoordinateRight coord fixed) ψ X lo hi hlo hhi φ G B D hB hD hφ hlip)
      2 * ‖c‖ * smoothPolynomialBudget W ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      ‖complexIntegerInterval q a u v J (fun y => c * movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G
          (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) -
        ∫ y in Set.Ioc u v, (c * movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G
          (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) *
          (integerLogDensity q J y : ℂ)‖ ≤
        Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) := by
  filter_upwards [moving_pair_integer_error_rate n C d] with L hL
  intro value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout
    coord fixed q a hq u v J huv hJ c
  dsimp only
  intro hbudget
  apply (moving_kernelPair_integer_bound value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi
    φ G B D hB hD hφ hlip hout coord fixed q a hq u v J huv c).trans
  convert hL J _ hJ hbudget using 1
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSamplePeriod.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingNaturalProduct_le_pow {σ : Type*} (value : σ → ℕ) (P : ℕ)
    (hvalue : ∀ i, value i ≤ P) (slots : List σ) :
    MovingSlotReversal.naturalProduct value slots ≤ P ^ slots.length := by
  induction slots with
  | nil => simp [MovingSlotReversal.naturalProduct]
  | cons i slots ih =>
    simpa only [MovingSlotReversal.naturalProduct, List.map_cons, List.prod_cons,
      List.length_cons, pow_succ, mul_comm] using Nat.mul_le_mul (hvalue i) ih

theorem MovingSlotData.CompensationBound.mono {σ : Type*} {n B C : ℕ}
    {T : MovingSlotData σ n} (value : σ → ℕ) (h : T.CompensationBound value B)
    (hBC : B ≤ C) : T.CompensationBound value C := by
  induction T with
  | leaf => trivial
  | node s CL CR u left right ihL ihR =>
    exact ⟨h.1.trans hBC, ihL h.2.1, ihR h.2.2⟩


theorem buildMovingSlotData_compensation_bound {σ : Type*} (value : σ → ℕ)
    (P : ℕ) (hP : 1 ≤ P) (hvalue : ∀ i, value i ≤ P)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n) :
    (buildMovingSlotData n t small bulk samples).CompensationBound value (P ^ (4 * 2 ^ n)) := by
  induction samples with
  | leaf => trivial
  | @node n samples left right ihL ihR =>
    have he : 4 * 2 ^ n ≤ 4 * 2 ^ (n + 1) := by rw [pow_succ]; omega
    have hp := Nat.pow_le_pow_right hP he
    refine ⟨?_, (ihL _ _ _).mono value hp, (ihR _ _ _).mono value hp⟩
    apply (movingNaturalProduct_le_pow value P hvalue _).trans
    apply Nat.pow_le_pow_right hP
    have hl := moving_flatten_length_le n (movingCompensationSlots n samples) 4
      (moving_compensation_length n samples)
    exact hl.trans (by rw [pow_succ]; omega)


theorem movingSample_topPeriod_bound {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (P V : ℕ) (hP : 1 ≤ P) (hV : 1 ≤ V)
    (hvalueP : ∀ i, value i ≤ P) (childBound pivotBound : ℕ → ℕ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n)
    (hf : (buildMovingSlotData n t small bulk samples).Frequencies (· ≠ 0))
    (hfreq : (buildMovingSlotData n t small bulk samples).Frequencies (fun s => s.natAbs ≤ V)) :
    movingTopPeriod value hvalue childBound pivotBound
      (buildMovingSlotData n t small bulk samples) hf ≤
        (V * P ^ (4 * 2 ^ n)) ^ (4 * (4 ^ n - 1)) := by
  have hp : 1 ≤ P ^ (4 * 2 ^ n) := Nat.one_le_pow _ _ hP
  have hVB : V ≤ V * P ^ (4 * 2 ^ n) := by nlinarith
  have hPB : P ^ (4 * 2 ^ n) ≤ V * P ^ (4 * 2 ^ n) := by nlinarith
  apply movingTopPeriod_bound value hvalue childBound pivotBound _ hf _ (hV.trans hVB)
  · have hmap {r : ℕ} (T : MovingSlotData σ r)
        (h : T.Frequencies (fun s => s.natAbs ≤ V)) :
        T.Frequencies (fun s => s.natAbs ≤ V * P ^ (4 * 2 ^ n)) := by
      induction T with
      | leaf => exact h.trans hVB
      | node s CL CR u left right ihL ihR => exact ⟨h.1.trans hVB, ihL h.2.1, ihR h.2.2⟩
    exact hmap _ hfreq
  · exact (buildMovingSlotData_compensation_bound value P hP hvalueP n t small bulk samples).mono value hPB

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPeriodScale.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter Asymptotics
open scoped Classical

theorem movingSample_topPeriod_exp {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (P V : ℕ) (hP : 1 ≤ P) (hV : 1 ≤ V)
    (hvalueP : ∀ i, value i ≤ P) (childBound pivotBound : ℕ → ℕ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n)
    (hf : (buildMovingSlotData n t small bulk samples).Frequencies (· ≠ 0))
    (hfreq : (buildMovingSlotData n t small bulk samples).Frequencies (fun s => s.natAbs ≤ V))
    (v p : ℝ) (hv : (V : ℝ) ≤ Real.exp v) (hp : (P : ℝ) ≤ Real.exp p) :
    (movingTopPeriod value hvalue childBound pivotBound
      (buildMovingSlotData n t small bulk samples) hf : ℝ) ≤
        Real.exp ((4 * (4 ^ n - 1) : ℕ) * (v + (4 * 2 ^ n : ℕ) * p)) := by
  have h := movingSample_topPeriod_bound value hvalue P V hP hV hvalueP
    childBound pivotBound n t small bulk samples hf hfreq
  calc
    _ ≤ ((V : ℝ) * (P : ℝ) ^ (4 * 2 ^ n)) ^ (4 * (4 ^ n - 1)) := by exact_mod_cast h
    _ ≤ (Real.exp v * (Real.exp p) ^ (4 * 2 ^ n)) ^ (4 * (4 ^ n - 1)) := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]


theorem movingSample_period_exponent_budget (n : ℕ) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      ((4 * (4 ^ n - 1) : ℕ) : ℝ) *
          (C * L + (4 * 2 ^ n : ℕ) * (C * Real.exp ((1 / 100 : ℝ) * L))) ≤
        Real.exp ((12 / 1000 : ℝ) * L) := by
  let E : ℝ := (4 * (4 ^ n - 1) : ℕ)
  let F : ℝ := (4 * 2 ^ n : ℕ)
  have hlin : (fun L : ℝ => (E * C) * L) =o[atTop]
      (fun L => Real.exp ((12 / 1000 : ℝ) * L)) := by
    simpa only [pow_one] using
      (isLittleO_pow_exp_pos_mul_atTop 1 (by norm_num : (0 : ℝ) < 12 / 1000)).const_mul_left (E * C)
  have hexp : (fun L : ℝ => (E * F * C) * Real.exp ((1 / 100 : ℝ) * L)) =o[atTop]
      (fun L => Real.exp ((12 / 1000 : ℝ) * L)) := by
    simpa only [Real.rpow_zero, mul_one] using
      (isLittleO_exp_mul_rpow_of_lt 0 (by norm_num : (1 / 100 : ℝ) < 12 / 1000)).const_mul_left (E * F * C)
  filter_upwards [(hlin.add hexp).bound (by norm_num : (0 : ℝ) < 1)] with L hL
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul] at hL
  have h := (le_abs_self _).trans hL
  change E * (C * L + F * (C * Real.exp ((1 / 100 : ℝ) * L))) ≤ _
  nlinarith only [h]


theorem movingSample_topPeriod_progression_range {σ : Type*} (n : ℕ) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
      (P V : ℕ), 1 ≤ P → 1 ≤ V → (∀ i, value i ≤ P) →
      (V : ℝ) ≤ Real.exp (C * L) → (P : ℝ) ≤ Real.exp (C * Real.exp ((1 / 100 : ℝ) * L)) →
      ∀ (childBound pivotBound : ℕ → ℕ) (t : FrequencyTree ℤ n)
        (small bulk : TreeLeafTuple (List σ) n) (samples : MovingSampleSlots σ n)
        (hf : (buildMovingSlotData n t small bulk samples).Frequencies (· ≠ 0)),
        (buildMovingSlotData n t small bulk samples).Frequencies (fun s => s.natAbs ≤ V) →
        movingTopPeriod value hvalue childBound pivotBound
          (buildMovingSlotData n t small bulk samples) hf ≤
          ⌊Real.exp (Real.exp ((12 / 1000 : ℝ) * L))⌋₊ := by
  filter_upwards [movingSample_period_exponent_budget n C] with L hL
  intro value hvalue P V hP hV hvalueP hfreqV hprimeP childBound pivotBound t small bulk samples hf hfreq
  apply Nat.le_floor
  exact (movingSample_topPeriod_exp value hvalue P V hP hV hvalueP childBound pivotBound
    n t small bulk samples hf hfreq _ _ hfreqV hprimeP).trans (Real.exp_le_exp.mpr hL)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSpectatorModulus.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingSpectatorModulus {σ I : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (q : I → ℕ) (S : Finset I) : ℕ :=
  movingTopPeriod value hvalue childBound pivotBound T hf *
    (movingSpectatorDenominator value T).natAbs * ∏ i ∈ S, q i

theorem movingSpectatorModulus_pos {σ I : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (q : I → ℕ) (S : Finset I)
    (hq : ∀ i ∈ S, 0 < q i) :
    0 < movingSpectatorModulus value hvalue childBound pivotBound T hf q S := by
  exact Nat.mul_pos (Nat.mul_pos (movingTopPeriod_pos value hvalue childBound pivotBound T hf)
    (Int.natAbs_pos.mpr (movingSpectatorDenominator_ne_zero value hvalue T hf)))
    (Finset.prod_pos hq)

theorem movingTopPeriod_dvd_spectatorModulus {σ I : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (q : I → ℕ) (S : Finset I) :
    movingTopPeriod value hvalue childBound pivotBound T hf ∣
      movingSpectatorModulus value hvalue childBound pivotBound T hf q S := by
  exact ⟨(movingSpectatorDenominator value T).natAbs * ∏ i ∈ S, q i, by
    simp only [movingSpectatorModulus, mul_assoc]⟩

theorem spectator_dvd_movingSpectatorModulus {σ I : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (q : I → ℕ) (S : Finset I)
    (i : I) (hi : i ∈ S) :
    (q i : ℤ) * movingSpectatorDenominator value T ∣
      (movingSpectatorModulus value hvalue childBound pivotBound T hf q S : ℤ) := by
  obtain ⟨z, hz⟩ := Int.dvd_natAbs.mpr (dvd_refl (movingSpectatorDenominator value T))
  obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem q hi
  refine ⟨(movingTopPeriod value hvalue childBound pivotBound T hf : ℤ) * z * w, ?_⟩
  simp only [movingSpectatorModulus, Nat.cast_mul, hz, hw]
  ring

theorem movingSpectatorModulus_bound {σ I : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (q : I → ℕ) (S : Finset I)
    (B : ℕ) (hB : 1 ≤ B) (hfreq : T.Frequencies (fun s => s.natAbs ≤ B))
    (hcomp : T.CompensationBound value B) :
    movingSpectatorModulus value hvalue childBound pivotBound T hf q S ≤
      B ^ (4 * (4 ^ n - 1) + 2 * (2 ^ n - 1)) * ∏ i ∈ S, q i := by
  unfold movingSpectatorModulus
  apply Nat.mul_le_mul_right
  calc
    _ ≤ B ^ (4 * (4 ^ n - 1)) * B ^ (2 * (2 ^ n - 1)) :=
      Nat.mul_le_mul (movingTopPeriod_bound value hvalue childBound pivotBound T hf B hB hfreq hcomp)
        (movingSpectatorDenominator_bound value T B hfreq hcomp)
    _ = _ := (pow_add _ _ _).symm


theorem small_spectator_product_bound (S : Finset ℕ) (R : ℕ)
    (hS : ∀ q ∈ S, 0 < q ∧ q ≤ R) : ∏ q ∈ S, q ≤ R ^ R := by
  have hsub : S ⊆ Finset.Icc 1 R := by
    intro q hq
    exact Finset.mem_Icc.mpr ⟨(hS q hq).1, (hS q hq).2⟩
  have hcard : S.card ≤ R := (Finset.card_le_card hsub).trans (by simp)
  calc
    _ ≤ ∏ _q ∈ S, R := Finset.prod_le_prod (fun q hq => (hS q hq).2)
    _ = R ^ S.card := by simp
    _ ≤ R ^ R := by
      by_cases hR : R = 0
      · subst R
        have : S = ∅ := Finset.card_eq_zero.mp (by omega)
        subst S
        simp
      · exact Nat.pow_le_pow_right (by omega) hcard

theorem small_spectator_product_exp (S : Finset ℕ) (R : ℕ)
    (hS : ∀ q ∈ S, 0 < q ∧ q ≤ R) (x : ℝ) (hx : 0 ≤ x)
    (hR : (R : ℝ) ≤ Real.exp x) :
    (∏ q ∈ S, q : ℕ) ≤ Real.exp (x * Real.exp x) := by
  calc
    ((∏ q ∈ S, q : ℕ) : ℝ) ≤ (R : ℝ) ^ R := by
      exact_mod_cast small_spectator_product_bound S R hS
    _ ≤ (Real.exp x) ^ R := by gcongr
    _ = Real.exp ((R : ℝ) * x) := (Real.exp_nat_mul x R).symm
    _ ≤ Real.exp (x * Real.exp x) := by
      apply Real.exp_le_exp.mpr
      nlinarith

theorem movingSpectatorModulus_exp {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (S : Finset ℕ)
    (B : ℕ) (hB : 1 ≤ B) (hfreq : T.Frequencies (fun s => s.natAbs ≤ B))
    (hcomp : T.CompensationBound value B) (b r : ℝ)
    (hb : (B : ℝ) ≤ Real.exp b) (hr : ((∏ q ∈ S, q : ℕ) : ℝ) ≤ Real.exp r) :
    (movingSpectatorModulus value hvalue childBound pivotBound T hf id S : ℝ) ≤
      Real.exp (((4 * (4 ^ n - 1) + 2 * (2 ^ n - 1) : ℕ) : ℝ) * b + r) := by
  calc
    _ ≤ (B : ℝ) ^ (4 * (4 ^ n - 1) + 2 * (2 ^ n - 1)) * (∏ q ∈ S, q : ℕ) := by
      exact_mod_cast movingSpectatorModulus_bound value hvalue childBound pivotBound T hf id S B hB hfreq hcomp
    _ ≤ (Real.exp b) ^ (4 * (4 ^ n - 1) + 2 * (2 ^ n - 1)) * Real.exp r := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RealSlotEvaluation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap ComplexConjugate

noncomputable def realSlotProduct {σ : Type*} (value : σ → ℝ) (slots : List σ) : ℝ :=
  (slots.map value).prod

noncomputable def MovingSlotReversal.realValuePivot {σ : Type*}
    (s : MovingSlotReversal σ) (value : σ → ℝ) (L R : ℝ) : ℝ :=
  ((s.leftFrequency : ℝ) * realSlotProduct value s.rightSlots * R -
    (s.rightFrequency : ℝ) * realSlotProduct value s.leftSlots * L) /
    ((s.rootFrequency : ℝ) * realSlotProduct value s.compensationSlots)

noncomputable def MovingSlotData.realValueLeafModuli {σ : Type*} (value : σ → ℝ) :
    {n : ℕ} → MovingSlotData σ n → ℝ → ℝ → TreeLeafIndex n → ℝ
  | _, .leaf _ regular, L, R, _ => L * R * realSlotProduct value regular
  | _, .node s CL CR u left right, L, R, j =>
      let p := (MovingSlotData.step s CL CR u left right false).realValuePivot value L R
      match j with
      | .inl j => left.realValueLeafModuli value p L j
      | .inr j => right.realValueLeafModuli value p R j

noncomputable def realValueNodeCutoff {σ : Type*} (value : σ → ℝ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) : {n : ℕ} → MovingSlotData σ n → ℝ → ℝ → ℂ
  | _, .leaf _ _, _, _ => 1
  | n + 1, .node s CL CR u left right, L, R =>
      let p := (MovingSlotData.step s CL CR u left right false).realValuePivot value L R
      (positiveLogCutoff φ (G (n + 1)) p : ℂ) *
        realValueNodeCutoff value φ G left p L * realValueNodeCutoff value φ G right p R

noncomputable def realValueFourierWeight {σ : Type*} (value : σ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (L R : ℝ) : ℂ :=
  ∏ j : TreeLeafIndex n,
    let v := (fourierPolynomialFactor Polynomial.X ψ (T.leafFrequencies j) lo hi hlo hhi).value
      (T.realValueLeafModuli value L R j / X)
    if treeLeafTupleEquiv Bool n (transferConjugations n false) j then conj v else v

noncomputable def realValueSmoothWeight {σ : Type*} (value : σ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ) (L R : ℝ) : ℂ :=
  realValueFourierWeight value T ψ X lo hi hlo hhi L R * realValueNodeCutoff value φ G T L R

theorem realSlotProduct_nat {σ : Type*} (value : σ → ℕ) (slots : List σ) :
    realSlotProduct (fun j => (value j : ℝ)) slots =
      (MovingSlotReversal.naturalProduct value slots : ℝ) := by
  induction slots with
  | nil => simp [realSlotProduct, MovingSlotReversal.naturalProduct]
  | cons j slots ih => simpa only [realSlotProduct, MovingSlotReversal.naturalProduct,
      List.map_cons, List.prod_cons, Nat.cast_mul] using congrArg ((value j : ℝ) * ·) ih

theorem MovingSlotReversal.realValuePivot_nat {σ : Type*}
    (s : MovingSlotReversal σ) (value : σ → ℕ) (L R : ℝ) :
    s.realValuePivot (fun j => (value j : ℝ)) L R = s.realPivot value L R := by
  simp only [realValuePivot, realPivot, realSlotProduct_nat]

theorem MovingSlotData.realValueLeafModuli_nat {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : ℝ) (j : TreeLeafIndex n) :
    T.realValueLeafModuli (fun i => (value i : ℝ)) L R j = T.realLeafModuli value L R j := by
  induction T generalizing L R with
  | leaf => simp only [realValueLeafModuli, realLeafModuli, realSlotProduct_nat]
  | node s CL CR u left right ihL ihR =>
    cases j with
    | inl j => simp only [realValueLeafModuli, realLeafModuli, MovingSlotReversal.realValuePivot_nat, ihL]
    | inr j => simp only [realValueLeafModuli, realLeafModuli, MovingSlotReversal.realValuePivot_nat, ihR]

theorem realValueNodeCutoff_nat {σ : Type*} (value : σ → ℕ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : ℝ) :
    realValueNodeCutoff (fun i => (value i : ℝ)) φ G T L R = movingRealNodeCutoff value φ G T L R := by
  induction T generalizing L R with
  | leaf => rfl
  | node s CL CR u left right ihL ihR =>
    simp only [realValueNodeCutoff, movingRealNodeCutoff, MovingSlotReversal.realValuePivot_nat, ihL, ihR]


theorem realValueSmoothWeight_nat {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ) (L R : ℝ) :
    realValueSmoothWeight (fun i => (value i : ℝ)) T ψ X lo hi hlo hhi φ G L R =
      movingRealSmoothWeight value T ψ X lo hi hlo hhi φ G L R := by
  simp only [realValueSmoothWeight, movingRealSmoothWeight, realValueFourierWeight,
    movingRealFourierWeight, realValueNodeCutoff_nat, MovingSlotData.realValueLeafModuli_nat]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkSlotPolynomials.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def MovingSlotData.CompensationAbsent {σ : Type*} (i : σ) :
    {n : ℕ} → MovingSlotData σ n → Prop
  | _, .leaf _ _ => True
  | _, .node _ _ _ u left right =>
      i ∉ u ∧ left.CompensationAbsent i ∧ right.CompensationAbsent i

theorem MovingSlotData.compensationAbsent_of_levels {σ : Type*}
    (tier : σ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hT : T.Levels tier) (i : σ) (hi : n ≤ tier i) : T.CompensationAbsent i := by
  induction T with
  | leaf => trivial
  | @node n s CL CR u left right ihL ihR =>
    refine ⟨?_, ihL hT.2.2.2.1 (by omega), ihR hT.2.2.2.2 (by omega)⟩
    intro hu
    have := hT.2.2.1 i hu
    omega

noncomputable def bulkSlotProduct {σ : Type*} (value : σ → ℝ)
    (i : σ) (slots : List σ) : Polynomial ℝ :=
  (slots.map (fun j => if j = i then Polynomial.X else Polynomial.C (value j))).prod

theorem bulkSlotProduct_eval {σ : Type*} (value : σ → ℝ)
    (i : σ) (slots : List σ) (p : ℝ) :
    (bulkSlotProduct value i slots).eval p =
      realSlotProduct (Function.update value i p) slots := by
  induction slots with
  | nil => simp [bulkSlotProduct, realSlotProduct]
  | cons j slots ih =>
    by_cases hji : j = i
    · subst j
      simp only [bulkSlotProduct, List.map_cons, List.prod_cons, Polynomial.eval_mul,
        ite_true, Polynomial.eval_X, realSlotProduct,
        Function.update_self] at *
      exact congrArg (p * ·) ih
    · simp only [bulkSlotProduct, List.map_cons, List.prod_cons, Polynomial.eval_mul,
        ite_eq_right hji, Polynomial.eval_C, realSlotProduct,
        Function.update_of_ne hji] at *
      exact congrArg (value j * ·) ih

theorem bulkSlotProduct_degree {σ : Type*} (value : σ → ℝ)
    (i : σ) (slots : List σ) : (bulkSlotProduct value i slots).natDegree ≤ slots.length := by
  induction slots with
  | nil => simp [bulkSlotProduct]
  | cons j slots ih =>
    change ((if j = i then Polynomial.X else Polynomial.C (value j)) *
      bulkSlotProduct value i slots).natDegree ≤ slots.length + 1
    have hj : (if j = i then Polynomial.X else Polynomial.C (value j)).natDegree ≤ 1 := by
      split_ifs <;> simp
    exact Polynomial.natDegree_mul_le.trans (by omega)

theorem realSlotProduct_update_of_absent {σ : Type*} (value : σ → ℝ)
    (i : σ) (slots : List σ) (hi : i ∉ slots) (p : ℝ) :
    realSlotProduct (Function.update value i p) slots =
      realSlotProduct value slots := by
  unfold realSlotProduct
  congr 1
  apply List.map_congr_left
  intro j hj
  apply Function.update_of_ne
  intro h
  subst j
  exact hi hj

noncomputable def MovingSlotReversal.bulkPivotPolynomial {σ : Type*}
    (s : MovingSlotReversal σ) (value : σ → ℝ) (i : σ)
    (L R : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C (((s.rootFrequency : ℝ) *
    realSlotProduct value s.compensationSlots)⁻¹) *
    (Polynomial.C (s.leftFrequency : ℝ) * bulkSlotProduct value i s.rightSlots * R -
      Polynomial.C (s.rightFrequency : ℝ) * bulkSlotProduct value i s.leftSlots * L)

theorem MovingSlotReversal.bulkPivotPolynomial_eval {σ : Type*}
    (s : MovingSlotReversal σ) (value : σ → ℝ) (i : σ)
    (hi : i ∉ s.compensationSlots) (L R : Polynomial ℝ) (p : ℝ) :
    (s.bulkPivotPolynomial value i L R).eval p =
      s.realValuePivot (Function.update value i p) (L.eval p) (R.eval p) := by
  simp only [bulkPivotPolynomial, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    bulkSlotProduct_eval, realValuePivot, realSlotProduct_update_of_absent value i _ hi, div_eq_mul_inv]
  ring

theorem MovingSlotReversal.bulkPivotPolynomial_degree {σ : Type*}
    (s : MovingSlotReversal σ) (value : σ → ℝ) (i : σ)
    (L R : Polynomial ℝ) (d e : ℕ) (hs : s.lengthLE d)
    (hL : L.natDegree ≤ e) (hR : R.natDegree ≤ e) :
    (s.bulkPivotPolynomial value i L R).natDegree ≤ d + e := by
  apply Polynomial.natDegree_mul_le.trans
  simp only [Polynomial.natDegree_C, zero_add]
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add
      (Polynomial.natDegree_mul_le.trans (by
        simpa only [Polynomial.natDegree_C, zero_add] using
          (bulkSlotProduct_degree value i s.rightSlots).trans hs.1)) hR)
  · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add
      (Polynomial.natDegree_mul_le.trans (by
        simpa only [Polynomial.natDegree_C, zero_add] using
          (bulkSlotProduct_degree value i s.leftSlots).trans hs.2.1)) hL)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SmoothPrimeAllRoots.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators
open MeasureTheory


theorem PublishedProgressionInput.smooth_prime_all_roots (P : PublishedProgressionInput)
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1)
    {k : ℕ} (F : Fin k → ClippedPolynomialFactor) (S : Finset ℝ)
    (hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S) :
    ‖complexPrimeInterval q a u v (fun y => smoothPolynomialWeight F (Real.exp y)) -
      ∫ y in Set.Ioc u v, smoothPolynomialWeight F (Real.exp y) *
        (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
      (S.card + 1 : ℕ) * smoothPolynomialBudget F *
        (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) +
          Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ))) + 2 * Real.exp (-u)) := by
  obtain ⟨s, N, hs, hs0, hsN, hN, hfree⟩ := finite_log_root_mesh S u v huv
  have h := P.common_root_prime_integral S s hs N hfree hQ hq hqQ ha
    (by simpa only [hs0] using hu) (by simpa only [hs0, hsN] using hshort)
    F hroots (fun _ => 1) 1 (by norm_num) (by intro; simp) (by intros; rfl)
  simp only [one_mul, norm_one, hs0, hsN] at h
  have hlog : 0 ≤ Real.log (4 * (Q : ℝ)) := by
    apply Real.log_nonneg
    have hQr : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith
  have hB : 0 ≤ smoothPolynomialBudget F := smoothPolynomialBudget_nonneg F
  let E := 18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) +
    Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ))) + 2 * Real.exp (-u)
  have hC := P.errorConstant_nonneg
  have hE : 0 ≤ E := by
    dsimp only [E]
    positivity
  apply h.trans
  calc
    _ ≤ ∑ _j ∈ Finset.range N, smoothPolynomialBudget F * E := by
      apply Finset.sum_le_sum
      intro j _
      have hj : u ≤ s j := by rw [← hs0]; exact hs (Nat.zero_le _)
      have ht : Real.exp (-P.decay * Real.sqrt (s j)) ≤ Real.exp (-P.decay * Real.sqrt u) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hj) (by linarith [P.decay_pos]))
      have hp : Real.exp (-P.kappa * s j / Real.log (4 * (Q : ℝ))) ≤
          Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ))) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonpos_left hj (by linarith [P.kappa_pos])) hlog)
      have ha' : Real.exp (-(s j)) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (neg_le_neg hj)
      have he := add_le_add
        (mul_le_mul_of_nonneg_left ht (show 0 ≤ 18 * P.errorConstant from mul_nonneg (by norm_num) hC)) hp
      have he' := mul_le_mul_of_nonneg_left he hB
      have he'' := mul_le_mul_of_nonneg_left ha' (show 0 ≤ 2 * smoothPolynomialBudget F from mul_nonneg (by norm_num) hB)
      dsimp only [E]
      nlinarith
    _ = (N : ℝ) * smoothPolynomialBudget F * E := by simp; ring
    _ ≤ (S.card + 1 : ℕ) * smoothPolynomialBudget F * E := by
      apply mul_le_mul_of_nonneg_right _ hE
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hB

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SmoothGatedPrimeRoots.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators
open MeasureTheory


theorem PublishedProgressionInput.gated_smooth_prime_all_roots (P : PublishedProgressionInput)
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1)
    {k : ℕ} (F : Fin k → ClippedPolynomialFactor) (S : Finset ℝ)
    (hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S)
    (w : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ x, ‖w x‖ ≤ C)
    (hconst : ∀ x y, rootCellCode S x = rootCellCode S y → w x = w y) :
    ‖complexPrimeInterval q a u v (fun y => w (Real.exp y) * smoothPolynomialWeight F (Real.exp y)) -
      ∫ y in Set.Ioc u v, w (Real.exp y) * smoothPolynomialWeight F (Real.exp y) *
        (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
      (S.card + 1 : ℕ) * (C * smoothPolynomialBudget F) *
        (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) +
          Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ))) + 2 * Real.exp (-u)) := by
  obtain ⟨s, N, hs, hs0, hsN, hN, hfree⟩ := finite_log_root_mesh S u v huv
  have h := P.common_root_prime_integral S s hs N hfree hQ hq hqQ ha
    (by simpa only [hs0] using hu) (by simpa only [hs0, hsN] using hshort)
    F hroots w C hC hw hconst
  simp only [hs0, hsN] at h
  have hlog : 0 ≤ Real.log (4 * (Q : ℝ)) := by
    apply Real.log_nonneg
    have hQr : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith
  have hB := smoothPolynomialBudget_nonneg F
  let E := 18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) +
    Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ))) + 2 * Real.exp (-u)
  have hPC := P.errorConstant_nonneg
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  apply h.trans
  calc
    _ ≤ ∑ _j ∈ Finset.range N, (C * smoothPolynomialBudget F) * E := by
      apply Finset.sum_le_sum
      intro j _
      have hj : u ≤ s j := by rw [← hs0]; exact hs (Nat.zero_le _)
      have ht : Real.exp (-P.decay * Real.sqrt (s j)) ≤ Real.exp (-P.decay * Real.sqrt u) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hj) (by linarith [P.decay_pos]))
      have hp : Real.exp (-P.kappa * s j / Real.log (4 * (Q : ℝ))) ≤
          Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ))) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonpos_left hj (by linarith [P.kappa_pos])) hlog)
      have ha' : Real.exp (-(s j)) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (neg_le_neg hj)
      have he := add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left ht (show 0 ≤ 18 * P.errorConstant from mul_nonneg (by norm_num) hPC)) hp)
        (mul_le_mul_of_nonneg_left ha' (by norm_num : (0 : ℝ) ≤ 2))
      have hA : 0 ≤ 18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt (s j)) +
          Real.exp (-P.kappa * s j / Real.log (4 * (Q : ℝ))) := by positivity
      calc
        _ ≤ C * smoothPolynomialBudget F *
              (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt (s j)) +
                Real.exp (-P.kappa * s j / Real.log (4 * (Q : ℝ)))) +
              2 * C * smoothPolynomialBudget F * Real.exp (-(s j)) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw _) hB) hA) le_rfl
        _ = (C * smoothPolynomialBudget F) *
              ((18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt (s j)) +
                Real.exp (-P.kappa * s j / Real.log (4 * (Q : ℝ)))) + 2 * Real.exp (-(s j))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (mul_nonneg hC hB)
    _ = (N : ℝ) * (C * smoothPolynomialBudget F) * E := by simp; ring
    _ ≤ (S.card + 1 : ℕ) * (C * smoothPolynomialBudget F) * E := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (mul_nonneg hC hB)) hE

end Ostmann

end OAI

end
