import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootCellPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareLiftExclusions
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPairwiseSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPeriodBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSignedSpectator
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGatedPrimeRoots
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampleEqualityPatterns
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PairedFrequencyProjection
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkSymmetrization

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSquareLines.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

@[simp] theorem naturalReduction_square {σ : Type*} (p : ℕ) (value : σ → ℕ)
    (f : MvPolynomial σ ℤ) :
    squareReduction p (MovingSlotReversal.naturalReduction (p ^ 2) value f) =
      MovingSlotReversal.naturalReduction p value f := by
  have he : (squareReduction p).comp (MovingSlotReversal.naturalReduction (p ^ 2) value) =
      MovingSlotReversal.naturalReduction p value := by
    ext i <;> simp [MovingSlotReversal.naturalReduction]
  exact DFunLike.congr_fun he f

theorem movingSlotLine_square_denominator_unit {σ : Type*} {p : ℕ} [Fact p.Prime]
    (value : σ → ℕ) (path : List (MovingSlotReversal σ)) (current : MovingSlotReversal σ)
    (hu : ∀ s ∈ path, MovingSlotReversal.naturalReduction p value s.polynomial.u ≠ 0) :
    IsUnit (MovingSlotReversal.naturalReduction (p ^ 2) value
      (movingSlotLine path current).denominator) := by
  apply (isUnit_square_iff _).mpr
  rw [naturalReduction_square]
  apply movingPolynomialAncestors_denominator
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact hu t ht


theorem movingSlotLine_square_zero_iff {σ : Type*} {p : ℕ} [Fact p.Prime]
    (value : σ → ℕ) (path : List (MovingSlotReversal σ))
    (current : MovingSlotReversal σ) (XL XR : ℕ)
    (hvalid : MovingSlotPathIntegral value path (XL, XR))
    (hu : ∀ s ∈ path, MovingSlotReversal.naturalReduction p value s.polynomial.u ≠ 0) :
    let φ := MovingSlotReversal.naturalReduction (p ^ 2) value
    let pair := movingSlotNaturalPath value path (XL, XR)
    φ (movingSlotLine path current).a * (XL : ZMod (p ^ 2)) +
        φ (movingSlotLine path current).b * (XR : ZMod (p ^ 2)) = 0 ↔
      (p : ℤ) ^ 2 ∣
        current.leftFrequency *
            ((pair.2 * MovingSlotReversal.naturalProduct value current.rightSlots : ℕ) : ℤ) -
          current.rightFrequency *
            ((pair.1 * MovingSlotReversal.naturalProduct value current.leftSlots : ℕ) : ℤ) := by
  let N : ℤ := current.leftFrequency *
    (((movingSlotNaturalPath value path (XL, XR)).2 *
      MovingSlotReversal.naturalProduct value current.rightSlots : ℕ) : ℤ) -
    current.rightFrequency *
    (((movingSlotNaturalPath value path (XL, XR)).1 *
      MovingSlotReversal.naturalProduct value current.leftSlots : ℕ) : ℤ)
  have he : MovingSlotReversal.naturalReduction (p ^ 2) value (movingSlotLine path current).a *
        (XL : ZMod (p ^ 2)) +
      MovingSlotReversal.naturalReduction (p ^ 2) value (movingSlotLine path current).b * (XR : ZMod (p ^ 2)) =
      MovingSlotReversal.naturalReduction (p ^ 2) value
        (movingSlotLine path current).denominator * (N : ZMod (p ^ 2)) := by
    simpa only [MovingSlotReversal.naturalReduction, N, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast] using
      movingSlotLine_cleared_numerator (R := ZMod (p ^ 2)) value path current XL XR hvalid
  change _ = 0 ↔ (p : ℤ) ^ 2 ∣ N
  rw [he, (movingSlotLine_square_denominator_unit value path current hu).mul_right_eq_zero]
  convert ZMod.intCast_zmod_eq_zero_iff_dvd N (p ^ 2) using 1
  norm_cast


theorem movingSlotLines_square_loss {σ I : Type*} [Fintype I] {p : ℕ} [Fact p.Prime]
    (value : σ → ℕ) (path : I → List (MovingSlotReversal σ))
    (current : I → MovingSlotReversal σ)
    (hunit : ∀ i s, s ∈ path i →
      MovingSlotReversal.naturalReduction p value s.polynomial.v ≠ 0 ∧
      MovingSlotReversal.naturalReduction p value s.polynomial.w ≠ 0 ∧
      MovingSlotReversal.naturalReduction p value s.polynomial.u ≠ 0)
    (hc : ∀ i, MovingSlotReversal.naturalReduction p value (current i).polynomial.v ≠ 0 ∧
      MovingSlotReversal.naturalReduction p value (current i).polynomial.w ≠ 0)
    (x₀ y₀ : ZMod p) (hy : y₀ ≠ 0)
    (hbase : ∀ i, MovingSlotReversal.naturalReduction p value (movingSlotLine (path i) (current i)).a * x₀ +
      MovingSlotReversal.naturalReduction p value (movingSlotLine (path i) (current i)).b * y₀ = 0)
    (F : SquareLiftPairs p x₀ y₀ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ v, ‖F v‖ ≤ B) :
    let φ := MovingSlotReversal.naturalReduction (p ^ 2) value
    ‖∑ v ∈ Finset.univ.filter (fun v : SquareLiftPairs p x₀ y₀ => ∃ i,
      φ (movingSlotLine (path i) (current i)).a * v.1.1 +
        φ (movingSlotLine (path i) (current i)).b * v.2.1 = 0), F v‖ / (p : ℝ) ^ 2 ≤
      B * (Fintype.card I : ℝ) / p := by
  apply square_lift_nonzero_rows_removed_mass_le _ _ x₀ y₀ hy
  · intro i
    simp only [naturalReduction_square]
    apply movingHistoryLine_nonzero
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      exact hunit i t ht
    · exact (hc i).1
    · exact (hc i).2
  · simpa only [naturalReduction_square] using hbase
  · exact hB
  · exact hF

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSquareSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def MovingSlotData.CompensationPrimeData {σ : Type*} (value : σ → ℕ) :
    {n : ℕ} → MovingSlotData σ n → Prop
  | _, .leaf _ _ => True
  | _, .node s _ _ U left right =>
      (∀ b ∈ U.map value, b.Prime) ∧ (U.map value).Pairwise Nat.Coprime ∧
      (∀ b ∈ U.map value, ¬ b ∣ s.natAbs) ∧
      left.CompensationPrimeData value ∧ right.CompensationPrimeData value


def MovingSlotData.CompensationDistinct {σ : Type*} (value : σ → ℕ) :
    {n : ℕ} → MovingSlotData σ n → Prop
  | _, .leaf _ _ => True
  | _, .node _ _ _ U left right =>
      (U.map value).Pairwise Nat.Coprime ∧
      left.CompensationDistinct value ∧ right.CompensationDistinct value

def MovingSampleSlots.DistinctCompensations {σ : Type*} (value : σ → ℕ) :
    {n : ℕ} → MovingSampleSlots σ n → Prop
  | _, .leaf => True
  | n + 1, .node samples left right =>
      ((flattenMovingSlots n (movingCompensationSlots n samples)).map value).Pairwise Nat.Coprime ∧
      left.DistinctCompensations value ∧ right.DistinctCompensations value

theorem buildMovingSlotData_compensation_distinct {σ : Type*} (value : σ → ℕ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n) (h : samples.DistinctCompensations value) :
    (buildMovingSlotData n t small bulk samples).CompensationDistinct value := by
  induction samples with
  | leaf => trivial
  | node samples left right ihL ihR =>
    exact ⟨h.1, ihL _ _ _ h.2.1, ihR _ _ _ h.2.2⟩


theorem MovingSlotData.compensationPrimeData_of_ranges {σ : Type*} (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime) (V : ℕ) (hlarge : ∀ i, V < value i)
    {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (hV : T.Frequencies (fun s => s.natAbs ≤ V))
    (hdistinct : T.CompensationDistinct value) : T.CompensationPrimeData value := by
  induction T with
  | leaf => trivial
  | node s CL CR U left right ihL ihR =>
    refine ⟨?_, hdistinct.1, ?_, ihL hf.2.1 hV.2.1 hdistinct.2.1,
      ihR hf.2.2 hV.2.2 hdistinct.2.2⟩
    · intro b hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      exact hprime i
    · intro b hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hf.1) (hV.1.trans_lt (hlarge i))


def MovingSlotData.PrimeSquareTests {σ : Type*} (value : σ → ℕ) :
    {n : ℕ} → MovingSlotData σ n → ℕ → ℕ → Prop
  | _, .leaf _ _, _, _ => True
  | _, .node s CL CR U left right, XL, XR =>
      let p := (MovingSlotData.step s CL CR U left right false).naturalPivot value XL XR
      (∀ b ∈ U.map value, ¬ (b : ℤ) ^ 2 ∣
        left.frequency * ((XR * MovingSlotReversal.naturalProduct value CR : ℕ) : ℤ) -
        right.frequency * ((XL * MovingSlotReversal.naturalProduct value CL : ℕ) : ℤ)) ∧
      left.PrimeSquareTests value p XL ∧ right.PrimeSquareTests value p XR

theorem MovingSlotData.newCompensationUnits_iff_squareTests {σ : Type*}
    (value : σ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hprime : T.CompensationPrimeData value) (XL XR : ℕ) (hI : T.Integral value XL XR) :
    T.NewCompensationUnits value XL XR ↔ T.PrimeSquareTests value XL XR := by
  induction T generalizing XL XR with
  | leaf => rfl
  | node s CL CR U left right ihL ihR =>
    have hs := moving_compensation_square_tests (U.map value)
      ((MovingSlotData.step s CL CR U left right false).naturalPivot value XL XR)
      s hprime.1 hprime.2.1 hprime.2.2.1
    have he : (∀ b ∈ U.map value, ¬ (b : ℤ) ^ 2 ∣
        left.frequency * ((XR * MovingSlotReversal.naturalProduct value CR : ℕ) : ℤ) -
        right.frequency * ((XL * MovingSlotReversal.naturalProduct value CL : ℕ) : ℤ)) ↔
      (∀ b ∈ U.map value, ¬ (b : ℤ) ^ 2 ∣ s *
        ((MovingSlotReversal.naturalProduct value U *
          (MovingSlotData.step s CL CR U left right false).naturalPivot value XL XR : ℕ) : ℤ)) := by
      have hrel := hI.1.2
      dsimp only [MovingSlotData.step] at hrel
      rw [hrel]
      rfl
    change (_ ∧ _ ∧ _) ↔ _ ∧ _ ∧ _
    rw [ihL hprime.2.2.2.1 _ _ hI.2.1, ihR hprime.2.2.2.2 _ _ hI.2.2, he]
    exact and_congr (by simpa only [MovingSlotReversal.naturalProduct, hprime.2.1, true_and] using hs)
      Iff.rfl


theorem MovingSlotData.fullPairwise_iff_squareTests {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (hcoh : T.RegularCoherent)
    (hprime : T.CompensationPrimeData value) (XL XR : ℕ)
    (hI : T.Integral value XL XR) (hfreq : T.CrossFrequencyUnits value XL XR) :
    T.FullPairwise value XL XR ↔ T.CurrentPairwise value XL XR ∧ T.PrimeSquareTests value XL XR := by
  rw [T.fullPairwise_iff value hcoh XL XR hI hfreq,
    T.newCompensationUnits_iff_squareTests value hprime XL XR hI]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOccurrenceSquares.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def MovingSlotReversal.integerNumerator {σ : Type*} (value : σ → ℕ)
    (s : MovingSlotReversal σ) (pair : ℕ × ℕ) : ℤ :=
  s.leftFrequency * ((pair.2 * MovingSlotReversal.naturalProduct value s.rightSlots : ℕ) : ℤ) -
    s.rightFrequency * ((pair.1 * MovingSlotReversal.naturalProduct value s.leftSlots : ℕ) : ℤ)


theorem MovingSlotData.squareTests_iff_occurrences {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ) :
    T.PrimeSquareTests value XL XR ↔
      ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots,
        ¬ (value i : ℤ) ^ 2 ∣ o.current.integerNumerator value
          (movingSlotNaturalPath value o.path (XL, XR)) := by
  induction T generalizing XL XR with
  | leaf => simp [PrimeSquareTests, occurrences]
  | @node n s CL CR U left right ihL ihR =>
    let step := MovingSlotData.step s CL CR U left right
    let p := (step false).naturalPivot value XL XR
    have hl := ihL p XL
    have hr := ihR p XR
    constructor
    · rintro ⟨hroot, hleft, hright⟩ o ho i hi
      rcases List.mem_cons.mp ho with ho | ho
      · subst o
        exact hroot (value i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
      · rcases List.mem_append.mp ho with ho | ho
        · obtain ⟨o', hmem, rfl⟩ := List.mem_map.mp ho
          have h := hl.mp hleft o' hmem i hi
          simpa only [MovingSlotOccurrence.extend, movingSlotNaturalPath_append,
            movingSlotNaturalPath, MovingSlotReversal.naturalStep, p, step, MovingSlotReversal.naturalPivot,
            MovingSlotData.step, ite_true] using h
        · obtain ⟨o', hmem, rfl⟩ := List.mem_map.mp ho
          have h := hr.mp hright o' hmem i hi
          simpa only [MovingSlotOccurrence.extend, movingSlotNaturalPath_append,
            movingSlotNaturalPath, MovingSlotReversal.naturalStep, p, step, MovingSlotReversal.naturalPivot,
            MovingSlotData.step, Bool.false_eq_true, ite_false] using h
    · intro h
      refine ⟨?_, hl.mpr ?_, hr.mpr ?_⟩
      · intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        exact h ⟨n + 1, step false, []⟩ (List.mem_cons_self) i hi
      · intro o ho i hi
        have hh := h (o.extend (step true))
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩))) i hi
        simpa only [MovingSlotOccurrence.extend, movingSlotNaturalPath_append,
          movingSlotNaturalPath, MovingSlotReversal.naturalStep, p, step, MovingSlotReversal.naturalPivot,
          MovingSlotData.step, ite_true] using hh
      · intro o ho i hi
        have hh := h (o.extend (step false))
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩))) i hi
        simpa only [MovingSlotOccurrence.extend, movingSlotNaturalPath_append,
          movingSlotNaturalPath, MovingSlotReversal.naturalStep, p, step, MovingSlotReversal.naturalPivot,
          MovingSlotData.step, Bool.false_eq_true, ite_false] using hh


theorem MovingSlotData.occurrence_compensation_level {σ : Type*} (tier : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (hT : T.Levels tier) :
    ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots, tier i < o.level := by
  induction T with
  | leaf => simp [occurrences]
  | @node n s CL CR U left right ihL ihR =>
    intro o ho i hi
    rcases List.mem_cons.mp ho with ho | ho
    · subst o
      have he := hT.2.2.1 i hi
      change tier i < n + 1
      omega
    · rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨o', hmem, rfl⟩ := List.mem_map.mp ho
        exact ihL hT.2.2.2.1 o' hmem i hi
      · obtain ⟨o', hmem, rfl⟩ := List.mem_map.mp ho
        exact ihR hT.2.2.2.2 o' hmem i hi

theorem MovingSlotData.occurrences_length {σ : Type*} {n : ℕ}
    (T : MovingSlotData σ n) : T.occurrences.length = 2 ^ n - 1 := by
  induction T with
  | leaf => simp [occurrences]
  | @node n s CL CR U left right ihL ihR =>
    simp only [occurrences, List.length_cons, List.length_append, List.length_map, ihL, ihR,
      pow_succ]
    have hpos : 0 < 2 ^ n := pow_pos (by decide) n
    omega


theorem MovingSlotData.squareTests_iff_lines {σ : Type*}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    {n : ℕ} (T : MovingSlotData σ n) (hlevels : T.Levels tier)
    (hfreq : ∀ i, T.Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
    (XL XR : ℕ) (hI : T.Integral value XL XR) :
    T.PrimeSquareTests value XL XR ↔
      ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots,
        let φ := MovingSlotReversal.naturalReduction (value i ^ 2) value
        φ (movingSlotLine o.path o.current).a * (XL : ZMod (value i ^ 2)) +
          φ (movingSlotLine o.path o.current).b * (XR : ZMod (value i ^ 2)) ≠ 0 := by
  rw [T.squareTests_iff_occurrences value XL XR]
  apply forall₂_congr
  intro o ho
  apply forall₂_congr
  intro i hi
  let : Fact (value i).Prime := ⟨hprime i⟩
  have hu := T.occurrence_units_of_prime_types tier value hprime hdisjoint hlevels
    o ho i (T.occurrence_compensation_level tier hlevels o ho i hi) (hfreq i)
  have hv := (T.occurrence_integral value XL XR hI o ho).1
  exact (not_congr (movingSlotLine_square_zero_iff value o.path o.current XL XR hv
    (fun s hs => (hu.1 s hs).2.2))).symm


theorem MovingSlotData.fullPairwise_iff_lines {σ : Type*}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    {n : ℕ} (T : MovingSlotData σ n) (hlevels : T.Levels tier)
    (hcoh : T.RegularCoherent) (hc : T.CompensationPrimeData value)
    (hf : ∀ i, T.Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
    (XL XR : ℕ) (hI : T.Integral value XL XR)
    (hcross : T.CrossFrequencyUnits value XL XR) :
    T.FullPairwise value XL XR ↔ T.CurrentPairwise value XL XR ∧
      ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots,
        let φ := MovingSlotReversal.naturalReduction (value i ^ 2) value
        φ (movingSlotLine o.path o.current).a * (XL : ZMod (value i ^ 2)) +
          φ (movingSlotLine o.path o.current).b * (XR : ZMod (value i ^ 2)) ≠ 0 := by
  rw [T.fullPairwise_iff_squareTests value hcoh hc XL XR hI hcross,
    T.squareTests_iff_lines tier value hprime hdisjoint hlevels hf XL XR hI]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingCompensationLines.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem pairwise_coprime_list_prod_dvd_iff (U : List ℕ)
    (hU : U.Pairwise Nat.Coprime) (Q : ℕ) :
    U.prod ∣ Q ↔ ∀ b ∈ U, b ∣ Q := by
  constructor
  · intro h b hb
    exact (List.dvd_prod hb).trans h
  · induction U with
    | nil => simp
    | cons b U ih =>
      intro h
      obtain ⟨hbU, hUU⟩ := List.pairwise_cons.mp hU
      have hb := h b (by simp)
      have ht := ih hUU (fun c hc => h c (List.mem_cons_of_mem b hc))
      exact (Nat.coprime_list_prod_right_iff.mpr hbU).mul_dvd_of_dvd_of_dvd hb ht

theorem compensation_dvd_iff_numerator (U : List ℕ) (s N : ℤ) (Q : ℕ)
    (hprime : ∀ b ∈ U, b.Prime) (hpair : U.Pairwise Nat.Coprime)
    (hs : ∀ b ∈ U, ¬ b ∣ s.natAbs) (hN : N = s * Q) :
    U.prod ∣ Q ↔ ∀ b ∈ U, (b : ℤ) ∣ N := by
  rw [pairwise_coprime_list_prod_dvd_iff U hpair Q]
  apply forall₂_congr
  intro b hb
  rw [hN]
  have hcop : IsCoprime (b : ℤ) s := by
    simpa only [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] using
      ((hprime b hb).coprime_iff_not_dvd.mpr (hs b hb))
  constructor
  · intro h
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h) s
  · intro h
    exact Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_left h)


theorem movingSlotLine_prime_zero_iff {σ : Type*} {p : ℕ} [Fact p.Prime]
    (value : σ → ℕ) (path : List (MovingSlotReversal σ))
    (current : MovingSlotReversal σ) (XL XR : ℕ)
    (hvalid : MovingSlotPathIntegral value path (XL, XR))
    (hu : ∀ s ∈ path, MovingSlotReversal.naturalReduction p value s.polynomial.u ≠ 0) :
    let φ := MovingSlotReversal.naturalReduction p value
    φ (movingSlotLine path current).a * (XL : ZMod p) +
        φ (movingSlotLine path current).b * (XR : ZMod p) = 0 ↔
      (p : ℤ) ∣ current.integerNumerator value (movingSlotNaturalPath value path (XL, XR)) := by
  have hd : MovingSlotReversal.naturalReduction p value
      (movingSlotLine path current).denominator ≠ 0 := by
    apply movingPolynomialAncestors_denominator
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact hu t ht
  have he := movingSlotLine_cleared_numerator (R := ZMod p) value path current XL XR hvalid
  change _ = 0 ↔ _
  have hn : MovingSlotReversal.naturalReduction p value (movingSlotLine path current).a *
        (XL : ZMod p) +
      MovingSlotReversal.naturalReduction p value (movingSlotLine path current).b * (XR : ZMod p) =
      MovingSlotReversal.naturalReduction p value (movingSlotLine path current).denominator *
        (current.integerNumerator value (movingSlotNaturalPath value path (XL, XR)) : ZMod p) := by
    simpa only [MovingSlotReversal.naturalReduction, MovingSlotReversal.integerNumerator,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast] using he
  rw [hn, mul_eq_zero, or_iff_right hd]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ p


theorem moving_compensation_division_iff_lines {σ : Type*}
    (value : σ → ℕ) (path : List (MovingSlotReversal σ))
    (current : MovingSlotReversal σ) (XL XR Q : ℕ)
    (hvalid : MovingSlotPathIntegral value path (XL, XR))
    (hprime : ∀ i ∈ current.compensationSlots, (value i).Prime)
    (hpair : (current.compensationSlots.map value).Pairwise Nat.Coprime)
    (hs : ∀ i ∈ current.compensationSlots, ¬ value i ∣ current.rootFrequency.natAbs)
    (hu : ∀ i ∈ current.compensationSlots, ∀ s ∈ path,
      MovingSlotReversal.naturalReduction (value i) value s.polynomial.u ≠ 0)
    (hN : current.integerNumerator value (movingSlotNaturalPath value path (XL, XR)) =
      current.rootFrequency * Q) :
    MovingSlotReversal.naturalProduct value current.compensationSlots ∣ Q ↔
      ∀ i ∈ current.compensationSlots,
        let φ := MovingSlotReversal.naturalReduction (value i) value
        φ (movingSlotLine path current).a * (XL : ZMod (value i)) +
          φ (movingSlotLine path current).b * (XR : ZMod (value i)) = 0 := by
  rw [MovingSlotReversal.naturalProduct,
    compensation_dvd_iff_numerator _ _ _ _
      (by intro b hb; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb; exact hprime i hi)
      hpair (by intro b hb; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb; exact hs i hi) hN]
  constructor
  · intro h i hi
    let : Fact (value i).Prime := ⟨hprime i hi⟩
    exact (movingSlotLine_prime_zero_iff value path current XL XR hvalid (hu i hi)).mpr
      (h (value i) (List.mem_map.mpr ⟨i, hi, rfl⟩))
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    let : Fact (value i).Prime := ⟨hprime i hi⟩
    exact (movingSlotLine_prime_zero_iff value path current XL XR hvalid (hu i hi)).mp (h i hi)


theorem MovingSlotData.integral_compensation_lines {σ : Type*}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    {n : ℕ} (T : MovingSlotData σ n) (hlevels : T.Levels tier)
    (hfreq : ∀ i, T.Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
    (XL XR : ℕ) (hI : T.Integral value XL XR) :
    ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots,
      let φ := MovingSlotReversal.naturalReduction (value i) value
      φ (movingSlotLine o.path o.current).a * (XL : ZMod (value i)) +
        φ (movingSlotLine o.path o.current).b * (XR : ZMod (value i)) = 0 := by
  intro o ho i hi
  let : Fact (value i).Prime := ⟨hprime i⟩
  have hu := T.occurrence_units_of_prime_types tier value hprime hdisjoint hlevels
    o ho i (T.occurrence_compensation_level tier hlevels o ho i hi) (hfreq i)
  have hv := T.occurrence_integral value XL XR hI o ho
  apply (movingSlotLine_prime_zero_iff value o.path o.current XL XR hv.1
    (fun s hs => (hu.1 s hs).2.2)).mpr
  have hd : value i ∣ MovingSlotReversal.naturalProduct value o.current.compensationSlots :=
    List.dvd_prod (List.mem_map.mpr ⟨i, hi, rfl⟩)
  change (value i : ℤ) ∣ _
  rw [show o.current.integerNumerator value (movingSlotNaturalPath value o.path (XL, XR)) =
      o.current.rootFrequency * ((MovingSlotReversal.naturalProduct value o.current.compensationSlots *
        o.current.naturalPivot value (movingSlotNaturalPath value o.path (XL, XR)).1
          (movingSlotNaturalPath value o.path (XL, XR)).2 : ℕ) : ℤ) from hv.2.2]
  exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left hd _)) _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSignedUnits.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem int_modEq_isCoprime_iff {x y m : ℤ} (h : x ≡ y [ZMOD m]) :
    IsCoprime x m ↔ IsCoprime y m := by
  have transport {a b : ℤ} (hab : a ≡ b [ZMOD m]) (ha : IsCoprime a m) :
      IsCoprime b m := by
    obtain ⟨k, hk⟩ := hab.dvd
    obtain ⟨u, v, huv⟩ := ha
    refine ⟨u, v - u * k, ?_⟩
    linear_combination huv + u * hk
  exact ⟨transport h, transport h.symm⟩

def MovingSlotData.frequencyProduct {σ : Type*} : {n : ℕ} → MovingSlotData σ n → ℤ
  | _, .leaf s _ => s
  | _, .node s _ _ _ left right => s * left.frequencyProduct * right.frequencyProduct

theorem MovingSlotData.frequencies_isCoprime {σ : Type*} {n : ℕ}
    (T : MovingSlotData σ n) (x : ℤ) :
    T.Frequencies (fun s => IsCoprime x s) ↔ IsCoprime x T.frequencyProduct := by
  induction T with
  | leaf => rfl
  | node s CL CR U left right ihL ihR =>
    simp only [Frequencies, frequencyProduct, IsCoprime.mul_right_iff, ihL, ihR, and_assoc]


def movingLocalGiantUnits {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℤ) : Prop :=
  IsCoprime XL T.frequencyProduct ∧ IsCoprime XR T.frequencyProduct ∧
    IsCoprime XL (MovingSlotReversal.naturalProduct value T.regularSlots : ℤ) ∧
    IsCoprime XR (MovingSlotReversal.naturalProduct value T.regularSlots : ℤ) ∧
    IsCoprime XL (outside.prod : ℤ) ∧ IsCoprime XR (outside.prod : ℤ)


noncomputable def movingSignedGiantUnits {σ : Type*} (value : σ → ℕ) (outside : List ℕ) :
    {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → Prop
  | _, T@(.leaf _ _), XL, XR => movingLocalGiantUnits value outside T XL XR
  | _, T@(.node s CL CR U left right), XL, XR =>
      let p := (MovingSlotData.step s CL CR U left right false).signedPivot value XL XR
      movingLocalGiantUnits value outside T XL XR ∧
        movingSignedGiantUnits value outside left p XL ∧
        movingSignedGiantUnits value outside right p XR

def movingNaturalGiantUnits {σ : Type*} (value : σ → ℕ) (outside : List ℕ) :
    {n : ℕ} → MovingSlotData σ n → ℕ → ℕ → Prop
  | _, T@(.leaf _ _), XL, XR => movingLocalGiantUnits value outside T XL XR
  | _, T@(.node s CL CR U left right), XL, XR =>
      let p := (MovingSlotData.step s CL CR U left right false).naturalPivot value XL XR
      movingLocalGiantUnits value outside T XL XR ∧
        movingNaturalGiantUnits value outside left p XL ∧
        movingNaturalGiantUnits value outside right p XR

theorem movingSignedGiantUnits_nat {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (XL XR : ℕ) (hI : T.Integral value XL XR) :
    movingSignedGiantUnits value outside T XL XR ↔ movingNaturalGiantUnits value outside T XL XR := by
  induction T generalizing XL XR with
  | leaf => rfl
  | node s CL CR U left right ihL ihR =>
    simp only [movingSignedGiantUnits, movingNaturalGiantUnits,
      (MovingSlotData.step s CL CR U left right false).signedPivot_nat value hvalue hf.1 XL XR hI.1,
      ihL hf.2.1 _ _ hI.2.1, ihR hf.2.2 _ _ hI.2.2]


def movingGiantUnitPeriod {σ : Type*} (value : σ → ℕ) (outside : List ℕ) :
    {n : ℕ} → MovingSlotData σ n → ℤ
  | _, T@(.leaf _ _) =>
      T.frequencyProduct * (MovingSlotReversal.naturalProduct value T.regularSlots : ℤ) * outside.prod
  | _, T@(.node s _ _ U left right) =>
      (T.frequencyProduct * (MovingSlotReversal.naturalProduct value T.regularSlots : ℤ) * outside.prod) *
        (s * (MovingSlotReversal.naturalProduct value U : ℤ)) *
        movingGiantUnitPeriod value outside left * movingGiantUnitPeriod value outside right

theorem movingLocalGiantUnits_modEq {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR YL YR : ℤ)
    (hL : XL ≡ YL [ZMOD T.frequencyProduct *
      (MovingSlotReversal.naturalProduct value T.regularSlots : ℤ) * outside.prod])
    (hR : XR ≡ YR [ZMOD T.frequencyProduct *
      (MovingSlotReversal.naturalProduct value T.regularSlots : ℤ) * outside.prod]) :
    movingLocalGiantUnits value outside T XL XR ↔ movingLocalGiantUnits value outside T YL YR := by
  have hfreq : T.frequencyProduct ∣ T.frequencyProduct *
      (MovingSlotReversal.naturalProduct value T.regularSlots : ℤ) * outside.prod :=
    ⟨(MovingSlotReversal.naturalProduct value T.regularSlots : ℤ) * outside.prod, by ring⟩
  have hreg : (MovingSlotReversal.naturalProduct value T.regularSlots : ℤ) ∣ T.frequencyProduct *
      (MovingSlotReversal.naturalProduct value T.regularSlots : ℤ) * outside.prod := ⟨T.frequencyProduct * outside.prod, by ring⟩
  have hout : (outside.prod : ℤ) ∣ T.frequencyProduct *
      (MovingSlotReversal.naturalProduct value T.regularSlots : ℤ) * outside.prod := ⟨T.frequencyProduct * (MovingSlotReversal.naturalProduct value T.regularSlots : ℤ), by ring⟩
  unfold movingLocalGiantUnits
  rw [int_modEq_isCoprime_iff (hL.of_dvd hfreq), int_modEq_isCoprime_iff (hR.of_dvd hfreq),
    int_modEq_isCoprime_iff (hL.of_dvd hreg), int_modEq_isCoprime_iff (hR.of_dvd hreg),
    int_modEq_isCoprime_iff (hL.of_dvd hout), int_modEq_isCoprime_iff (hR.of_dvd hout)]

theorem movingSignedGiantUnits_modEq {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (XL XR YL YR : ℤ)
    (hL : XL ≡ YL [ZMOD movingGiantUnitPeriod value outside T])
    (hR : XR ≡ YR [ZMOD movingGiantUnitPeriod value outside T]) :
    movingSignedGiantUnits value outside T XL XR ↔ movingSignedGiantUnits value outside T YL YR := by
  induction T generalizing XL XR YL YR with
  | leaf s regular => exact movingLocalGiantUnits_modEq value outside _ _ _ _ _ hL hR
  | node s CL CR U left right ihL ihR =>
    let T := MovingSlotData.node s CL CR U left right
    let a := T.frequencyProduct * (MovingSlotReversal.naturalProduct value T.regularSlots : ℤ) * outside.prod
    let c := s * (MovingSlotReversal.naturalProduct value U : ℤ)
    let dl := movingGiantUnitPeriod value outside left
    let dr := movingGiantUnitPeriod value outside right
    have hd : movingGiantUnitPeriod value outside T = a * c * dl * dr := rfl
    have hl : movingLocalGiantUnits value outside T XL XR ↔ movingLocalGiantUnits value outside T YL YR :=
      movingLocalGiantUnits_modEq value outside T XL XR YL YR
        (hL.of_dvd ⟨c * dl * dr, by rw [hd]; ring⟩)
        (hR.of_dvd ⟨c * dl * dr, by rw [hd]; ring⟩)
    let step := MovingSlotData.step s CL CR U left right false
    let p := step.signedPivot value XL XR
    let r := step.signedPivot value YL YR
    have hp : p ≡ r [ZMOD a * dl * dr] :=
      step.signedPivot_modEq value hvalue hf.1 XL XR YL YR _
        (hL.of_dvd ⟨1, by change a * c * dl * dr = c * (a * dl * dr) * 1; ring⟩)
        (hR.of_dvd ⟨1, by change a * c * dl * dr = c * (a * dl * dr) * 1; ring⟩)
    have hleft := ihL hf.2.1 p XL r YL
      (hp.of_dvd ⟨a * dr, by ring⟩) (hL.of_dvd ⟨a * c * dr, by rw [hd]; ring⟩)
    have hright := ihR hf.2.2 p XR r YR
      (hp.of_dvd ⟨a * dl, by ring⟩) (hR.of_dvd ⟨a * c * dl, by rw [hd]; ring⟩)
    exact and_congr hl (and_congr hleft hright)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingUnitPeriodBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def MovingSlotData.RegularBound {σ : Type*} (value : σ → ℕ) (B : ℕ) :
    {n : ℕ} → MovingSlotData σ n → Prop
  | _, T@(.leaf _ _) => MovingSlotReversal.naturalProduct value T.regularSlots ≤ B
  | _, T@(.node _ _ _ _ left right) =>
      MovingSlotReversal.naturalProduct value T.regularSlots ≤ B ∧
        left.RegularBound value B ∧ right.RegularBound value B

def movingGiantUnitExponent : ℕ → ℕ
  | 0 => 3
  | n + 1 => (2 ^ (n + 2) - 1) + 4 + 2 * movingGiantUnitExponent n

theorem MovingSlotData.frequencyProduct_bound {σ : Type*} {n : ℕ}
    (T : MovingSlotData σ n) (B : ℕ)
    (hfreq : T.Frequencies (fun s => s.natAbs ≤ B)) :
    T.frequencyProduct.natAbs ≤ B ^ (2 ^ (n + 1) - 1) := by
  induction T with
  | leaf s regular => simpa [frequencyProduct, Frequencies] using hfreq
  | @node n s CL CR u left right ihL ihR =>
    have he : 1 + (2 ^ (n + 1) - 1) + (2 ^ (n + 1) - 1) = 2 ^ (n + 1 + 1) - 1 := by
      have hp : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ]
      omega
    simp only [frequencyProduct, Int.natAbs_mul]
    calc
      _ ≤ B * B ^ (2 ^ (n + 1) - 1) * B ^ (2 ^ (n + 1) - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul hfreq.1 (ihL hfreq.2.1)) (ihR hfreq.2.2)
      _ = B ^ (1 + (2 ^ (n + 1) - 1) + (2 ^ (n + 1) - 1)) := by
        simp only [pow_add, pow_one]
      _ = _ := congrArg (B ^ ·) he

theorem MovingSlotData.frequencyProduct_ne_zero {σ : Type*} {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) : T.frequencyProduct ≠ 0 := by
  induction T with
  | leaf => exact hf
  | node s CL CR u left right ihL ihR =>
    exact mul_ne_zero (mul_ne_zero hf.1 (ihL hf.2.1)) (ihR hf.2.2)

theorem movingGiantUnitPeriod_ne_zero {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) (hout : outside.prod ≠ 0)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) :
    movingGiantUnitPeriod value outside T ≠ 0 := by
  induction T with
  | leaf s regular =>
    exact mul_ne_zero (mul_ne_zero hf (by exact_mod_cast
      MovingSlotReversal.naturalProduct_ne_zero value hvalue regular)) (by exact_mod_cast hout)
  | node s CL CR u left right ihL ihR =>
    apply mul_ne_zero
    · apply mul_ne_zero
      · apply mul_ne_zero
        · exact mul_ne_zero (mul_ne_zero
            (MovingSlotData.frequencyProduct_ne_zero _ hf)
            (by exact_mod_cast MovingSlotReversal.naturalProduct_ne_zero value hvalue (CL ++ CR)))
            (by exact_mod_cast hout)
        · exact mul_ne_zero hf.1 (by exact_mod_cast MovingSlotReversal.naturalProduct_ne_zero value hvalue u)
      · exact ihL hf.2.1
    · exact ihR hf.2.2

theorem movingGiantUnitPeriod_bound {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (B : ℕ)
    (hfreq : T.Frequencies (fun s => s.natAbs ≤ B))
    (hcomp : T.CompensationBound value B) (hregular : T.RegularBound value B)
    (hout : outside.prod ≤ B) :
    (movingGiantUnitPeriod value outside T).natAbs ≤ B ^ movingGiantUnitExponent n := by
  induction T with
  | leaf s regular =>
    simp only [movingGiantUnitPeriod, MovingSlotData.frequencyProduct, Int.natAbs_mul, Int.natAbs_natCast]
    have h := Nat.mul_le_mul (Nat.mul_le_mul hfreq hregular) hout
    simpa [movingGiantUnitExponent, pow_succ] using h
  | @node n s CL CR u left right ihL ihR =>
    have hfp := MovingSlotData.frequencyProduct_bound (MovingSlotData.node s CL CR u left right) B hfreq
    have hl := ihL hfreq.2.1 hcomp.2.1 hregular.2.1
    have hr := ihR hfreq.2.2 hcomp.2.2 hregular.2.2
    simp only [movingGiantUnitPeriod, Int.natAbs_mul, Int.natAbs_natCast]
    calc
      _ ≤ (B ^ (2 ^ (n + 2) - 1) * B * B) * (B * B) *
          B ^ movingGiantUnitExponent n * B ^ movingGiantUnitExponent n :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul hfp hregular.1) hout)
          (Nat.mul_le_mul hfreq.1 hcomp.1)) hl) hr
      _ = B ^ movingGiantUnitExponent (n + 1) := by
        rw [movingGiantUnitExponent, two_mul]
        simp only [pow_add]
        ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRepresentativeSquares.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

abbrev MovingRepresentativeOccurrences {σ : Type*} {n : ℕ}
    (T : MovingSlotData σ n) (rep : σ) :=
  {j : Fin T.occurrences.length // rep ∈ (T.occurrences.get j).current.compensationSlots}

theorem movingRepresentativeOccurrences_card {σ : Type*} {n : ℕ}
    (T : MovingSlotData σ n) (rep : σ) :
    Fintype.card (MovingRepresentativeOccurrences T rep) ≤ 2 ^ n - 1 := by
  classical
  calc
    _ ≤ Fintype.card (Fin T.occurrences.length) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = _ := by rw [Fintype.card_fin, T.occurrences_length]


theorem moving_representative_square_loss {σ : Type*} (tier : σ → ℕ)
    (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    {n : ℕ} (T : MovingSlotData σ n) (hlevels : T.Levels tier) (rep : σ)
    (hfreq : T.Frequencies (fun s => (s : ZMod (value rep)) ≠ 0))
    (x₀ y₀ : ZMod (value rep)) (hy : y₀ ≠ 0)
    (hbase : ∀ j : MovingRepresentativeOccurrences T rep,
      let o := T.occurrences.get j.val
      let φ := MovingSlotReversal.naturalReduction (value rep) value
      φ (movingSlotLine o.path o.current).a * x₀ +
        φ (movingSlotLine o.path o.current).b * y₀ = 0)
    (F : SquareLiftPairs (value rep) x₀ y₀ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ v, ‖F v‖ ≤ B) :
    let _ : Fact (value rep).Prime := ⟨hprime rep⟩
    let φ := MovingSlotReversal.naturalReduction (value rep ^ 2) value
    ‖∑ v ∈ Finset.univ.filter (fun v : SquareLiftPairs (value rep) x₀ y₀ =>
      ∃ j : MovingRepresentativeOccurrences T rep,
        let o := T.occurrences.get j.val
        φ (movingSlotLine o.path o.current).a * v.1.1 +
          φ (movingSlotLine o.path o.current).b * v.2.1 = 0), F v‖ / (value rep : ℝ) ^ 2 ≤
      B * (2 ^ n - 1 : ℕ) / value rep := by
  classical
  let : Fact (value rep).Prime := ⟨hprime rep⟩
  let path := fun j : MovingRepresentativeOccurrences T rep => (T.occurrences.get j.val).path
  let current := fun j : MovingRepresentativeOccurrences T rep => (T.occurrences.get j.val).current
  have hu (j : MovingRepresentativeOccurrences T rep) :=
    T.occurrence_units_of_prime_types tier value hprime hdisjoint hlevels
      (T.occurrences.get j.val) (List.get_mem _ _ ) rep
      (T.occurrence_compensation_level tier hlevels _ (List.get_mem _ _) rep j.property) hfreq
  have hb := movingSlotLines_square_loss value path current
    (fun j s hs => (hu j).1 s hs) (fun j => (hu j).2) x₀ y₀ hy hbase F B hB hF
  refine hb.trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hB
  exact_mod_cast movingRepresentativeOccurrences_card T rep

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/JointSquareLiftExclusions.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem squareLiftPairs_card (p : ℕ) [Fact p.Prime] (x₀ y₀ : ZMod p) :
    Fintype.card (SquareLiftPairs p x₀ y₀) = p ^ 2 := by
  rw [Fintype.card_prod, card_squareReduction_fiber, card_squareReduction_fiber, pow_two]

theorem squareLiftPairs_nonempty (p : ℕ) [Fact p.Prime] (x₀ y₀ : ZMod p) :
    Nonempty (SquareLiftPairs p x₀ y₀) := by
  exact ⟨⟨⟨(x₀.val : ZMod (p ^ 2)), by simp only [squareReduction_natCast, ZMod.natCast_zmod_val]⟩, ⟨(y₀.val : ZMod (p ^ 2)), by simp only [squareReduction_natCast, ZMod.natCast_zmod_val]⟩⟩⟩


theorem joint_square_lift_removed_mass_le {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (J : I → Type*) [∀ i, Fintype (J i)]
    (a b : ∀ i, J i → ZMod (p i ^ 2)) (x₀ y₀ : ∀ i, ZMod (p i))
    (hy : ∀ i, y₀ i ≠ 0)
    (hrow : ∀ i j, squareReduction (p i) (a i j) ≠ 0 ∨ squareReduction (p i) (b i j) ≠ 0)
    (hbase : ∀ i j, squareReduction (p i) (a i j) * x₀ i +
      squareReduction (p i) (b i j) * y₀ i = 0)
    (F : (∀ i, SquareLiftPairs (p i) (x₀ i) (y₀ i)) → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hF : ∀ x, ‖F x‖ ≤ B) :
    (Fintype.card (∀ i, SquareLiftPairs (p i) (x₀ i) (y₀ i)) : ℝ)⁻¹ *
      ‖(∑ x, if ∀ i j, a i j * (x i).1.1 + b i j * (x i).2.1 ≠ 0 then F x else 0) -
        ∑ x, F x‖ ≤ 2 * B * ∑ i, (Fintype.card (J i) : ℝ) / p i := by
  let X := fun i => SquareLiftPairs (p i) (x₀ i) (y₀ i)
  let : ∀ i, Nonempty (X i) := fun i => squareLiftPairs_nonempty _ _ _
  let bad := fun i (x : X i) => ∃ j, a i j * x.1.1 + b i j * x.2.1 = 0
  let w : ℝ := (Fintype.card (∀ i, X i) : ℝ)⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hlocal (i : I) : (Fintype.card (X i) : ℝ)⁻¹ *
      (∑ x : X i, if bad i x then (1 : ℝ) else 0) ≤
      (Fintype.card (J i) : ℝ) / p i := by
    have h := square_lift_nonzero_rows_removed_mass_le (a i) (b i) (x₀ i) (y₀ i)
      (hy i) (hrow i) (hbase i) (fun _ => (1 : ℂ)) 1 (by norm_num) (by simp)
    rw [squareLiftPairs_card]
    simpa only [bad, X, ← Finset.sum_filter, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, Nat.cast_pow, norm_natCast, one_mul, div_eq_mul_inv, mul_comm] using h
  have hprob (i : I) : ∑ x : ∀ i, X i, w * (if bad i (x i) then (1 : ℝ) else 0) ≤
      (Fintype.card (J i) : ℝ) / p i := by
    rw [← Finset.mul_sum]
    exact (uniform_pi_coordinate_average X i (fun x => if bad i x then 1 else 0)).trans_le (hlocal i)
  let Ψ := fun (x : ∀ i, X i) (flags : I → Bool) => if ∀ i, flags i = true then F x else 0
  have h := weighted_flag_comparison_le (fun _ : ∀ i, X i => w) (fun _ => hw)
    (fun x i => decide (¬bad i (x i))) (fun _ _ => true)
    (fun i x => bad i (x i))
    (by intro x hx; funext i; simp [hx i]) Ψ B hB (by
      intro x flags
      dsimp only [Ψ]
      split_ifs
      · exact hF x
      · simpa using hB)
  have he (x : ∀ i, X i) : Ψ x (fun i => decide (¬bad i (x i))) =
      if ∀ i j, a i j * (x i).1.1 + b i j * (x i).2.1 ≠ 0 then F x else 0 := by
    simp only [Ψ, decide_eq_true_eq, bad, not_exists]
  simp only [he, Ψ, implies_true, ite_true] at h
  have hn : ‖∑ x : ∀ i, X i, (w : ℂ) *
      ((if ∀ i j, a i j * (x i).1.1 + b i j * (x i).2.1 ≠ 0 then F x else 0) - F x)‖ =
      w * ‖(∑ x, if ∀ i j, a i j * (x i).1.1 + b i j * (x i).2.1 ≠ 0 then F x else 0) -
        ∑ x, F x‖ := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hw]
  rw [hn] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hprob i) (by positivity))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingLeafAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingDataWeight_unit_leaf_bound {σ : Type*}
    (F : {k : ℕ} → MovingSlotData σ k → ℤ → ℂ) (V : ℕ)
    (hF : ∀ s regular, ‖F (.leaf s regular) s‖ ≤ if s.natAbs ≤ V then 1 else 0)
    (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (small bulk : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) :
    ‖movingDataWeight F (fun _ _ _ _ => 1)
      (buildMovingSlotData n (frequencyTreeMap Subtype.val n t) small bulk a)‖ ≤
      frequencyLeafWeight (singleFrequencyLeaf S V) n t := by
  induction a with
  | leaf => exact hF _ _
  | @node n u l r ihL ihR =>
    simp only [buildMovingSlotData, frequencyTreeMap, movingDataWeight,
      Complex.ofReal_one, one_mul, norm_mul, norm_star, frequencyLeafWeight]
    exact mul_le_mul (ihL _ _ _) (ihR _ _ _) (norm_nonneg _)
      (frequencyLeafWeight_nonneg _ (fun _ => by unfold singleFrequencyLeaf; split_ifs <;> norm_num) _ _)


theorem movingDataWeight_unit_norm_le_one {σ : Type*}
    (F : {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
    (hF : ∀ s regular, ‖F (.leaf s regular) s‖ ≤ 1)
    {n : ℕ} (T : MovingSlotData σ n) :
    ‖movingDataWeight F (fun _ _ _ _ => 1) T‖ ≤ 1 := by
  induction T with
  | leaf s regular => exact hF s regular
  | node s CL CR U l r ihL ihR =>
    simp only [movingDataWeight, Complex.ofReal_one, one_mul, norm_mul, norm_star]
    exact (mul_le_mul ihL ihR (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)

theorem frequencyLeafWeight_pair_projection (S : Finset ℤ) (V n : ℕ)
    (t : FrequencyTree (S × S) n) :
    frequencyLeafWeight (singleFrequencyLeaf S V) n (frequencyPairProjection S n false t) *
      frequencyLeafWeight (singleFrequencyLeaf S V) n (frequencyPairProjection S n true t) =
      frequencyLeafWeight (pairedFrequencyLeaf S V) n t := by
  induction n with
  | zero =>
    change (if (t.1 : ℤ).natAbs ≤ V then (1 : ℝ) else 0) *
      (if (t.2 : ℤ).natAbs ≤ V then 1 else 0) = _
    unfold frequencyLeafWeight pairedFrequencyLeaf
    split_ifs <;> simp_all
  | succ n ih =>
    change
      (frequencyLeafWeight (singleFrequencyLeaf S V) n (frequencyPairProjection S n false t.2.1) *
        frequencyLeafWeight (singleFrequencyLeaf S V) n (frequencyPairProjection S n false t.2.2)) *
      (frequencyLeafWeight (singleFrequencyLeaf S V) n (frequencyPairProjection S n true t.2.1) *
        frequencyLeafWeight (singleFrequencyLeaf S V) n (frequencyPairProjection S n true t.2.2)) = _ * _
    rw [show ∀ a b c d : ℝ, (a * b) * (c * d) = (a * c) * (b * d) by intros; ring]
    rw [ih t.2.1, ih t.2.2]

theorem movingDataWeight_pair_unit_leaf_bound {σ : Type*}
    (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ) (V : ℕ)
    (hF : ∀ b s regular, ‖F b (.leaf s regular) s‖ ≤ if s.natAbs ≤ V then 1 else 0)
    (S : Finset ℤ) (n : ℕ) (t : FrequencyTree (S × S) n)
    (small : Bool → TreeLeafTuple (List σ) n) (bulk : TreeLeafTuple (List σ) n)
    (a : Bool → MovingSampleSlots σ n) :
    let T := fun b => buildMovingSlotData n
      (frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t)) (small b) bulk (a b)
    ‖movingDataWeight (F false) (fun _ _ _ _ => 1) (T false)‖ *
      ‖movingDataWeight (F true) (fun _ _ _ _ => 1) (T true)‖ ≤
      frequencyLeafWeight (pairedFrequencyLeaf S V) n t := by
  intro T
  rw [← frequencyLeafWeight_pair_projection]
  exact mul_le_mul (movingDataWeight_unit_leaf_bound (F false) V (hF false) S n _ _ bulk _)
    (movingDataWeight_unit_leaf_bound (F true) V (hF true) S n _ _ bulk _) (norm_nonneg _)
    (frequencyLeafWeight_nonneg _ (fun _ => by unfold singleFrequencyLeaf; split_ifs <;> norm_num) _ _)

end Ostmann

end OAI

end
