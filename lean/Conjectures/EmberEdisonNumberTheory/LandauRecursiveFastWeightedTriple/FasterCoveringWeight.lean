import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

/-
SPDX-License-Identifier: Apache-2.0
Kernel replay with early termination of the interval-covering search.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau






































 

 
def maxIntervalWeight : List WeightedInterval → Nat
  | [] => 0
  | x :: rest => max x.weight (maxIntervalWeight rest)

theorem weight_le_maxIntervalWeight :
    ∀ (xs : List WeightedInterval) (x : WeightedInterval),
      x ∈ xs → x.weight ≤ maxIntervalWeight xs
  | [], _, h => False.elim (List.not_mem_nil h)
  | y :: rest, x, h => by
    simp only [maxIntervalWeight]
    rcases List.mem_cons.mp h with rfl | hx
    · omega
    · have hrest := weight_le_maxIntervalWeight rest x hx
      omega

 
theorem foldl_cover_max (lo hi : Nat) :
    ∀ (xs : List WeightedInterval) (answer : Nat),
      xs.foldl (fun answer x => if x.lo ≤ lo ∧ hi ≤ x.hi then max answer x.weight else answer) answer =
        max answer
          (xs.foldl (fun answer x => if x.lo ≤ lo ∧ hi ≤ x.hi then max answer x.weight else answer) 0)
  | [], answer => by
    simp only [List.foldl_nil]
    omega
  | x :: rest, answer => by
    simp only [List.foldl_cons]
    by_cases h : x.lo ≤ lo ∧ hi ≤ x.hi
    · simp only [if_pos h, Nat.zero_max]
      calc
        _ = max (max answer x.weight)
            (rest.foldl
              (fun a y => if y.lo ≤ lo ∧ hi ≤ y.hi then max a y.weight else a) 0) :=
          foldl_cover_max lo hi rest (max answer x.weight)
        _ = _ := by
          rw [foldl_cover_max lo hi rest x.weight, max_assoc]
    · simp only [if_neg h]
      exact foldl_cover_max lo hi rest answer


theorem foldl_cover_le (lo hi limit : Nat) :
    ∀ (xs : List WeightedInterval) (answer : Nat),
      answer ≤ limit → (∀ x ∈ xs, x.weight ≤ limit) →
        xs.foldl (fun answer x => if x.lo ≤ lo ∧ hi ≤ x.hi then max answer x.weight else answer) answer ≤ limit
  | [], answer, hanswer, _ => by
    simp only [List.foldl_nil]
    exact hanswer
  | x :: rest, answer, hanswer, hxs => by
    simp only [List.foldl_cons]
    apply foldl_cover_le lo hi limit rest
      (if x.lo ≤ lo ∧ hi ≤ x.hi then max answer x.weight else answer)
    · by_cases h : x.lo ≤ lo ∧ hi ≤ x.hi
      · simp only [if_pos h]
        have hx : x.weight ≤ limit := hxs x (List.mem_cons.mpr (Or.inl rfl))
        omega
      · simp only [if_neg h]
        exact hanswer
    · intro y hy
      exact hxs y (List.mem_cons.mpr (Or.inr hy))


 
def coveringWeightFrom (limit : Nat) (lo hi : Nat) : List WeightedInterval → Nat → Nat
  | [], answer => answer
  | x :: rest, answer =>
    if limit ≤ answer then answer
    else coveringWeightFrom limit lo hi rest
      (if x.lo ≤ lo ∧ hi ≤ x.hi then max answer x.weight else answer)

theorem coveringWeightFrom_eq (limit lo hi : Nat) :
    ∀ (xs : List WeightedInterval) (answer : Nat),
      answer ≤ limit → (∀ x ∈ xs, x.weight ≤ limit) →
        coveringWeightFrom limit lo hi xs answer =
          if limit ≤ answer then answer
          else max answer
            (xs.foldl (fun answer x => if x.lo ≤ lo ∧ hi ≤ x.hi then max answer x.weight else answer) 0)
  | [], answer, _, _ => by
    simp only [coveringWeightFrom, List.foldl_nil]
    by_cases h : limit ≤ answer <;> simp only [h, if_true, if_false] <;> omega
  | x :: rest, answer, hanswer, hxs => by
    have hx : x.weight ≤ limit := hxs x (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ y ∈ rest, y.weight ≤ limit := fun y hy => hxs y (List.mem_cons.mpr (Or.inr hy))
    simp only [coveringWeightFrom]
    by_cases hstop : limit ≤ answer
    · simp only [if_pos hstop]
    · simp only [if_neg hstop]
      by_cases hc : x.lo ≤ lo ∧ hi ≤ x.hi
      · simp only [if_pos hc]
        rw [coveringWeightFrom_eq limit lo hi rest (max answer x.weight) (by omega) hrest]
        simp only [List.foldl_cons, if_pos hc]
        rw [foldl_cover_max lo hi rest (max 0 x.weight)]
        have hR : rest.foldl
            (fun answer x => if x.lo ≤ lo ∧ hi ≤ x.hi then max answer x.weight else answer) 0 ≤ limit :=
          foldl_cover_le lo hi limit rest 0 (Nat.zero_le limit) hrest
        by_cases h2 : limit ≤ max answer x.weight
        · simp only [if_pos h2]
          omega
        · simp only [if_neg h2]
          omega
      · simp only [if_neg hc]
        rw [coveringWeightFrom_eq limit lo hi rest answer hanswer hrest]
        simp only [List.foldl_cons, if_neg hc, if_neg hstop]


 
theorem foldl_cover_reverse (lo hi : ℕ) (xs : List WeightedInterval) :
    xs.reverse.foldl
        (fun answer x => if x.lo ≤ lo ∧ hi ≤ x.hi then max answer x.weight else answer) 0 =
      xs.foldl
        (fun answer x => if x.lo ≤ lo ∧ hi ≤ x.hi then max answer x.weight else answer) 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    by_cases h : x.lo ≤ lo ∧ hi ≤ x.hi
    · simp only [if_pos h, Nat.zero_max]
      rw [foldl_cover_max lo hi rest x.weight, max_comm]
    · simp only [if_neg h]


theorem coveringWeightFrom_reverse_eq (limit : Nat) (xs : List WeightedInterval) (lo hi : Nat)
    (hlimit : ∀ x ∈ xs, x.weight ≤ limit) :
    coveringWeightFrom limit lo hi xs.reverse 0 = maxCoveringWeight xs lo hi := by
  rw [coveringWeightFrom_eq limit lo hi xs.reverse 0 (Nat.zero_le limit)
    (fun x hx => hlimit x (List.mem_reverse.mp hx))]
  unfold maxCoveringWeight
  rw [foldl_cover_reverse]
  by_cases h : limit ≤ 0
  · simp only [if_pos h]
    have h0 := foldl_cover_le lo hi limit xs 0 (Nat.zero_le limit) hlimit
    omega
  · simp only [if_neg h, Nat.zero_max]

theorem coveringWeightFrom_eq_foldr (limit lo hi : ℕ) (xs : List WeightedInterval) (a : ℕ) :
    coveringWeightFrom limit lo hi xs a =
      (xs.foldr (fun x next current =>
        if limit ≤ current then current
        else next (if x.lo ≤ lo ∧ hi ≤ x.hi then max current x.weight else current))
        (id : ℕ → ℕ)) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x rest ih =>
    simp only [coveringWeightFrom, List.foldr_cons]
    split
    · rfl
    · exact ih _

def weightedSegmentsLowerFast (limit : Nat) (xsRev : List WeightedInterval) (den current : Nat) :
    List Nat → Nat
  | [] => 0
  | next :: rest =>
    if 0 < current ∧ current < next then
      let weight := coveringWeightFrom limit current next xsRev 0
      (if 0 < weight then mulDown (floorScaled den current - ceilScaled den next) weight else 0)
        + weightedSegmentsLowerFast limit xsRev den next rest
    else weightedSegmentsLowerFast limit xsRev den next rest

theorem weightedSegmentsLowerFast_eq (limit : Nat) (xsRev xs : List WeightedInterval) (den current : Nat)
    (hrev : xsRev = xs.reverse) (hlimit : ∀ x ∈ xs, x.weight ≤ limit) :
    ∀ rest : List Nat,
      weightedSegmentsLowerFast limit xsRev den current rest = weightedSegmentsLower xs den current rest
  | [] => rfl
  | next :: rest => by
    rw [hrev]
    simp only [weightedSegmentsLowerFast, weightedSegmentsLower]
    simp only [coveringWeightFrom_reverse_eq limit xs current next hlimit]
    by_cases h : 0 < current ∧ current < next
    · simp only [if_pos h]
      by_cases hw : 0 < maxCoveringWeight xs current next
      · have hcond : 0 < current ∧ current < next ∧ 0 < maxCoveringWeight xs current next :=
          ⟨h.1, h.2, hw⟩
        simp only [if_pos hw, if_pos hcond]
        rw [weightedSegmentsLowerFast_eq limit xs.reverse xs den next rfl hlimit rest]
      · have hcond : ¬(0 < current ∧ current < next ∧ 0 < maxCoveringWeight xs current next) :=
          fun hc => hw hc.2.2
        simp only [if_neg hw, if_neg hcond, Nat.zero_add]
        rw [weightedSegmentsLowerFast_eq limit xs.reverse xs den next rfl hlimit rest]
    · have hcond : ¬(0 < current ∧ current < next ∧ 0 < maxCoveringWeight xs current next) :=
        fun hc => h ⟨hc.1, hc.2.1⟩
      simp only [if_neg h, if_neg hcond, Nat.zero_add]
      rw [weightedSegmentsLowerFast_eq limit xs.reverse xs den next rfl hlimit rest]


 
def weightedReciprocalLowerFast (xs : List WeightedInterval) (den : Nat) : Nat :=
  let limit := maxIntervalWeight xs
  let xsRev := xs.reverse
  let endpoints := sortNats (xs.flatMap fun x => [x.lo, x.hi])
  match endpoints with
  | [] => 0
  | first :: rest => weightedSegmentsLowerFast limit xsRev den first rest

theorem weightedReciprocalLowerFast_eq (xs : List WeightedInterval) (den : Nat) :
    weightedReciprocalLowerFast xs den = weightedReciprocalLower xs den := by
  unfold weightedReciprocalLowerFast weightedReciprocalLower
  cases h : sortNats (xs.flatMap fun x => [x.lo, x.hi]) with
  | nil => rfl
  | cons first rest =>
    exact weightedSegmentsLowerFast_eq (maxIntervalWeight xs) xs.reverse xs den first rfl
      (weight_le_maxIntervalWeight xs) rest


 
def weightedRowBoxSumFast (n b i den i1 : Nat) : Nat :=
  let b1 : ExponentCell :=
    { lo := commonBetaNum n b i i1
      hi := commonBetaNum n b i (i1 + 1) }
  (List.range (i1 - 1)).foldl (fun total j =>
    let i2 := j + 1
    let b2 : ExponentCell :=
      { lo := commonBetaNum n b i i2
        hi := commonBetaNum n b i (i2 + 1) }
    let intervals := thirdPrimeLowerIntervals b1 b2
      (commonBetaNum n b i 0) b2.lo
      ((2 * n + i + 1) * 6 * b) ((10 * n - i - 1) * 2 * b) (den / 2)
    let beta3Lower := weightedReciprocalLowerFast intervals den
    let reciprocalB1B2 := floorScaled (den * den) (b1.hi * b2.hi)
    total + mulDown beta3Lower reciprocalB1B2) 0

theorem weightedRowBoxSumFast_eq (n b i den i1 : Nat) :
    weightedRowBoxSumFast n b i den i1 = weightedRowBoxSum n b i den i1 := by
  unfold weightedRowBoxSumFast weightedRowBoxSum
  simp only [weightedReciprocalLowerFast_eq]

 
def weightedTripleRowTermFast (n b i den commonWidthLower i1 : Nat) : Nat :=
  mulDown (mulDown commonWidthLower commonWidthLower) (weightedRowBoxSumFast n b i den i1)



 
def weightedTripleChunkFast (n b i den commonWidthLower start len : Nat) : Nat :=
  ((List.range len).map
    (fun index =>
      weightedTripleRowTermFast n b i den commonWidthLower (start + index + 1))).sum

theorem weightedTripleChunkFast_eq (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkFast n b i den commonWidthLower start len =
      weightedTripleChunk n b i den commonWidthLower start len := by
  simp only [weightedTripleChunkFast, weightedTripleChunk, weightedTripleRowTermFast,
    weightedTripleRowTerm, weightedRowBoxSumFast_eq]

 
theorem weightedTripleLower_eq_chunksFast (n b i den commonWidthLower : Nat) (lens : List Nat)
    (hlens : lens.sum = b - 1) :
    weightedTripleLower n b i den commonWidthLower =
      (chunkSums
        (fun index => weightedTripleRowTermFast n b i den commonWidthLower (index + 1)) lens 0).sum := by
  rw [weightedTripleLower_eq_chunks n b i den commonWidthLower lens hlens]
  have hfun :
      (fun index => weightedTripleRowTerm n b i den commonWidthLower (index + 1)) =
        (fun index => weightedTripleRowTermFast n b i den commonWidthLower (index + 1)) := by
    funext index
    simp only [weightedTripleRowTerm, weightedTripleRowTermFast, weightedRowBoxSumFast_eq]
  rw [hfun]

end Landau
