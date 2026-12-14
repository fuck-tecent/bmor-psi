import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate

namespace Landau

/-!
# Cacheable chunk reduction for the recursive certificate

Generic `List.foldl` / `List.sum` identities that split a closed range of
indices into contiguous blocks, and the two bridge lemmas that recombine block
sums into the archived functions `weightedTripleLower` and
`recursiveTailLower`.  No chunk is evaluated in this module: the block values
are supplied by separately replayable leaf theorems.
-/

/-- A `foldl` that only adds a per-index contribution is the `List.sum` of the
mapped contributions. -/
theorem foldl_add_eq_sum_map (f : Nat → Nat) :
    ∀ (xs : List Nat) (init : Nat),
      xs.foldl (fun total index => total + f index) init = init + (xs.map f).sum
  | [], init => by
      show init = init + 0
      omega
  | x :: xs, init => by
      rw [List.foldl_cons]
      rw [foldl_add_eq_sum_map f xs (init + f x)]
      rw [List.map_cons, List.sum_cons]
      omega

/-- Splitting `List.range (start + len)` at `start` splits the mapped sum. -/
theorem range_map_sum_add (f : Nat → Nat) (start len : Nat) :
    ((List.range (start + len)).map f).sum =
      ((List.range start).map f).sum +
        ((List.range len).map (fun index => f (start + index))).sum := by
  simp only [List.range_add, List.map_append, List.sum_append, List.map_map] <;> rfl

/-- `chunkSums f lens start` evaluates `f` on consecutive blocks of indices
starting at `start`, one block per entry of `lens`. -/
def chunkSums (f : Nat → Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | len :: rest, start =>
      ((List.range len).map (fun index => f (start + index))).sum ::
        chunkSums f rest (start + len)

/-- The mapped sum over a whole range is the sum of the block sums. -/
theorem range_map_sum_eq_chunkSums (f : Nat → Nat) :
    ∀ (lens : List Nat) (start : Nat),
      ((List.range (start + lens.sum)).map f).sum =
        ((List.range start).map f).sum + (chunkSums f lens start).sum
  | [], start => by
      show ((List.range start).map f).sum = ((List.range start).map f).sum + 0
      omega
  | len :: rest, start => by
      have hsplit : ((List.range (start + (len :: rest).sum)).map f).sum =
          ((List.range (start + len)).map f).sum +
            (chunkSums f rest (start + len)).sum := by
        rw [List.sum_cons, ← Nat.add_assoc]
        exact range_map_sum_eq_chunkSums f rest (start + len)
      rw [hsplit, range_map_sum_add f start len]
      simp only [chunkSums, List.sum_cons]
      omega

/-- Contribution of row `i1` to `weightedTripleLower`. -/
def weightedTripleRowTerm (n b i den commonWidthLower i1 : Nat) : Nat :=
  mulDown (mulDown commonWidthLower commonWidthLower) (weightedRowBoxSum n b i den i1)

theorem weightedTripleLower_eq_foldl (n b i den commonWidthLower : Nat) :
    weightedTripleLower n b i den commonWidthLower =
      (List.range (b - 1)).foldl
        (fun total index =>
          total + weightedTripleRowTerm n b i den commonWidthLower (index + 1)) 0 := rfl

theorem weightedTripleLower_eq_sum (n b i den commonWidthLower : Nat) :
    weightedTripleLower n b i den commonWidthLower =
      ((List.range (b - 1)).map
        (fun index => weightedTripleRowTerm n b i den commonWidthLower (index + 1))).sum := by
  rw [weightedTripleLower_eq_foldl,
    foldl_add_eq_sum_map
      (fun index => weightedTripleRowTerm n b i den commonWidthLower (index + 1))
      (List.range (b - 1)) 0]
  omega

/-- Sum of the row contributions `i1 = start + 1, …, start + len`. -/
def weightedTripleChunk (n b i den commonWidthLower start len : Nat) : Nat :=
  ((List.range len).map
    (fun index =>
      weightedTripleRowTerm n b i den commonWidthLower (start + index + 1))).sum

theorem weightedTripleLower_eq_chunks (n b i den commonWidthLower : Nat) (lens : List Nat)
    (hlens : lens.sum = b - 1) :
    weightedTripleLower n b i den commonWidthLower =
      (chunkSums
        (fun index => weightedTripleRowTerm n b i den commonWidthLower (index + 1)) lens 0).sum := by
  rw [weightedTripleLower_eq_sum]
  have hsum := range_map_sum_eq_chunkSums
    (fun index => weightedTripleRowTerm n b i den commonWidthLower (index + 1)) lens 0
  rw [hlens] at hsum
  simpa only [Nat.zero_add, List.range_zero, List.map_nil, List.sum_nil] using hsum

/-- One outer step of `recursiveTailLower`, with the accumulator exposed. -/
def recursiveTailStep (ab : RecursiveAlphaBounds) (steps total i1 : Nat) : Nat :=
  let b1 := equalExponentCell ab.tauMax ab.aMin i1 steps
  if 0 < b1.lo ∧ b1.lo < b1.hi then
    let baseLower := floorScaled omegaLower ab.gammaMax
    let children : Option Nat := (List.range steps).foldl (fun answer i2 =>
      match answer with
      | none => none
      | some subtotal =>
          let b2 := equalExponentCell ab.gammaMin b1.hi i2 steps
          match pairChildUpper ab b1 b2 with
          | none => none
          | some upper =>
              let logUpper := ceilScaled (b2.hi - b2.lo) b2.lo
              some (subtotal + mulUp upper logUpper)) (some 0)
    match children with
    | none => total
    | some childrenUpper =>
        if childrenUpper < baseLower then
          let nodeLower := baseLower - childrenUpper
          let logLower := floorScaled (b1.hi - b1.lo) b1.hi
          total + mulDown (mulDown ab.alphaLo nodeLower) logLower
        else total
  else total

/-- Sum of the child upper bounds for outer step `i1`. -/
def tailChildrenUpper (ab : RecursiveAlphaBounds) (steps i1 : Nat) : Option Nat :=
  let b1 := equalExponentCell ab.tauMax ab.aMin i1 steps
  (List.range steps).foldl (fun answer i2 =>
    match answer with
    | none => none
    | some subtotal =>
        let b2 := equalExponentCell ab.gammaMin b1.hi i2 steps
        match pairChildUpper ab b1 b2 with
        | none => none
        | some upper =>
            let logUpper := ceilScaled (b2.hi - b2.lo) b2.lo
            some (subtotal + mulUp upper logUpper)) (some 0)

/-- Contribution of outer step `i1` once the child sum is known. -/
def tailContribution (ab : RecursiveAlphaBounds) (steps i1 childrenUpper : Nat) : Nat :=
  let b1 := equalExponentCell ab.tauMax ab.aMin i1 steps
  if childrenUpper < floorScaled omegaLower ab.gammaMax then
    mulDown (mulDown ab.alphaLo (floorScaled omegaLower ab.gammaMax - childrenUpper))
      (floorScaled (b1.hi - b1.lo) b1.hi)
  else 0

/-- Contribution of outer step `i1` to `recursiveTailLower`. -/
def recursiveTailRowLower (ab : RecursiveAlphaBounds) (steps i1 : Nat) : Nat :=
  let b1 := equalExponentCell ab.tauMax ab.aMin i1 steps
  if 0 < b1.lo ∧ b1.lo < b1.hi then
    match tailChildrenUpper ab steps i1 with
    | none => 0
    | some childrenUpper => tailContribution ab steps i1 childrenUpper
  else 0

theorem recursiveTailStep_eq_add (ab : RecursiveAlphaBounds) (steps i1 total : Nat) :
    recursiveTailStep ab steps total i1 = total + recursiveTailRowLower ab steps i1 := by
  dsimp only [recursiveTailStep, recursiveTailRowLower]
  by_cases h1 : 0 < (equalExponentCell ab.tauMax ab.aMin i1 steps).lo ∧
      (equalExponentCell ab.tauMax ab.aMin i1 steps).lo <
        (equalExponentCell ab.tauMax ab.aMin i1 steps).hi
  · simp only [if_pos h1]
    have key : ∀ (children : Option Nat) (base : Nat) (term : Nat → Nat),
        total + (match children with
          | none => 0
          | some upper => if upper < base then term upper else 0) =
        match children with
        | none => total
        | some upper => if upper < base then total + term upper else total := by
      intro children base term
      cases children with
      | none => simp
      | some upper =>
        by_cases h2 : upper < base
        · simp only [if_pos h2]
        · simp only [if_neg h2, Nat.add_zero]
    exact (key (tailChildrenUpper ab steps i1) (floorScaled omegaLower ab.gammaMax)
      (fun upper => mulDown (mulDown ab.alphaLo (floorScaled omegaLower ab.gammaMax - upper))
        (floorScaled ((equalExponentCell ab.tauMax ab.aMin i1 steps).hi -
          (equalExponentCell ab.tauMax ab.aMin i1 steps).lo)
          (equalExponentCell ab.tauMax ab.aMin i1 steps).hi))).symm
  · simp only [if_neg h1, Nat.add_zero]

theorem foldl_congr_step {f g : Nat → Nat → Nat} :
    ∀ (xs : List Nat) (init : Nat), (∀ total index, f total index = g total index) →
      xs.foldl f init = xs.foldl g init
  | [], _, _ => rfl
  | x :: xs, init, hstep => by
      show xs.foldl f (f init x) = xs.foldl g (g init x)
      rw [hstep init x]
      exact foldl_congr_step xs (g init x) hstep

theorem recursiveTailLower_eq_sum (ab : RecursiveAlphaBounds) (steps : Nat) :
    recursiveTailLower ab steps =
      if 0 < ab.gammaMin ∧ ab.tauMax < ab.aMin then
        ((List.range steps).map (recursiveTailRowLower ab steps)).sum
      else 0 := by
  unfold recursiveTailLower
  by_cases h : 0 < ab.gammaMin ∧ ab.tauMax < ab.aMin
  · simp only [if_pos h]
    trans ((List.range steps).foldl
      (fun total i1 => total + recursiveTailRowLower ab steps i1) 0)
    · apply foldl_congr_step
      intro total i1
      exact recursiveTailStep_eq_add ab steps i1 total
    · rw [foldl_add_eq_sum_map (recursiveTailRowLower ab steps) (List.range steps) 0]
      omega
  · simp only [if_neg h]

/-- Sum of the outer-step contributions `i1 = start, …, start + len - 1`. -/
def recursiveTailChunk (ab : RecursiveAlphaBounds) (steps start len : Nat) : Nat :=
  ((List.range len).map (fun index => recursiveTailRowLower ab steps (start + index))).sum

theorem recursiveTailLower_eq_chunks (ab : RecursiveAlphaBounds) (steps : Nat) (lens : List Nat)
    (hlens : lens.sum = steps) :
    recursiveTailLower ab steps =
      if 0 < ab.gammaMin ∧ ab.tauMax < ab.aMin then
        (chunkSums (recursiveTailRowLower ab steps) lens 0).sum
      else 0 := by
  rw [recursiveTailLower_eq_sum]
  by_cases h : 0 < ab.gammaMin ∧ ab.tauMax < ab.aMin
  · simp only [if_pos h]
    have hsum := range_map_sum_eq_chunkSums (recursiveTailRowLower ab steps) lens 0
    rw [hlens] at hsum
    simpa only [Nat.zero_add, List.range_zero, List.map_nil, List.sum_nil] using hsum
  · simp only [if_neg h]

end Landau
