import Conjectures.ArxivProblems.BayesSecurity.LinearFeasibility
import Conjectures.ArxivProblems.BayesSecurity.Padding

/- Adapted for Goldbach from Open Math Agents PR 167755 by @amtamasi.
   Apache License 2.0, see LICENSE. -/

-- Step Arxiv.2610.08796.exists_isPolyTime_bayesNash.R3.H1.R1.H1
-- Credit: @amtamasi

/-!
Exact rational LP perturbation and rounding for the Khachiyan reduction in
Shiva Kintali's algorithm for Vincent Conitzer's Bayesian simple security games.
Finite-machine arithmetic and encoding combinators are from @paynebrowning's
merged OMA proof #35697. The bounded folds and serialized list helpers are
adapted from @amtamasi's fixed-coverage recovery and subsequent local work.
The degeneracy analysis, tight-row and bordered-minor repair, Bird recurrence,
and margin theorem follow Robert Thomas Collins's formalization at commit
37e6f2f922555172c46ea3e29426e9132cb45d35. We adapt the companion to the
pinned library, homogenize to obtain a bounded witness, and prove an exact
finite-machine refinement on the board's binary lists. Bird's determinant
identity and its formal verification are supplied by Mathlib.
https://github.com/robbiemu/bayesian-simple-security-games
https://shivakintali.github.io/papers/SecurityGames-short.pdf

Companion software notice:

MIT License

Copyright (c) 2026 Robert Thomas Collins and contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- Array-to-matrix lemmas from Mathlib, adapted with a namespace change.
   Copyright (c) 2026 Paul Cadman. All rights reserved.
   Apache License 2.0, see LICENSE. -/

namespace Perturbation

namespace LPBird
open BirdDet

open Function
variable {R : Type*} [CommRing R] {m n : ℕ}

/-- `sumFrom n lo f` is the sum of `f` over the half-open interval `[lo, n)`. -/
theorem sumFrom_eq_sum_Ico {lo : ℕ} (f : ℕ → R) :
    BirdDet.sumFrom n lo f = ∑ k ∈ Finset.Ico lo n, f k := by
  induction lo using BirdDet.sumFrom_induct n with
  | step lo hlo ih => rw [sumFrom_step n lo f hlo, ih, ← Finset.sum_eq_sum_Ico_succ_bot hlo f]
  | stop lo hlo => rw [sumFrom_stop n lo f hlo, Finset.Ico_eq_empty hlo, Finset.sum_empty]

theorem sumFrom_fin_tail (i : Fin n) (f : ℕ → R) :
    BirdDet.sumFrom n (i.val + 1) f = ∑ k ∈ Finset.Ioi i, f k.val := calc
  _ = ∑ k ∈ Finset.Ico (i.val + 1) n, f k := by rw [sumFrom_eq_sum_Ico]
  _ = ∑ k ∈ (Finset.range n).filter (i.val < ·), f k := by congr; ext; aesop
  _ = ∑ k ∈ Finset.range n, if i.val < k then f k else 0 := by rw [Finset.sum_filter]
  _ = ∑ k : Fin n, if i.val < k.val then f k.val else 0 := by rw [← Fin.sum_univ_eq_sum_range]
  _ = ∑ k ∈ Finset.Ioi i, f k.val := by simp [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]

/-- The scalar recurrence starting from array lookup agrees pointwise
  with the matrix recurrence. -/
theorem iterate_stepEntry_get_eq_spec (A : Array R) (hA : A.size = n * n) (t : ℕ) (i j : Fin n) :
    ((stepEntry n A)^[t] (BirdDet.get n A)) i.val j.val =
      (Spec.stepEntry (.ofArray A hA))^[t] (.ofArray A hA) i j := by
  rw [Matrix.ofArray_eq_of_getD]
  induction t generalizing i j with
  | zero => simp [get_eq]
  | succ t ih =>
    simp_rw [iterate_succ_apply', stepEntry_eq, Spec.stepEntry_eq, sumFrom_fin_tail, ih,
      Matrix.of_apply, get_eq]

/-- The flat-array algorithm `BirdDet.birdDet` computes the same determinant as
  `BirdDet.Spec.birdDet`. -/
theorem birdDet_eq_birdDetSpec (A : Array R) (hA : A.size = n * n) :
    birdDet n A = Spec.birdDet (.ofArray A hA) := by
  cases n with
  | zero => rw [birdDet_zero, Spec.birdDetSpec_zero]
  | succ k => simp [birdDet_succ, Spec.birdDetSpec_succ, ← iterate_stepEntry_get_eq_spec A hA k]
theorem det_eq_spec (M : Matrix (Fin n) (Fin n) R) : M.det = BirdDet.Spec.birdDet M := by
  let a := Array.ofFn (fun k : Fin (n*n) => M k.divNat k.modNat)
  have ha : a.size=n*n := Array.size_ofFn
  have hm : Matrix.ofArray a ha=M := Matrix.ofArray_ofFn M
  simpa only [hm] using (BirdDet.det_eq_birdDet a ha).trans (birdDet_eq_birdDetSpec a ha)
end LPBird

-- StochasticGames.BoundedLinearProgram
/- ## A tight point in a bounded linear system

Among feasible points no worse than a supplied point, choose one with as many
tight rows as possible. Any nonzero direction annihilated by those rows can
be signed to keep the objective from increasing. Move along it until another
row becomes tight, contradicting the choice of point.
-/

namespace StochasticGames
namespace BoundedLinearProgram

variable {κ ι K : Type*} [Fintype κ] [Fintype ι]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Feasible (A : Matrix κ ι K) (b : κ → K) (x : ι → K) : Prop :=
  ∀ i, A.mulVec x i ≤ b i

def tightRows (A : Matrix κ ι K) (b : κ → K) (x : ι → K) : Finset κ :=
  Finset.univ.filter (fun i => A.mulVec x i = b i)

def Bounded (A : Matrix κ ι K) (b : κ → K) : Prop :=
  ∃ B : K, ∀ x, Feasible A b x → ∀ j, |x j| ≤ B

omit [IsStrictOrderedRing K] in
@[simp] theorem mem_tightRows (A : Matrix κ ι K) (b : κ → K) (x : ι → K) (i : κ) :
    i ∈ tightRows A b x ↔ A.mulVec x i = b i := by
  simp [tightRows]

omit [Fintype κ] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem row_along (A : Matrix κ ι K) (x d : ι → K) (t : K) (i : κ) :
    A.mulVec (x + t • d) i = A.mulVec x i + t * A.mulVec d i := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  rfl

private theorem exists_positive_row (A : Matrix κ ι K) (b : κ → K)
    (bounded : Bounded A b) {x d : ι → K} (feasible : Feasible A b x) (nonzero : d ≠ 0) :
    ∃ i, 0 < A.mulVec d i := by
  by_contra! noPositive
  obtain ⟨B, bound⟩ := bounded
  have existsCoordinate : ∃ j, d j ≠ 0 := by
    by_contra! allZero
    apply nonzero
    funext j
    exact allZero j
  obtain ⟨j, directionNonzero⟩ := existsCoordinate
  have directionPos : 0 < |d j| := abs_pos.mpr directionNonzero
  have Bnonneg := (abs_nonneg (x j)).trans (bound x feasible j)
  let t := (2 * B + 1) / |d j|
  have tPos : 0 < t := by
    dsimp [t]
    apply div_pos _ directionPos
    linarith
  have feasibleRay : Feasible A b (x + t • d) := by
    intro i
    rw [row_along]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos tPos.le
      (noPositive i))).trans (feasible i)
  have movement : |(x + t • d) j - x j| = 2 * B + 1 := by
    change |x j + t * d j - x j| = _
    rw [show x j + t * d j - x j = t * d j by ring, abs_mul, abs_of_pos tPos]
    exact div_mul_cancel₀ _ directionPos.ne'
  have limited := abs_sub_le ((x + t • d) j) 0 (x j)
  simp only [sub_zero, zero_sub, abs_neg] at limited
  rw [movement] at limited
  linarith [bound (x + t • d) feasibleRay j, bound x feasible j]

private theorem step_to_new_row (A : Matrix κ ι K) (b : κ → K)
    (bounded : Bounded A b) {x d : ι → K} (feasible : Feasible A b x) (nonzero : d ≠ 0)
    (vanishing : ∀ i ∈ tightRows A b x, A.mulVec d i = 0) :
    ∃ t : K, 0 < t ∧ Feasible A b (x + t • d) ∧
      tightRows A b x ⊂ tightRows A b (x + t • d) := by
  classical
  let rising := Finset.univ.filter (fun i => 0 < A.mulVec d i)
  let time := fun i => (b i - A.mulVec x i) / A.mulVec d i
  have rising_nonempty : rising.Nonempty := by
    obtain ⟨i, pos⟩ := exists_positive_row A b bounded feasible nonzero
    exact ⟨i, by simp [rising, pos]⟩
  obtain ⟨j, jMem, earliest⟩ := rising.exists_min_image time rising_nonempty
  have slope : 0 < A.mulVec d j := by simpa [rising] using jMem
  have notTight : j ∉ tightRows A b x := by
    intro already
    exact slope.ne' (vanishing j already)
  have strictSlack : A.mulVec x j < b j :=
    lt_of_le_of_ne (feasible j) (by simpa using notTight)
  have positiveTime : 0 < time j := div_pos (sub_pos.mpr strictSlack) slope
  refine ⟨time j, positiveTime, ?_, ?_⟩
  · intro i
    rw [row_along]
    by_cases rises : 0 < A.mulVec d i
    · have ile := earliest i (by simp [rising, rises])
      have timeLe : time j * A.mulVec d i ≤ b i - A.mulVec x i :=
        (le_div_iff₀ rises).1 ile
      linarith
    · linarith [feasible i, mul_nonpos_of_nonneg_of_nonpos positiveTime.le
        (le_of_not_gt rises)]
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro i active
      rw [mem_tightRows] at active ⊢
      rw [row_along, vanishing i (by simpa using active), mul_zero, add_zero, active]
    · intro equal
      apply notTight
      rw [equal, mem_tightRows, row_along]
      dsimp [time]
      rw [div_mul_cancel₀ _ slope.ne']
      ring

/-- There is a feasible point, with no larger objective, whose tight rows
annihilate only the zero direction. -/
theorem exists_tight_point (A : Matrix κ ι K) (b : κ → K)
    (bounded : Bounded A b) (objective : (ι → K) →ₗ[K] K) {x : ι → K}
    (feasible : Feasible A b x) :
    ∃ y, Feasible A b y ∧ objective y ≤ objective x ∧
      ∀ d : ι → K, (∀ i ∈ tightRows A b y, A.mulVec d i = 0) → d = 0 := by
  classical
  let attainable :=
    (Finset.range (Fintype.card κ + 1)).filter fun k =>
      ∃ y, Feasible A b y ∧ objective y ≤ objective x ∧ (tightRows A b y).card = k
  have mem_attainable {y : ι → K} (ok : Feasible A b y)
      (cost : objective y ≤ objective x) : (tightRows A b y).card ∈ attainable := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)),
      y, ok, cost, rfl⟩
  have attainable_nonempty : attainable.Nonempty :=
    ⟨_, mem_attainable feasible le_rfl⟩
  obtain ⟨y, opt, cost, cardinality⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem attainable attainable_nonempty)).2
  refine ⟨y, opt, cost, ?_⟩
  have impossibleDirection (d : ι → K) (vanishing : ∀ i ∈ tightRows A b y, A.mulVec d i = 0)
      (nonzero : d ≠ 0) (slopeNonpos : objective d ≤ 0) : False := by
    obtain ⟨t, positive, next, enlarged⟩ :=
      step_to_new_row A b bounded opt nonzero vanishing
    have newCost : objective (y + t • d) ≤ objective x := by
      rw [map_add, map_smul, smul_eq_mul]
      linarith [mul_nonpos_of_nonneg_of_nonpos positive.le slopeNonpos]
    have atMost := Finset.le_max' _ _ (mem_attainable next newCost)
    rw [← cardinality] at atMost
    exact (not_lt_of_ge atMost) (Finset.card_lt_card enlarged)
  intro d vanishing
  by_contra nonzero
  by_cases nonpos : objective d ≤ 0
  · exact impossibleDirection d vanishing nonzero nonpos
  · apply impossibleDirection (-d)
    · intro i active
      rw [Matrix.mulVec_neg, Pi.neg_apply, vanishing i active, neg_zero]
    · exact neg_ne_zero.mpr nonzero
    · rw [map_neg]
      exact neg_nonpos.mpr (le_of_not_ge nonpos)

end BoundedLinearProgram
end StochasticGames

-- StochasticGames.DeterminantGap
/- ## Separation from zero at a rational basis

Clearing the right-hand side by a common denominator makes a Cramer
numerator integral. This gives a uniform positive gap for a coordinate
of any nonsingular tight basis.
-/

namespace StochasticGames
namespace DeterminantGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section CramerRule

variable {R : Type*} [CommRing R]

private theorem cramer_mulVec (A : Matrix ι ι R) (x : ι → R) :
    A.cramer (A.mulVec x) = A.det • x := by
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

private theorem cast_cramer (A : Matrix ι ι ℤ) (b : ι → ℤ) (i : ι) :
    (A.cramer b i : R) =
      ((Int.castRingHom R).mapMatrix A).cramer (fun j => (b j : R)) i := by
  simp only [Matrix.cramer_apply]
  change Int.castRingHom R (A.updateCol i b).det = _
  rw [(Int.castRingHom R).map_det]
  congr 1
  exact Matrix.map_updateCol (Int.castRingHom R)

/-- A cleared integer right-hand side makes the scaled coordinate integral. -/
theorem cramer_scaled_coordinate (A : Matrix ι ι ℤ) (b : ι → ℤ) (D : R)
    (x : ι → R)
    (tight : ((Int.castRingHom R).mapMatrix A).mulVec (fun i => D * x i) =
      (fun i => (b i : R))) (i : ι) :
    (A.det : R) * (D * x i) = (A.cramer b i : R) := by
  have identity := cramer_mulVec ((Int.castRingHom R).mapMatrix A) (fun j => D * x j)
  rw [tight] at identity
  have coordinate := congrFun identity i
  rw [← cast_cramer A b i] at coordinate
  change (A.cramer b i : R) =
    ((Int.castRingHom R).mapMatrix A).det * (D * x i) at coordinate
  rw [← (Int.castRingHom R).map_det] at coordinate
  exact coordinate.symm

end CramerRule

/-- Any positive coordinate is at least the reciprocal of the determinant bound
times the common denominator. -/
theorem positive_coordinate_gap {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix ι ι ℤ) (b : ι → ℤ) (D B : K)
    (x : ι → K)
    (tight : ((Int.castRingHom K).mapMatrix A).mulVec (fun i => D * x i) =
      (fun i => (b i : K)))
    (detNonzero : A.det ≠ 0) (Dpos : 0 < D) (Bpos : 0 < B)
    (detBound : |(A.det : K)| ≤ B) (i : ι) (xpos : 0 < x i) :
    1 / (D * B) ≤ x i := by
  have determinantNonzero : (A.det : K) ≠ 0 := Int.cast_ne_zero.mpr detNonzero
  have identity := cramer_scaled_coordinate A b D x tight i
  have numeratorNonzero : A.cramer b i ≠ 0 := by
    intro zeroNumerator
    rw [zeroNumerator, Int.cast_zero, mul_eq_zero] at identity
    exact identity.elim determinantNonzero (mul_ne_zero Dpos.ne' xpos.ne')
  have numeratorAbs : 1 ≤ |(A.cramer b i : K)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs numeratorNonzero
  have absIdentity := congrArg (fun q : K => |q|) identity
  rw [abs_mul, abs_mul, abs_of_pos Dpos, abs_of_pos xpos] at absIdentity
  apply (div_le_iff₀ (mul_pos Dpos Bpos)).2
  calc
    1 ≤ |(A.det : K)| * (D * x i) := absIdentity.symm ▸ numeratorAbs
    _ ≤ B * (D * x i) := mul_le_mul_of_nonneg_right detBound (mul_nonneg Dpos.le xpos.le)
    _ = x i * (D * B) := by ring

theorem det_abs_le_of_entries (A : Matrix ι ι ℤ) (h : ℤ)
    (entries : ∀ i j, |A i j| ≤ h) :
    |A.det| ≤ ((Fintype.card ι).factorial : ℤ) * h ^ Fintype.card ι := by
  simpa [nsmul_eq_mul] using
    (Matrix.det_le (A := A) (abv := AbsoluteValue.abs) (x := h) entries)

end DeterminantGap
end StochasticGames

-- StochasticGames.TightRows
/- # Selecting a nonsingular system of active rows -/

namespace StochasticGames.TightRows

variable {K k n : Type*} [Field K] [Fintype n]

private theorem finrank_row_span [Fintype k] (M : Matrix k n K)
    (hinj : Function.Injective M.mulVecLin) :
    Module.finrank K (Submodule.span K (Set.range M.row)) = Fintype.card n := by
  rw [← M.rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_eq_card_basis (Pi.basisFun K n)]

private theorem exists_nonsingular_row_selection [Fintype k] [DecidableEq n] (M : Matrix k n K)
    (hinj : Function.Injective M.mulVecLin) :
    ∃ g : n → k, (M.submatrix g id).det ≠ 0 := by
  classical
  obtain ⟨f, hf, _, hli⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.row)
  let e := Fintype.equivFinOfCardEq (finrank_row_span M hinj).symm
  choose g hg using fun i : n => hf (e i)
  refine ⟨g, Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_row ?_)⟩
  have hrows : (M.submatrix g id).row = f ∘ e := by
    funext i
    exact hg i
  rw [hrows]
  exact hli.comp e e.injective

/-- If the active rows have trivial common kernel, some square selection of active rows
has nonzero determinant. The ambient collection of rows may be infinite. -/
theorem exists_active_nonsingular_submatrix [DecidableEq n] (A : Matrix k n K) (S : Finset k)
    (h : ∀ d : n → K, (∀ i ∈ S, A.mulVec d i = 0) → d = 0) :
    ∃ g : n → k, (∀ i, g i ∈ S) ∧ (A.submatrix g id).det ≠ 0 := by
  classical
  let M : Matrix S n K := A.submatrix Subtype.val id
  have hinj : Function.Injective M.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro d hd
    apply h d
    intro i hi
    exact congrFun hd ⟨i, hi⟩
  obtain ⟨g, hg⟩ := exists_nonsingular_row_selection M hinj
  exact ⟨fun i => (g i).val, fun i => (g i).property, hg⟩

end StochasticGames.TightRows

-- StochasticGames.LinearFeasibilityGap
/- ## Bounded linear programs have a rational coordinate gap

Find a point with spanning tight rows, use those rows as a basis, and apply
the determinant gap. Minimizing the slack tests exact feasibility. Maximizing
a common margin performs the same step for a system with strict rows.
-/

namespace StochasticGames
namespace LinearFeasibilityGap

open BoundedLinearProgram

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

def rationalMatrix (A : Matrix κ ι ℤ) : Matrix κ ι ℚ :=
  A.map (fun value => (value : ℚ))

def rationalRhs (b : κ → ℤ) (D : ℚ) : κ → ℚ :=
  fun i => (b i : ℚ) / D

def determinantBound (ι : Type*) [Fintype ι] (h : ℤ) : ℚ :=
  ((Fintype.card ι).factorial : ℚ) * (h : ℚ) ^ Fintype.card ι

omit [DecidableEq ι] in
theorem determinantBound_pos {h : ℤ} (hpos : 0 < h) :
    0 < determinantBound ι h := by
  have factorialPos : (0 : ℚ) < (Fintype.card ι).factorial := by
    exact_mod_cast Nat.factorial_pos (Fintype.card ι)
  have boundPos : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hpos
  exact mul_pos factorialPos (pow_pos boundPos _)

/-- Any common upper bound for the determinants of square row selections
gives a common lower bound for the positive coordinates of a tight point. -/
theorem exists_point_with_gap_of_det_bound (A : Matrix κ ι ℤ) (b : κ → ℤ) (D B : ℚ)
    (Dpos : 0 < D) (Bpos : 0 < B)
    (bound : ∀ rows : ι → κ, |((A.submatrix rows id).det : ℚ)| ≤ B)
    (bounded : Bounded (rationalMatrix A) (rationalRhs b D))
    (objective : (ι → ℚ) →ₗ[ℚ] ℚ) {x : ι → ℚ}
    (feasible : Feasible (rationalMatrix A) (rationalRhs b D) x) :
    ∃ y, Feasible (rationalMatrix A) (rationalRhs b D) y ∧ objective y ≤ objective x ∧
      ∀ i, 0 < y i → 1 / (D * B) ≤ y i := by
  obtain ⟨y, feasibleY, objectiveLe, kernelZero⟩ :=
    exists_tight_point _ _ bounded objective feasible
  obtain ⟨rows, active, detNonzero⟩ :=
    TightRows.exists_active_nonsingular_submatrix _ _ kernelZero
  let M := A.submatrix rows id
  have detM : M.det ≠ 0 := by
    intro zero
    apply detNonzero
    change ((Int.castRingHom ℚ).mapMatrix M).det = 0
    rw [← (Int.castRingHom ℚ).map_det, zero, map_zero]
  have tight : ((Int.castRingHom ℚ).mapMatrix M).mulVec (fun j => D * y j) =
      (fun i => (b (rows i) : ℚ)) := by
    funext i
    change (rationalMatrix A).mulVec (D • y) (rows i) = _
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      (mem_tightRows _ _ _ _).1 (active i)]
    exact mul_div_cancel₀ _ Dpos.ne'
  exact ⟨y, feasibleY, objectiveLe, fun i => DeterminantGap.positive_coordinate_gap
    M _ D B y tight detM Dpos Bpos (bound rows) i⟩

/-- A bounded feasible system admits a point no worse for the given objective
whose positive coordinates satisfy the same determinant bound. -/
theorem exists_point_with_gap (A : Matrix κ ι ℤ) (b : κ → ℤ) (D : ℚ) (h : ℤ)
    (Dpos : 0 < D) (hpos : 0 < h) (entryBound : ∀ i j, |A i j| ≤ h)
    (bounded : Bounded (rationalMatrix A) (rationalRhs b D))
    (objective : (ι → ℚ) →ₗ[ℚ] ℚ) {x : ι → ℚ}
    (feasible : Feasible (rationalMatrix A) (rationalRhs b D) x) :
    ∃ y, Feasible (rationalMatrix A) (rationalRhs b D) y ∧ objective y ≤ objective x ∧
      ∀ i, 0 < y i → 1 / (D * determinantBound ι h) ≤ y i := by
  apply exists_point_with_gap_of_det_bound A b D _ Dpos (determinantBound_pos hpos) _
    bounded objective feasible
  intro rows
  have bound := DeterminantGap.det_abs_le_of_entries (A.submatrix rows id) h
    (fun i j => entryBound (rows i) j)
  unfold determinantBound
  exact_mod_cast bound

/-- A feasible slack strictly smaller than the uniform gap can be replaced by
an exact zero slack. -/
theorem exists_zero_slack (A : Matrix κ ι ℤ) (b : κ → ℤ) (D : ℚ) (h : ℤ)
    (Dpos : 0 < D) (hpos : 0 < h) (entryBound : ∀ i j, |A i j| ≤ h)
    (bounded : Bounded (rationalMatrix A) (rationalRhs b D))
    (slack : ι) (nonnegative :
      ∀ y, Feasible (rationalMatrix A) (rationalRhs b D) y → 0 ≤ y slack)
    {x : ι → ℚ} (feasible : Feasible (rationalMatrix A) (rationalRhs b D) x)
    (small : x slack < 1 / (D * determinantBound ι h)) :
    ∃ y, Feasible (rationalMatrix A) (rationalRhs b D) y ∧ y slack = 0 := by
  obtain ⟨y, feasibleY, smaller, gap⟩ :=
    exists_point_with_gap A b D h Dpos hpos entryBound bounded (LinearMap.proj slack) feasible
  refine ⟨y, feasibleY, le_antisymm ?_ (nonnegative y feasibleY)⟩
  by_contra! positive
  exact (not_lt_of_ge (gap slack positive)) (lt_of_le_of_lt smaller small)

/-- Any strictly positive feasible margin can be replaced by one at least the
uniform gap, while satisfying the same weak rows. -/
theorem exists_uniform_margin (A : Matrix κ ι ℤ) (b : κ → ℤ) (D : ℚ) (h : ℤ)
    (Dpos : 0 < D) (hpos : 0 < h) (entryBound : ∀ i j, |A i j| ≤ h)
    (bounded : Bounded (rationalMatrix A) (rationalRhs b D))
    (margin : ι) {x : ι → ℚ} (feasible : Feasible (rationalMatrix A) (rationalRhs b D) x)
    (positive : 0 < x margin) :
    ∃ y, Feasible (rationalMatrix A) (rationalRhs b D) y ∧
      1 / (D * determinantBound ι h) ≤ y margin := by
  obtain ⟨y, feasibleY, greater, gap⟩ :=
    exists_point_with_gap A b D h Dpos hpos entryBound bounded (-LinearMap.proj margin) feasible
  have vectorLe : x margin ≤ y margin := neg_le_neg_iff.mp greater
  exact ⟨y, feasibleY, gap margin (positive.trans_le vectorLe)⟩

end LinearFeasibilityGap
end StochasticGames

-- StochasticGames.BinarySize
/- Elementary binary length bounds for arithmetic and indexing. -/

namespace StochasticGames.BinarySize

theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact (Nat.mul_le_mul_right b (Nat.lt_size_self a).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self b) (by positivity))

theorem size_succ_le (a : ℕ) : (a + 1).size ≤ a.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have below := Nat.lt_size_self a
  omega

theorem size_le_self (a : ℕ) : a.size ≤ a :=
  Nat.size_le.mpr Nat.lt_two_pow_self

theorem size_mul_pow_two_le (d k : ℕ) : (d * 2 ^ k).size ≤ d.size + k := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self d) (by positivity)

theorem size_mul_pow_three_le (d k : ℕ) : (d * 3 ^ k).size ≤ d.size + 2 * k := by
  have bound : 3 ^ k ≤ 2 ^ (2 * k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _
  exact (Nat.size_le_size (Nat.mul_le_mul_left d bound)).trans (size_mul_pow_two_le d _)

end StochasticGames.BinarySize

-- Kintali.LinearProgramming.LPSystem
/-
# Integer rows for exact rational feasibility

Multiply each rational inequality by the product of the positive denominators
in that row, including its right-hand side.  Feasibility is unchanged, and the
binary length of each resulting entry is bounded by the length of its own row.
-/

namespace Kintali.LinearProgramming

open scoped BigOperators

structure LPSystem (Row Var : Type*) where
  coeff : Matrix Row Var ℤ
  rhs : Row → ℤ

variable {Row Var : Type*} [Fintype Var]

namespace LPSystem

def matrix (P : LPSystem Row Var) : Matrix Row Var ℚ :=
  P.coeff.map (fun a => (a : ℚ))

def Feasible (P : LPSystem Row Var) (x : Var → ℚ) : Prop :=
  ∀ i, P.matrix.mulVec x i ≤ (P.rhs i : ℚ)

def Bounded (P : LPSystem Row Var) : Prop :=
  ∃ B : ℚ, ∀ x, P.Feasible x → ∀ j, |x j| ≤ B

instance [Fintype Row] (P : LPSystem Row Var) (x : Var → ℚ) : Decidable (P.Feasible x) :=
  inferInstanceAs (Decidable (∀ i, P.matrix.mulVec x i ≤ (P.rhs i : ℚ)))

/-- One common positive multiplier per row. -/
def rowScale (a : Var → ℚ) (b : ℚ) : ℕ :=
  b.den * ∏ j, (a j).den

theorem rowScale_pos (a : Var → ℚ) (b : ℚ) : 0 < rowScale a b :=
  Nat.mul_pos b.den_pos (Finset.prod_pos (fun j _ => (a j).den_pos))

/-- Integer encoding of a rational coefficient whose denominator divides `D`. -/
def scaleEntry (D : ℕ) (q : ℚ) : ℤ :=
  q.num * (D / q.den : ℕ)

theorem scaleEntry_cast {D : ℕ} (q : ℚ) (divides : q.den ∣ D) :
    ((scaleEntry D q : ℤ) : ℚ) = (D : ℚ) * q := by
  have multiple : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel divides
  have num : (q.num : ℚ) = q * (q.den : ℚ) :=
    (div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp q.num_div_den
  calc
    _ = (q.num : ℚ) * ((D / q.den : ℕ) : ℚ) := by rw [scaleEntry, Int.cast_mul, Int.cast_natCast]
    _ = ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) * q := by rw [num]; ring
    _ = _ := congrArg (· * q) multiple

def ofRational (A : Matrix Row Var ℚ) (b : Row → ℚ) : LPSystem Row Var where
  coeff i j := scaleEntry (rowScale (A i) (b i)) (A i j)
  rhs i := scaleEntry (rowScale (A i) (b i)) (b i)

theorem ofRational_coeff (A : Matrix Row Var ℚ) (b : Row → ℚ) (i : Row) (j : Var) :
    (((ofRational A b).coeff i j : ℤ) : ℚ) = (rowScale (A i) (b i) : ℚ) * A i j := by
  apply scaleEntry_cast
  exact (Finset.dvd_prod_of_mem (fun k => (A i k).den) (Finset.mem_univ j)).trans
    (dvd_mul_left _ _)

theorem ofRational_rhs (A : Matrix Row Var ℚ) (b : Row → ℚ) (i : Row) :
    (((ofRational A b).rhs i : ℤ) : ℚ) = (rowScale (A i) (b i) : ℚ) * b i := by
  apply scaleEntry_cast
  exact dvd_mul_right _ _

theorem ofRational_mulVec (A : Matrix Row Var ℚ) (b : Row → ℚ) (x : Var → ℚ) (i : Row) :
    (ofRational A b).matrix.mulVec x i = (rowScale (A i) (b i) : ℚ) * A.mulVec x i := by
  change (∑ j, (((ofRational A b).coeff i j : ℤ) : ℚ) * x j) = _
  simp_rw [ofRational_coeff, mul_assoc]
  exact (Finset.mul_sum ..).symm

theorem feasible_ofRational_iff (A : Matrix Row Var ℚ) (b : Row → ℚ) (x : Var → ℚ) :
    (ofRational A b).Feasible x ↔ StochasticGames.BoundedLinearProgram.Feasible A b x := by
  unfold Feasible StochasticGames.BoundedLinearProgram.Feasible
  apply forall_congr'
  intro i
  have pos : (0 : ℚ) < rowScale (A i) (b i) := by exact_mod_cast rowScale_pos (A i) (b i)
  rw [ofRational_mulVec, ofRational_rhs, mul_le_mul_iff_right₀ pos]

omit [Fintype Var] in
theorem prod_size_le (s : Finset Var) (a : Var → ℕ) :
    (∏ j ∈ s, a j).size ≤ 1 + ∑ j ∈ s, (a j).size := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h := StochasticGames.BinarySize.size_mul_le (a j) (∏ k ∈ s, a k)
    omega

theorem rowScale_size (a : Var → ℚ) (b : ℚ) :
    (rowScale a b).size ≤ 1 + b.den.size + ∑ j, (a j).den.size := by
  have h := StochasticGames.BinarySize.size_mul_le b.den (∏ j, (a j).den)
  have k := prod_size_le Finset.univ (fun j => (a j).den)
  unfold rowScale
  omega

theorem scaleEntry_size (D : ℕ) (q : ℚ) :
    (scaleEntry D q).natAbs.size ≤ q.num.natAbs.size + D.size := by
  unfold scaleEntry
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact (StochasticGames.BinarySize.size_mul_le _ _).trans
    (Nat.add_le_add_left (Nat.size_le_size (Nat.div_le_self D q.den)) _)

end LPSystem

end Kintali.LinearProgramming

-- Kintali.LinearProgramming.Bird
/-
# Integer determinant with stored intermediate matrices

Richard Bird's division-free recurrence, as verified in Mathlib, is evaluated
one table at a time. Each lookup in a stage reads a previously materialized
integer. The stage bound also bounds the intermediate sums in its two
dot products.
-/

namespace Kintali.LinearProgramming

open scoped BigOperators

namespace Bird

abbrev Table (n : ℕ) := Vector (Vector ℤ n) n

def tabulate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Table n :=
  Vector.ofFn fun i => Vector.ofFn (A i)

def entries {n : ℕ} (T : Table n) : Matrix (Fin n) (Fin n) ℤ :=
  .of fun i j => T[i.val][j.val]

@[simp] theorem entries_tabulate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    entries (tabulate A) = A := by
  ext i j
  simp [entries, tabulate]

def stages {n : ℕ} (A : Table n) : ℕ → Table n
  | 0 => A
  | t + 1 =>
    let F := stages A t
    tabulate (BirdDet.Spec.stepEntry (entries A) (entries F))

theorem stages_spec {n : ℕ} (A : Table n) (t : ℕ) :
    entries (stages A t) = (BirdDet.Spec.stepEntry (entries A))^[t] (entries A) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [stages, entries_tabulate, ih, Function.iterate_succ_apply']

theorem sum_bound {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℤ) {H : ℤ} (hn : 0 ≤ H)
    (bound : ∀ i, |f i| ≤ H) : |∑ i ∈ s, f i| ≤ (n : ℤ) * H := by
  calc
    _ ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ s, H := Finset.sum_le_sum fun i _ => bound i
    _ = (s.card : ℤ) * H := by simp
    _ ≤ _ := by
      have count : s.card ≤ n := by simpa using Finset.card_le_univ s
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) hn

theorem step_bound {n h b : ℕ} (A F : Matrix (Fin n) (Fin n) ℤ)
    (input : ∀ i j, |A i j| ≤ (h : ℤ)) (prior : ∀ i j, |F i j| ≤ (b : ℤ)) (i j : Fin n) :
    |BirdDet.Spec.stepEntry A F i j| ≤ ((2 * n * h * b : ℕ) : ℤ) := by
  rw [BirdDet.Spec.stepEntry_eq, Matrix.of_apply]
  have diagonal := sum_bound (Finset.Ioi i) _ (by positivity) (fun k => prior k k)
  have term (k : Fin n) : |F i k * A k j| ≤ (b : ℤ) * h := by
    rw [abs_mul]
    exact mul_le_mul (prior i k) (input k j) (abs_nonneg _) (by positivity)
  have row := sum_bound (Finset.Ioi i) _ (by positivity) term
  calc
    _ ≤ |(-∑ k ∈ Finset.Ioi i, F k k) * A i j| +
      |∑ k ∈ Finset.Ioi i, F i k * A k j| := abs_add_le ..
    _ ≤ ((n : ℤ) * b) * h + n * ((b : ℤ) * h) := by
      rw [abs_mul, abs_neg]
      exact add_le_add (mul_le_mul diagonal (input i j) (abs_nonneg _) (by positivity)) row
    _ = _ := by push_cast; ring

theorem stages_bound {n h : ℕ} (A : Table n) (input : ∀ i j, |entries A i j| ≤ (h : ℤ))
    (t : ℕ) (i j : Fin n) :
    |entries (stages A t) i j| ≤ (((2 * n * h) ^ t * h : ℕ) : ℤ) := by
  induction t generalizing i j with
  | zero => simpa [stages] using input i j
  | succ t ih =>
    rw [stages, entries_tabulate]
    apply (step_bound _ _ input ih i j).trans
    apply le_of_eq
    push_cast
    rw [pow_succ]
    ring

end Bird

/-- Integer determinant computed from stored Bird tables. -/
def determinant : {n : ℕ} → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | t + 1, A => (-1 : ℤ) ^ t * Bird.entries (Bird.stages (Bird.tabulate A) t) 0 0

@[simp] theorem determinant_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    determinant A = A.det := by
  rw [LPBird.det_eq_spec]
  cases n with
  | zero => simp [determinant]
  | succ t =>
    rw [determinant, Bird.stages_spec, Bird.entries_tabulate, BirdDet.Spec.birdDetSpec_succ]

end Kintali.LinearProgramming

-- Kintali.LinearProgramming.BasisSearch
/-
# Exact solution by basis enumeration

A bounded nonempty system has a point determined by independent tight rows.
The executable solver visits all row selections and tests each nonsingular
Cramer solution. The list has `m ^ n` entries for `m` rows and `n` unknowns.
This is a total exact reference implementation for the LP call in §3 of
Kintali's paper. Polynomial-time decision requires another algorithm.
-/

namespace Kintali.LinearProgramming

open scoped BigOperators
open StochasticGames

def rowSelections (m : ℕ) : (n : ℕ) → List (Fin n → Fin m)
  | 0 => [fun i => i.elim0]
  | n + 1 => (List.finRange m).flatMap fun i =>
    (rowSelections m n).map (Fin.cons i)

theorem mem_rowSelections {m n : ℕ} (rows : Fin n → Fin m) : rows ∈ rowSelections m n := by
  induction n with
  | zero =>
    rw [rowSelections, List.mem_singleton]
    funext i
    exact i.elim0
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨rows 0, List.mem_finRange _, List.mem_map.mpr ⟨Fin.tail rows, ih _, ?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem length_rowSelections (m n : ℕ) : (rowSelections m n).length = m ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [rowSelections, List.length_flatMap, ih, pow_succ, Nat.mul_comm]

namespace LPSystem

variable {m n : ℕ} (P : LPSystem (Fin m) (Fin n))

def basisMatrix (rows : Fin n → Fin m) : Matrix (Fin n) (Fin n) ℤ :=
  P.coeff.submatrix rows id

def basisPoint (rows : Fin n → Fin m) (den : ℤ) : Fin n → ℚ :=
  fun j => Rat.divInt (determinant ((P.basisMatrix rows).updateCol j (P.rhs ∘ rows))) den

def checkedBasis (rows : Fin n → Fin m) : Option (Fin n → ℚ) :=
  let den := determinant (P.basisMatrix rows)
  if den = 0 then none else
    let x := P.basisPoint rows den
    if P.Feasible x then some x else none

/-- Enumerate the row selections until one supplies a feasible point. -/
def solve : Option (Fin n → ℚ) :=
  (rowSelections m n).findSome? P.checkedBasis

theorem checkedBasis_spec {rows : Fin n → Fin m} {x : Fin n → ℚ}
    (hit : P.checkedBasis rows = some x) :
    determinant (P.basisMatrix rows) ≠ 0 ∧ P.Feasible x ∧
      x = P.basisPoint rows (determinant (P.basisMatrix rows)) := by
  unfold checkedBasis at hit
  dsimp only at hit
  split at hit
  · contradiction
  · rename_i den
    split at hit
    · rename_i feasible
      cases hit
      exact ⟨den, feasible, rfl⟩
    · contradiction

theorem solve_sound {x : Fin n → ℚ} (hit : P.solve = some x) : P.Feasible x := by
  obtain ⟨rows, _, h⟩ := List.exists_of_findSome?_eq_some hit
  exact (P.checkedBasis_spec h).2.1

private theorem exists_checkedBasis (bounded : P.Bounded) {x : Fin n → ℚ}
    (feasible : P.Feasible x) : ∃ rows y, P.checkedBasis rows = some y := by
  obtain ⟨y, hy, _, kernel⟩ := BoundedLinearProgram.exists_tight_point
    P.matrix (fun i => (P.rhs i : ℚ)) bounded 0 feasible
  obtain ⟨rows, active, regular⟩ := TightRows.exists_active_nonsingular_submatrix _ _ kernel
  let M := P.basisMatrix rows
  let b := P.rhs ∘ rows
  have den : M.det ≠ 0 := by
    intro zero
    apply regular
    change ((Int.castRingHom ℚ).mapMatrix M).det = 0
    rw [← (Int.castRingHom ℚ).map_det, zero, map_zero]
  have tight : ((Int.castRingHom ℚ).mapMatrix M).mulVec (fun j => (1 : ℚ) * y j) =
      (fun i => (b i : ℚ)) := by
    simp only [one_mul]
    funext i
    exact (BoundedLinearProgram.mem_tightRows _ _ _ _).mp (active i)
  have point : P.basisPoint rows (determinant M) = y := by
    funext j
    have idn := DeterminantGap.cramer_scaled_coordinate M b (1 : ℚ) y tight j
    simp only [one_mul] at idn
    change Rat.divInt (determinant (M.updateCol j b)) (determinant M) = _
    rw [determinant_eq, determinant_eq, Rat.divInt_eq_div, div_eq_iff (Int.cast_ne_zero.mpr den)]
    rw [mul_comm, idn, Matrix.cramer_apply]
  refine ⟨rows, y, ?_⟩
  change (if determinant M = 0 then none else
    if P.Feasible (P.basisPoint rows (determinant M)) then some _ else none) = some y
  have feasibleY : P.Feasible y := hy
  rw [ite_eq_right (by simpa using den), point, ite_eq_left feasibleY]

/-- On bounded systems the negative answer certifies infeasibility. -/
theorem solve_eq_none_iff (bounded : P.Bounded) : P.solve = none ↔ ¬ ∃ x, P.Feasible x := by
  constructor
  · intro miss feasible
    obtain ⟨x, hx⟩ := feasible
    obtain ⟨rows, y, hit⟩ := P.exists_checkedBasis bounded hx
    have failure := List.findSome?_eq_none_iff.mp miss rows (mem_rowSelections _)
    rw [hit] at failure
    contradiction
  · intro empty
    cases h : P.solve with
    | none => rfl
    | some x => exact (empty ⟨x, P.solve_sound h⟩).elim

theorem solve_isSome_iff (bounded : P.Bounded) : P.solve.isSome ↔ ∃ x, P.Feasible x := by
  rw [Option.isSome_iff_ne_none, ne_eq, P.solve_eq_none_iff bounded]
  exact Classical.not_not

end LPSystem

end Kintali.LinearProgramming

-- Kintali.LinearProgramming.Bounds
/-
# Binary length of a feasible basis solution

Both determinants in a Cramer coordinate have magnitude at most `n! * h^n`
when the integer coefficients and right-hand sides have magnitude at most `h`.
Reduction to lowest terms preserves the bounds.
-/

namespace Kintali.LinearProgramming

open StochasticGames

def minorBound (n h : ℕ) : ℕ := n.factorial * h ^ n

theorem minorBound_pos {h : ℕ} (n : ℕ) (positive : 0 < h) : 0 < minorBound n h :=
  Nat.mul_pos n.factorial_pos (Nat.pow_pos positive)

theorem power_size_le (a n : ℕ) : (a ^ n).size ≤ 1 + n * a.size := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    have h := BinarySize.size_mul_le (a ^ n) a
    omega

theorem minorBound_size (n h : ℕ) :
    (minorBound n h).size ≤ 1 + n * (n.size + h.size) := by
  have bound : minorBound n h ≤ (n * h) ^ n := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ n.factorial_le_pow
  exact ((Nat.size_le_size bound).trans (power_size_le _ _)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left n (BinarySize.size_mul_le n h)) _)

theorem determinant_natAbs_le {n h : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (entries : ∀ i j, |M i j| ≤ (h : ℤ)) : (determinant M).natAbs ≤ minorBound n h := by
  have bound := DeterminantGap.det_abs_le_of_entries M (h : ℤ) entries
  rw [determinant_eq]
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  simpa [minorBound] using bound

theorem divInt_parts_le (p d : ℤ) (hd : d ≠ 0) :
    (Rat.divInt p d).num.natAbs ≤ p.natAbs ∧ (Rat.divInt p d).den ≤ d.natAbs := by
  let q := Rat.divInt p d
  obtain ⟨c, hc, hd'⟩ := Rat.num_den_mk (q := q) hd rfl
  have hc0 : c ≠ 0 := by
    intro zero
    exact hd (by simpa [zero] using hd')
  have pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc0
  have num := congrArg Int.natAbs hc
  have den := congrArg Int.natAbs hd'
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at num den
  change q.num.natAbs ≤ _ ∧ q.den ≤ _
  exact ⟨num ▸ Nat.le_mul_of_pos_left _ pos, den ▸ Nat.le_mul_of_pos_left _ pos⟩

namespace LPSystem

variable {m n : ℕ} (P : LPSystem (Fin m) (Fin n))

/-- A bound on the signed magnitude of every stored integer. -/
def HeightAtMost (h : ℕ) : Prop :=
  (∀ i j, |P.coeff i j| ≤ (h : ℤ)) ∧ (∀ i, |P.rhs i| ≤ (h : ℤ))

theorem solve_coordinate_size {x : Fin n → ℚ} {h : ℕ}
    (hit : P.solve = some x) (height : P.HeightAtMost h) (j : Fin n) :
    (x j).num.natAbs.size ≤ 1 + n * (n.size + h.size) ∧
    (x j).den.size ≤ 1 + n * (n.size + h.size) := by
  obtain ⟨rows, _, accepted⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨nonzero, _, rfl⟩ := P.checkedBasis_spec accepted
  let M := P.basisMatrix rows
  let num := determinant (M.updateCol j (P.rhs ∘ rows))
  let den := determinant M
  have denBound : den.natAbs ≤ minorBound n h :=
    determinant_natAbs_le M (fun i k => height.1 (rows i) k)
  have numBound : num.natAbs ≤ minorBound n h := by
    apply determinant_natAbs_le
    intro i k
    rw [Matrix.updateCol_apply]
    split
    · exact height.2 (rows i)
    · exact height.1 (rows i) k
  have bounds := divInt_parts_le num den nonzero
  exact ⟨(Nat.size_le_size (bounds.1.trans numBound)).trans (minorBound_size ..),
    (Nat.size_le_size (bounds.2.trans denBound)).trans (minorBound_size ..)⟩

end LPSystem

end Kintali.LinearProgramming

-- Kintali.LinearProgramming.Rounding
/-
# Recovering exact feasibility from a supplied approximate point

A pivot selects some nearly tight equations. Its integer matrix lifts their
slacks to a correction of the variables, with one integer denominator.
For a represented row, the residual after that correction times the pivot
denominator is an integer. The gap bound forces that integer to vanish.
Rows separated from zero stay feasible under the same correction.
-/

namespace Kintali.LinearProgramming

open scoped BigOperators

variable {m n k : ℕ}

namespace LPSystem

def slack (P : LPSystem (Fin m) (Fin n)) (x : Fin n → ℚ) (i : Fin m) : ℚ :=
  (P.rhs i : ℚ) - P.matrix.mulVec x i

theorem feasible_iff_slack (P : LPSystem (Fin m) (Fin n)) (x : Fin n → ℚ) :
    P.Feasible x ↔ ∀ i, 0 ≤ P.slack x i := by
  simp [Feasible, slack]

end LPSystem

/-- For a square minor this is the adjugate inserted at the pivot columns.
The rank-zero pivot uses the empty matrix and denominator one. -/
structure Pivot (m n k : ℕ) where
  rows : Fin k → Fin m
  lift : Matrix (Fin n) (Fin k) ℤ
  den : ℤ

namespace Pivot

variable (q : Pivot m n k) (P : LPSystem (Fin m) (Fin n))

def weights : Matrix (Fin m) (Fin k) ℤ := P.coeff * q.lift

def Represents (i : Fin m) : Prop :=
  ∀ j, q.den * P.coeff i j = (q.weights P * P.coeff.submatrix q.rows id) i j

def repair (x : Fin n → ℚ) : Fin n → ℚ :=
  x + (q.den : ℚ)⁻¹ •
    ((q.lift.map (Int.castRingHom ℚ)).mulVec (fun t => P.slack x (q.rows t)))

private theorem movement (x : Fin n → ℚ) (i : Fin m) :
    P.slack x i - P.slack (q.repair P x) i =
    ((q.weights P).map (Int.castRingHom ℚ)).mulVec (fun t => P.slack x (q.rows t)) i /
      (q.den : ℚ) := by
  rw [LPSystem.slack, LPSystem.slack, repair, Matrix.mulVec_add, Pi.add_apply,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec]
  change _ = ((P.coeff * q.lift).map (Int.castRingHom ℚ)).mulVec _ i / _
  rw [Matrix.map_mul]
  rw [show P.matrix = P.coeff.map (Int.castRingHom ℚ) from rfl]
  ring

private theorem weighted_row_value {i : Fin m} (represented : q.Represents P i) (x : Fin n → ℚ) :
    (q.den : ℚ) * P.matrix.mulVec x i =
      ((q.weights P).map (Int.castRingHom ℚ)).mulVec
        (fun t => P.matrix.mulVec x (q.rows t)) i := by
  let C := (q.weights P).map (Int.castRingHom ℚ)
  let T := (P.coeff.submatrix q.rows id).map (Int.castRingHom ℚ)
  have rows : (q.den : ℚ) • P.matrix i = (C * T) i := by
    funext j
    change (Int.castRingHom ℚ) q.den * (Int.castRingHom ℚ) (P.coeff i j) =
      ((q.weights P).map (Int.castRingHom ℚ) *
        (P.coeff.submatrix q.rows id).map (Int.castRingHom ℚ)) i j
    rw [← map_mul, ← RingHom.map_matrix_mul]
    exact congrArg _ (represented j)
  calc
    _ = ((q.den : ℚ) • P.matrix i) ⬝ᵥ x := (smul_dotProduct ..).symm
    _ = (C * T).mulVec x i := congrArg (· ⬝ᵥ x) rows
    _ = _ := congrFun (Matrix.mulVec_mulVec x C T).symm i

/-- The variables outside the pivot can have arbitrary rational denominators.
For a represented row they cancel from the residual. -/
theorem integral_residual {i : Fin m} (represented : q.Represents P i) (nonzero : q.den ≠ 0)
    (x : Fin n → ℚ) :
    ∃ z : ℤ, (q.den : ℚ) * P.slack (q.repair P x) i = (z : ℚ) := by
  let C := (q.weights P).map (Int.castRingHom ℚ)
  let b := P.rhs ∘ q.rows
  let u := fun t => P.matrix.mulVec x (q.rows t)
  have den : (q.den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr nonzero
  have changeRow := (eq_div_iff den).mp (q.movement P x i)
  have residuals : (fun t => P.slack x (q.rows t)) = (fun t => (b t : ℚ)) - u := rfl
  rw [residuals, Matrix.mulVec_sub, Pi.sub_apply] at changeRow
  have rowValue := q.weighted_row_value P represented x
  refine ⟨q.den * P.rhs i - (q.weights P).mulVec b i, ?_⟩
  have intValue := (Int.castRingHom ℚ).map_mulVec (q.weights P) b i
  rw [Int.cast_sub, Int.cast_mul]
  change (((q.weights P).mulVec b i : ℤ) : ℚ) = C.mulVec (fun t => (b t : ℚ)) i at intValue
  rw [intValue]
  unfold LPSystem.slack at changeRow ⊢
  dsimp only [u, b, Function.comp_apply] at changeRow
  change _ = (q.den : ℚ) * (P.rhs i : ℚ) - C.mulVec (fun t => (P.rhs (q.rows t) : ℚ)) i
  change (q.den : ℚ) * _ = C.mulVec _ i at rowValue
  change (_ - _) * _ = C.mulVec _ i - C.mulVec _ i at changeRow
  linarith only [changeRow, rowValue]

private theorem abs_dot_le {s : ℕ} (a v : Fin s → ℚ) {H E : ℚ} (hn : 0 ≤ H)
    (ha : ∀ j, |a j| ≤ H) (hv : ∀ j, |v j| ≤ E) :
    |a ⬝ᵥ v| ≤ (s : ℚ) * H * E := by
  calc
    _ ≤ ∑ j, |a j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin s, H * E := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (ha j) (hv j) (abs_nonneg _) hn
    _ = _ := by simp [mul_assoc]

theorem movement_bound (x : Fin n → ℚ) (i : Fin m) {h g : ℕ} {a : ℚ}
    (nonzero : q.den ≠ 0) (coeff : ∀ r j, |P.coeff r j| ≤ (h : ℤ))
    (liftBound : ∀ j t, |q.lift j t| ≤ (g : ℤ)) (near : ∀ t, |P.slack x (q.rows t)| ≤ a) :
    |P.slack x i - P.slack (q.repair P x) i| ≤ ((k * n * h * g : ℕ) : ℚ) * a := by
  let C := (q.weights P).map (Int.castRingHom ℚ)
  have weight (t : Fin k) : |C i t| ≤ (n : ℚ) * h * g := by
    change |(P.coeff * q.lift).map (Int.castRingHom ℚ) i t| ≤ _
    rw [Matrix.map_mul]
    exact abs_dot_le _ _ (by positivity)
      (fun j => by change |((P.coeff i j : ℤ) : ℚ)| ≤ _; exact_mod_cast coeff i j)
      (fun j => by change |((q.lift j t : ℤ) : ℚ)| ≤ _; exact_mod_cast liftBound j t)
  have total := abs_dot_le (C i) _ (by positivity) weight near
  have one : (1 : ℚ) ≤ |(q.den : ℚ)| := by exact_mod_cast Int.one_le_abs nonzero
  rw [q.movement, abs_div]
  refine (div_le_self (abs_nonneg _) one).trans ?_
  change |C i ⬝ᵥ (fun j => P.slack x (q.rows j))| ≤ ((k * n * h * g : ℕ) : ℚ) * a
  push_cast
  simpa only [mul_assoc] using total

/-- At the chosen slack gap, the projected point satisfies every inequality. -/
theorem repair_feasible (x : Fin n → ℚ) {h g : ℕ} {a : ℚ}
    (nonzero : q.den ≠ 0) (coeff : ∀ r j, |P.coeff r j| ≤ (h : ℤ))
    (liftBound : ∀ j t, |q.lift j t| ≤ (g : ℤ)) (denBound : |q.den| ≤ (g : ℤ))
    (near : ∀ t, |P.slack x (q.rows t)| ≤ a)
    (cover : ∀ i, |P.slack x i| ≤ a → q.Represents P i)
    (separated : ∀ i, |P.slack x i| ≤ a ∨ ((k * n * h * g : ℕ) : ℚ) * a ≤ P.slack x i)
    (tiny : (g : ℚ) * (a + ((k * n * h * g : ℕ) : ℚ) * a) < 1) :
    P.Feasible (q.repair P x) := by
  rw [LPSystem.feasible_iff_slack]
  intro i
  let s := P.slack x i
  let t := P.slack (q.repair P x) i
  let L : ℚ := (k * n * h * g : ℕ)
  have changeRow : |s - t| ≤ L * a := q.movement_bound P x i nonzero coeff liftBound near
  rcases separated i with close | far
  · obtain ⟨z, hz⟩ := q.integral_residual P (cover i close) nonzero x
    have ht : |t| ≤ a + L * a := by
      have triangle := abs_add_le s (t - s)
      rw [show s + (t - s) = t by ring, abs_sub_comm t s] at triangle
      exact triangle.trans (add_le_add close changeRow)
    have hd : |(q.den : ℚ)| ≤ (g : ℚ) := by exact_mod_cast denBound
    have hzlt : |(z : ℚ)| < 1 := by
      rw [← hz, abs_mul]
      exact (mul_le_mul hd ht (abs_nonneg _) (by positivity)).trans_lt tiny
    have z0 : z = 0 := by
      by_contra nz
      have ge : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs nz
      linarith
    rw [z0, Int.cast_zero] at hz
    exact le_of_eq ((mul_eq_zero.mp hz).resolve_left (Int.cast_ne_zero.mpr nonzero)).symm
  · exact sub_nonpos.mp (by linarith only [le_abs_self (s - t), changeRow, far] : 0 - t ≤ 0)

end Pivot

end Kintali.LinearProgramming

-- Kintali.LinearProgramming.SlackWindow
/- # Selecting an empty interval among the row slacks

There are `m+1` disjoint intervals and `m` rows. The selection scans their
endpoints and handles ties using an open lower and a closed upper endpoint.
The inverse starting precision has polynomial binary length.
-/

namespace Kintali.LinearProgramming

namespace SlackWindow

variable {m n k h : ℕ}

def lower (e K : ℚ) (l : ℕ) : ℚ := e * K ^ l

def Empty (s : Fin m → ℚ) (e K : ℚ) (l : Fin (m + 1)) : Prop :=
  ∀ i, ¬(lower e K l < s i ∧ s i ≤ lower e K (l + 1))

instance (s : Fin m → ℚ) (e K : ℚ) (l : Fin (m + 1)) : Decidable (Empty s e K l) :=
  inferInstanceAs (Decidable (∀ i, ¬(lower e K l < s i ∧ s i ≤ lower e K (l + 1))))

theorem exists_empty (s : Fin m → ℚ) {e K : ℚ} (epos : 0 ≤ e) (Klarge : 1 ≤ K) :
    ∃ l, Empty s e K l := by
  classical
  by_contra! busy
  have occupied (l : Fin (m + 1)) : ∃ i, lower e K l < s i ∧ s i ≤ lower e K (l + 1) := by
    by_contra none
    exact busy l (fun i pair => none ⟨i, pair⟩)
  choose i hi using occupied
  have ordered {a b : Fin (m + 1)} (ab : a < b) : i a ≠ i b := by
    intro eq
    have mono : lower e K (a + 1) ≤ lower e K b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Klarge (show a.val + 1 ≤ b.val from ab)) epos
    have left := (hi b).1
    rw [← eq] at left
    exact (not_lt_of_ge ((hi a).2.trans mono)) left
  have inj : Function.Injective i := by
    intro a b eq
    rcases lt_trichotomy a b with h | h | h
    · exact (ordered h eq).elim
    · exact h
    · exact (ordered h eq.symm).elim
  have more := Fintype.card_le_of_injective i inj
  simp at more

def select (s : Fin m → ℚ) (e K : ℚ) : Fin (m + 1) :=
  ((List.finRange (m + 1)).find? fun l => decide (Empty s e K l)).getD 0

theorem select_empty (s : Fin m → ℚ) {e K : ℚ} (epos : 0 ≤ e) (Klarge : 1 ≤ K) :
    Empty s e K (select s e K) := by
  obtain ⟨l, hl⟩ := exists_empty s epos Klarge
  unfold select
  cases opt : (List.finRange (m + 1)).find? (fun l => decide (Empty s e K l)) with
  | none =>
    have hn := List.find?_eq_none.mp opt l (List.mem_finRange _)
    simp [hl] at hn
  | some w =>
    have good : decide (Empty s e K w) = true := List.find?_some (p := fun l => decide (Empty s e K l)) opt
    exact of_decide_eq_true good

/-- A uniform cofactor bound, valid for all pivot sizes up to `n`. -/
def height (n h : ℕ) : ℕ := minorBound (n + 1) h

def amplification (n h : ℕ) : ℕ := n * n * h * height n h

def radix (n h : ℕ) : ℕ := amplification n h + 2

def divisor (m n h : ℕ) : ℕ := height n h * radix n h ^ (m + 1)

def precision (m n h : ℕ) : ℚ := 1 / (divisor m n h : ℚ)

theorem divisor_pos (m n : ℕ) {h : ℕ} (positive : 0 < h) : 0 < divisor m n h :=
  Nat.mul_pos (minorBound_pos _ positive) (Nat.pow_pos (by simp [radix]))

theorem precision_pos (m n : ℕ) {h : ℕ} (positive : 0 < h) : 0 < precision m n h := by
  exact one_div_pos.mpr (by exact_mod_cast divisor_pos m n positive)

theorem separated (s : Fin m → ℚ) {e K : ℚ} (epos : 0 ≤ e) (Klarge : 1 ≤ K)
    (near : ∀ i, -e ≤ s i) (l : Fin (m + 1)) (empty : Empty s e K l) (i : Fin m) :
    |s i| ≤ lower e K l ∨ K * lower e K l < s i := by
  have grow : e ≤ lower e K l := by
    simpa [lower] using mul_le_mul_of_nonneg_left (one_le_pow₀ Klarge (n := (l : ℕ))) epos
  by_cases small : s i ≤ lower e K l
  · exact Or.inl (abs_le.mpr ⟨(neg_le_neg grow).trans (near i), small⟩)
  · right
    have out : lower e K (l + 1) < s i := lt_of_not_ge (fun le => empty i ⟨lt_of_not_ge small, le⟩)
    simpa [lower, pow_succ, mul_assoc, mul_left_comm, mul_comm] using out

theorem tiny (m n : ℕ) {h : ℕ} (positive : 0 < h) (l : Fin (m + 1)) :
    (height n h : ℚ) *
      (lower (precision m n h) (radix n h) l +
        (amplification n h : ℚ) * lower (precision m n h) (radix n h) l) < 1 := by
  let H : ℚ := height n h
  let K : ℚ := radix n h
  let e := precision m n h
  have Hp : 0 < H := by
    change (0 : ℚ) < (minorBound (n + 1) h : ℚ)
    exact_mod_cast minorBound_pos (n + 1) positive
  have Klarge : 1 ≤ K := by
    change (1 : ℚ) ≤ ((amplification n h + 2 : ℕ) : ℚ)
    exact_mod_cast (show 1 ≤ amplification n h + 2 by omega)
  have Kp : 0 < K := by linarith
  have ep : 0 < e := precision_pos m n positive
  have gap : 1 + (amplification n h : ℚ) < K := by dsimp [K, radix]; push_cast; linarith
  have geometric : (K ^ (l : ℕ)) ≤ K ^ m := pow_le_pow_right₀ Klarge (by omega)
  have last : H * K * (e * K ^ m) = 1 := by
    dsimp [e, precision, divisor, H, K]
    push_cast
    rw [pow_succ]
    field_simp [ne_of_gt (show (0 : ℚ) < height n h from Hp),
      ne_of_gt (show (0 : ℚ) < radix n h from Kp)]
  change H * (e * K ^ (l : ℕ) + (amplification n h : ℚ) * (e * K ^ (l : ℕ))) < 1
  calc
    _ = H * (1 + (amplification n h : ℚ)) * (e * K ^ (l : ℕ)) := by ring
    _ < H * K * (e * K ^ (l : ℕ)) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left gap Hp) (mul_pos ep (pow_pos Kp _))
    _ ≤ H * K * (e * K ^ m) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left geometric ep.le) (mul_nonneg Hp.le Kp.le)
    _ = 1 := last

theorem divisor_size (m n h : ℕ) :
    (divisor m n h).size ≤ (height n h).size + (1 + (m + 1) * (radix n h).size) :=
  (StochasticGames.BinarySize.size_mul_le _ _).trans
    (Nat.add_le_add_left (power_size_le _ _) _)

end SlackWindow

end Kintali.LinearProgramming

-- Kintali.LinearProgramming.BorderMinor
/- # Bordered minors and pivot selection

Extending a nonsingular pivot with one more row and one more column tests the
corresponding residual coefficient. A Cramer identity computes the bordered
determinant, including when the starting minor has dimension zero.
-/

namespace Kintali.LinearProgramming

open scoped BigOperators

namespace Border

variable {k : ℕ}

def matrix (w : ℤ) (v u : Fin k → ℤ) (M : Matrix (Fin k) (Fin k) ℤ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  .of (Fin.cons (Fin.cons w v) (fun i => Fin.cons (u i) (M i)))

private theorem updateCol_mulVec (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (z : Fin (k + 1) → ℤ) :
    (B.updateCol 0 (B.mulVec z)).det = B.det * z 0 := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

private theorem single_column (w : ℤ) (v u : Fin k → ℤ) (M : Matrix (Fin k) (Fin k) ℤ)
    (r : ℤ) :
    ((matrix w v u M).updateCol 0 (Fin.cons r 0)).det = r * M.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [matrix, Matrix.submatrix]
  exact Or.inl rfl

/-- The Schur complement numerator of the integer pivot. -/
theorem det_matrix (w : ℤ) (v u : Fin k → ℤ) (M : Matrix (Fin k) (Fin k) ℤ)
    (nonzero : M.det ≠ 0) :
    (matrix w v u M).det = w * M.det - v ⬝ᵥ (M.adjugate.mulVec u) := by
  let B := matrix w v u M
  let z : Fin (k + 1) → ℤ := Fin.cons M.det (-(M.adjugate.mulVec u))
  let r := w * M.det - v ⬝ᵥ (M.adjugate.mulVec u)
  have image : B.mulVec z = Fin.cons r 0 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (∑ l, (Fin.cons w v : Fin (k + 1) → ℤ) l * z l) = r
      rw [Fin.sum_univ_succ]
      simp [z, r, dotProduct, sub_eq_add_neg]
    · have annihilate (j : Fin k) : M.mulVec (M.adjugate.mulVec u) j = M.det * u j := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
        rfl
      change (∑ l, (Fin.cons (u j) (M j) : Fin (k + 1) → ℤ) l * z l) = 0
      rw [Fin.sum_univ_succ]
      simp only [z, Fin.cons_zero, Fin.cons_succ, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      change u j * M.det + -M.mulVec (M.adjugate.mulVec u) j = _
      rw [annihilate, mul_comm]
      ring
  have identity := updateCol_mulVec B z
  rw [image, single_column] at identity
  exact mul_right_cancel₀ nonzero identity.symm

end Border

end Kintali.LinearProgramming

-- Kintali.LinearProgramming.PivotSelection
/-
# Constructing a pivot by single-row, single-column extensions

Start with the empty nonsingular minor. Test each selected row together with
each column for a nonsingular border. Every successful extension increases
the rank. At termination the bordered determinant identity shows that all
selected rows are represented by the lifted adjugate.
-/

namespace Kintali.LinearProgramming

open scoped BigOperators

variable {m n : ℕ}

structure Minor (m n : ℕ) where
  rank : ℕ
  rows : Fin rank → Fin m
  cols : Fin rank → Fin n

namespace Minor

def empty (m n : ℕ) : Minor m n := ⟨0, Fin.elim0, Fin.elim0⟩

def matrix (s : Minor m n) (P : LPSystem (Fin m) (Fin n)) :
    Matrix (Fin s.rank) (Fin s.rank) ℤ := P.coeff.submatrix s.rows s.cols

def extend (s : Minor m n) (i : Fin m) (j : Fin n) : Minor m n :=
  ⟨s.rank + 1, Fin.cons i s.rows, Fin.cons j s.cols⟩

theorem rank_le (s : Minor m n) (P : LPSystem (Fin m) (Fin n)) (reg : (s.matrix P).det ≠ 0) :
    s.rank ≤ n := by
  have inject : Function.Injective s.cols := by
    intro a b eq
    by_contra ne
    exact reg (Matrix.det_zero_of_column_eq ne (fun t => congrArg (P.coeff (s.rows t)) eq))
  simpa using Fintype.card_le_of_injective s.cols inject

def pairs (m n : ℕ) : List (Fin m × Fin n) := (List.finRange m).product (List.finRange n)

theorem pair_mem (p : Fin m × Fin n) : p ∈ pairs m n := by
  obtain ⟨i,j⟩ := p
  simp [pairs]

theorem pairs_length (m n : ℕ) : (pairs m n).length = m * n :=
  (List.length_product (List.finRange m) (List.finRange n)).trans (by simp)

def next? (s : Minor m n) (P : LPSystem (Fin m) (Fin n)) (active : Fin m → Bool) :
    Option (Fin m × Fin n) :=
  (pairs m n).find? fun p =>
    active p.1 && decide (determinant ((s.extend p.1 p.2).matrix P) ≠ 0)

theorem next_spec {s : Minor m n} {P : LPSystem (Fin m) (Fin n)} {active : Fin m → Bool}
    {p : Fin m × Fin n} (found : s.next? P active = some p) :
    active p.1 = true ∧ ((s.extend p.1 p.2).matrix P).det ≠ 0 := by
  have check := List.find?_some (p := fun t : Fin m × Fin n =>
    active t.1 && decide (determinant ((s.extend t.1 t.2).matrix P) ≠ 0)) found
  simpa using check

def Maximal (s : Minor m n) (P : LPSystem (Fin m) (Fin n)) (active : Fin m → Bool) : Prop :=
  ∀ i, active i = true → ∀ j, ((s.extend i j).matrix P).det = 0

theorem no_next {s : Minor m n} {P : LPSystem (Fin m) (Fin n)} {active : Fin m → Bool}
    (noneLeft : s.next? P active = none) : s.Maximal P active := by
  intro i inSet j
  have rejected := List.find?_eq_none.mp noneLeft (i,j) (pair_mem _)
  simpa [inSet] using rejected

def grow (P : LPSystem (Fin m) (Fin n)) (active : Fin m → Bool) :
    ℕ → Minor m n → Minor m n
  | 0, s => s
  | t + 1, s => match s.next? P active with
    | none => s
    | some (i,j) => grow P active t (s.extend i j)

private theorem grow_spec (P : LPSystem (Fin m) (Fin n)) (active : Fin m → Bool)
    (fuel : ℕ) (s : Minor m n) (regular : (s.matrix P).det ≠ 0)
    (selected : ∀ t, active (s.rows t) = true) (enough : n ≤ s.rank + fuel) :
    let r := grow P active fuel s
    (r.matrix P).det ≠ 0 ∧ (∀ t, active (r.rows t) = true) ∧ r.Maximal P active := by
  induction fuel generalizing s with
  | zero =>
    refine ⟨regular, selected, fun i _ j => ?_⟩
    by_contra nz
    have count := (s.extend i j).rank_le P nz
    change s.rank + 1 ≤ n at count
    omega
  | succ t ih =>
    rw [grow]
    cases found : s.next? P active with
    | none => exact ⟨regular, selected, no_next found⟩
    | some p =>
      obtain ⟨i,j⟩ := p
      obtain ⟨on, nz⟩ := next_spec found
      exact ih _ nz (fun k => Fin.cases on (fun l => selected l) k)
        (show n ≤ s.rank + 1 + t by omega)

def choose (P : LPSystem (Fin m) (Fin n)) (active : Fin m → Bool) : Minor m n :=
  grow P active n (empty m n)

theorem choose_spec (P : LPSystem (Fin m) (Fin n)) (active : Fin m → Bool) :
    let s := choose P active
    (s.matrix P).det ≠ 0 ∧ (∀ t, active (s.rows t) = true) ∧ s.Maximal P active :=
  grow_spec P active n _ (by simp [empty, matrix]) (fun t => t.elim0) (by simp [empty])

def selector (s : Minor m n) : Matrix (Fin n) (Fin s.rank) ℤ :=
  .of fun j t => if s.cols t = j then 1 else 0

theorem mul_selector (s : Minor m n) (P : LPSystem (Fin m) (Fin n)) :
    P.coeff * s.selector = P.coeff.submatrix id s.cols := by
  ext i t
  simp [Matrix.mul_apply, selector, mul_ite]

def adjugate {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  .of fun i j => determinant (M.updateRow j (Pi.single i 1))

@[simp] theorem adjugate_eq {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) : adjugate M = M.adjugate := by
  ext i j
  simp [adjugate, Matrix.adjugate_apply]

def pivot (s : Minor m n) (P : LPSystem (Fin m) (Fin n)) : Pivot m n s.rank where
  rows := s.rows
  lift := s.selector * adjugate (s.matrix P)
  den := determinant (s.matrix P)

theorem represented (s : Minor m n) (P : LPSystem (Fin m) (Fin n)) (active : Fin m → Bool)
    (regular : (s.matrix P).det ≠ 0) (terminal : s.Maximal P active) {i : Fin m}
    (inSet : active i = true) : (s.pivot P).Represents P i := by
  intro j
  let M := s.matrix P
  let v := fun t => P.coeff i (s.cols t)
  let u := fun t => P.coeff (s.rows t) j
  have block : (s.extend i j).matrix P = Border.matrix (P.coeff i j) v u M := by
    ext a b
    exact Fin.cases (Fin.cases rfl (fun _ => rfl) b)
      (fun _ => Fin.cases rfl (fun _ => rfl) b) a
  have identity : P.coeff i j * M.det - v ⬝ᵥ M.adjugate.mulVec u = 0 :=
    (Border.det_matrix (P.coeff i j) v u M regular).symm.trans
      ((congrArg Matrix.det block).symm.trans (terminal i inSet j))
  have weights : (s.pivot P).weights P = P.coeff.submatrix id s.cols * M.adjugate := by
    change P.coeff * (s.selector * adjugate M) = _
    rw [← Matrix.mul_assoc, s.mul_selector P, adjugate_eq]
  rw [weights, Matrix.mul_assoc]
  change determinant M * P.coeff i j =
    v ⬝ᵥ (fun t => (M.adjugate * P.coeff.submatrix s.rows id) t j)
  change determinant M * P.coeff i j = v ⬝ᵥ (M.adjugate.mulVec u)
  rw [determinant_eq, mul_comm]
  exact sub_eq_zero.mp identity

private theorem minorBound_le {a b h : ℕ} (le : a ≤ b) (hp : 0 < h) :
    minorBound a h ≤ minorBound b h :=
  Nat.mul_le_mul (Nat.factorial_le le) (Nat.pow_le_pow_right hp le)

theorem pivot_bounds (s : Minor m n) (P : LPSystem (Fin m) (Fin n)) {h : ℕ} (hp : 0 < h)
    (coeff : ∀ i j, |P.coeff i j| ≤ (h : ℤ)) (regular : (s.matrix P).det ≠ 0) :
    |(s.pivot P).den| ≤ (SlackWindow.height n h : ℤ) ∧
    ∀ j t, |(s.pivot P).lift j t| ≤ (SlackWindow.height n h : ℤ) := by
  let M := s.matrix P
  let d := s.rank
  have dn : d ≤ n := s.rank_le P regular
  have dh := minorBound_le (Nat.le_succ_of_le dn) hp
  have B (N : Matrix (Fin d) (Fin d) ℤ) (entries : ∀ i j, |N i j| ≤ (h : ℤ)) :
      |determinant N| ≤ (minorBound d h : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast determinant_natAbs_le _ entries
  refine ⟨(B M (fun i j => coeff _ _)).trans (by exact_mod_cast dh), ?_⟩
  have one : (1 : ℤ) ≤ h := by exact_mod_cast hp
  have adj (t l : Fin d) : |adjugate M t l| ≤ (minorBound d h : ℤ) := by
    apply B
    intro i j
    by_cases il : l = i
    · subst i
      by_cases tj : t = j <;> simp [Matrix.updateRow_apply, tj, one]
    · simpa [M, matrix, Matrix.updateRow_apply, il, Ne.symm il] using coeff (s.rows i) (s.cols j)
  intro j t
  have big : d * minorBound d h ≤ SlackWindow.height n h := by
    calc
      _ ≤ (n + 1) * minorBound n h :=
        Nat.mul_le_mul (Nat.le_succ_of_le dn) (minorBound_le dn hp)
      _ ≤ (n + 1) * minorBound n h * h := Nat.le_mul_of_pos_right _ hp
      _ = _ := by simp [SlackWindow.height, minorBound, Nat.factorial_succ, pow_succ, Nat.mul_assoc]
  change |∑ l, s.selector j l * adjugate M l t| ≤ _
  calc
    _ ≤ ∑ l, |s.selector j l * adjugate M l t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, (minorBound d h : ℤ) := Finset.sum_le_sum fun l _ => by
      by_cases hit : s.cols l = j
      · simpa [selector, hit] using adj l t
      · simp [selector, hit]
    _ = ((d * minorBound d h : ℕ) : ℤ) := by simp
    _ ≤ _ := by exact_mod_cast big

end Minor

end Kintali.LinearProgramming

-- Kintali.LinearProgramming.Recovery
/-
# Exact recovery of a supplied near-feasible point

`LPSystem.recover_feasible` is the main theorem. Its hypotheses are an
integer coefficient bound and an explicit residual bound at the supplied
rational point. The procedure searches slack intervals and bordered
minors, with no call to an LP solver.
-/

namespace Kintali.LinearProgramming.LPSystem

open SlackWindow

variable {m n : ℕ} (P : LPSystem (Fin m) (Fin n))

def cutoff (h : ℕ) (x : Fin n → ℚ) : ℚ :=
  let e := precision m n h
  let K : ℚ := radix n h
  lower e K (select (P.slack x) e K)

def nearlyTight (h : ℕ) (x : Fin n → ℚ) (i : Fin m) : Bool :=
  decide (|P.slack x i| ≤ P.cutoff h x)

def recover (h : ℕ) (x : Fin n → ℚ) : Fin n → ℚ :=
  ((Minor.choose P (P.nearlyTight h x)).pivot P).repair P x

theorem recover_feasible (h : ℕ) (x : Fin n → ℚ) (positive : 0 < h)
    (coeff : ∀ i j, |P.coeff i j| ≤ (h : ℤ))
    (approximate : ∀ i, -(precision m n h) ≤ P.slack x i) :
    P.Feasible (P.recover h x) := by
  let e := precision m n h
  let K : ℚ := radix n h
  let l := select (P.slack x) e K
  let a := lower e K l
  let g := height n h
  let s := Minor.choose P (P.nearlyTight h x)
  have ep : 0 < e := precision_pos m n positive
  have Kbig : 1 ≤ K := by
    change (1 : ℚ) ≤ ((amplification n h + 2 : ℕ) : ℚ)
    exact_mod_cast (show 1 ≤ amplification n h + 2 by omega)
  have an : 0 ≤ a := mul_nonneg ep.le (pow_nonneg (by linarith : 0 ≤ K) _)
  obtain ⟨reg, active, terminal⟩ := Minor.choose_spec P (P.nearlyTight h x)
  have regS : (s.matrix P).det ≠ 0 := reg
  obtain ⟨dBound, liftBound⟩ := s.pivot_bounds P positive coeff regS
  have count := s.rank_le P regS
  have le : s.rank * n * h * g ≤ amplification n h :=
    Nat.mul_le_mul_right g (Nat.mul_le_mul_right h (Nat.mul_le_mul_right n count))
  have ratio : ((s.rank * n * h * g : ℕ) : ℚ) ≤ (amplification n h : ℚ) := by exact_mod_cast le
  have enlarged : ((s.rank * n * h * g : ℕ) : ℚ) * a ≤ (amplification n h : ℚ) * a :=
    mul_le_mul_of_nonneg_right ratio an
  apply (s.pivot P).repair_feasible P x (h := h) (g := g) (a := a)
  · simpa [Minor.pivot] using regS
  · exact coeff
  · exact liftBound
  · exact dBound
  · intro t
    exact of_decide_eq_true (active t)
  · intro i close
    exact s.represented P _ regS terminal (i := i) (decide_eq_true close)
  · intro i
    rcases separated (P.slack x) ep.le Kbig approximate l
      (select_empty _ ep.le Kbig) i with close | far
    · exact Or.inl close
    · have Kge : (amplification n h : ℚ) ≤ K := by
        change (amplification n h : ℚ) ≤ ((amplification n h + 2 : ℕ) : ℚ)
        exact_mod_cast (show amplification n h ≤ amplification n h + 2 by omega)
      exact Or.inr (enlarged.trans ((mul_le_mul_of_nonneg_right Kge an).trans far.le))
  · exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl a) enlarged) (by positivity : (0 : ℚ) ≤ g)).trans_lt
      (tiny m n positive l)

/-- A rowwise residual bound for the original rational input. Each tolerance
is divided by the positive multiplier actually used to clear its row. -/
theorem recover_rational_feasible (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (h : ℕ) (x : Fin n → ℚ) (positive : 0 < h)
    (coeff : ∀ i j, |(ofRational A b).coeff i j| ≤ (h : ℤ))
    (approximate : ∀ i, A.mulVec x i ≤ b i + precision m n h / rowScale (A i) (b i)) :
    StochasticGames.BoundedLinearProgram.Feasible A b ((ofRational A b).recover h x) := by
  apply (feasible_ofRational_iff ..).mp
  apply recover_feasible _ _ x positive coeff
  intro i
  rw [slack, ofRational_mulVec, ofRational_rhs]
  let D : ℚ := rowScale (A i) (b i)
  have pos : 0 < D := by
    change (0 : ℚ) < (rowScale (A i) (b i) : ℚ)
    exact_mod_cast rowScale_pos (A i) (b i)
  have inequality : A.mulVec x i - b i ≤ precision m n h / D := by linarith [approximate i]
  have multiplied := (le_div_iff₀ pos).mp inequality
  change _ ≤ D * _ - D * _
  linarith only [multiplied]

end Kintali.LinearProgramming.LPSystem

/- A bounded witness for any feasible integer inequality system. Homogenize
inside a unit cube, apply the Collins companion's uniform positive margin
theorem to its extra coordinate, and divide by that coordinate. -/
namespace LPRounding
open StochasticGames.LinearFeasibilityGap
open StochasticGames.BoundedLinearProgram
open BigOperators
variable {m n : ℕ}
abbrev Aug (n : ℕ) := Option (Fin n)
abbrev Rows (m n : ℕ) := Fin m ⊕ (Aug n × Bool)
def chart (a : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : Matrix (Rows m n) (Aug n) ℤ
  | .inl i, none => -b i
  | .inl i, some j => a i j
  | .inr (k,s), j => if j=k then (if s then 1 else -1) else 0
def rhs : Rows m n → ℤ | .inl _ => 0 | .inr _ => 1
def lim (n h : ℕ) := (n+1).factorial * h^(n+1)
def valid (a : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (x : Fin n → ℚ) :=
  ∀ i, (∑ j, (a i j:ℚ)*x j) ≤ (b i:ℚ)
private theorem chart_spec (a : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (w : Aug n → ℚ) :
    Feasible (rationalMatrix (chart a b)) (rationalRhs rhs 1) w ↔
      (∀ i, (∑ j, (a i j:ℚ)*w (some j)) ≤ (b i:ℚ)*w none) ∧ ∀ k, |w k|≤1 := by
  have realRow (i : Fin m) : (rationalMatrix (chart a b)).mulVec w (.inl i) =
      -(b i:ℚ)*w none + ∑ j, (a i j:ℚ)*w (some j) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_option,rationalMatrix,chart]
  have boxRow (k : Aug n) (s : Bool) : (rationalMatrix (chart a b)).mulVec w (.inr (k,s)) =
      if s then w k else -w k := by
    change (∑ j, (((if j=k then (if s then 1 else -1) else 0 : ℤ):ℚ)*w j)) = _
    cases s <;> simp [ite_mul]
  constructor
  · intro h
    refine ⟨fun i => ?_,fun k => ?_⟩
    · have e := h (.inl i)
      rw [realRow] at e
      simp [rationalRhs,rhs] at e
      linarith
    · have lo := h (.inr (k,false)); have hi := h (.inr (k,true))
      rw [boxRow] at lo hi
      simp [rationalRhs,rhs] at lo hi
      exact abs_le.mpr ⟨by linarith,hi⟩
  · rintro ⟨h,box⟩ (i|⟨k,s⟩)
    · rw [realRow]
      simp only [rationalRhs,rhs,Int.cast_zero,zero_div]
      linarith [h i]
    · rw [boxRow]
      have := abs_le.mp (box k)
      cases s <;> simp [rationalRhs,rhs] <;> linarith

theorem small_witness (a : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (h : ℕ)
    (hp : 0<h) (ca : ∀ i j, |a i j| ≤ (h:ℤ)) (cb : ∀ i, |b i|≤(h:ℤ))
    {x : Fin n → ℚ} (feas : valid a b x) :
    ∃ y, valid a b y ∧ ∀ j, |y j| ≤ (lim n h:ℚ) := by
  let s : ℚ := 1 + ∑ j, |x j|
  have one : 1 ≤ s := by dsimp [s]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have spos : 0<s := zero_lt_one.trans_le one
  let w : Aug n → ℚ := fun j => j.elim (1/s) (fun k => x k/s)
  have feasible : Feasible (rationalMatrix (chart a b)) (rationalRhs rhs 1) w := by
    apply (chart_spec ..).mpr
    refine ⟨fun i => ?_,?_⟩
    · change (∑ j, (a i j:ℚ)*(x j/s)) ≤ (b i:ℚ)*(1/s)
      simp only [←mul_div_assoc,←Finset.sum_div,mul_one]
      exact div_le_div_of_nonneg_right (feas i) spos.le
    · intro k
      cases k with
      | none => change |1/s|≤1; rw [abs_of_pos (one_div_pos.mpr spos),div_le_iff₀ spos,one_mul]; exact one
      | some k =>
        change |x k/s| ≤ 1
        rw [abs_div,abs_of_pos spos,div_le_iff₀ spos,one_mul]
        have e := Finset.single_le_sum (s:=Finset.univ) (fun j _ => abs_nonneg (x j)) (Finset.mem_univ k)
        dsimp [s]; linarith
  have entries (r : Rows m n) (k : Aug n) : |chart a b r k| ≤ (h:ℤ) := by
    rcases r with i|⟨j,s'⟩
    · cases k with
      | none => simpa [chart] using cb i
      | some k => exact ca i k
    · cases s' <;> by_cases same : k=j <;> simp [chart,same] <;> omega
  have bounded : Bounded (rationalMatrix (chart a b)) (rationalRhs rhs 1) :=
    ⟨1,fun z ok => ((chart_spec ..).mp ok).2⟩
  obtain ⟨z,hz,gap⟩ := exists_uniform_margin (chart a b) rhs 1 (h:ℤ) zero_lt_one
    (by exact_mod_cast hp) entries bounded none feasible (one_div_pos.mpr spos)
  obtain ⟨rows,box⟩ := (chart_spec ..).mp hz
  have gap' : 1/(lim n h:ℚ) ≤ z none := by
    simpa [determinantBound,lim] using gap
  have Bpos : (0:ℚ) < lim n h := by exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos hp)
  have positive := (one_div_pos.mpr Bpos).trans_le gap'
  refine ⟨fun j => z (some j)/z none,fun i => ?_,fun j => ?_⟩
  · simp only [←mul_div_assoc,←Finset.sum_div,div_le_iff₀ positive]
    exact rows i
  · rw [abs_div,abs_of_pos positive,div_le_iff₀ positive,mul_comm]
    exact (box _).trans ((div_le_iff₀ Bpos).mp gap')
end LPRounding

/- Denominator clearing and the board's forward perturbation map, including
polynomial clocks on malformed typed inputs. The dimension controlling an
iteration is taken from an explicit row. -/
namespace LPRounding
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP getP idsP lenP)
open Kintali.LinearProgramming
abbrev Row := List ℚ × ℚ
abbrev Input := ℕ × List Row
abbrev IRow := List ℤ × ℤ
def mult (r : Row) := r.2.den * CapacityCost.denList r.1
def clear (r : Row) : IRow :=
  (r.1.map (LPSystem.scaleEntry (mult r)),LPSystem.scaleEntry (mult r) r.2)
def rows (z : Input) := z.2.map clear
def dimList (z : Input) := (z.2[0]?.getD ([],0)).1
def dimension (z : Input) := (dimList z).length
def factor (a : ℤ) := a.natAbs+1
def rowHeight (r : IRow) := factor r.2 * (r.1.map factor).prod
def height (z : Input) := ((rows z).map rowHeight).prod
def epsilon (z : Input) := SlackWindow.precision z.2.length (dimension z) (height z)
def delta (z : Input) := epsilon z / ((dimension z * height z + 1 : ℕ):ℚ)
def radius (z : Input) : ℚ := (lim (dimension z) (height z) : ℚ) + 1
def shift (e : ℚ) (r : IRow) : Row := (r.1.map (fun v : ℤ => (v:ℚ)),(r.2:ℚ)+e)
def perturb (z : Input) := ((dimension z,(rows z).map (shift (epsilon z))),delta z,radius z)

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
theorem times {a b : A → ℕ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => a x*b x) := isPolyTime_comp (isPolyTime_pair ha hb) isPolyTime_mulNat
theorem plus {a b : A → ℕ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => a x+b x) := isPolyTime_comp (isPolyTime_pair ha hb) isPolyTime_addNat
theorem clearP : IsPolyTime clear := by
  have d : IsPolyTime mult := times (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) (isPolyTime_comp isPolyTime_fst CapacityCost.denList_poly)
  have scaleP {A : Type} [BitstringEncoding A] {a : A → ℕ} {b : A → ℚ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime (fun x => LPSystem.scaleEntry (a x) (b x)) := by
    have q := isPolyTime_comp (isPolyTime_pair ha (isPolyTime_comp hb isPolyTime_ratDen)) isPolyTime_divNat
    exact isPolyTime_comp (isPolyTime_pair (isPolyTime_comp hb isPolyTime_ratNum)
      (isPolyTime_comp q isPolyTime_natToInt)) isPolyTime_mulInt
  exact isPolyTime_pair (isPolyTime_mapCtx isPolyTime_fst (scaleP (BudgetPadding.left d) isPolyTime_snd))
    (scaleP d isPolyTime_snd)
theorem rowsP : IsPolyTime rows := isPolyTime_comp (g:=List.map clear) isPolyTime_snd (isPolyTime_map clearP)
theorem dimListP : IsPolyTime dimList := fstP (getP (([],0):Row) isPolyTime_snd (isPolyTime_const 0))
theorem heightP : IsPolyTime height := by
  have f : IsPolyTime factor := plus isPolyTime_intNatAbs (isPolyTime_const 1)
  have r : IsPolyTime rowHeight := times (isPolyTime_comp isPolyTime_snd f)
    (isPolyTime_comp (isPolyTime_comp isPolyTime_fst (isPolyTime_map f)) CapacityCost.product_poly)
  exact isPolyTime_comp (g:=List.prod) (isPolyTime_comp rowsP (isPolyTime_map r)) CapacityCost.product_poly

theorem clockPow {f : A → ℕ} {xs : A → List B} (a : IsPolyTime f) (b : IsPolyTime xs) :
    IsPolyTime (fun x => (f x)^((xs x).length+1)) := by
  have ls := isPolyTime_mapCtx b (BudgetPadding.left (C:=B) a)
  have prod := isPolyTime_comp ls CapacityCost.product_poly
  have h (v : ℕ) (ys : List B) : (ys.map (fun _ => v)).prod = v^ys.length := by
    induction ys with
    | nil => simp
    | cons y ys ih => simp [pow_succ,mul_comm]
  simpa only [h,pow_succ] using times prod a

private theorem clockFactorial {xs : A → List B} (b : IsPolyTime xs) : IsPolyTime (fun x => ((xs x).length+1).factorial) := by
  have vals := isPolyTime_comp (idsP b) (isPolyTime_map (plus isPolyTime_id (isPolyTime_const 1)))
  have h (n : ℕ) : ((List.range n).map fun k => k+1).prod = n.factorial := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ,ih,Nat.factorial_succ,mul_comm]
  simpa only [id_eq,h,Nat.factorial_succ] using times (plus (lenP b) (isPolyTime_const 1)) (isPolyTime_comp vals CapacityCost.product_poly)

theorem boundP : IsPolyTime (fun z : Input => lim (dimension z) (height z)) :=
  times (clockFactorial dimListP) (clockPow heightP dimListP)
theorem divisorP : IsPolyTime (fun z : Input => SlackWindow.divisor z.2.length (dimension z) (height z)) := by
  have n := lenP dimListP
  have rad := plus (times (times (times n n) heightP) boundP) (isPolyTime_const 2)
  exact times boundP (clockPow rad isPolyTime_snd)
theorem perturbP : IsPolyTime perturb := by
  have k := divisorP
  have e : IsPolyTime epsilon := isPolyTime_comp (g:=fun p : ℤ × ℕ => (p.1:ℚ)/(p.2:ℚ))
    (isPolyTime_pair (isPolyTime_const 1) k) isPolyTime_divIntRat
  have n := lenP dimListP
  have den := times k (plus (times n heightP) (isPolyTime_const 1))
  have d : IsPolyTime delta := by
    have h := isPolyTime_comp (g:=fun p : ℤ × ℕ => (p.1:ℚ)/(p.2:ℚ)) (isPolyTime_pair (isPolyTime_const (1:ℤ)) den) isPolyTime_divIntRat
    convert h using 1
    funext x
    simp [delta,epsilon,SlackWindow.precision,dimension,div_eq_mul_inv,mul_comm]
  have rad : IsPolyTime radius := isPolyTime_comp (g:=fun p : ℚ × ℚ => p.1+p.2)
    (isPolyTime_pair (isPolyTime_comp boundP isPolyTime_natToRat) (isPolyTime_const 1)) isPolyTime_addRat
  have intRat : IsPolyTime (fun z : ℤ => (z:ℚ)) := by
    simpa using isPolyTime_comp (g:=fun p : ℤ × ℕ => (p.1:ℚ)/(p.2:ℚ)) (isPolyTime_pair isPolyTime_id (isPolyTime_const 1)) isPolyTime_divIntRat
  have row := isPolyTime_snd (α:=Input) (β:=IRow)
  have shifted := isPolyTime_mapCtx rowsP (isPolyTime_pair (isPolyTime_comp (fstP row) (isPolyTime_map intRat))
    (isPolyTime_comp (isPolyTime_pair (isPolyTime_comp (sndP row) intRat) (BudgetPadding.left e)) isPolyTime_addRat))
  have ok : IsPolyTime (fun x : Input => (rows x).map (shift (epsilon x))) := by
    convert shifted using 1
    funext x
    rfl
  exact isPolyTime_pair (isPolyTime_pair n ok) (isPolyTime_pair d rad)
end LPRounding

/- The exact forward and backward mathematical specifications of the board
leaf. Only the binary-machine implementation of the rounding function is a
separate complexity obligation. -/
namespace LPRounding
open Kintali.LinearProgramming BigOperators
def readQ (xs : List ℚ) (j : ℕ) := xs[j]?.getD 0
def readI (xs : List ℤ) (j : ℕ) := xs[j]?.getD 0
def system (n : ℕ) (rs : List Row) : LPSystem (Fin rs.length) (Fin n) :=
  ⟨fun i j => readI (clear (rs.get i)).1 j.val, fun i => (clear (rs.get i)).2⟩
def workRound (z : Input) (ys : List ℚ) (n : ℕ) : List ℚ :=
  List.ofFn ((system n z.2).recover (height z) (fun j => readQ ys j.val))
def roundPoint (u : Input × List ℚ) := workRound u.1 u.2 (dimension u.1)
def shape (z : Input) := ∀ r ∈ z.2, r.1.length=z.1

theorem dim_eq {z : Input} (sh : shape z) (ne : z.1=0 ∨ z.2≠[]) : dimension z=z.1 := by
  rcases z with ⟨n,rs⟩
  cases rs with
  | nil => simpa [dimension,dimList] using (show n=0 from ne.resolve_right (by simp)).symm
  | cons r rs => exact sh r (by simp)

private theorem prod_pos {xs : List ℕ} (h : ∀ k∈xs,0<k) : 0<xs.prod := by
  induction xs with
  | nil => decide
  | cons a xs ih => exact Nat.mul_pos (h a (by simp)) (ih (fun k hk => h k (by simp [hk])))

private theorem elem_le {xs : List ℕ} (p : 0<xs.prod) {a : ℕ} (h : a∈xs) : a≤xs.prod :=
  Nat.le_of_dvd p (List.dvd_prod h)
theorem height_pos (z : Input) : 0 < height z := by
  apply prod_pos
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
  intro r _
  exact Nat.mul_pos (Nat.succ_pos _) (prod_pos (by simp [factor]))

private theorem mult_pos (r : Row) : 0 < mult r :=
  Nat.mul_pos r.2.den_pos (prod_pos (by simp [Rat.den_pos]))
private theorem cast_entry (r : Row) {q : ℚ} (m : q∈r.1 ∨ q=r.2) :
    (LPSystem.scaleEntry (mult r) q : ℚ) = (mult r:ℚ)*q := by
  apply LPSystem.scaleEntry_cast
  rcases m with mem|rfl
  · exact dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map_of_mem (f:=Rat.den) mem)) _
  · exact dvd_mul_right .. 
private theorem coeff_cast {z : Input} (sh : shape z) (i : Fin z.2.length) (j : Fin z.1) :
    ((system z.1 z.2).coeff i j:ℚ) = (mult (z.2.get i):ℚ)*readQ (z.2.get i).1 j.val := by
  let r := z.2.get i
  have bound : j.val<r.1.length := (sh r (List.get_mem _ i)).symm ▸ j.isLt
  change (((r.1.map (LPSystem.scaleEntry (mult r)))[j.val]?.getD 0:ℤ):ℚ) = _ * r.1[j.val]?.getD 0
  simp only [List.getElem?_map,List.getElem?_eq_getElem bound,Option.map_some,Option.getD_some]
  exact cast_entry r (Or.inl (List.getElem_mem ..))
private theorem scale_dot {z : Input} (sh : shape z) (i : Fin z.2.length) (x : Fin z.1 → ℚ) :
    (∑ j, ((system z.1 z.2).coeff i j:ℚ)*x j) =
      (mult (z.2.get i):ℚ) * ∑ j, readQ (z.2.get i).1 j.val*x j := by
  simp only [coeff_cast sh,Finset.mul_sum,mul_assoc]
theorem limits (z : Input) :
    (∀ i j, |(system z.1 z.2).coeff i j| ≤ (height z:ℤ)) ∧
    ∀ i, |(system z.1 z.2).rhs i| ≤ (height z:ℤ) := by
  have rowle (i : Fin z.2.length) : rowHeight (clear (z.2.get i)) ≤ height z := by
    apply elem_le (height_pos z)
    exact List.mem_map_of_mem (List.mem_map_of_mem (List.get_mem _ i))
  have pos (r : IRow) : 0<(r.1.map factor).prod := prod_pos (by simp [factor])
  constructor
  · intro i j
    let r := clear (z.2.get i)
    change |readI r.1 j.val| ≤ _
    by_cases yes : j.val<r.1.length
    · simp only [readI,List.getElem?_eq_getElem yes,Option.getD_some]
      rw [←Int.natCast_natAbs]
      exact_mod_cast (Nat.le_succ _).trans ((elem_le (pos r) (List.mem_map_of_mem (f:=factor) (List.getElem_mem ..))).trans
        ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (rowle i)))
    · simp [readI,List.getElem?_eq_none (by omega : r.1.length ≤ j.val)]
  · intro i
    rw [←Int.natCast_natAbs]
    exact_mod_cast (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (pos _)).trans (rowle i))

def satisfies (n : ℕ) (rs : List Row) (x : Fin n → ℚ) :=
  ∀ r ∈ rs, ∑ j, readQ r.1 j.val*x j ≤ r.2

theorem clear_iff {z : Input} (sh : shape z) (x : Fin z.1 → ℚ) :
    valid (system z.1 z.2).coeff (system z.1 z.2).rhs x ↔ satisfies z.1 z.2 x := by
  have one (i : Fin z.2.length) :
      (∑ j, ((system z.1 z.2).coeff i j:ℚ)*x j ≤ ((system z.1 z.2).rhs i:ℚ)) ↔
      ∑ j, readQ (z.2.get i).1 j.val*x j ≤ (z.2.get i).2 := by
    rw [scale_dot sh]
    change _ ≤ (LPSystem.scaleEntry _ _ : ℚ) ↔ _
    rw [cast_entry _ (Or.inr rfl),mul_le_mul_iff_right₀ (by exact_mod_cast mult_pos (z.2.get i))]
  constructor
  · intro h r mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact (one i).mp (h i)
  · intro h i
    exact (one i).mpr (h _ (List.get_mem _ i))

theorem shifted_iff (z : Input) (x : Fin z.1 → ℚ) : satisfies z.1 (perturb z).1.2 x ↔
    ∀ i, ∑ j, ((system z.1 z.2).coeff i j:ℚ)*x j ≤ ((system z.1 z.2).rhs i:ℚ)+epsilon z := by
  have value (r : IRow) (j : ℕ) : readQ (shift (epsilon z) r).1 j = (readI r.1 j:ℚ) := by
    simp only [readQ,readI,shift,List.getElem?_map]
    cases r.1[j]? <;> rfl
  constructor
  · intro h i
    have w := h (shift (epsilon z) (clear (z.2.get i))) (List.mem_map_of_mem (List.mem_map_of_mem (List.get_mem _ i)))
    simp only [value] at w
    exact w
  · intro h r mem
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
    simp only [value]
    exact h i

private theorem radii (z : Input) : 0<delta z ∧ delta z≤1 ∧ 0<radius z := by
  have hd := SlackWindow.divisor_pos z.2.length (dimension z) (positive:=height_pos z)
  have e := SlackWindow.precision_pos z.2.length (dimension z) (positive:=height_pos z)
  have den : (1:ℚ) ≤ ((dimension z * height z+1:ℕ):ℚ) := by exact_mod_cast Nat.le_add_left 1 _
  have e1 : epsilon z ≤ 1 := (div_le_iff₀ (by exact_mod_cast hd)).mpr (by simpa using (show (1:ℚ) ≤ (SlackWindow.divisor z.2.length (dimension z) (height z):ℚ) by exact_mod_cast hd))
  refine ⟨div_pos e (zero_lt_one.trans_le den), (div_le_iff₀ (zero_lt_one.trans_le den)).mpr (by simpa using e1.trans den),?_⟩
  dsimp [radius]; positivity

theorem forward {z : Input} (sh : shape z) (ne : z.1=0 ∨ z.2≠[]) {x : Fin z.1 → ℚ}
    (ok : satisfies z.1 z.2 x) :
    ∃ x₀ : Fin z.1 → ℚ, (∀ j, |x₀ j| + delta z ≤ radius z) ∧
      ∀ y : Fin z.1 → ℚ, (∀ j, |y j-x₀ j| ≤ delta z) → satisfies z.1 (perturb z).1.2 y := by
  have eq := dim_eq sh ne
  let P := system z.1 z.2
  obtain ⟨a,b⟩ := limits z
  obtain ⟨x₀,feas,small⟩ := small_witness P.coeff P.rhs (height z) (height_pos z) a b (x:=x) (by exact (clear_iff sh x).mpr ok)
  refine ⟨x₀,fun j => ?_,fun y near => (shifted_iff z y).mpr (fun i => ?_)⟩
  · simpa only [radius,eq] using add_le_add (small j) (radii z).2.1
  · have coeff (j : Fin z.1) : |(P.coeff i j:ℚ)| ≤ (height z:ℚ) := by exact_mod_cast a i j
    have per (j : Fin z.1) :
        (P.coeff i j:ℚ)*y j ≤ (P.coeff i j:ℚ)*x₀ j + (height z:ℚ)*delta z := by
      have bd : (P.coeff i j:ℚ)*(y j-x₀ j) ≤ (height z:ℚ)*delta z := (le_abs_self ((P.coeff i j:ℚ)*(y j-x₀ j))).trans (by rw [abs_mul]; exact mul_le_mul (coeff j) (near j) (abs_nonneg _) (Nat.cast_nonneg _))
      linarith
    have move := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => per j)
    rw [Finset.sum_add_distrib] at move
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at move
    have room : ((z.1:ℚ)*(height z:ℚ)+1)*delta z=epsilon z := by
      unfold delta
      rw [eq]
      push_cast
      field_simp
    have dn := (radii z).1
    linarith [feas i]

theorem backward {z : Input} (sh : shape z) (ne : z.1=0 ∨ z.2≠[]) (ys : List ℚ)
    (sat : satisfies z.1 (perturb z).1.2 (fun j => readQ ys j.val)) :
    (roundPoint (z,ys)).length=z.1 ∧ satisfies z.1 z.2 (fun j => readQ (roundPoint (z,ys)) j.val) := by
  let P := system z.1 z.2
  let x := fun j : Fin z.1 => readQ ys j.val
  let h := height z
  have exactPt := P.recover_feasible h x (height_pos z) (limits z).1 (by
    intro i
    have a := (shifted_iff z x).mp sat i
    change _ ≤ (P.rhs i:ℚ) - ∑ j, (P.coeff i j:ℚ)*x j
    rw [show SlackWindow.precision z.2.length z.1 h = epsilon z from by simp [epsilon,h,dim_eq sh ne]]
    linarith)
  have rp : roundPoint (z,ys) = List.ofFn (P.recover h x) := congrArg (workRound z ys) (dim_eq sh ne)
  rw [rp]
  simp only [List.length_ofFn,true_and]
  apply (clear_iff sh _).mp
  have eq (j : Fin z.1) : readQ (List.ofFn (P.recover h x)) j.val = P.recover h x j := by simp [readQ]
  simp only [eq]
  exact exactPt

theorem leaf_of_round (machine : ComplexityTheory.IsPolyTime roundPoint) :
    OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H1_R1.H1 := by
  refine ⟨perturb,roundPoint,perturbP,machine,?_⟩
  intro n rs sh ne
  let z : Input := (n,rs)
  have hs : shape z := sh
  have eq : dimension z=n := dim_eq hs ne
  dsimp only
  change 0<delta z ∧ 0<radius z ∧ (∀ r ∈ (perturb z).1.2, r.1.length=dimension z) ∧
    (dimension z=0 ∨ (perturb z).1.2≠[]) ∧ _ ∧ _
  refine ⟨(radii z).1,(radii z).2.2,?_,?_,?_,?_⟩
  · intro r mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
    simpa [shift,clear,eq] using sh v hv
  · rcases ne with hn|hn
    · exact Or.inl (eq.trans hn)
    · right
      simpa [perturb,rows,z] using hn
  · rintro ⟨xs,_,sat⟩
    obtain ⟨c,bd,box⟩ := forward hs ne (x:=fun j => readQ xs j.val) sat
    change ∃ c₀ : List ℚ, c₀.length=dimension z ∧
      (∀ j : Fin (dimension z), |readQ c₀ j.val|+delta z ≤ radius z) ∧
      ∀ ys : List ℚ, ys.length=dimension z →
        (∀ j : Fin (dimension z), |readQ ys j.val-readQ c₀ j.val| ≤delta z) →
        satisfies (dimension z) (perturb z).1.2 (fun j => readQ ys j.val)
    rw [eq]
    refine ⟨List.ofFn c,List.length_ofFn,?_,?_⟩
    · intro j
      simpa [readQ,z,j.isLt] using bd j
    · intro ys _ near
      apply box
      intro j
      simpa [readQ,z,j.isLt] using near j
  · intro ys _ _ sat
    apply backward hs ne
    change satisfies (dimension z) (perturb z).1.2 (fun j => readQ ys j.val) at sat
    rw [eq] at sat
    exact sat
end LPRounding

/- Binary list-machine implementation of Bird's division-free determinant.
The companion supplies the exact stage recurrence and its coefficient bound.
The iteration clock is the number of explicit rows, and its workspace is
measured in canonical encoded bits. -/
namespace LPRounding.BirdMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
open Kintali.LinearProgramming FlowMachine
variable {T : Type} [BitstringEncoding T]
abbrev Query := Grid × ℕ
def ids (M : Grid) := List.range M.length
def cells {S : Type} (n : ℕ) (f : ℕ → ℕ → S) := (List.range n).map fun i => (List.range n).map (f i)
def above (M : Grid) (i : ℕ) (f : ℕ → ℤ) := ((ids M).map (fun k => if i<k then f k else 0)).sum
def advanceTable (M F : Grid) := cells M.length fun i j =>
  (0-above M i (fun k => cell F k k))*cell M i j + above M i (fun k => cell F i k*cell M k j)
theorem entryP {f : T → Grid} {i j : T → ℕ} (hf : IsPolyTime f) (hi : IsPolyTime i) (hj : IsPolyTime j) :
    IsPolyTime (fun t => cell (f t) (i t) (j t)) := getP 0 (getP [] hf hi) hj
theorem cellsP {S : Type} [BitstringEncoding S] {m : T → Grid} {f : (T × ℕ) × ℕ → S}
    (hm : IsPolyTime m) (hf : IsPolyTime f) :
    IsPolyTime (fun t => cells (m t).length (fun i j => f ((t,i),j))) :=
  isPolyTime_mapCtx (idsP hm) (isPolyTime_mapCtx (idsP (BudgetPadding.left hm)) hf)
private theorem aboveP {m : T → Grid} {i : T → ℕ} {f : T × ℕ → ℤ}
    (hm : IsPolyTime m) (hi : IsPolyTime i) (hf : IsPolyTime f) :
    IsPolyTime (fun t => above (m t) (i t) (fun k => f (t,k))) := by
  have test := notP (isPolyTime_comp (isPolyTime_pair (isPolyTime_snd (α:=T) (β:=ℕ)) (BudgetPadding.left hi)) isPolyTime_leNat)
  simpa only [above,ids,← decide_not,not_le,decide_eq_true_eq] using isPolyTime_comp
    (isPolyTime_mapCtx (idsP hm) (ifP test hf (isPolyTime_const 0))) RecoveryMachine.intSum_poly
theorem stepP : IsPolyTime (fun p : Grid × Grid => advanceTable p.1 p.2) := by
  have m : IsPolyTime (fun p : ((Grid × Grid) × ℕ) × ℕ => p.1.1.1) := fstP (fstP isPolyTime_fst)
  have v : IsPolyTime (fun p : ((Grid × Grid) × ℕ) × ℕ => p.1.1.2) := sndP (fstP isPolyTime_fst)
  have i := sndP (isPolyTime_fst (α:=(Grid × Grid) × ℕ) (β:=ℕ))
  have j := isPolyTime_snd (α:=(Grid × Grid) × ℕ) (β:=ℕ)
  have d := aboveP m i (entryP (BudgetPadding.left v) isPolyTime_snd isPolyTime_snd)
  have dot := aboveP m i (isPolyTime_comp (isPolyTime_pair
    (entryP (BudgetPadding.left v) (BudgetPadding.left i) isPolyTime_snd)
    (entryP (BudgetPadding.left m) isPolyTime_snd (BudgetPadding.left j))) isPolyTime_mulInt)
  exact cellsP isPolyTime_fst (addP (isPolyTime_comp (isPolyTime_pair (subP (isPolyTime_const 0) d)
    (entryP m i j)) isPolyTime_mulInt) dot)

private theorem above_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (f : ℕ → ℤ) :
    above (grid M) i.val f = ∑ k ∈ Finset.Ioi i, f k.val := by
  simp only [above,ids,grid,List.length_ofFn,range_map,List.sum_ofFn]
  rw [←Finset.sum_filter]
  congr 1
  ext k
  simp
theorem advance_eq {n : ℕ} (M F : Matrix (Fin n) (Fin n) ℤ) :
    advanceTable (grid M) (grid F) = grid (BirdDet.Spec.stepEntry M F) := by
  simp only [advanceTable,cells,show (grid M).length=n from List.length_ofFn,range_map]
  change List.ofFn _ = List.ofFn _
  congr 1
  funext i
  congr 1
  funext j
  have vc (A : Matrix (Fin n) (Fin n) ℤ) (s t : Fin n) : cell (grid A) s.val t.val=A s t := grid_cell A s t
  simp only [above_eq,vc,zero_sub,BirdDet.Spec.stepEntry_eq,Matrix.of_apply]

def cap (p : Query) := (2*p.1.length*p.2+1)^(p.1.length+1)*p.2
def exemplar (p : Query) := cells p.1.length fun _ _ => (cap p,cap p)
def pad (p : Query) := List.replicate ((bitEncode (exemplar p)).length+1) true
def ticks (p : Query) := (ids p.1).filter (fun i => !(decide (i=0)))
def update (u : (Query × Grid) × ℕ) := advanceTable u.1.1.1 u.1.2
def stage (p : Query) := boundedFold Prod.fst update pad p (ticks p)
def sign (t : ℕ) : ℤ := if t % 2=0 then 1 else -1
def eval (p : Query) : ℤ := if p.1.length=0 then 1 else sign (ticks p).length * cell (stage p) 0 0

theorem capP : IsPolyTime cap := by
  have m := lenP (isPolyTime_fst (α:=Grid) (β:=ℕ))
  have k := LPRounding.plus (LPRounding.times (LPRounding.times (isPolyTime_const 2) m) isPolyTime_snd) (isPolyTime_const 1)
  exact LPRounding.times (LPRounding.clockPow k isPolyTime_fst) isPolyTime_snd
set_option maxHeartbeats 1600000 in
theorem evalP : IsPolyTime eval := by
  have template : IsPolyTime exemplar := cellsP isPolyTime_fst (BudgetPadding.left (BudgetPadding.left (isPolyTime_pair capP capP)))
  have budget : IsPolyTime pad := isPolyTime_comp (g:=fun v : List (List (ℕ × ℕ)) => List.replicate ((bitEncode v).length+1) true) template isPolyTime_unaryBitLenSucc
  have tick : IsPolyTime ticks := isPolyTime_comp (g:=List.filter (fun i : ℕ => !(decide (i=0)))) (idsP isPolyTime_fst) (isPolyTime_filter (notP (eqP isPolyTime_id (isPolyTime_const 0))))
  have step0 := isPolyTime_comp (g:=fun p : Grid × Grid => advanceTable p.1 p.2) (isPolyTime_pair (fstP (fstP (isPolyTime_fst (α:=Query × Grid) (β:=ℕ)))) (sndP isPolyTime_fst)) stepP
  have step : IsPolyTime update := step0
  have loop := boundedFold_poly (init:=fun p : Query => p.1) (step:=update) (budget:=pad) isPolyTime_fst step budget
  have both := isPolyTime_pair (isPolyTime_id (α:=Query)) tick
  have st' := isPolyTime_comp both loop
  have st : IsPolyTime stage := st'
  have sg : IsPolyTime (fun p => sign (ticks p).length) := by
    have test := eqP (isPolyTime_comp (isPolyTime_pair (lenP tick) (isPolyTime_const 2)) isPolyTime_modNat) (isPolyTime_const 0)
    simpa only [sign,decide_eq_true_eq] using ifP test (isPolyTime_const (1:ℤ)) (isPolyTime_const (-1:ℤ))
  unfold eval
  simpa only [decide_eq_true_eq] using ifP (eqP (lenP (isPolyTime_fst (α:=Grid) (β:=ℕ))) (isPolyTime_const 0))
    (isPolyTime_const (1:ℤ)) (isPolyTime_comp (isPolyTime_pair sg (entryP st (isPolyTime_const 0) (isPolyTime_const 0))) isPolyTime_mulInt)
end LPRounding.BirdMachine

/- Correctness and encoded workspace of the determinant machine. -/
namespace LPRounding.BirdMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
open Kintali.LinearProgramming FlowMachine Computability
variable {n h : ℕ}
private theorem rep_bits {α : Type} [BitstringEncoding α] (c : α) (k : ℕ) :
    (bitEncode (List.replicate k c)).length=k*(2*(bitEncode c).length+1) := by
  induction k with
  | zero => simp [bitEncode_nil]
  | succ k ih => simp [List.replicate_succ,bitEncode_cons,length_delimit,ih,Nat.succ_mul,add_comm]

private theorem budget_bound (p : Query) (M : Matrix (Fin n) (Fin n) ℤ)
    (dim : p.1.length=n) (bd : ∀ i j, |M i j| ≤ (cap p:ℤ)) : size1 (grid M) ≤ size1 (pad p) := by
  let c := (cap p,cap p)
  have one (i j : Fin n) : (bitEncode (M i j)).length ≤ (bitEncode c).length := by
    obtain ⟨lo,hi⟩ := abs_le.mp (bd i j)
    have a := encodeNat_length_mono (show (M i j).toNat ≤ cap p by omega)
    have b := encodeNat_length_mono (show (-(M i j)).toNat ≤ cap p by omega)
    simp only [c,int_bits,bitEncode_pair,length_delimit,List.length_append,bitEncode_nat_eq]
    omega
  have rows := ofFn_bits (fun i => List.ofFn (M i)) _ (fun i => ofFn_bits _ _ (one i))
  have code : (bitEncode (exemplar p)).length = n*(2*(n*(2*(bitEncode c).length+1))+1) := by
    simp [exemplar,cells,dim,rep_bits,c]
  have room := list_length_le_bitEncode_length (pad p)
  rw [show (pad p).length = (bitEncode (exemplar p)).length+1 from List.length_replicate,code] at room
  unfold size1
  exact Nat.add_le_add_right (rows.trans (by omega)) 1

private theorem steps_length (p : Query) : (ticks p).length=p.1.length-1 := by
  unfold ticks ids
  cases p.1.length with
  | zero => rfl
  | succ k => simp [List.range_succ_eq_map,List.filter_map,Function.comp_def]

def tab (M : Matrix (Fin n) (Fin n) ℤ) (t : ℕ) := Bird.entries (Bird.stages (Bird.tabulate M) t)
private theorem tab_succ (M : Matrix (Fin n) (Fin n) ℤ) (t : ℕ) :
    tab M (t+1) = BirdDet.Spec.stepEntry M (tab M t) := by simp [tab,Bird.stages]
private theorem fold_eq (M : Matrix (Fin n) (Fin n) ℤ) (xs : List ℕ) :
    xs.foldl (fun F _ => advanceTable (grid M) F) (grid M) = grid (tab M xs.length) := by
  induction xs using List.reverseRecOn with
  | nil => simp [tab,Bird.stages]
  | append_singleton xs x ih => simp [List.foldl_append,ih,advance_eq,tab_succ]

theorem stage_eq (M : Matrix (Fin n) (Fin n) ℤ) (bd : ∀ i j, |M i j| ≤ (h:ℤ)) :
    stage (grid M,h) = grid (tab M (n-1)) := by
  let p : Query := (grid M,h)
  have dim : p.1.length=n := List.length_ofFn
  have nt : (ticks p).length = n-1 := (steps_length p).trans (congrArg (·-1) dim)
  unfold stage
  rw [boundedFold_eq]
  · change (ticks p).foldl (fun F _ => advanceTable (grid M) F) (grid M) = _
    rw [fold_eq M,nt]
  intro pre tail t eq
  change size1 (advanceTable (grid M) (pre.foldl (fun F _ => advanceTable (grid M) F) (grid M))) ≤ size1 (pad p)
  rw [fold_eq M,advance_eq M,←tab_succ]
  apply budget_bound p _ dim
  intro i j
  have k : pre.length+1 ≤ n+1 := by
    have eq' : (ticks p).length=pre.length+(tail.length+1) := by simpa only [List.length_append,List.length_cons] using congrArg List.length eq
    omega
  have b := Bird.stages_bound (Bird.tabulate M) (h:=h) (by simpa using bd) (pre.length+1) i j
  apply b.trans
  change (((2*n*h)^(pre.length+1)*h:ℕ):ℤ) ≤ ((cap p:ℕ):ℤ)
  simp only [cap,dim,show p.2=h from rfl]
  exact_mod_cast Nat.mul_le_mul_right h ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) k))

theorem eval_eq_det (M : Matrix (Fin n) (Fin n) ℤ) (bd : ∀ i j, |M i j| ≤ (h:ℤ)) :
    eval (grid M,h) = M.det := by
  rw [←determinant_eq]
  have len : (grid M).length=n := List.length_ofFn
  have signpow (t : ℕ) : sign t=(-1:ℤ)^t := by simp [sign,neg_one_pow_eq_ite,Nat.even_iff]
  cases n with
  | zero => simp [eval,len,determinant]
  | succ k =>
    simp only [eval,len,Nat.succ_ne_zero,↓reduceIte,steps_length,Nat.add_one_sub_one,signpow,stage_eq M bd]
    change (-1:ℤ)^k * cell (grid (tab M k)) (0:Fin (k+1)).val (0:Fin (k+1)).val = _
    rw [grid_cell (tab M k) (0:Fin (k+1)) (0:Fin (k+1))]
    rfl
end LPRounding.BirdMachine

/- First empty geometric slack interval on binary encoded lists. An initial segment of
an explicit list bounds every exponent, including on malformed input. -/
namespace LPRounding.SlackMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
open Kintali.LinearProgramming
abbrev Query := List ℚ × (ℚ × ℕ)
def radix (p : Query) := p.2.2
def origin (p : Query) := p.2.1
def num (p : Query) := p.1.length
def indices (p : Query) := List.range (num p+1)
def power (p : Query) (l : ℕ) := ((indices p).map (fun k => if k<l then radix p else 1)).prod
def lower (p : Query) (l : ℕ) := origin p*(power p l:ℚ)
def empty (p : Query) (l : ℕ) := p.1.all fun v => !(decide (lower p l < v) && decide (v ≤ lower p (l+1)))
def selected (p : Query) := ((indices p).find? (empty p)).getD 0
def cutoff (p : Query) := lower p (selected p)
def mask (p : Query) := p.1.map fun v => decide (|v| ≤ cutoff p)
private theorem pow_prefix (n l K : ℕ) :
    ((List.range n).map (fun k => if k<l then K else 1)).prod = K^(min n l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.prod_append,ih]
    by_cases h : n<l
    · simp [h,Nat.min_eq_left h.le,pow_succ]
    · simp [h,Nat.min_eq_right (by omega : l≤n),Nat.min_eq_right (by omega : l≤n+1)]

private theorem lower_eq (p : Query) (l : ℕ) (hl : l≤num p+1) :
    lower p l = SlackWindow.lower (origin p) (radix p) l := by
  simp [lower,power,indices,pow_prefix,Nat.min_eq_right hl,SlackWindow.lower]
private theorem indicesP : IsPolyTime indices := by
  have cons : IsPolyTime (fun p : Query => (0:ℚ)::p.1) := by
    exact isPolyTime_comp (g:=fun xs : List ℚ × List ℚ => xs.1++xs.2)
      (isPolyTime_pair (isPolyTime_const [0]) isPolyTime_fst) isPolyTime_append
  exact idsP cons
variable {A : Type} [BitstringEncoding A]
theorem lowerP {p : A → Query} {l : A → ℕ} (hp : IsPolyTime p) (hl : IsPolyTime l) :
    IsPolyTime (fun x => lower (p x) (l x)) := by
  have htest := notP (isPolyTime_comp (isPolyTime_pair (BudgetPadding.left (C:=ℕ) hl) isPolyTime_snd) isPolyTime_leNat)
  have vals := isPolyTime_mapCtx (isPolyTime_comp hp indicesP) (ifP htest (BudgetPadding.left (sndP (sndP hp))) (isPolyTime_const 1))
  have powr := isPolyTime_comp (g:=List.prod) vals CapacityCost.product_poly
  simpa only [lower,power,origin,radix,←decide_not,not_le,decide_eq_true_eq] using
    isPolyTime_comp (isPolyTime_pair (fstP (sndP hp)) (isPolyTime_comp powr isPolyTime_natToRat)) isPolyTime_mulRat
theorem emptyP : IsPolyTime (fun x : Query × ℕ => empty x.1 x.2) := by
  have p : IsPolyTime (fun x : (Query × ℕ) × ℚ => x.1.1) := fstP isPolyTime_fst
  have idx := sndP (isPolyTime_fst (α:=Query × ℕ) (β:=ℚ))
  have lowerStrict := notP (PinWalk.ratLeP isPolyTime_snd (lowerP p idx))
  have upper := PinWalk.ratLeP isPolyTime_snd (lowerP p (LPRounding.plus idx (isPolyTime_const 1)))
  simpa only [empty,←decide_not,not_le] using PinWalk.allP (fstP (isPolyTime_fst (α:=Query) (β:=ℕ))) (notP (andP lowerStrict upper))
private theorem selectedP : IsPolyTime selected := by
  have v := getP 0 (PivotMachine.filterCtx indicesP emptyP) (isPolyTime_const 0)
  convert v using 1
  funext p
  rw [selected,←List.head?_filter]
  cases (indices p).filter (empty p) <;> rfl
theorem cutoffP : IsPolyTime cutoff := lowerP isPolyTime_id selectedP
theorem maskP : IsPolyTime mask := by
  have absP : IsPolyTime (fun x : ℚ => |x|) := by
    have cost := ifP (PinWalk.ratLeP (isPolyTime_const (0:ℚ)) isPolyTime_id) isPolyTime_id
      (isPolyTime_comp (isPolyTime_pair (isPolyTime_const (0:ℚ)) isPolyTime_id) isPolyTime_subRat)
    convert cost using 1
    funext x
    by_cases hx : 0≤x <;> simp [hx,abs_of_nonneg,abs_of_neg,lt_of_not_ge]
  exact isPolyTime_mapCtx isPolyTime_fst (PinWalk.ratLeP (isPolyTime_comp isPolyTime_snd absP) (BudgetPadding.left cutoffP))

theorem cutoff_eq {m : ℕ} (s : Fin m → ℚ) (e : ℚ) (K : ℕ) :
    cutoff (List.ofFn s,e,K) = SlackWindow.lower e K (SlackWindow.select s e K).val := by
  let p : Query := (List.ofFn s,e,K)
  have sz : num p=m := List.length_ofFn
  have empt (l : Fin (m+1)) : empty p l.val = decide (SlackWindow.Empty s e K l) := by
    apply Bool.eq_iff_iff.mpr
    have lo := lower_eq p l.val (by omega)
    have hi := lower_eq p (l.val+1) (by omega)
    simp [empty,lo,hi,p,SlackWindow.Empty,origin,radix]
    constructor
    · intro h i hlt
      exact (h i).resolve_left (not_le.mpr hlt)
    · intro h i
      by_cases hlt : SlackWindow.lower e (K:ℚ) l < s i
      · exact Or.inr (h i hlt)
      · exact Or.inl (le_of_not_gt hlt)
  have ids : indices p=(List.finRange (m+1)).map Fin.val := by
    rw [indices,sz]
    apply List.ext_getElem <;> simp
  have sel : selected p = (SlackWindow.select s e K).val := by
    rw [selected,ids,List.find?_map]
    have pred : empty p ∘ Fin.val = fun l : Fin (m+1) => decide (SlackWindow.Empty s e K l) := funext empt
    rw [pred,SlackWindow.select]
    cases (List.finRange (m+1)).find? (fun l => decide (SlackWindow.Empty s e K l)) <;> rfl
  change lower p (selected p)=_
  rw [sel,lower_eq _ _ (by rw [sz]; exact (SlackWindow.select s e K).isLt.le)]
  rfl
end LPRounding.SlackMachine

/- Greedy bordered-minor search on the board's binary lists. The list of
candidate row/column pairs supplies an encoded bound for each selected pair. -/
namespace LPRounding.BorderSearch
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine FlowMachine
open Kintali.LinearProgramming
variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]
def advance (ls : A → List B) (ok : (A × List B) × B → Bool) (p : A × List B) :=
  match (ls p.1).find? (fun x => ok (p,x)) with
  | none => p.2
  | some x => x::p.2
private theorem advanceP {ls : A → List B} {ok : (A × List B) × B → Bool}
    (hl : IsPolyTime ls) (ho : IsPolyTime ok) : IsPolyTime (advance ls ok) := by
  let hits := fun p : A × List B => (ls p.1).filter (fun x => ok (p,x))
  have ph : IsPolyTime hits := PivotMachine.filterCtx (BudgetPadding.left hl) ho
  have one := isPolyTime_mapCtx ph (isPolyTime_comp (g:=fun w : List B × List B => w.1++w.2)
    (isPolyTime_pair (singletonP (isPolyTime_snd (α:=A × List B) (β:=B))) (sndP isPolyTime_fst)) isPolyTime_append)
  have allv := isPolyTime_comp (isPolyTime_pair one (singletonP (isPolyTime_snd (α:=A) (β:=List B)))) isPolyTime_append
  have pick := getP ([]:List B) allv (isPolyTime_const 0)
  convert pick using 1
  funext p
  rw [advance,←List.head?_filter]
  change (match (hits p).head? with | none => p.2 | some x => x::p.2) =
    get _ (((hits p).map fun x => [x]++p.2)++[p.2]) 0
  cases hits p <;> rfl

def iterate (ls : A → List B) (ok : (A × List B) × B → Bool) (p : A × List C) :=
  p.2.foldl (fun s _ => advance ls ok (p.1,s)) []
theorem iterateP {ls : A → List B} {ok : (A × List B) × B → Bool}
    (hl : IsPolyTime ls) (ho : IsPolyTime ok) : IsPolyTime (iterate (C:=C) ls ok) := by
  let Bnd : Polynomial ℕ := Polynomial.C 4*(Polynomial.X+1)^2
  -- Make the candidate list part of the measured, fixed context of the fold.
  let ctx := fun p : A × List B => p.2
  let test := fun u : ((A × List B) × List B) × B => ok ((u.1.1.1,u.1.2),u.2)
  have t := isPolyTime_comp (g:=ok) (isPolyTime_pair
    (isPolyTime_pair (fstP (fstP (isPolyTime_fst (α:=(A × List B) × List B) (β:=B)))) (sndP isPolyTime_fst)) isPolyTime_snd) ho
  have adv := advanceP (ls:=ctx) (ok:=test) isPolyTime_snd t
  have run := isPolyTime_foldlCtx (isPolyTime_const (α:=A × List B) ([]:List B)) (BudgetPadding.left (C:=C) adv) Bnd (by
    intro p done rem
    let seq := fun xs : List C => xs.foldl (fun s _ => advance ctx test (p,s)) []
    have inv (xs : List C) : (seq xs).length≤xs.length ∧ ∀ b∈seq xs,b∈p.2 := by
      induction xs using List.reverseRecOn with
      | nil => simp [seq]
      | append_singleton xs v ih =>
        have stepEq : seq (xs++[v]) = advance ctx test (p,seq xs) := by simp [seq]
        rw [stepEq]
        simp only [List.length_append,List.length_singleton]
        unfold advance
        cases e : (ctx p).find? (fun x => test ((p,seq xs),x)) with
        | none => exact ⟨ih.1.trans (Nat.le_succ _),ih.2⟩
        | some b =>
          have mem := List.mem_of_find?_eq_some e
          exact ⟨Nat.succ_le_succ ih.1,by simpa using And.intro mem ih.2⟩
    have bound := list_bits (seq done) (bitEncode p.2).length
      (fun b hb => elem_bitEncode_le_list_bitEncode ((inv done).2 b hb))
    have c := list_length_le_bitEncode_length (done++rem)
    simp only [List.length_append] at c
    change (bitEncode (seq done)).length ≤ _
    apply bound.trans
    simp only [Bnd,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,bitEncode_pair,List.length_append,length_delimit]
    have l := (inv done).1
    obtain ⟨a,bs⟩ := p
    simp only [bitEncode_pair,List.length_append,length_delimit]
    apply (Nat.mul_le_mul (l.trans (by omega : done.length ≤ (bitEncode (done++rem)).length)) (le_refl _)).trans
    let k := 2*(2*(bitEncode a).length+1+(bitEncode bs).length)+1+(bitEncode (done++rem)).length+1
    change _ ≤ 4*k^2
    apply (Nat.mul_le_mul (show (bitEncode (done++rem)).length ≤ k by dsimp [k]; omega)
      (show 2*(bitEncode bs).length+1 ≤ k by dsimp [k]; omega)).trans
    rw [pow_two]
    omega)
  have pack := isPolyTime_pair (isPolyTime_pair (isPolyTime_fst (α:=A) (β:=List C)) (BudgetPadding.left hl)) isPolyTime_snd
  have endToEnd := isPolyTime_comp pack run
  exact endToEnd

abbrev Query := (Grid × List ℕ) × (List Bool × ℕ)
abbrev Index := ℕ × ℕ
abbrev Basis := List Index
def pairs (p : Query) := (List.range p.1.1.length).product (List.range p.1.2.length)
def minor (M : Grid) (b : Basis) := b.map fun i => b.map fun j => cell M i.1 j.2
def eligible (u : (Query × Basis) × Index) := get false u.1.1.2.1 u.2.1 &&
  !(decide (BirdMachine.eval (minor u.1.1.1.1 (u.2::u.1.2),u.1.1.2.2)=0))
def basis (p : Query) := iterate pairs eligible (p,p.1.2)
theorem minorP : IsPolyTime (fun p : Grid × Basis => minor p.1 p.2) :=
  isPolyTime_mapCtx isPolyTime_snd (isPolyTime_mapCtx (sndP isPolyTime_fst)
    (BirdMachine.entryP (fstP (fstP isPolyTime_fst)) (fstP (sndP isPolyTime_fst)) (sndP isPolyTime_snd)))
theorem basisP : IsPolyTime basis := by
  have candidates : IsPolyTime pairs := by
    exact isPolyTime_flatMapCtx (idsP (fstP isPolyTime_fst)) (isPolyTime_mapCtx (idsP (sndP (fstP isPolyTime_fst))) (isPolyTime_pair (sndP isPolyTime_fst) isPolyTime_snd))
  have p := fstP (isPolyTime_fst (α:=Query × Basis) (β:=Index))
  have b := isPolyTime_comp (isPolyTime_pair (singletonP (isPolyTime_snd (α:=Query × Basis) (β:=Index))) (sndP isPolyTime_fst)) isPolyTime_append
  have mat := isPolyTime_comp (isPolyTime_pair (fstP (fstP p)) b) minorP
  have det := isPolyTime_comp (isPolyTime_pair mat (sndP (sndP p))) BirdMachine.evalP
  have eq : IsPolyTime (fun x : (Query × Basis) × Index => decide (BirdMachine.eval (minor x.1.1.1.1 (x.2::x.1.2),x.1.1.2.2)=0)) := by
    have nn := eqP (isPolyTime_comp det isPolyTime_intNatAbs) (isPolyTime_const 0)
    simpa using nn
  have nz := notP eq
  have test : IsPolyTime eligible := andP (getP false (fstP (sndP p)) (fstP isPolyTime_snd)) nz
  have run := iterateP (C:=ℕ) candidates test
  have pack := isPolyTime_pair (isPolyTime_id (α:=Query)) (sndP isPolyTime_fst)
  have endToEnd := isPolyTime_comp pack run
  exact endToEnd
end LPRounding.BorderSearch

/- The binary search visits the identical ordered pairs used by the
companion's maximal nonsingular minor selection, including rank zero. -/
namespace LPRounding.BorderSearch
open ComplexityTheory BitstringEncoding PolyTimeLib BoundedMachine FlowMachine
open Kintali.LinearProgramming
variable {m n h : ℕ}
def rectangle (M : Matrix (Fin m) (Fin n) ℤ) := List.ofFn fun i => List.ofFn (M i)
def pack (P : LPSystem (Fin m) (Fin n)) (on : Fin m → Bool) (h : ℕ) : Query :=
  ((rectangle P.coeff,List.range n),List.ofFn on,h)
def code (s : Minor m n) : Basis := List.ofFn fun k => ((s.rows k).val,(s.cols k).val)
def index (e : Fin m × Fin n) : Index := (e.1.val,e.2.val)
theorem extend_eq (s : Minor m n) (i : Fin m) (j : Fin n) :
    code (s.extend i j) = (i.val,j.val)::code s := by simp [code,Minor.extend,List.ofFn_succ]
theorem minor_eq (P : LPSystem (Fin m) (Fin n)) (s : Minor m n) :
    minor (rectangle P.coeff) (code s) = grid (s.matrix P) := by
  simp [minor,rectangle,code,grid,List.map_ofFn,Function.comp_def,cell,BoundedMachine.get,Minor.matrix]
  rfl
private theorem pairs_eq (P : LPSystem (Fin m) (Fin n)) (on : Fin m → Bool) :
    pairs (pack P on h) = (Minor.pairs m n).map index := by
  have ids (d : ℕ) : (List.finRange d).map Fin.val=List.range d := by apply List.ext_getElem <;> simp
  change (List.range (rectangle P.coeff).length).product (List.range (List.range n).length) = _
  rw [show (rectangle P.coeff).length=m from List.length_ofFn,List.length_range,←ids m,←ids n]
  simp only [Minor.pairs,List.product,List.flatMap_map,List.map_flatMap,List.map_map,index,Function.comp_def]
private theorem test_eq (P : LPSystem (Fin m) (Fin n)) (on : Fin m → Bool) (bd : ∀ i j, |P.coeff i j| ≤ (h:ℤ))
    (s : Minor m n) (pr : Fin m × Fin n) :
    eligible ((pack P on h,code s),index pr) =
      (on pr.1 && decide (determinant ((s.extend pr.1 pr.2).matrix P) ≠ 0)) := by
  let u := s.extend pr.1 pr.2
  have bound : ∀ i j, |u.matrix P i j| ≤ (h:ℤ) := fun i j => bd _ _
  simp only [eligible,pack,index,BoundedMachine.get,List.getElem?_ofFn,pr.1.isLt,↓reduceDIte,Option.getD_some]
  have same : BirdMachine.eval (minor (rectangle P.coeff) ((pr.1.val,pr.2.val)::code s),h) = determinant (u.matrix P) := by
    rw [←extend_eq,minor_eq,determinant_eq]
    exact BirdMachine.eval_eq_det _ bound
  simp only [same,←decide_not]
  rfl
private theorem advance_eq (P : LPSystem (Fin m) (Fin n)) (on : Fin m → Bool) (bd : ∀ i j, |P.coeff i j| ≤ (h:ℤ))
    (s : Minor m n) :
    advance pairs eligible (pack P on h,code s) =
      match s.next? P on with | none => code s | some (i,j) => code (s.extend i j) := by
  simp only [advance,pairs_eq,List.find?_map,Minor.next?,Function.comp_def,test_eq P on bd]
  cases (Minor.pairs m n).find? (fun p => on p.1 && decide (determinant ((s.extend p.1 p.2).matrix P) ≠ 0)) with
  | none => rfl
  | some e => exact (extend_eq s e.1 e.2).symm
theorem basis_eq (P : LPSystem (Fin m) (Fin n)) (on : Fin m → Bool) (bd : ∀ i j, |P.coeff i j| ≤ (h:ℤ)) :
    basis (pack P on h)=code (Minor.choose P on) := by
  let p := pack P on h
  have fix (s : Minor m n) (stop : s.next? P on=none) (xs : List ℕ) :
      xs.foldl (fun a _ => advance pairs eligible (p,a)) (code s) = code s := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.foldl_cons]
      rw [show advance pairs eligible (p,code s)=code s by rw [advance_eq P on bd,stop]]
      exact ih
  have loop (xs : List ℕ) (s : Minor m n) :
      xs.foldl (fun a _ => advance pairs eligible (p,a)) (code s) = code (Minor.grow P on xs.length s) := by
    induction xs generalizing s with
    | nil => rfl
    | cons k xs ih =>
      simp only [List.foldl_cons,List.length_cons,Minor.grow]
      rw [advance_eq P on bd]
      cases st : s.next? P on with
      | none => exact fix s st xs
      | some e => exact ih (s.extend e.1 e.2)
  have result := loop (List.range n) (Minor.empty m n)
  rw [List.length_range] at result
  have initial : code (Minor.empty m n) = [] := by simp [code,Minor.empty]
  rw [initial] at result
  exact result
end LPRounding.BorderSearch

/- Connect rational input rows and the supplied approximate point to the
integer matrix and nearly-tight mask read by the bordered-minor machine. -/
namespace LPRounding.PrepareRound
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
open Kintali.LinearProgramming
abbrev Source := Input × List ℚ
def P (u : Source) := system (dimension u.1) u.1.2
def x (u : Source) (j : Fin (dimension u.1)) := readQ u.2 j.val
def coords (u : Source) := List.range (dimension u.1)
def coeffs (u : Source) := (rows u.1).map fun r => (coords u).map (fun j => readI r.1 j)
def slacks (u : Source) := (rows u.1).map fun r =>
  (r.2:ℚ) - BudgetPadding.total (dimension u.1) (fun j => (readI r.1 j:ℚ)*readQ u.2 j)
def window (u : Source) : SlackMachine.Query :=
  (slacks u,epsilon u.1,SlackWindow.radix (dimension u.1) (height u.1))
def compile (u : Source) : BorderSearch.Query := ((coeffs u,coords u),SlackMachine.mask (window u),height u.1)
variable {T : Type} [BitstringEncoding T]
theorem castP {f : T → ℤ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x:ℚ)) := by
  simpa using isPolyTime_comp (g:=fun p : ℤ × ℕ => (p.1:ℚ)/(p.2:ℚ)) (isPolyTime_pair hf (isPolyTime_const 1)) isPolyTime_divIntRat
theorem mulQ {f g : T → ℚ} (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x*g x) :=
  isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_mulRat
theorem coordsP : IsPolyTime coords := idsP (BudgetPadding.left dimListP)
theorem coeffsP : IsPolyTime coeffs :=
  isPolyTime_mapCtx (BudgetPadding.left rowsP) (isPolyTime_mapCtx (BudgetPadding.left coordsP)
    (getP (0:ℤ) (fstP (sndP isPolyTime_fst)) isPolyTime_snd))
theorem slacksP : IsPolyTime slacks := by
  have rp := isPolyTime_snd (α:=Source) (β:=IRow)
  have sum := BudgetPadding.sumP (BudgetPadding.left (C:=IRow) coordsP)
    (mulQ (castP (getP (0:ℤ) (fstP (sndP isPolyTime_fst)) isPolyTime_snd))
      (getP (0:ℚ) (sndP (fstP isPolyTime_fst)) isPolyTime_snd))
  exact isPolyTime_mapCtx (BudgetPadding.left rowsP) (isPolyTime_comp (isPolyTime_pair (castP (sndP rp)) sum) isPolyTime_subRat)
theorem compileP : IsPolyTime compile := by
  have m := lenP dimListP
  have r := LPRounding.plus (LPRounding.times (LPRounding.times (LPRounding.times m m) heightP) boundP) (isPolyTime_const 2)
  have e : IsPolyTime epsilon := isPolyTime_comp (g:=fun p : ℤ × ℕ => (p.1:ℚ)/(p.2:ℚ)) (isPolyTime_pair (isPolyTime_const 1) divisorP) isPolyTime_divIntRat
  have win : IsPolyTime window := isPolyTime_pair slacksP (BudgetPadding.left (isPolyTime_pair e r))
  have mask := isPolyTime_comp win SlackMachine.maskP
  exact isPolyTime_pair (isPolyTime_pair coeffsP coordsP) (isPolyTime_pair mask (BudgetPadding.left heightP))

theorem slacks_eq (u : Source) : slacks u=List.ofFn ((P u).slack (x u)) := by
  apply List.ext_getElem
  · simp [slacks,rows]
  · intro i h1 h2
    simp only [slacks,rows,List.getElem_map,List.getElem_ofFn,BudgetPadding.total_eq]
    rfl
theorem compile_eq (u : Source) : compile u = BorderSearch.pack (P u) ((P u).nearlyTight (height u.1) (x u)) (height u.1) := by
  have mat : coeffs u = BorderSearch.rectangle (P u).coeff := by
    apply List.ext_getElem
    · simp [coeffs,rows,BorderSearch.rectangle]
    · intro i h1 h2
      simp [coeffs,rows,coords,FlowMachine.range_map,BorderSearch.rectangle,P,system]
  have mask : SlackMachine.mask (window u) = List.ofFn ((P u).nearlyTight (height u.1) (x u)) := by
    simp only [SlackMachine.mask,window,slacks_eq,SlackMachine.cutoff_eq,List.map_ofFn]
    rfl
  rw [compile,mat,mask]
  rfl
theorem bounds (u : Source) : ∀ i j, |(P u).coeff i j| ≤ (height u.1:ℤ) :=
  (limits (dimension u.1,u.1.2)).1
end LPRounding.PrepareRound

/- Serialize the companion's pivot repair. Each adjugate entry is Bird's
determinant of a matrix with one substituted unit row. -/
namespace LPRounding.AdjugateMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine FlowMachine
open Kintali.LinearProgramming PrepareRound
abbrev Core := (Grid × BorderSearch.Basis) × ℕ
def replaced (M : Grid) (t a : ℕ) := BirdMachine.cells M.length fun i j =>
  if i=t then (if j=a then (1:ℤ) else 0) else cell M i j
def cofactor (q : Core) (a t : ℕ) := BirdMachine.eval (replaced q.1.1 t a,q.2)
def pairAt (q : Core) (a : ℕ) := BoundedMachine.get (0,0) q.1.2 a
def liftEntry (q : Core) (j t : ℕ) := ((List.range q.1.2.length).map fun a =>
  if (pairAt q a).2=j then cofactor q a t else 0).sum
def correction (q : Core) (ss : List ℚ) (j : ℕ) := BudgetPadding.total q.1.2.length fun t =>
  (liftEntry q j t:ℚ)*readQ ss (pairAt q t).1
def applyTo (q : Core) (ss ys : List ℚ) (cols : List ℕ) := cols.map fun j =>
  readQ ys j + correction q ss j / (BirdMachine.eval (q.1.1,q.2):ℚ)
variable {A : Type} [BitstringEncoding A]
private theorem replaceP {M : A → Grid} {t a : A → ℕ} (hm : IsPolyTime M) (ht : IsPolyTime t) (ha : IsPolyTime a) :
    IsPolyTime (fun u => replaced (M u) (t u) (a u)) := by
  have top := fstP (isPolyTime_fst (α:=A × ℕ) (β:=ℕ))
  have i := sndP (isPolyTime_fst (α:=A × ℕ) (β:=ℕ))
  have j := isPolyTime_snd (α:=A × ℕ) (β:=ℕ)
  have v := ifP (eqP i (isPolyTime_comp top ht)) (ifP (eqP j (isPolyTime_comp top ha))
    (isPolyTime_const (1:ℤ)) (isPolyTime_const (0:ℤ))) (BirdMachine.entryP (isPolyTime_comp top hm) i j)
  simpa only [replaced,decide_eq_true_eq] using BirdMachine.cellsP hm v
private theorem cofactorP {q : A → Core} {a t : A → ℕ} (hq : IsPolyTime q) (ha : IsPolyTime a) (ht : IsPolyTime t) :
    IsPolyTime (fun u => cofactor (q u) (a u) (t u)) := by
  have mat := replaceP (fstP (fstP hq)) ht ha
  exact isPolyTime_comp (g:=BirdMachine.eval) (isPolyTime_pair mat (sndP hq)) BirdMachine.evalP
private theorem atP {q : A → Core} {a : A → ℕ} (hq : IsPolyTime q) (ha : IsPolyTime a) :
    IsPolyTime (fun u => pairAt (q u) (a u)) := getP (0,0) (sndP (fstP hq)) ha
private theorem liftP {q : A → Core} {j t : A → ℕ} (hq : IsPolyTime q) (hj : IsPolyTime j) (ht : IsPolyTime t) :
    IsPolyTime (fun u => liftEntry (q u) (j u) (t u)) := by
  have src := BudgetPadding.left (C:=ℕ) hq
  have term := ifP (eqP (sndP (atP src isPolyTime_snd)) (BudgetPadding.left hj))
    (cofactorP src isPolyTime_snd (BudgetPadding.left ht)) (isPolyTime_const (0:ℤ))
  simpa only [liftEntry,decide_eq_true_eq] using isPolyTime_comp
    (isPolyTime_mapCtx (idsP (sndP (fstP hq))) term) RecoveryMachine.intSum_poly
private theorem corrP {q : A → Core} {ss : A → List ℚ} {j : A → ℕ} (hq : IsPolyTime q) (hs : IsPolyTime ss) (hj : IsPolyTime j) :
    IsPolyTime (fun u => correction (q u) (ss u) (j u)) := by
  let qr := BudgetPadding.left (C:=ℕ) hq
  exact BudgetPadding.sumP (idsP (sndP (fstP hq))) (mulQ (castP (liftP qr (BudgetPadding.left hj) isPolyTime_snd))
    (getP (0:ℚ) (BudgetPadding.left hs) (fstP (atP qr isPolyTime_snd))))
theorem applyP {q : A → Core} {ss ys : A → List ℚ} {cols : A → List ℕ}
    (hq : IsPolyTime q) (hs : IsPolyTime ss) (hy : IsPolyTime ys) (hc : IsPolyTime cols) :
    IsPolyTime (fun u => applyTo (q u) (ss u) (ys u) (cols u)) := by
  have det := isPolyTime_comp (isPolyTime_pair (fstP (fstP hq)) (sndP hq)) BirdMachine.evalP
  have inv : IsPolyTime (fun z : ℤ => (z:ℚ)⁻¹) := by
    have sign := ifP (BoundedMachine.ltP (isPolyTime_id (α:=ℤ)) (isPolyTime_const 0)) (isPolyTime_const (-1:ℤ)) (isPolyTime_const (1:ℤ))
    have f := isPolyTime_comp (isPolyTime_pair sign isPolyTime_intNatAbs) isPolyTime_divIntRat
    convert f using 1
    funext z
    have az : (z.natAbs:ℚ)=|(z:ℚ)| := by
      rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
    by_cases hn : z<0
    · simp [hn,az,abs_of_neg (by exact_mod_cast hn : (z:ℚ)<0),one_div]
    · simp [hn,az,abs_of_nonneg (by exact_mod_cast le_of_not_gt hn : (0:ℚ)≤z),one_div]
  have den := isPolyTime_comp det inv
  have num := corrP (BudgetPadding.left hq) (BudgetPadding.left hs) isPolyTime_snd
  have div := mulQ num (BudgetPadding.left den)
  simpa only [applyTo,div_eq_mul_inv,readQ,BoundedMachine.get] using isPolyTime_mapCtx hc (isPolyTime_comp (isPolyTime_pair (getP (0:ℚ) (BudgetPadding.left hy) isPolyTime_snd) div) isPolyTime_addRat)

variable {m n h : ℕ}
def core (P : LPSystem (Fin m) (Fin n)) (s : Minor m n) (h : ℕ) : Core :=
  ((grid (s.matrix P),BorderSearch.code s),h)
private theorem replaced_eq {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (t a : Fin k) :
    replaced (grid M) t.val a.val = grid (M.updateRow t (Pi.single a 1)) := by
  simp only [replaced,BirdMachine.cells,show (grid M).length=k from List.length_ofFn,range_map]
  change List.ofFn _ = List.ofFn _
  congr 1
  funext i
  congr 1
  funext j
  rw [grid_cell M i j]
  by_cases hi : i=t <;> by_cases hj : j=a <;> simp [Matrix.updateRow_apply,hi,hj,Fin.val_inj]
private theorem cof_eq (P : LPSystem (Fin m) (Fin n)) (s : Minor m n) (hp : 0<h)
    (bound : ∀ i j, |P.coeff i j|≤(h:ℤ)) (a t : Fin s.rank) :
    cofactor (core P s h) a.val t.val = Minor.adjugate (s.matrix P) a t := by
  have bd : ∀ i j, |((s.matrix P).updateRow t (Pi.single a 1)) i j| ≤ (h:ℤ) := by
    intro i j
    by_cases hi : i=t <;> by_cases hj : j=a <;> simp [Matrix.updateRow_apply,hi,hj,Minor.matrix,bound]
    omega
  simp only [cofactor,core,replaced_eq,BirdMachine.eval_eq_det _ bd,Minor.adjugate,Matrix.of_apply,determinant_eq]
private theorem at_eq (P : LPSystem (Fin m) (Fin n)) (s : Minor m n) (a : Fin s.rank) :
    pairAt (core P s h) a.val = ((s.rows a).val,(s.cols a).val) := by
  simp [pairAt,core,BorderSearch.code,BoundedMachine.get]
private theorem lift_eq (P : LPSystem (Fin m) (Fin n)) (s : Minor m n) (hp : 0<h)
    (bd : ∀ i j, |P.coeff i j|≤(h:ℤ)) (j : Fin n) (t : Fin s.rank) :
    liftEntry (core P s h) j.val t.val = (s.pivot P).lift j t := by
  have dim : (core P s h).1.2.length=s.rank := List.length_ofFn
  simp only [liftEntry,dim,range_map,List.sum_ofFn,at_eq,cof_eq P s hp bd,
    Minor.pivot,Matrix.mul_apply,Minor.selector,Matrix.of_apply,Fin.val_inj,ite_mul,one_mul,zero_mul]
theorem apply_eq (P : LPSystem (Fin m) (Fin n)) (s : Minor m n) (hp : 0<h)
    (bd : ∀ i j, |P.coeff i j|≤(h:ℤ)) (ys : List ℚ) (x : Fin n → ℚ) (yx : ∀ j,readQ ys j.val=x j) :
    applyTo (core P s h) (List.ofFn (P.slack x)) ys (List.range n) = List.ofFn ((s.pivot P).repair P x) := by
  rw [applyTo,range_map]
  congr 1
  funext j
  have dim : (core P s h).1.2.length=s.rank := List.length_ofFn
  have den := BirdMachine.eval_eq_det (s.matrix P) (h:=h) (fun i j => bd _ _)
  change readQ ys j.val + correction (core P s h) _ j.val / (BirdMachine.eval (grid (s.matrix P),h):ℚ) = _
  rw [den,yx]
  simp only [correction,dim,BudgetPadding.total_eq,lift_eq P s hp bd,at_eq]
  simp [readQ,Pivot.repair,Matrix.mulVec,dotProduct,Minor.pivot,div_eq_mul_inv,mul_comm,Matrix.map_apply]
end LPRounding.AdjugateMachine

/- Exact perturbation and rational recovery for the registered LP leaf.
The runtime certificate applies to every typed input under the board's
canonical bitstring encoding. The full root still uses the ellipsoid leaf. -/
namespace LPRounding
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
open Kintali.LinearProgramming PrepareRound
def selectedBasis (u : Source) := BorderSearch.basis (compile u)
def recoveryCore (u : Source) : AdjugateMachine.Core :=
  ((BorderSearch.minor (coeffs u) (selectedBasis u),selectedBasis u),height u.1)
def runRound (u : Source) := AdjugateMachine.applyTo (recoveryCore u) (slacks u) u.2 (coords u)
theorem runRoundP : IsPolyTime runRound := by
  have b : IsPolyTime selectedBasis := isPolyTime_comp (g:=BorderSearch.basis) compileP BorderSearch.basisP
  have minor := isPolyTime_comp (isPolyTime_pair coeffsP b) BorderSearch.minorP
  have ctx : IsPolyTime recoveryCore := isPolyTime_pair (isPolyTime_pair minor b) (BudgetPadding.left heightP)
  exact AdjugateMachine.applyP ctx slacksP isPolyTime_snd coordsP

theorem runRound_eq (u : Source) : runRound u=roundPoint u := by
  let on := (P u).nearlyTight (height u.1) (x u)
  let s := Minor.choose (P u) on
  have basis : selectedBasis u=BorderSearch.code s := by
    unfold selectedBasis
    rw [compile_eq]
    exact BorderSearch.basis_eq _ _ (bounds u)
  have mat : coeffs u=BorderSearch.rectangle (P u).coeff := congrArg (fun v : BorderSearch.Query => v.1.1) (compile_eq u)
  have ctx : recoveryCore u=AdjugateMachine.core (P u) s (height u.1) := by
    simp only [recoveryCore,mat,basis,BorderSearch.minor_eq,AdjugateMachine.core]
  rw [runRound,ctx,slacks_eq]
  exact AdjugateMachine.apply_eq (P u) s (height_pos u.1) (bounds u) u.2 (x u) (fun _ => rfl)

theorem roundPointP : IsPolyTime roundPoint := (funext runRound_eq) ▸ runRoundP
theorem perturbation_leaf : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H1_R1.H1 :=
  leaf_of_round roundPointP
end LPRounding

theorem OMA.solution : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H1_R1.H1 :=
  LPRounding.perturbation_leaf

end Perturbation
