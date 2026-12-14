import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-
Adapted from https://github.com/jmoy/farkas_lean/tree/30c319dd52ca89cfa82a68352b1f39f4f3026fc2/FarkasLean
AlgebraHelpers.lean, FourierMotzkin.lean, Farkas1.lean.
The MIT license for these sources follows.

Copyright 2026 Jyotirmoy Bhattacharya

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

universe u v

open Matrix

namespace FarkasLemma

lemma mulVec_lastCases_split
    {m : Type*} {F : Type*} [Semiring F] {n : ℕ}
    (A : Matrix m (Fin (n + 1)) F)
    (xₙ : F)
    (x' : Fin n → F)
    (i : m) :
    A.mulVec (Fin.lastCases xₙ x') i
      = (A.submatrix id Fin.castSucc i ⬝ᵥ x') + A i (Fin.last n) * xₙ := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

lemma dotProduct_mul_right
  {F : Type*} [CommSemiring F] {n : ℕ}
    (a x : Fin n → F)
    (c : F) :
    ((fun j : Fin n => a j * c) ⬝ᵥ x) = (a ⬝ᵥ x) * c := by
  calc
    ((fun j : Fin n => a j * c) ⬝ᵥ x)
        = ∑ j : Fin n, (a j * c) * x j := by simp [dotProduct]
    _ = ∑ j : Fin n, (a j * x j) * c := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          ring
    _ = (∑ j : Fin n, a j * x j) * c := by
          rw [← Finset.sum_mul]
    _ = (a ⬝ᵥ x) * c := by simp [dotProduct]

lemma dotProduct_scaled_inv_mul
    {F : Type*} [Field F] {n : ℕ}
    (a x : Fin n → F)
    (c : F)
    (hc : c ≠ 0) :
    ((fun j : Fin n => a j * c⁻¹) ⬝ᵥ x) * c = a ⬝ᵥ x := by
  calc
    ((fun j : Fin n => a j * c⁻¹) ⬝ᵥ x) * c
        = ((a ⬝ᵥ x) * c⁻¹) * c := by
            rw [dotProduct_mul_right]
    _ = a ⬝ᵥ x := by
          field_simp [hc]

lemma dotProduct_mul_inv
  {F : Type*} [Field F] {n : ℕ}
    (a x : Fin n → F)
    (c : F) :
    ((fun j : Fin n => a j * c⁻¹) ⬝ᵥ x) = (a ⬝ᵥ x) * c⁻¹ := by
  simpa using dotProduct_mul_right a x c⁻¹

lemma split_add_mul_inv
    {F : Type*} [Field F]
    (u x c : F)
    (hc : c ≠ 0) :
    ((u + c * x) * c⁻¹) = u * c⁻¹ + x := by
  calc
    ((u + c * x) * c⁻¹)
        = u * c⁻¹ + (c * x) * c⁻¹ := by ring
    _ = u * c⁻¹ + x := by
          have hx : (c * x) * c⁻¹ = x := by
            calc
              (c * x) * c⁻¹ = x * (c * c⁻¹) := by ring
              _ = x := by simp [mul_inv_cancel₀ hc]
          simp [hx]

lemma mul_inv_cancel_right
    {F : Type*} [Field F]
    (a c : F)
    (hc : c ≠ 0) :
    (a * c⁻¹) * c = a := by
  calc
    (a * c⁻¹) * c = a * (c⁻¹ * c) := by ring
    _ = a := by simp [inv_mul_cancel₀ hc]

lemma upper_bound_from_linear_pos
  {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (u x b c : F)
    (hc : 0 < c)
    (hlin : u + c * x ≤ b) :
    x + u * c⁻¹ ≤ b * c⁻¹ := by
  have hscaled : (u + c * x) * c⁻¹ ≤ b * c⁻¹ :=
    mul_le_mul_of_nonneg_right hlin (inv_nonneg.mpr (le_of_lt hc))
  calc
    x + u * c⁻¹ = u * c⁻¹ + x := by ring
    _ = (u + c * x) * c⁻¹ := by
          symm
          exact split_add_mul_inv u x c (ne_of_gt hc)
    _ ≤ b * c⁻¹ := hscaled

lemma lower_bound_from_linear_neg
  {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (u x b c : F)
    (hc : c < 0)
    (hlin : u + c * x ≤ b) :
    b * c⁻¹ ≤ x + u * c⁻¹ := by
  have hscaled : b * c⁻¹ ≤ (u + c * x) * c⁻¹ :=
    mul_le_mul_of_nonpos_right hlin (inv_nonpos.mpr (le_of_lt hc))
  calc
    b * c⁻¹ ≤ (u + c * x) * c⁻¹ := hscaled
    _ = u * c⁻¹ + x := split_add_mul_inv u x c (ne_of_lt hc)
    _ = x + u * c⁻¹ := by ring

end FarkasLemma



namespace FarkasLemma

-- A helper lemma first

-- Given finite index sets of lower and upper bounds in a lattice, if every lower bound
-- is below every upper bound, then there exists an element lying between all lowers
-- and all uppers.
--
-- If one side is empty, the witness is chosen from the nonempty side via `sup'`/`inf'`;
-- if both are empty, a witness is provided by `h_nonempty`.
private lemma finite_bounds_witness
    {ι : Type*} [Finite ι]
    {κ : Type*} [Finite κ]
    {F : Type*} [Lattice F]
    (h_nonempty : Nonempty F)
    (lhss : ι → F)
    (rhss : κ → F)
    (h : ∀ i j, lhss i ≤ rhss j) :
    ∃ x : F, ((∀ i, lhss i ≤ x) ∧ (∀ j, x ≤ rhss j)) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  by_cases hi: Nonempty ι
  · -- lhss is nonempty, use sup over it
    exact ⟨ Finset.univ.sup' Finset.univ_nonempty lhss,
            fun i => Finset.univ.le_sup' lhss (Finset.mem_univ i),
            fun j => Finset.sup'_le _ _ (fun i _ => h i j) ⟩
  · by_cases hj: Nonempty κ
    · -- rhss is nonempty, use inf over it
      exact ⟨ Finset.univ.inf' Finset.univ_nonempty rhss,
              fun i => False.elim (hi ⟨i⟩),
              fun j => Finset.univ.inf'_le _ (Finset.mem_univ j) ⟩
    · -- both are empty, any element will do
      obtain ⟨x⟩ := h_nonempty
      exact ⟨x,fun i => False.elim (hi ⟨i⟩),
               fun j => False.elim (hj ⟨j⟩)⟩

/--
`Fourier_Motzkin` performs one-step Fourier–Motzkin elimination on the last variable
of a finite linear system `A.mulVec x ≤ b`.

It constructs a finite index type `κ` and a nonnegative matrix `M` such that:
* the last column is eliminated: `(M * A) i (Fin.last n) = 0`,
* feasibility is preserved and reflected:
  the original system in `n+1` variables is feasible iff the projected system
  `(M * (A.submatrix id Fin.castSucc)).mulVec x' ≤ M.mulVec b` is feasible in `n` variables.

This is the standard elimination step used in proofs of Farkas-type results.
-/
theorem Fourier_Motzkin
  {m : Type u}
  {F : Type v}
  [Fintype m]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {n : ℕ}
  (A : Matrix m (Fin (n + 1)) F)
  (b : m → F) :
  ∃ κ : Type u, ∃ _ : Fintype κ, ∃ M : Matrix κ m F,
      (∀ i j, 0 ≤ M i j) ∧
      (∀ i, (M * A) i (Fin.last n) = 0) ∧
      ((∃ x : Fin (n + 1) → F, A.mulVec x ≤ b) ↔
        ∃ x' : Fin n → F,
          (M * (A.submatrix id Fin.castSucc)).mulVec x' ≤ M.mulVec b) := by
  /-

  ----------------------------------------------
  PART 1. Definitions and setup.
  ----------------------------------------------

  -/
  -- Split A into its final column and remaining columns
  let Aₙ : m → F := fun i => A i (Fin.last n)
  let A₀ : Matrix m (Fin n) F := A.submatrix id Fin.castSucc
  -- Partition rows by the sign of the eliminated variable coefficient.
  let posRow : Finset m := Finset.univ.filter (fun i => 0 < Aₙ i)
  let negRow : Finset m := Finset.univ.filter (fun i => Aₙ i < 0)
  let zeroRow : Finset m := Finset.univ.filter (fun i => Aₙ i = 0)
  -- New row index type after elimination:
  -- * `inl (iPos, iNeg)` for combined inequalities from positive/negative rows,
  -- * `inr iZero` for rows already independent of the eliminated variable.
  let κ : Type _ := ((↥posRow × ↥negRow) ⊕ ↥zeroRow)
  -- Normalized coefficient/bound functions used to isolate `xₙ`.
  let posCoeffs : posRow -> Fin n -> F := fun i j => A₀ i j * (Aₙ i)⁻¹
  let posb : posRow -> F := fun i => b i * (Aₙ i)⁻¹
  let negCoeffs : negRow -> Fin n -> F := fun i j => A₀ i j * (Aₙ i)⁻¹
  let negb : negRow -> F := fun i => b i * (Aₙ i)⁻¹
  let zeroCoeffs : zeroRow -> Fin n -> F := fun i j => A₀ i j
  let zerob : zeroRow -> F := fun i => b i
  -- Eliminated system `(A', b')` in `n` variables.
  let A' : Matrix κ (Fin n) F := fun i j => match i with
    | Sum.inl (iPos, iNeg) => posCoeffs iPos j - negCoeffs iNeg j
    | Sum.inr iZero => zeroCoeffs iZero j
  let b' : κ -> F := fun i => match i with
    | Sum.inl (iPos, iNeg) => posb iPos - negb iNeg
    | Sum.inr iZero => zerob iZero
  /-

  ----------------------------------------------
  PART 2. Forward direction.
  ----------------------------------------------
  Every solution of the original system projects to
  a solution of the eliminated system.


  -/
  have hlft: ∀ x : Fin (n + 1) → F,
        A.mulVec x ≤ b → ∃ x' : Fin n → F, A'.mulVec x' ≤ b' := by
    intro x hx
    -- Just dropping the last coordinate is going to be enough
    -- But the value of the last coordinate will have work to do.
    let x' : Fin n → F := fun j => x (Fin.castSucc j)
    let xₙ := x (Fin.last n)
    use x'
    intro i
    match i with
    | Sum.inl (iPos, iNeg) =>
      -- We have to satisfy a combined inequality arising from a positive
      -- and a negative row.
      -- Strategy: use the eliminated coordinate `xₙ` itself as a witness.
      -- From the positive row we derive an upper bound on `xₙ`, and from the
      -- negative row a lower bound on `xₙ`; combining these yields the reduced
      -- inequality for the `(iPos, iNeg)` row.
      --
      -- Now the real work begins. We will use xₙ to chain two inequalities
      -- Derive the upper-bound inequality for xₙ from the positive row.
      have h₁ : xₙ ≤ posb iPos - (posCoeffs iPos) ⬝ᵥ x' := by
        have hpos : 0 < Aₙ iPos := (Finset.mem_filter.mp iPos.property).2
        have hrow_pos := hx iPos
        have hpos_ne : Aₙ iPos ≠ 0 := ne_of_gt hpos
        have hlin_pos :
            (A₀ iPos ⬝ᵥ x') + Aₙ iPos * xₙ ≤ b iPos := by
          simpa [Matrix.mulVec, dotProduct, x', xₙ, Aₙ, Fin.sum_univ_castSucc, add_assoc, add_left_comm, add_comm, A₀] using hrow_pos
        have hdot_pos :
            (posCoeffs iPos) ⬝ᵥ x' = (A₀ iPos ⬝ᵥ x') * (Aₙ iPos)⁻¹ := by
          simpa [posCoeffs] using dotProduct_mul_inv (A₀ iPos) x' (Aₙ iPos)
        have hbound_pos : xₙ + (posCoeffs iPos) ⬝ᵥ x' ≤ posb iPos := by
          calc
            xₙ + (posCoeffs iPos) ⬝ᵥ x'
                = xₙ + (A₀ iPos ⬝ᵥ x') * (Aₙ iPos)⁻¹ := by rw [hdot_pos]
            _ ≤ b iPos * (Aₙ iPos)⁻¹ :=
              upper_bound_from_linear_pos
                (A₀ iPos ⬝ᵥ x') xₙ (b iPos) (Aₙ iPos) hpos hlin_pos
            _ = posb iPos := by simp [posb]
        simpa [le_sub_iff_add_le] using hbound_pos
      -- Derive the lower-bound inequality for xₙ from the negative row.
      have h₂ : negb iNeg - (negCoeffs iNeg) ⬝ᵥ x' ≤ xₙ := by
        have hneg : Aₙ iNeg < 0 := (Finset.mem_filter.mp iNeg.property).2
        have hrow_neg := hx iNeg
        have hneg_ne : Aₙ iNeg ≠ 0 := ne_of_lt hneg
        have hlin_neg :
            (A₀ iNeg ⬝ᵥ x') + Aₙ iNeg * xₙ ≤ b iNeg := by
          simpa [Matrix.mulVec, dotProduct, x', xₙ, Aₙ, Fin.sum_univ_castSucc, add_assoc, add_left_comm, add_comm, A₀] using hrow_neg
        have hdot_neg :
            (negCoeffs iNeg) ⬝ᵥ x' = (A₀ iNeg ⬝ᵥ x') * (Aₙ iNeg)⁻¹ := by
          simpa [negCoeffs] using dotProduct_mul_inv (A₀ iNeg) x' (Aₙ iNeg)
        have hbound_neg : negb iNeg ≤ xₙ + (negCoeffs iNeg) ⬝ᵥ x' := by
          calc
            negb iNeg = b iNeg * (Aₙ iNeg)⁻¹ := by simp [negb]
            _ ≤ xₙ + (A₀ iNeg ⬝ᵥ x') * (Aₙ iNeg)⁻¹ :=
              lower_bound_from_linear_neg
                (A₀ iNeg ⬝ᵥ x') xₙ (b iNeg) (Aₙ iNeg) hneg hlin_neg
            _ = xₙ + (negCoeffs iNeg) ⬝ᵥ x' := by rw [hdot_neg]
        simpa [sub_le_iff_le_add] using hbound_neg
      -- Combine the upper and lower bounds to get the eliminated inequality.
      have h_combined : (posCoeffs iPos) ⬝ᵥ x' - negCoeffs iNeg ⬝ᵥ x'
                          ≤ posb iPos - negb iNeg := by
        linarith [h₁, h₂]
      simpa [A', b', Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib] using h_combined
    --
    | Sum.inr iZero =>
      -- A zero row is easy, the reduced inequality is the same as the original
      simp only [A', b', Matrix.mulVec,zeroCoeffs, zerob]
      have hzero : Aₙ iZero = 0 := (Finset.mem_filter.mp iZero.property).2
      have hzero' : A iZero (Fin.last n) = 0 := by simpa [Aₙ] using hzero
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hzero', A₀, x'] using hx iZero
  /-

  ----------------------------------------------
  PART 3. Backward direction.
  ----------------------------------------------

  From an eliminated solution, reconstruct a witness
  for the eliminated coordinate and then lift back to the original system.



  -/
  have hright : ∀ x' : Fin n → F,
        A'.mulVec x' ≤ b' → ∃ x : Fin (n + 1) → F, A.mulVec x ≤ b := by
    intro x' hsol
    -- Candidate lower/upper bounds for the eliminated variable.
    let valpos : posRow → F := fun i => posb i - (posCoeffs i) ⬝ᵥ x'
    let valneg : negRow → F := fun i => negb i - (negCoeffs i) ⬝ᵥ x'
    -- Pairwise compatibility of lower and upper bounds follows from `hsol`.
    have hbounds : ∀ iNeg iPos, valneg iNeg ≤ valpos iPos := by
      intro iNeg iPos
      have := hsol (Sum.inl (iPos, iNeg))
      dsimp [A', b'] at this
      have hlin :
          (posCoeffs iPos) ⬝ᵥ x' - (negCoeffs iNeg) ⬝ᵥ x' ≤ posb iPos - negb iNeg := by
        simpa [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib] using this
      have hbound :
          negb iNeg - (negCoeffs iNeg) ⬝ᵥ x' ≤
        posb iPos - (posCoeffs iPos) ⬝ᵥ x' := by
        linarith [hlin]
      simpa [valpos, valneg] using hbound
    -- Choose `xₙ` between all lower and upper bounds.
    obtain ⟨xₙ, h_xₙn, h_xₙp⟩ := finite_bounds_witness ⟨0⟩ valneg valpos hbounds
    -- Reassemble the full vector from `xₙ` and `x'`.
    let x : Fin (n + 1) → F := Fin.lastCases xₙ x'
    -- We need to show that this will work
    refine ⟨x, fun i => ?_⟩
    by_cases hlast : Aₙ i = 0
    -- The zero row is the easy case
    · let iZero : zeroRow := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlast⟩⟩
      have hlast' : A i (Fin.last n) = 0 := by simpa [Aₙ] using hlast
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hlast', x, A', b', zeroCoeffs, zerob, A₀, iZero]
        using hsol (Sum.inr iZero)
    · cases lt_or_gt_of_ne hlast with
      | inl hneg =>
      -- Negative row
        let iNeg : negRow := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg⟩⟩
        have hiNeg : (iNeg : m) = i := rfl
        have h := h_xₙn iNeg
        dsimp [valneg] at h
        rw [sub_le_iff_le_add] at h
        rw [add_comm] at h
        have h_scaled := mul_le_mul_of_nonpos_right h (le_of_lt hneg)
        have h_scaled' : (xₙ + (negCoeffs iNeg) ⬝ᵥ x') * Aₙ iNeg ≤ negb iNeg * Aₙ iNeg := by
          simpa [hiNeg, add_comm] using h_scaled
        have hdot_neg : A₀ i ⬝ᵥ x' = ((negCoeffs iNeg) ⬝ᵥ x') * Aₙ iNeg := by
          calc
            A₀ i ⬝ᵥ x' = A₀ iNeg ⬝ᵥ x' := by simp [hiNeg]
            _ = ((fun j : Fin n => A₀ iNeg j * (Aₙ iNeg)⁻¹) ⬝ᵥ x') * Aₙ iNeg := by
                  symm
                  exact dotProduct_scaled_inv_mul (A₀ iNeg) x' (Aₙ iNeg) (ne_of_lt hneg)
            _ = ((negCoeffs iNeg) ⬝ᵥ x') * Aₙ iNeg := by rfl
        calc
          A.mulVec x i
              = (A₀ i ⬝ᵥ x') + Aₙ i * xₙ := by
                  simpa [x, A₀, Aₙ] using mulVec_lastCases_split A xₙ x' i
          _ = ((negCoeffs iNeg) ⬝ᵥ x') * Aₙ iNeg + xₙ * Aₙ iNeg := by
                rw [hdot_neg]
                simp [Aₙ, hiNeg, mul_comm]
          _ = (xₙ + (negCoeffs iNeg) ⬝ᵥ x') * Aₙ iNeg := by ring
          _ ≤ negb iNeg * Aₙ iNeg := h_scaled'
          _ = b i := by
                calc
                  negb iNeg * Aₙ iNeg
                      = (b iNeg * (Aₙ iNeg)⁻¹) * Aₙ iNeg := by simp [negb]
                  _ = b iNeg := by
                    simpa using mul_inv_cancel_right (b iNeg) (Aₙ iNeg) (ne_of_lt hneg)
                  _ = b i := by simp [hiNeg]
      | inr hpos =>
      -- Positive row
        let iPos : posRow := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩⟩
        have hiPos : (iPos : m) = i := rfl
        have h := h_xₙp iPos
        dsimp [valpos] at h
        rw [le_sub_iff_add_le, add_comm] at h
        have h_scaled := mul_le_mul_of_nonneg_right h (le_of_lt hpos)
        have h_scaled' : ((posCoeffs iPos) ⬝ᵥ x' + xₙ) * Aₙ iPos ≤ posb iPos * Aₙ iPos := by
          simpa [hiPos] using h_scaled
        have hdot_pos : A₀ i ⬝ᵥ x' = ((posCoeffs iPos) ⬝ᵥ x') * Aₙ iPos := by
          calc
            A₀ i ⬝ᵥ x' = A₀ iPos ⬝ᵥ x' := by simp [hiPos]
            _ = ((fun j : Fin n => A₀ iPos j * (Aₙ iPos)⁻¹) ⬝ᵥ x') * Aₙ iPos := by
                  symm
                  exact dotProduct_scaled_inv_mul (A₀ iPos) x' (Aₙ iPos) hpos.ne'
            _ = ((posCoeffs iPos) ⬝ᵥ x') * Aₙ iPos := by rfl
        calc
          A.mulVec x i
              = (A₀ i ⬝ᵥ x') + Aₙ i * xₙ := by
                  simpa [x, A₀, Aₙ] using mulVec_lastCases_split A xₙ x' i
          _ = ((posCoeffs iPos) ⬝ᵥ x') * Aₙ iPos + xₙ * Aₙ iPos := by
                rw [hdot_pos]
                simp [Aₙ, hiPos, mul_comm]
          _ = ((posCoeffs iPos) ⬝ᵥ x' + xₙ) * Aₙ iPos := by ring
          _ ≤ posb iPos * Aₙ iPos := h_scaled'
          _ = b i := by
                calc
                  posb iPos * Aₙ iPos
                      = (b iPos * (Aₙ iPos)⁻¹) * Aₙ iPos := by simp [posb]
                  _ = b iPos := by
                    simpa using mul_inv_cancel_right (b iPos) (Aₙ iPos) hpos.ne'
                  _ = b i := by simp [hiPos]
  /-

  ----------------------------------------------
  PART 4. Assembling the products
  ----------------------------------------------

  The difficult mathematical work has been done.
  Now we have to assemble the products into the form required by
  the statement of the theorem.

  -/
  classical
  -- Build a nonnegative combination matrix `M` realizing the elimination:
  -- rows for `(iPos,iNeg)` combine one positive and one negative row,
  -- zero rows are copied.
  let M : Matrix κ m F := fun i j =>
    match i with
    | Sum.inl (iPos, iNeg) =>
      (if (j : m) = (iPos : m) then (Aₙ iPos)⁻¹ else 0) +
      (if (j : m) = (iNeg : m) then -(Aₙ iNeg)⁻¹ else 0)
    | Sum.inr iZero =>
        if (j : m) = (iZero : m) then 1 else 0
  -- Identify abstract eliminated data `(A', b')` with matrix expressions via `M`.
  have hA'_eq : A' = M * A₀ := by
    ext i j
    cases i with
    | inl ij =>
      rcases ij with ⟨iPos, iNeg⟩
      rw [Matrix.mul_apply]
      simp [A', M, posCoeffs, negCoeffs, A₀, add_mul, Finset.sum_add_distrib]
      ring
    | inr iZero =>
      rw [Matrix.mul_apply]
      simp [A', M, zeroCoeffs, A₀]
  have hb'_eq : b' = M.mulVec b := by
    ext i
    cases i with
    | inl ij =>
      rcases ij with ⟨iPos, iNeg⟩
      rw [Matrix.mulVec, dotProduct]
      simp [b', M, posb, negb, add_mul, Finset.sum_add_distrib]
      ring
    | inr iZero =>
      rw [Matrix.mulVec, dotProduct]
      simp [b', M, zerob]
  -- `M` is entrywise nonnegative.
  have hM_nonneg : ∀ i j, 0 ≤ M i j := by
    intro i j
    cases i with
    | inl ij =>
      rcases ij with ⟨iPos, iNeg⟩
      refine add_nonneg ?_ ?_
      · by_cases h : (j : m) = (iPos : m)
        · simpa [M, h] using inv_nonneg.mpr (le_of_lt (Finset.mem_filter.mp iPos.property).2)
        · simp [h]
      · by_cases h : (j : m) = (iNeg : m)
        · simpa [M, h]
            using neg_nonneg.mpr (inv_nonpos.mpr (le_of_lt (Finset.mem_filter.mp iNeg.property).2))
        · simp [h]
    | inr iZero =>
      by_cases h0 : (j : m) = (iZero : m)
      · simp [M, h0]
      · simp [M, h0]
  -- Multiplying by `M` eliminates the last column exactly.
  have hM_last_zero : ∀ i, (M * A) i (Fin.last n) = 0 := by
    intro i
    cases i with
    | inl ij =>
      rcases ij with ⟨iPos, iNeg⟩
      have hposnz : Aₙ iPos ≠ 0 := ne_of_gt (Finset.mem_filter.mp iPos.property).2
      have hnegnz : Aₙ iNeg ≠ 0 := ne_of_lt (Finset.mem_filter.mp iNeg.property).2
      rw [Matrix.mul_apply]
      simp [M, Aₙ, hposnz, hnegnz, add_mul, Finset.sum_add_distrib]
    | inr iZero =>
      rw [Matrix.mul_apply]
      simp [M, Aₙ, (Finset.mem_filter.mp iZero.property).2]
  -- Main equivalence rewritten in terms of `M`.
  have h_equiv_M :
      (∃ x : Fin (n + 1) → F, A.mulVec x ≤ b) ↔
        ∃ x' : Fin n → F,
          (M * A₀).mulVec x' ≤ M.mulVec b := by
    constructor
    · rintro ⟨x, hx⟩
      rcases hlft x hx with ⟨x', hElim⟩
      refine ⟨x', ?_⟩
      simpa only [hA'_eq, hb'_eq] using hElim
    · rintro ⟨x', hxElim⟩
      have hA'ineq : A'.mulVec x' ≤ b' := by
        simpa only [hA'_eq, hb'_eq] using hxElim
      exact hright x' hA'ineq
  -- Package all existential witnesses and side conditions.
  exact ⟨κ, inferInstance, M, hM_nonneg, hM_last_zero, by simpa [A₀] using h_equiv_M⟩
end FarkasLemma



open Matrix
/-
Either the system or its dual is feasible.

Either Ax <= b has a solution, or
y >=0, y'A = 0, y'b < 0 has a solution.

We prove it using our Fourier-Motzkin elimination theorem.
-/

namespace FarkasLemma

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {m : Type*} [Fintype m]

/-!
## Definitions using Matrix Operations
A is an m × n matrix.
`A.mulVec x` is matrix-vector multiplication (Ax).
`vecMul y A` is vector-matrix multiplication (y^T A).
-/

def Farkas1Primal {n : ℕ} (A : Matrix m (Fin n) F) (b : m → F) : Prop :=
  ∃ x : Fin n → F, A.mulVec x ≤  b

def Farkas1Dual {n : ℕ} (A : Matrix m (Fin n) F) (b : m → F) : Prop :=
  ∃ y : m → F, (∀ j, 0 ≤ y j) ∧ (y ᵥ* A = 0) ∧ (y ⬝ᵥ b < 0)

/-!
## Mutual Exclusivity
Matrix associativity makes this trivial compared to manual sums.
-/

theorem Farkas1Exclusive {n : ℕ} (A : Matrix m (Fin n) F) (b : m → F) :
  ¬(Farkas1Primal A b ∧ Farkas1Dual A b) := by
  rintro ⟨⟨x, hAx⟩, ⟨y, hy, hyA, hyb⟩⟩
  have hyb_nonneg : 0 ≤ y ⬝ᵥ b := by
    have hdot_le : y ⬝ᵥ (A *ᵥ x) ≤ y ⬝ᵥ b := by
      simpa using dotProduct_le_dotProduct_of_nonneg_left hAx hy
    have hdot_eq : y ⬝ᵥ (A *ᵥ x) = 0 := by
      calc
        y ⬝ᵥ (A *ᵥ x) = (y ᵥ* A) ⬝ᵥ x := by
          simpa using Matrix.dotProduct_mulVec y A x
        _ = 0 := by simp [hyA]
    have hzero : 0 ≤ y ⬝ᵥ (A *ᵥ x) := by
      simp [hdot_eq]
    exact le_trans hzero hdot_le
  linarith

private theorem liftDual_of_fourierMotzkin {κ : Type*} [Fintype κ] {n : ℕ}
    (A : Matrix m (Fin (n + 1)) F) (b : m → F) (M : Matrix κ m F)
    (hM_last : ∀ i, (M * A) i (Fin.last n) = 0)
    (hMt_nonneg : ∀ i j, 0 ≤ (M.transpose) i j)
  (y' : κ → F)
  (hy'_nonneg : ∀ j, 0 ≤ y' j)
  (hy'_Ared : y' ᵥ* (M * (A.submatrix id Fin.castSucc)) = 0)
  (hy'_bred : y' ⬝ᵥ M.mulVec b < 0) :
  let y : m → F := M.transpose.mulVec y'
  (∀ j, 0 ≤ y j) ∧ (y ᵥ* A = 0) ∧ (y ⬝ᵥ b < 0) := by
  have hy_nonneg : ∀ j, 0 ≤ (M.transpose.mulVec y') j := by
    intro j
    exact dotProduct_nonneg_of_nonneg (hMt_nonneg j) hy'_nonneg
  have hy'_Acast : y' ᵥ* ((M * A).submatrix id Fin.castSucc) = 0 := by
    have hAred_eq : M * (A.submatrix id Fin.castSucc) = (M * A).submatrix id Fin.castSucc := by
      simpa using
        (submatrix_mul M A id id Fin.castSucc Function.bijective_id).symm
    simpa [hAred_eq] using hy'_Ared
  have hy'_MA : y' ᵥ* (M * A) = 0 := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [Matrix.vecMul, dotProduct, hM_last]
    · intro k
      simpa [Matrix.vecMul, dotProduct] using congr_fun hy'_Acast k
  have hyA : (M.transpose.mulVec y') ᵥ* A = 0 := by
    calc
      (M.transpose.mulVec y') ᵥ* A = (y' ᵥ* M) ᵥ* A := by
        rw [Matrix.mulVec_transpose]
      _ = y' ᵥ* (M * A) := by
        rw [Matrix.vecMul_vecMul]
      _ = 0 := hy'_MA
  have hyb : (M.transpose.mulVec y') ⬝ᵥ b < 0 := by
    calc
      (M.transpose.mulVec y') ⬝ᵥ b = (y' ᵥ* M) ⬝ᵥ b := by
        rw [Matrix.mulVec_transpose]
      _ = y' ⬝ᵥ M.mulVec b := by
        symm
        simpa using Matrix.dotProduct_mulVec y' M b
      _ < 0 := hy'_bred
  simpa using
    (show (∀ j, 0 ≤ (M.transpose.mulVec y') j) ∧
        ((M.transpose.mulVec y') ᵥ* A = 0) ∧ ((M.transpose.mulVec y') ⬝ᵥ b < 0) from
      ⟨hy_nonneg, hyA, hyb⟩)

/-!
## Farkas' Lemma
-/

theorem Farkas1Exhaust {n : ℕ} (A : Matrix m (Fin n) F) (b : m → F) :
  Farkas1Primal A b ∨ Farkas1Dual A b := by
  induction n generalizing m b with
  | zero =>
      by_cases hb : 0 ≤ b
      · left
        refine ⟨Fin.elim0, ?_⟩
        simpa [Matrix.mulVec] using hb
      · right
        have hbi : ∃ i : m, b i < 0 := by
          by_contra hbi
          apply hb
          intro i
          by_contra hnonneg
          exact hbi ⟨i, lt_of_not_ge hnonneg⟩
        rcases hbi with ⟨i, hbi⟩
        classical
        let y : m → F := fun j => if j = i then 1 else 0
        refine ⟨y, ?_, ?_, ?_⟩
        · intro j
          by_cases hji : j = i <;> simp [y, hji]
        · ext j
          exact j.elim0
        · have hyb : y ⬝ᵥ b = b i := by
            simp [y, dotProduct]
          rw [hyb]
          exact hbi
  | succ n ih =>
      by_cases hP : Farkas1Primal A b
      · exact Or.inl hP
      · right
        rcases Fourier_Motzkin A b with ⟨κ, _, M, hM_nonneg, hM_last, hFM⟩
        let Ared : Matrix κ (Fin n) F := M * (A.submatrix id Fin.castSucc)
        let bred : κ → F := M.mulVec b
        have hFM' : Farkas1Primal A b ↔ Farkas1Primal (m := κ) Ared bred := by
          simpa [Farkas1Primal, Ared, bred] using hFM
        have hred_noPrimal : ¬ Farkas1Primal (m := κ) Ared bred := by
          intro h
          exact hP (hFM'.2 h)
        have hred_exhaust : Farkas1Primal (m := κ) Ared bred ∨ Farkas1Dual (m := κ) Ared bred :=
          ih (m := κ) (A := Ared) (b := bred)
        have hred_dual : Farkas1Dual (m := κ) Ared bred := by
          cases hred_exhaust with
          | inl h => exact False.elim (hred_noPrimal h)
          | inr h => exact h
        rcases hred_dual with ⟨y', hy'_nonneg, hy'_Ared, hy'_bred⟩
        have hMt_nonneg : ∀ i j, 0 ≤ (M.transpose) i j := by
          intro i j
          simpa [Matrix.transpose_apply] using hM_nonneg j i
        have hdual_lift : Farkas1Dual A b := by
          refine ⟨M.transpose.mulVec y', ?_⟩
          simpa [Ared, bred] using
            (liftDual_of_fourierMotzkin A b M hM_last hMt_nonneg y' hy'_nonneg hy'_Ared hy'_bred)
        exact hdual_lift
end FarkasLemma


namespace VizingDual

/-- Either there is a normalized strict separating price, or a rational mixture. -/
theorem price_or_mix {m n : ℕ} (hm : 0 < m) (d : Fin m → Fin n → ℚ) :
    (∃ w : Fin n → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ ∀ t, 0 < ∑ i, w i * d t i) ∨
    (∃ a : Fin m → ℚ, (∀ t, 0 ≤ a t) ∧ 0 < ∑ t, a t ∧ ∀ i, (∑ t, a t * d t i) ≤ 0) := by
  let A : Matrix (Fin m ⊕ Fin n) (Fin n) ℚ :=
    fun a i => Sum.elim (fun t => -d t i) (fun j => if i = j then -1 else 0) a
  let b : (Fin m ⊕ Fin n) → ℚ := Sum.elim (fun _ => -1) (fun _ => 0)
  rcases FarkasLemma.Farkas1Exhaust A b with ⟨w, hw⟩ | ⟨a, ha, hA, hb⟩
  · left
    have hp (i : Fin n) : 0 ≤ w i := by
      simpa [A, b, Matrix.mulVec, dotProduct] using hw (Sum.inr i)
    have hd (t : Fin m) : 0 < ∑ i, w i * d t i := by
      have h : 1 ≤ ∑ i, w i * d t i := by
        simpa [A, b, Matrix.mulVec, dotProduct, mul_comm] using hw (Sum.inl t)
      exact lt_of_lt_of_le zero_lt_one h
    have hsum : 0 < ∑ i, w i := by
      have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hp i)
      refine lt_of_le_of_ne hn ?_
      intro h
      have hz : ∀ i, w i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp h.symm i (Finset.mem_univ _)
      have := hd ⟨0, hm⟩
      simp [hz] at this
    refine ⟨fun i => (∑ j, w j)⁻¹ * w i,
      fun i => mul_nonneg (inv_nonneg.mpr hsum.le) (hp i), ?_, ?_⟩
    · rw [← Finset.mul_sum, inv_mul_cancel₀ hsum.ne']
    · intro t
      simp only [mul_assoc, ← Finset.mul_sum]
      exact mul_pos (inv_pos.mpr hsum) (hd t)
  · right
    refine ⟨fun t => a (Sum.inl t), fun t => ha _, ?_, ?_⟩
    · simpa [b, dotProduct, Fintype.sum_sum_type] using hb
    · intro i
      have h := congrFun hA i
      simp [A, Matrix.vecMul, dotProduct, Fintype.sum_sum_type] at h
      linarith [ha (Sum.inr i)]

/-- One common positive denominator realizes all nonnegative rational coefficients as naturals. -/
theorem clear_weights {m : ℕ} (a : Fin m → ℚ) (ha : ∀ t, 0 ≤ a t) :
    ∃ (C : ℚ) (k : Fin m → ℕ), 0 < C ∧ ∀ t, (k t : ℚ) = C * a t := by
  let N : ℕ := ∏ t, (a t).den
  have hN : 0 < N := Finset.prod_pos (fun t _ => Rat.den_pos (a t))
  have hh (t : Fin m) : ∃ k : ℕ, (k : ℚ) = (N : ℚ) * a t := by
    have hdiv : (a t).den ∣ N := Finset.dvd_prod_of_mem (fun t => (a t).den) (Finset.mem_univ t)
    obtain ⟨b, hb⟩ := hdiv
    refine ⟨b * (a t).num.toNat, ?_⟩
    rw [hb, Nat.cast_mul, Nat.cast_mul, mul_comm ((a t).den : ℚ), mul_assoc,
      Rat.den_mul_eq_num]
    exact congrArg ((b : ℚ) * ·) (by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (ha t)))
  choose k hk using hh
  exact ⟨N, k, by exact_mod_cast hN, hk⟩

/-- No nonzero natural mixture implies a rational probability price with strict pairings. -/
theorem finite_price {m n : ℕ} (hm : 0 < m) (_hn : 0 < n) (d : Fin m → Fin n → ℚ)
    (h : ¬ ∃ k : Fin m → ℕ, 0 < ∑ t, k t ∧ ∀ i, (∑ t, (k t : ℚ) * d t i) ≤ 0) :
    ∃ w : Fin n → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ ∀ t, 0 < ∑ i, w i * d t i := by
  rcases price_or_mix hm d with hp | ⟨a, ha, hsum, hd⟩
  · exact hp
  obtain ⟨C, k, hC, hk⟩ := clear_weights a ha
  exfalso
  apply h
  refine ⟨k, ?_, ?_⟩
  · have hp : 0 < ∑ t, (k t : ℚ) := by
      simp only [hk, ← Finset.mul_sum]
      exact mul_pos hC hsum
    exact_mod_cast hp
  · intro i
    simp only [hk, mul_assoc, ← Finset.mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos hC.le (hd i)
end VizingDual


open Finset
namespace VizingSparse

theorem sparse {m n : ℕ} (d : Fin m → Fin n → ℚ) (z : Fin n → ℚ)
    (hz : z ∈ convexHull ℚ (Set.range d)) :
    ∃ w : Fin m → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (univ.filter fun i => 0 < w i).card ≤ n + 1 ∧ ∑ i, w i • d i = z := by
  classical
  obtain ⟨ι, _, v, a, hvr, hva, ha, hsum, hz'⟩ := eq_pos_convex_span_of_mem_convexHull hz
  have he (i : ι) : ∃ t : Fin m, d t = v i := hvr (Set.mem_range_self i)
  choose j hj using he
  have hij : Function.Injective j := by
    intro i l hil
    apply hva.injective
    rw [← hj i, ← hj l, hil]
  let J : ι ↪ Fin m := ⟨j, hij⟩
  let T : Finset (Fin m) := univ.map J
  let w : Fin m → ℚ := Function.extend j a (fun _ => 0)
  have hwj (i : ι) : w (j i) = a i := hij.extend_apply _ _ _
  have hwout (i : Fin m) (hi : i ∉ T) : w i = 0 := by
    apply Function.extend_apply'
    intro ⟨l, hl⟩
    exact hi (mem_map.mpr ⟨l, mem_univ _, hl⟩)
  have hwn (i : Fin m) : 0 ≤ w i := by
    by_cases hi : i ∈ T
    · obtain ⟨l, _, rfl⟩ := mem_map.mp hi
      simpa [J, hwj] using (ha l).le
    · simp [hwout i hi]
  have hcard : T.card ≤ n + 1 := by
    rw [card_map, card_univ]
    refine hva.card_le_finrank_succ.trans (Nat.add_le_add_right ?_ _)
    have hf := Submodule.finrank_le (vectorSpan ℚ (Set.range v))
    exact hf.trans (by simp)
  refine ⟨w, hwn, ?_, (card_le_card (by intro i hi; by_contra h; have := (mem_filter.mp hi).2; simp [hwout i h] at this)).trans hcard, ?_⟩
  · rw [← sum_subset (subset_univ T) (fun i _ hi => hwout i hi), sum_map]
    simpa [J, hwj] using hsum
  · rw [← sum_subset (subset_univ T) (fun i _ hi => by simp [hwout i hi]), sum_map]
    simpa [J, hwj, hj] using hz'


theorem clearDenom {m : ℕ} (r : Fin m → ℚ) (hr : ∀ i, 0 ≤ r i) :
    ∃ D : ℕ, 0 < D ∧ ∃ k : Fin m → ℕ, ∀ i, (k i : ℚ) = (D : ℚ) * r i := by
  classical
  let D := ∏ i, (r i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (r i).den_pos
  have hd (i : Fin m) : (r i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose a ha using hd
  refine ⟨D, hD, fun i => (r i).num.toNat * a i, ?_⟩
  intro i
  have hh : 0 ≤ (r i).num := Rat.num_nonneg.mpr (hr i)
  have hz : ((r i).num.toNat : ℚ) = ((r i).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hh
  rw [Nat.cast_mul, hz, ha i, Nat.cast_mul]
  have hne : ((r i).den : ℚ) ≠ 0 := by exact_mod_cast (r i).den_nz
  calc
    _ = (↑(r i).den * (a i : ℚ)) * ((r i).num / ((r i).den : ℚ)) := by field_simp
    _ = _ := by rw [Rat.num_div_den]


theorem blue_of_finite_price
    (finite_price : ∀ {m n : ℕ}, 0 < m → 0 < n → ∀ d : Fin m → Fin n → ℚ,
      (¬ ∃ k : Fin m → ℕ, 0 < ∑ t, k t ∧ ∀ i, (∑ t, (k t : ℚ) * d t i) ≤ 0) →
      ∃ w : Fin n → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ t, 0 < ∑ i, w i * d t i)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (M : Fin m → ℕ) (hM : ∀ t, 0 < M t)
    (f : Fin m → Fin n → ℕ) (b : Fin n → ℕ) :
      ((∃ k : Fin m → ℕ, 0 < ∑ t, k t ∧
         (Finset.univ.filter fun t => 0 < k t).card ≤ n+1 ∧
         ∀ i, (∑ t, k t * f t i) ≤ (∑ t, k t * M t) * b i) ↔
        ∀ w : Fin n → ℚ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
          ∃ t, (∑ i, w i * ((f t i : ℚ) / M t - b i)) ≤ 0) := by
  classical
  let d (t : Fin m) (i : Fin n) : ℚ := (f t i : ℚ) / M t - b i
  have hmQ (t : Fin m) : (0 : ℚ) < M t := by exact_mod_cast hM t
  change (_ ↔ ∀ w : Fin n → ℚ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    ∃ t, (∑ i, w i * d t i) ≤ 0)
  have hEq (k : Fin m → ℕ) (i : Fin n) :
      (∑ t, ((k t : ℚ) * f t i)) - (∑ t, ((k t : ℚ) * M t)) * b i =
        ∑ t, ((k t : ℚ) * M t) * d t i := by
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    dsimp [d]
    have hm0 := (hmQ t).ne'
    field_simp
  constructor
  · rintro ⟨k, hk, _, hf⟩ w hw _
    by_contra hbad
    push Not at hbad
    let v (t : Fin m) : ℚ := (k t : ℚ) * M t
    have hv (t : Fin m) : 0 ≤ v t := by dsimp [v]; positivity
    have hz (i : Fin n) : (∑ t, v t * d t i) ≤ 0 := by
      change (∑ t, ((k t : ℚ) * M t) * d t i) ≤ 0
      rw [← hEq]
      have hq : (∑ t, ((k t : ℚ) * f t i)) ≤ (∑ t, ((k t : ℚ) * M t)) * b i := by
        exact_mod_cast hf i
      linarith
    have hposk : ∃ t, 0 < k t := by
      by_contra h
      push Not at h
      have hzero : ∀ t, k t = 0 := fun t => Nat.eq_zero_of_le_zero (h t)
      simp [hzero] at hk
    have hpos : 0 < ∑ t, v t * (∑ i, w i * d t i) := by
      apply Finset.sum_pos' (fun t _ => mul_nonneg (hv t) (hbad t).le)
      obtain ⟨t, ht⟩ := hposk
      exact ⟨t, mem_univ _, mul_pos (mul_pos (by exact_mod_cast ht) (hmQ t)) (hbad t)⟩
    have hswap : (∑ t, v t * (∑ i, w i * d t i)) =
        ∑ i, w i * (∑ t, v t * d t i) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro t _
      ring
    rw [hswap] at hpos
    exact (not_lt_of_ge (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (hz i))) hpos
  · intro H
    have he : ∃ k : Fin m → ℕ, 0 < ∑ t, k t ∧
        ∀ i, (∑ t, (k t : ℚ) * d t i) ≤ 0 := by
      by_contra h
      obtain ⟨w, hw, hw1, hwpos⟩ := finite_price hm hn d h
      obtain ⟨t, ht⟩ := H w hw hw1
      exact (not_lt_of_ge ht) (hwpos t)
    obtain ⟨k, hk, hk0⟩ := he
    let K : ℚ := (∑ t, k t : ℕ)
    have hK : 0 < K := by
      dsimp [K]
      exact_mod_cast hk
    let q : Fin m → ℚ := fun t => (k t : ℚ) / K
    have hqn : ∀ t, 0 ≤ q t := fun t => div_nonneg (by positivity) hK.le
    have hq1 : ∑ t, q t = 1 := by
      change (∑ t, (k t : ℚ) / K) = 1
      rw [← sum_div]
      have hcast : (∑ t, (k t : ℚ)) = K := by simp [K]
      rw [hcast, div_self hK.ne']
    let z := ∑ t, q t • d t
    have hz : z ∈ convexHull ℚ (Set.range d) :=
      mem_convexHull_of_exists_fintype q d hqn hq1 (fun t => Set.mem_range_self t) rfl
    have hz0 (i : Fin n) : z i ≤ 0 := by
      change (∑ t, q t • d t) i ≤ 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have haux (t : Fin m) : q t * d t i = ((k t : ℚ) * d t i) / K := by dsimp [q]; ring
      simp_rw [haux]
      rw [← sum_div]
      exact div_nonpos_of_nonpos_of_nonneg (hk0 i) hK.le
    obtain ⟨w, hw, hw1, hws, hwz⟩ := sparse d z hz
    obtain ⟨D, hD, v, hv⟩ :=
      clearDenom (fun t => w t / (M t : ℚ))
        (fun t => div_nonneg (hw t) (hmQ t).le)
    have hDq : (0 : ℚ) < D := by exact_mod_cast hD
    have hgroups : (univ.filter fun t => 0 < v t).card ≤ n + 1 := by
      apply (card_le_card ?_).trans hws
      intro t ht
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hp : (0 : ℚ) < v t := by exact_mod_cast (mem_filter.mp ht).2
      rw [hv t] at hp
      have hwDiv : 0 < w t / (M t : ℚ) := pos_of_mul_pos_right hp hDq.le
      exact (div_pos_iff_of_pos_right (hmQ t)).mp hwDiv
    have hvpos : ∃ t, 0 < v t := by
      have hwt : ∃ t, 0 < w t := by
        by_contra hh
        push Not at hh
        have hzero : ∀ t, w t = 0 := fun t => le_antisymm (hh t) (hw t)
        simp [hzero] at hw1
      obtain ⟨t, ht⟩ := hwt
      refine ⟨t, ?_⟩
      have hp : (0 : ℚ) < v t := by rw [hv]; exact mul_pos hDq (div_pos ht (hmQ t))
      exact_mod_cast hp
    refine ⟨v, ?_, hgroups, ?_⟩
    · obtain ⟨t, ht⟩ := hvpos
      exact ht.trans_le (single_le_sum (fun j _ => Nat.zero_le (v j)) (mem_univ t))
    · intro i
      have hzsum : ∑ t, w t * d t i = z i := by
        have h := congrFun hwz i
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
      have hvSum : (∑ t, ((v t : ℚ) * M t) * d t i) = (D : ℚ) * z i := by
        rw [← hzsum, mul_sum]
        apply sum_congr rfl
        intro t _
        rw [hv t]
        have hm0 := (hmQ t).ne'
        field_simp
      have hh : (∑ t, ((v t : ℚ) * f t i)) ≤ (∑ t, ((v t : ℚ) * M t)) * b i := by
        rw [← sub_nonpos, hEq, hvSum]
        exact mul_nonpos_of_nonneg_of_nonpos hDq.le (hz0 i)
      exact_mod_cast hh

end VizingSparse

theorem Conjectures.Vizing.LabelsMenuPricesSparseCopies : (by
  classical
  exact
    ∀ m n : ℕ, 0 < m → 0 < n →
    ∀ M : Fin m → ℕ, (∀ t, 0 < M t) →
    ∀ f : Fin m → Fin n → ℕ, ∀ b : Fin n → ℕ,
      ((∃ k : Fin m → ℕ, 0 < ∑ t, k t ∧
         (Finset.univ.filter fun t => 0 < k t).card ≤ n+1 ∧
         ∀ i, (∑ t, k t * f t i) ≤ (∑ t, k t * M t) * b i) ↔
        ∀ w : Fin n → ℚ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
          ∃ t, (∑ i, w i * ((f t i : ℚ) / M t - b i)) ≤ 0)) := by
  exact VizingSparse.blue_of_finite_price (@VizingDual.finite_price)
