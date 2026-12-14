import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

/- SPDX-License-Identifier: Apache-2.0
The expansion into indexed tuples and the coefficient bound adapt
ChowlaMajor.prodSet_injOn and Anorm_le_four from Goldbach-Proofs,
ChowlaTypicalLiouvilleCancellation. -/
namespace ASingle.MA.Spot
open Finset ChowlaMajor Complex GoldbachQuasiRh
open scoped Classical ComplexConjugate

noncomputable section
variable {k : ℕ}

def freq (t : ℝ) (x : Fin k → ℕ) : ℂ :=
  ((∏ i, x i : ℕ) : ℂ) ^ ((t : ℂ)*I)

def mass (P : PrimePoolData k) (x : Fin k → ℕ) : ℝ :=
  (1 / ((∏ i, x i : ℕ) : ℝ)) / (∏ i, P.V i)

def coeff (P : PrimePoolData k) (q Q : ℕ) (j a : ℤ) (ω : ℝ)
    (χ : DirichletCharacter ℂ Q) (x : Fin k → ℕ) : ℂ :=
  let b := ∏ i, x i
  (((2 : ℝ) ^ j * (∏ i, P.V i) : ℝ) : ℂ)⁻¹ *
    ((GoldbachVaughan.jv j b : ℂ) *
      GoldbachVaughan.eC (((a : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
      χ (b : ZMod Q))

theorem expand (P : PrimePoolData k) (q Q : ℕ) (j a : ℤ) (ω : ℝ)
    (χ : DirichletCharacter ℂ Q) (t : ℝ) :
    Anorm P (∏ i, P.V i) j q a ω Q χ t =
      ∑ x ∈ Fintype.piFinset P.pool, coeff P q Q j a ω χ x * freq t x := by
  unfold Anorm prodSet
  rw [sum_image (prodSet_injOn P), mul_sum]
  exact sum_congr rfl fun x _ => (mul_assoc _ _ _).symm

theorem mass_nonneg (P : PrimePoolData k) (x : Fin k → ℕ) : 0 ≤ mass P x :=
  div_nonneg (by positivity) (prod_nonneg fun i _ => (P.V_pos i).le)

theorem mass_sum (P : PrimePoolData k)
    (hV : ∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) :
    ∑ x ∈ Fintype.piFinset P.pool, mass P x = 1 := by
  have h := sum_prodSet_inv P hV
  unfold prodSet at h
  rw [sum_image (prodSet_injOn P)] at h
  unfold mass
  rw [← sum_div, h, div_self (prod_pos fun i _ => P.V_pos i).ne']

theorem coeff_le (P : PrimePoolData k) (q Q : ℕ) (j a : ℤ) (ω : ℝ)
    (χ : DirichletCharacter ℂ Q) (x : Fin k → ℕ) :
    ‖coeff P q Q j a ω χ x‖ ≤ 4 * mass P x := by
  let b := ∏ i, x i
  let Y := (2 : ℝ)^j
  let V := ∏ i, P.V i
  have hY : 0 < Y := by unfold Y; positivity
  have hV : 0 < V := prod_pos fun i _ => P.V_pos i
  change ‖(((Y * V : ℝ) : ℂ)⁻¹ *
    ((GoldbachVaughan.jv j b : ℂ) *
      GoldbachVaughan.eC (((a : ℝ) / (q : ℝ) + ω / Y) * (b : ℝ)) *
      χ (b : ZMod Q)))‖ ≤ 4 * ((1 / (b : ℝ)) / V)
  by_cases hz : GoldbachVaughan.jv j b = 0
  · simp only [hz, ofReal_zero, zero_mul, mul_zero, norm_zero]
    positivity
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (GoldbachVaughan.q0v hz).1
  have hy : (b : ℝ) ≤ 4 * Y := (GoldbachVaughan.q0v hz).2.2.le
  have heC (s : ℝ) : ‖GoldbachVaughan.eC s‖ = 1 := by
    unfold GoldbachVaughan.eC
    rw [Complex.norm_exp]
    simp
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_pos hY hV).le,
    norm_mul, norm_mul, heC, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (GoldbachVaughan.q1g j b)]
  have hj := (mul_le_mul (GoldbachVaughan.q2s j b) (χ.norm_le_one (b : ZMod Q))
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  refine (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (Y*V)⁻¹)).trans ?_
  field_simp
  linarith

end
end ASingle.MA.Spot
