import Mathlib


/- SPDX-License-Identifier: Apache-2.0
Original source: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/lean/Conjectures/Goldbach/BdgWooley2016VinogradovMeanValueMainConjecture/Congruencing.lean
Relocated as a private standalone proof dependency; original source credit retained.
License terms: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/LICENSE
-/
open Finset Polynomial

namespace GoldbachVMVT

private theorem eval_add_primePower_modEq {p a : ℕ} (ha : 1 ≤ a)
    (f : Polynomial ℤ) (x v : ℤ) :
    f.eval (x + (p : ℤ) ^ a * v) ≡
      f.eval x + (p : ℤ) ^ a * (f.derivative.eval x * v) [ZMOD (p : ℤ) ^ (a + 1)] := by
  obtain ⟨c, hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add x ((p : ℤ) ^ a * v)
  rw [Int.modEq_iff_dvd, ← hc]
  have h : (p : ℤ) ^ (a + 1) ∣ (p : ℤ) ^ (a + a) :=
    pow_dvd_pow _ (by omega)
  convert h.mul_right (-c * v ^ 2) using 1
  rw [pow_add]
  ring

private theorem polynomialSum_modEq_succ {p a r : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (f : Fin r → Polynomial ℤ) (x y : Fin r → ℤ)
    (hxy : ∀ i, x i ≡ y i [ZMOD (p : ℤ) ^ a])
    (hs : ∀ j, (∑ i, (f j).eval (x i)) ≡ ∑ i, (f j).eval (y i)
      [ZMOD (p : ℤ) ^ (a + 1)])
    (hdet : (Matrix.of (fun j i => (((f j).derivative.eval (x i) : ℤ) : ZMod p)) :
      Matrix (Fin r) (Fin r) (ZMod p)).det ≠ 0) :
    ∀ i, x i ≡ y i [ZMOD (p : ℤ) ^ (a + 1)] := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  choose v hv using fun i => Int.modEq_iff_dvd.mp (hxy i)
  have hy (i : Fin r) : y i = x i + (p : ℤ) ^ a * v i := by
    have h := hv i
    omega
  have hlin (j : Fin r) : (p : ℤ) ∣ ∑ i, (f j).derivative.eval (x i) * v i := by
    have ht : (∑ i, (f j).eval (y i)) ≡
        ∑ i, ((f j).eval (x i) + (p : ℤ) ^ a * ((f j).derivative.eval (x i) * v i))
          [ZMOD (p : ℤ) ^ (a + 1)] := by
      apply Int.ModEq.sum
      intro i _
      simpa only [← hy i] using eval_add_primePower_modEq (p := p) ha (f j) (x i) (v i)
    have hd := Int.modEq_iff_dvd.mp ((hs j).trans ht)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_sub_cancel_left, pow_succ] at hd
    exact Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) hd
  let A : Matrix (Fin r) (Fin r) (ZMod p) :=
    Matrix.of fun j i => ((f j).derivative.eval (x i) : ℤ)
  have hkernel : A.mulVec (fun i => (v i : ZMod p)) = 0 := by
    funext j
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (hlin j)
    simpa [A, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul] using h
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet hkernel
  intro i
  have hd : (p : ℤ) ∣ v i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun hz i)
  rw [Int.modEq_iff_dvd, hy, add_sub_cancel_left, pow_succ]
  exact mul_dvd_mul_left _ hd

/-- Moment equations for integer polynomials have at most one lift with prescribed
residues modulo the prime whenever their derivative matrix is nonsingular there. -/
theorem polynomialSum_modEq_of_nonsingular {p r B : ℕ} (hp : p.Prime)
    (f : Fin r → Polynomial ℤ) (x y : Fin r → ℤ)
    (hxy : ∀ i, x i ≡ y i [ZMOD (p : ℤ)])
    (hs : ∀ j, (∑ i, (f j).eval (x i)) ≡ ∑ i, (f j).eval (y i) [ZMOD (p : ℤ) ^ B])
    (hdet : (Matrix.of (fun j i => (((f j).derivative.eval (x i) : ℤ) : ZMod p)) :
      Matrix (Fin r) (Fin r) (ZMod p)).det ≠ 0) :
    ∀ i, x i ≡ y i [ZMOD (p : ℤ) ^ B] := by
  induction B with
  | zero => simp [Int.ModEq]
  | succ a ih =>
    by_cases ha : a = 0
    · subst a
      simpa using hxy
    · have hprev := ih fun j => (hs j).of_dvd (pow_dvd_pow _ (Nat.le_succ a))
      exact polynomialSum_modEq_succ hp (Nat.one_le_iff_ne_zero.mpr ha) f x y hprev hs hdet

/-- For the first `r` powers perturbed by multiples of `p`, the derivative matrix
is nonsingular at tuples with distinct residues, provided `r < p`. -/
theorem spacedPowerSum_modEq {p r B : ℕ} (hp : p.Prime) (hr : r < p)
    (g : Fin r → Polynomial ℤ) (x y : Fin r → ℤ)
    (hsep : Function.Injective (fun i => (x i : ZMod p)))
    (hxy : ∀ i, x i ≡ y i [ZMOD (p : ℤ)])
    (hs : ∀ j : Fin r,
      (∑ i, (x i ^ (j.val + 1) + (p : ℤ) * (g j).eval (x i))) ≡
      (∑ i, (y i ^ (j.val + 1) + (p : ℤ) * (g j).eval (y i))) [ZMOD (p : ℤ) ^ B]) :
    ∀ i, x i ≡ y i [ZMOD (p : ℤ) ^ B] := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let f (j : Fin r) := X ^ (j.val + 1) + C (p : ℤ) * g j
  refine polynomialSum_modEq_of_nonsingular hp f x y hxy (fun j => ?_) ?_
  · simpa only [f, eval_add, eval_pow, eval_X, eval_mul, eval_C] using hs j
  let d (j : Fin r) : ZMod p := ((j.val + 1 : ℕ) : ZMod p)
  let V := Matrix.vandermonde (fun i => (x i : ZMod p))
  have hmatrix : (Matrix.of (fun j i => (((f j).derivative.eval (x i) : ℤ) : ZMod p)) :
      Matrix (Fin r) (Fin r) (ZMod p)) = Matrix.diagonal d * V.transpose := by
    ext j i
    simp [f, d, V, derivative_X_pow_succ, Matrix.diagonal_mul]
  rw [hmatrix, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  apply mul_ne_zero _ (Matrix.det_vandermonde_ne_zero_iff.2 hsep)
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  refine mt (ZMod.natCast_eq_zero_iff _ _).1 ?_
  intro h
  have hj : j.val + 1 < p := (Nat.succ_le_of_lt j.isLt).trans_lt hr
  exact (not_le_of_gt hj) (Nat.le_of_dvd (Nat.succ_pos _) h)

/-- The linear base of nested efficient congruencing. A polynomial equal to the
identity modulo `p` in every coefficient preserves congruence modulo `p ^ B`. -/
theorem spacedLinear_modEq_iff (p x y : ℤ) (B : ℕ) (g : Polynomial ℤ) :
    (x + p * g.eval x ≡ y + p * g.eval y [ZMOD p ^ B]) ↔ x ≡ y [ZMOD p ^ B] := by
  obtain ⟨v, hv⟩ := g.sub_dvd_eval_sub y x
  have he : (y + p * g.eval y) - (x + p * g.eval x) = (y - x) * (1 + p * v) := by
    calc
      _ = (y - x) + p * (g.eval y - g.eval x) := by ring
      _ = _ := by rw [hv]; ring
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, he]
  have hc : IsCoprime p (1 + p * v) := ⟨-v, 1, by ring⟩
  exact ⟨hc.pow_left.dvd_of_dvd_mul_right, fun h => h.mul_right _⟩

private theorem natCast_zmod_ne_zero_of_pos_lt {p n : ℕ} (h₀ : 0 < n) (h₁ : n < p) :
    (n : ZMod p) ≠ 0 :=
  fun h => (not_le_of_gt h₁) (Nat.le_of_dvd h₀ ((ZMod.natCast_eq_zero_iff _ _).mp h))

/-- The consecutive upper degrees have an invertible matrix of the first `r`
nonconstant binomial coefficients modulo a prime larger than any degree. -/
theorem binomialMomentMatrix_det_ne_zero {p d r : ℕ} (hp : p.Prime) (hr : d + r < p) :
    (Matrix.of (fun i j : Fin r => ((d + i.val + 1).choose (j.val + 1) : ZMod p))).det ≠ 0 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let v (i : Fin r) := d + i.val
  let M : Matrix (Fin r) (Fin r) (ZMod p) :=
    Matrix.of fun i j => ((v i + 1).choose (j.val + 1) : ZMod p)
  let D₁ := Matrix.diagonal fun i : Fin r => ((v i + 1 : ℕ) : ZMod p)
  let D₂ := Matrix.diagonal fun j : Fin r => ((j.val + 1).factorial : ZMod p)
  let T : Matrix (Fin r) (Fin r) (ZMod p) :=
    Matrix.of fun i j => (descPochhammer (ZMod p) j.val).eval (v i : ZMod p)
  have hM : M * D₂ = D₁ * T := by
    ext i j
    simp only [M, D₁, D₂, T, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply,
      descPochhammer_eval_eq_descFactorial, ← Nat.cast_mul]
    exact congrArg Nat.cast (by
      rw [Nat.mul_comm ((v i + 1).choose _), ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.succ_descFactorial_succ])
  have hv : Function.Injective (fun i : Fin r => (v i : ZMod p)) := by
    intro i j hij
    have hi : v i < p := by dsimp [v]; omega
    have hj : v j < p := by dsimp [v]; omega
    apply Fin.ext
    have hvij : v i = v j := by
      have hvals := congrArg ZMod.val hij
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hvals
    dsimp only [v] at hvij
    omega
  have hT : T.det ≠ 0 := by
    change (Matrix.of (fun i j : Fin r => (descPochhammer (ZMod p) j.val).eval (v i : ZMod p))).det ≠ 0
    rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun i : Fin r => (v i : ZMod p)) (fun j => descPochhammer _ j.val)
      (fun j => descPochhammer_natDegree _ _) (fun j => monic_descPochhammer _ _)]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have hD₁ : D₁.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => natCast_zmod_ne_zero_of_pos_lt (by omega) (by
      have hi := i.isLt
      dsimp [v]
      omega)
  have hdet := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  exact left_ne_zero_of_mul (hdet ▸ mul_ne_zero hD₁ hT)

/-- The binomial coefficient matrix stays invertible over every prime power and
after any entrywise perturbation divisible by the prime. -/
theorem binomialMomentMatrix_isUnit {p d r B : ℕ} (hp : p.Prime) (hr : d + r < p)
    (hB : 0 < B) (A : Matrix (Fin r) (Fin r) ℤ)
    (hA : ∀ i j, A i j ≡ ((d + i.val + 1).choose (j.val + 1) : ℤ) [ZMOD (p : ℤ)]) :
    IsUnit (A.map (Int.castRingHom (ZMod (p ^ B)))) := by
  classical
  let _ : NeZero (p ^ B) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let red := ZMod.castHom (dvd_pow_self p hB.ne') (ZMod p)
  let M := A.map (Int.castRingHom (ZMod (p ^ B)))
  have hred : M.map red =
      Matrix.of (fun i j : Fin r => ((d + i.val + 1).choose (j.val + 1) : ZMod p)) := by
    ext i j
    have hc := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (hA i j)
    simpa [M, red, map_intCast] using hc
  have hdet : red M.det ≠ 0 := by
    rw [red.map_det]
    change (M.map red).det ≠ 0
    rw [hred]
    exact binomialMomentMatrix_det_ne_zero hp hr
  apply (Matrix.isUnit_iff_isUnit_det M).mpr
  have hrval : (M.det.val : ZMod p) ≠ 0 := by
    simpa only [map_natCast] using
      (show red (M.det.val : ZMod (p ^ B)) ≠ 0 by rwa [ZMod.natCast_zmod_val])
  rw [← ZMod.natCast_zmod_val M.det]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hB).mpr
    (mt (ZMod.natCast_eq_zero_iff _ _).mpr hrval)

/-- The difference of the evaluations summed over two tuples of the same length. -/
def momentDifference {m : ℕ} (x y : Fin m → ℤ) (g : Polynomial ℤ) : ℤ :=
  (∑ i, g.eval (y i)) - ∑ i, g.eval (x i)

private theorem momentDifference_add {m : ℕ} (x y : Fin m → ℤ) (g h : Polynomial ℤ) :
    momentDifference x y (g + h) = momentDifference x y g + momentDifference x y h := by
  simp only [momentDifference, eval_add, Finset.sum_add_distrib]
  ring

private theorem momentDifference_C_mul {m : ℕ} (x y : Fin m → ℤ) (u : ℤ) (g : Polynomial ℤ) :
    momentDifference x y (C u * g) = u * momentDifference x y g := by
  simp [momentDifference, ← Finset.mul_sum, mul_sub]

private theorem momentDifference_sum {m r : ℕ} (x y : Fin m → ℤ) (g : Fin r → Polynomial ℤ) :
    momentDifference x y (∑ j, g j) = ∑ j, momentDifference x y (g j) := by
  simp only [momentDifference, eval_finsetSum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => (g j).eval (y i)),
    Finset.sum_comm (f := fun i j => (g j).eval (x i))]

/-- Inverting a matrix of rescaled leading coefficients extracts lower-degree
power sums with polynomial perturbations divisible by the unused scale. -/
theorem extractLowerMomentCongruences {p B E L c m r : ℕ} (hp : p.Prime) (hLB : L ≤ B)
    (A : Matrix (Fin r) (Fin r) ℤ)
    (hA : IsUnit (A.map (Int.castRingHom (ZMod (p ^ B)))))
    (e : Fin r → ℕ) (he : ∀ j, e j ≤ L) (hc : ∀ j, e j + c ≤ E)
    (u : Fin r → ℤ) (hu : ∀ j, IsCoprime (p : ℤ) (u j))
    (g : Fin r → Polynomial ℤ) :
    ∃ G : Fin r → Polynomial ℤ, ∀ x y : Fin m → ℤ,
      (∀ i, (p : ℤ) ^ B ∣
      (∑ j, A i j * (u j * (p : ℤ) ^ e j * momentDifference x y (X ^ (j.val + 1)))) +
        (p : ℤ) ^ E * momentDifference x y (g i)) → ∀ j,
      (∑ i, (x i ^ (j.val + 1) + (p : ℤ) ^ c * (G j).eval (x i))) ≡
      (∑ i, (y i ^ (j.val + 1) + (p : ℤ) ^ c * (G j).eval (y i))) [ZMOD (p : ℤ) ^ (B - L)] := by
  classical
  let _ : NeZero (p ^ B) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let K := ZMod (p ^ B)
  let M : Matrix (Fin r) (Fin r) K := A.map (Int.castRingHom K)
  let N : Matrix (Fin r) (Fin r) K := ↑hA.unit⁻¹
  let H (j : Fin r) : Polynomial ℤ := ∑ i, C ((N j i).val : ℤ) * g i
  choose b v hv using fun j => (hu j).pow_left (m := B)
  let G (j : Fin r) := C (v j * (p : ℤ) ^ (E - (e j + c))) * H j
  refine ⟨G, fun x y hs j => ?_⟩
  have hcst (z : ℤ) : (z : K) = 0 ↔ (p : ℤ) ^ B ∣ z := by
    simpa only [Nat.cast_pow] using ZMod.intCast_zmod_eq_zero_iff_dvd z (p ^ B)
  have hNM : N * M = 1 := by
    calc
      _ = N * ↑hA.unit := congrArg (fun D : Matrix (Fin r) (Fin r) K => N * D) hA.unit_spec.symm
      _ = 1 := Units.inv_mul _
  let V (j : Fin r) : K := ((u j * (p : ℤ) ^ e j * momentDifference x y (X ^ (j.val + 1)) : ℤ) : K)
  let W (i : Fin r) : K := (momentDifference x y (g i) : ℤ)
  have hsystem : M.mulVec V + ((p : K) ^ E) • W = 0 := by
    funext i
    have hi := (hcst _).2 (hs i)
    simpa [M, V, W, Matrix.mulVec, dotProduct, Int.cast_sum] using hi
  have hlin : V + ((p : K) ^ E) • N.mulVec W = 0 := by
    have h := congrArg N.mulVec hsystem
    simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec,
      Matrix.mulVec_zero] using h
  have hH : ((momentDifference x y (H j) : ℤ) : K) = N.mulVec W j := by
    simp only [H, W, momentDifference_sum, momentDifference_C_mul, Matrix.mulVec, dotProduct,
      Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun w : K => w * W i) (ZMod.natCast_zmod_val _)
  have hpcast : ((p : K) ^ B) = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (p ^ B)
  have hvcast : ((v j : ℤ) : K) * ((u j : ℤ) : K) = 1 := by
    have h := congrArg (Int.castRingHom K) (hv j)
    simpa [hpcast] using h
  have hj := congrArg (fun z : K => ((v j : ℤ) : K) * z) (congrFun hlin j)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_add, mul_zero,
    ← hH, V, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hj
  rw [← mul_assoc, ← mul_assoc, hvcast, one_mul] at hj
  have hd : (p : ℤ) ^ B ∣ (p : ℤ) ^ e j * momentDifference x y (X ^ (j.val + 1) +
      C ((p : ℤ) ^ c) * G j) := by
    apply (hcst _).1
    rw [momentDifference_add, momentDifference_C_mul]
    dsimp only [G]
    rw [momentDifference_C_mul]
    push_cast
    rw [mul_add]
    have hE : e j + c + (E - (e j + c)) = E := Nat.add_sub_of_le (hc j)
    have hprod : (p : K) ^ e j * ((p : K) ^ c * (((v j : ℤ) : K) *
        (p : K) ^ (E - (e j + c)) * (momentDifference x y (H j) : K))) =
          ((v j : ℤ) : K) * ((p : K) ^ E * (momentDifference x y (H j) : K)) := by
      calc
        _ = ((v j : ℤ) : K) * ((p : K) ^ (e j + c + (E - (e j + c))) *
            (momentDifference x y (H j) : K)) := by rw [pow_add, pow_add]; ring
        _ = _ := by rw [hE]
    rw [hprod]
    exact hj
  have hpe : (p : ℤ) ^ e j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hpB : (p : ℤ) ^ B = (p : ℤ) ^ e j * (p : ℤ) ^ (B - e j) := by
    rw [← pow_add, Nat.add_sub_of_le ((he j).trans hLB)]
  rw [hpB] at hd
  have hd' := (pow_dvd_pow (p : ℤ) (Nat.sub_le_sub_left (he j) B)).trans
    (Int.dvd_of_mul_dvd_mul_left hpe hd)
  apply Int.modEq_iff_dvd.mpr
  simpa only [momentDifference, eval_add, eval_pow, eval_X, eval_mul, eval_C] using hd'

end GoldbachVMVT
