import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.VendorBdg.MixedMoments
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.VendorBdg.Congruencing
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.VendorBdg.Iteration


/- SPDX-License-Identifier: Apache-2.0
Original source: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/lean/Conjectures/Goldbach/BdgWooley2016VinogradovMeanValueMainConjecture/CriticalBoundCore.lean
Relocated as a private standalone proof dependency; original source credit retained.
License terms: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/LICENSE
-/
open Finset Polynomial

namespace GoldbachVMVT

/-- The phase vector of a polynomial system that is congruent to the powers. -/
def spacedPhase (p B c k : ℕ) (g : Fin k → Polynomial ℤ) (x : ℤ) :
    Fin k → ZMod (p ^ B) :=
  fun j => (x ^ (j.val + 1) + (p : ℤ) ^ c * (g j).eval x : ℤ)

theorem support_of_tupleWeight {s : ℕ} {A : Type*} (w : A → ℂ)
    (xy : MomentPairs s A) (h : tupleWeight w xy ≠ 0) :
    (∀ i, w (xy.1 i) ≠ 0) ∧ (∀ i, w (xy.2 i) ≠ 0) := by
  classical
  unfold tupleWeight at h
  constructor <;> intro i hi <;> apply h
  · rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul]
  · rw [Finset.prod_eq_zero (f := fun j => w (xy.2 j)) (Finset.mem_univ i) hi, map_zero, mul_zero]

theorem int_sub_from_phase {p B c k s t : ℕ} {A D : Type*}
    (g : Fin k → Polynomial ℤ) (x : A → ℤ) (y : D → ℤ)
    (xy : MomentPairs s A) (uv : MomentPairs t D)
    (h : tupleDifference (spacedPhase p B c k g ∘ x) xy +
      tupleDifference (spacedPhase p B c k g ∘ y) uv = 0) (j : Fin k) :
    (p : ℤ) ^ B ∣
      momentDifference (x ∘ xy.1) (x ∘ xy.2) (X ^ (j.val + 1) + C ((p : ℤ) ^ c) * g j) +
      momentDifference (y ∘ uv.1) (y ∘ uv.2) (X ^ (j.val + 1) + C ((p : ℤ) ^ c) * g j) := by
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hj := congrFun h j
  simp only [tupleDifference, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Finset.sum_apply,
    Function.comp_apply, spacedPhase, Int.cast_add] at hj
  simp only [momentDifference, eval_add, eval_pow, eval_X, eval_mul, eval_C,
    Function.comp_apply, Int.cast_add, Int.cast_sub, Int.cast_sum]
  linear_combination -hj

theorem tail_split (f : Polynomial ℤ) (r : ℕ) :
    ∃ g : Polynomial ℤ,
      f = C (f.coeff 0) + (∑ j : Fin r, monomial (j.val + 1) (f.coeff (j.val + 1))) +
        X ^ (r + 1) * g := by
  classical
  let low : Polynomial ℤ :=
    C (f.coeff 0) + ∑ j : Fin r, monomial (j.val + 1) (f.coeff (j.val + 1))
  have h : X ^ (r + 1) ∣ f - low := by
    rw [X_pow_dvd_iff]
    intro n hn
    rw [coeff_sub, sub_eq_zero]
    cases n with
    | zero => simp [low, coeff_monomial]
    | succ n =>
      let j : Fin r := ⟨n, by omega⟩
      simp only [low, coeff_add, coeff_C, Nat.succ_ne_zero, ite_false, zero_add,
        finsetSum_coeff]
      rw [Finset.sum_eq_single j]
      · simp [j]
      · intro l _ hl
        have hne : l.val + 1 ≠ n + 1 := fun he => hl (Fin.ext (by simpa [j] using he))
        exact coeff_monomial_of_ne _ hne.symm
      · simp
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  change f = low + X ^ (r + 1) * g
  rw [← hg]
  abel

theorem translated_tail_coeff_dvd (t : ℤ) (D N n : ℕ) (hDN : D ≤ N)
    (g : Polynomial ℤ) :
    t ^ (D - n) ∣ (((X + C t) ^ N) * g).coeff n := by
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro ij hij
  have hi := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [coeff_X_add_C_pow]
  exact ((pow_dvd_pow t (by omega) : t ^ (D - n) ∣ t ^ (N - ij.1)).mul_right _).mul_right _

theorem momentDifference_linear_form {m r : ℕ} (x y : Fin m → ℤ) (v : ℤ)
    (b : Fin r → ℤ) (g : Polynomial ℤ) :
    momentDifference x y (C v + (∑ j : Fin r, monomial (j.val + 1) (b j)) + g) =
      (∑ j : Fin r, b j * momentDifference x y (X ^ (j.val + 1))) +
        momentDifference x y g := by
  simp only [momentDifference, eval_add, eval_C, eval_finsetSum, eval_monomial, eval_pow, eval_X,
    Finset.sum_add_distrib, Finset.sum_const,
    mul_sub, Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => b j * y i ^ (j.val + 1)),
    Finset.sum_comm (f := fun i j => b j * x i ^ (j.val + 1))]
  abel

/-- Upper-degree congruences on one progression give a spaced lower-degree
system, with a precision loss determined by the separation of the two progressions. -/
theorem extractShiftedUpperMomentCongruences {p d r a c γ B m : ℕ}
    (hp : p.Prime) (hdeg : d + r < p) (hc : 0 < c) (ha : γ ≤ a)
    (hprec : d * γ ≤ a) (hB : r * a + d * γ ≤ B) (hBpos : 0 < B)
    (ω : ℤ) (hω : IsCoprime (p : ℤ) ω) (g : Fin r → Polynomial ℤ) :
    ∃ G : Fin r → Polynomial ℤ, ∀ x y : Fin m → ℤ,
      (∀ i : Fin r, (p : ℤ) ^ B ∣ momentDifference x y
        ((X ^ (d + i.val + 1) + C ((p : ℤ) ^ c) * X ^ (d + r + 1) * g i).comp
          (C ((p : ℤ) ^ a) * X + C ((p : ℤ) ^ γ * ω)))) →
      ∀ j : Fin r, (p : ℤ) ^ (B - (r * a + d * γ)) ∣
        momentDifference x y (X ^ (j.val + 1) + C ((p : ℤ) ^ (a - d * γ)) * G j) := by
  classical
  let t : ℤ := (p : ℤ) ^ γ * ω
  let f (i : Fin r) : Polynomial ℤ :=
    X ^ (d + i.val + 1) + C ((p : ℤ) ^ c) * X ^ (d + r + 1) * g i
  let F (i : Fin r) := taylor t (f i)
  let w (i : Fin r) : ℤ := t ^ (r - (i.val + 1))
  have htail (i j : Fin r) : t ^ (d + r - (j.val + 1)) ∣
      (((X + C t) ^ (d + r + 1)) * taylor t (g i)).coeff (j.val + 1) :=
    translated_tail_coeff_dvd t _ _ _ (by omega) _
  choose v hv using htail
  let A : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
    ((d + i.val + 1).choose (j.val + 1) : ℤ) + (p : ℤ) ^ c * (w i * v i j)
  have hA : ∀ i j, A i j ≡ ((d + i.val + 1).choose (j.val + 1) : ℤ) [ZMOD (p : ℤ)] := by
    intro i j
    rw [Int.modEq_iff_dvd]
    change (p : ℤ) ∣ ((d + i.val + 1).choose (j.val + 1) : ℤ) -
      (((d + i.val + 1).choose (j.val + 1) : ℤ) + (p : ℤ) ^ c * (w i * v i j))
    rw [show ∀ z w : ℤ, z - (z + w) = -w from fun z w => by ring]
    exact dvd_neg.mpr ((dvd_pow_self (p : ℤ) hc.ne').mul_right _)
  have hcoeff (i j : Fin r) : w i * (F i).coeff (j.val + 1) =
      t ^ (d + r - (j.val + 1)) * A i j := by
    simp only [F, f, map_add, taylor_X_pow, taylor_mul, taylor_C, mul_assoc, coeff_add,
      coeff_C_mul, coeff_X_add_C_pow, A, Matrix.of_apply, hv i j]
    by_cases hij : j.val + 1 ≤ d + i.val + 1
    · have hexp : r - (i.val + 1) + (d + i.val + 1 - (j.val + 1)) =
          d + r - (j.val + 1) := by have := i.isLt; omega
      dsimp only [w]
      rw [mul_add, ← mul_assoc, ← pow_add, hexp]
      ring
    · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hij), Nat.cast_zero]
      ring
  choose T hT using fun i => tail_split (F i) r
  let q : ℤ := (p : ℤ) ^ a
  let e (j : Fin r) : ℕ := a * (j.val + 1) + γ * (d + r - (j.val + 1))
  let u (j : Fin r) : ℤ := ω ^ (d + r - (j.val + 1))
  let L : ℕ := r * a + d * γ
  let E : ℕ := a * (r + 1)
  have he (j : Fin r) : e j ≤ L := by
    have hj : j.val + 1 ≤ r := j.isLt
    let z := r - (j.val + 1)
    have hz : j.val + 1 + z = r := Nat.add_sub_of_le hj
    have hdz : d + r - (j.val + 1) = d + z := by omega
    have hz' := Nat.mul_le_mul_right z ha
    dsimp [e, L]
    rw [hdz, Nat.mul_add γ, Nat.mul_comm r a]
    have hamul : a * r = a * (j.val + 1) + a * z := by rw [← Nat.mul_add, hz]
    linarith only [hz', hamul]
  have hE (j : Fin r) : e j + (a - d * γ) ≤ E := by
    have hsum : L + (a - d * γ) = E := by
      dsimp [L, E]
      rw [Nat.mul_succ, Nat.mul_comm a r, add_assoc, Nat.add_sub_of_le hprec]
    rw [← hsum]
    exact Nat.add_le_add_right (he j) _
  let H (i : Fin r) : Polynomial ℤ :=
    C (w i) * (X ^ (r + 1) * (T i).comp (C q * X))
  obtain ⟨G, hG⟩ := extractLowerMomentCongruences (m := m) hp hB A
    (binomialMomentMatrix_isUnit hp hdeg hBpos A hA) e he hE u
    (fun _ => hω.pow_right) H
  refine ⟨G, fun x y hs j => ?_⟩
  have hsys (i : Fin r) : (p : ℤ) ^ B ∣
      (∑ l, A i l * (u l * (p : ℤ) ^ e l * momentDifference x y (X ^ (l.val + 1)))) +
        (p : ℤ) ^ E * momentDifference x y (H i) := by
    have hcompose : (F i).comp (C q * X) = (f i).comp (C q * X + C t) := by
      simp [F, taylor_apply, comp_assoc, add_comp]
    have hsplit : (F i).comp (C q * X) =
        C ((F i).coeff 0) +
          (∑ l : Fin r, monomial (l.val + 1) ((F i).coeff (l.val + 1) * q ^ (l.val + 1))) +
          C ((p : ℤ) ^ E) * (X ^ (r + 1) * (T i).comp (C q * X)) := by
      conv_lhs => rw [hT i]
      have hpow (n : ℕ) : (C q * X : Polynomial ℤ) ^ n = C (q ^ n) * X ^ n := by
        rw [mul_pow, ← C_pow]
      have hq : q ^ (r + 1) = (p : ℤ) ^ E := by simp only [q, E, pow_mul]
      simp only [add_comp, C_comp, Polynomial.sum_comp, monomial_comp, mul_comp, pow_comp, X_comp,
        hpow, ← mul_assoc, C_mul_X_pow_eq_monomial, C_mul_monomial, hq]
    have ht := hs i
    change (p : ℤ) ^ B ∣ momentDifference x y ((f i).comp (C q * X + C t)) at ht
    rw [← hcompose, hsplit, momentDifference_linear_form] at ht
    have hscale (l : Fin r) :
        w i * ((F i).coeff (l.val + 1) * q ^ (l.val + 1)) =
          A i l * (u l * (p : ℤ) ^ e l) := by
      rw [← mul_assoc, hcoeff]
      dsimp only [u, q, e, t]
      rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]
      ring
    have hC (z : ℤ) (P : Polynomial ℤ) :
        momentDifference x y (C z * P) = z * momentDifference x y P := by
      simp [momentDifference, ← Finset.mul_sum, mul_sub]
    rw [hC] at ht
    have hw := ht.mul_right (w i)
    rw [mul_comm _ (w i), mul_add, Finset.mul_sum] at hw
    have hsum :
        (∑ l : Fin r, w i * (((F i).coeff (l.val + 1) * q ^ (l.val + 1)) *
          momentDifference x y (X ^ (l.val + 1)))) =
        ∑ l : Fin r, A i l * (u l * (p : ℤ) ^ e l * momentDifference x y (X ^ (l.val + 1))) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [← mul_assoc, hscale, mul_assoc]
    rw [hsum] at hw
    rw [show w i * ((p : ℤ) ^ E * momentDifference x y (X ^ (r + 1) * (T i).comp (C q * X))) =
        (p : ℤ) ^ E * momentDifference x y (H i) by
          dsimp only [H]; rw [hC]; ring] at hw
    exact hw
  simpa only [momentDifference, eval_add, eval_pow, eval_X, eval_mul, eval_C] using
    Int.modEq_iff_dvd.mp (hG x y hsys j)

theorem tail_split_of_natDegree_le (f : Polynomial ℤ) {k : ℕ} (hk : f.natDegree ≤ k) :
    f = C (f.coeff 0) + (∑ i : Fin k, monomial (i.val + 1) (f.coeff (i.val + 1))) := by
  classical
  obtain ⟨T, hT⟩ := tail_split f k
  have hz : T = 0 := by
    ext n
    have hn : f.natDegree < k + 1 + n := by omega
    have hv := congrArg (fun q : Polynomial ℤ => q.coeff (k + 1 + n)) hT
    rw [coeff_eq_zero_of_natDegree_lt hn, coeff_add, coeff_add, coeff_C,
      finsetSum_coeff] at hv
    have ht : ((X : Polynomial ℤ) ^ (k + 1) * T).coeff (k + 1 + n) = T.coeff n := by
      conv_lhs => rw [Nat.add_comm (k + 1) n]
      exact coeff_X_pow_mul T (k + 1) n
    rw [ht] at hv
    have hs : ∑ j : Fin k, (monomial (j.val + 1) (f.coeff (j.val + 1))).coeff (k + 1 + n) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      apply coeff_monomial_of_ne
      have hj := j.isLt
      omega
    rw [hs] at hv
    simpa [show k + 1 + n ≠ 0 by omega] using hv.symm
  simpa [hz] using hT

noncomputable def momentDifferenceLinear {m : ℕ} (x y : Fin m → ℤ) : Polynomial ℤ →ₗ[ℤ] ℤ :=
  (∑ i, leval (y i)) - ∑ i, leval (x i)

theorem momentDifferenceLinear_apply {m : ℕ} (x y : Fin m → ℤ) (f : Polynomial ℤ) :
    momentDifferenceLinear x y f = momentDifference x y f := by
  simp [momentDifferenceLinear, momentDifference]

theorem isUnit_of_prime_reduction {p B k : ℕ} (hp : p.Prime) (hB : 0 < B)
    (M : Matrix (Fin k) (Fin k) (ZMod (p ^ B)))
    (hM : (M.map (ZMod.castHom (dvd_pow_self p hB.ne') (ZMod p))).det ≠ 0) :
    IsUnit M := by
  let _ : NeZero (p ^ B) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let red := ZMod.castHom (dvd_pow_self p hB.ne') (ZMod p)
  have hdet : red M.det ≠ 0 := by rw [red.map_det]; exact hM
  have hrval : (M.det.val : ZMod p) ≠ 0 := by
    simpa only [map_natCast] using
      (show red (M.det.val : ZMod (p ^ B)) ≠ 0 by rwa [ZMod.natCast_zmod_val])
  apply (Matrix.isUnit_iff_isUnit_det M).mpr
  rw [← ZMod.natCast_zmod_val M.det]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hB).mpr
    (mt (ZMod.natCast_eq_zero_iff _ _).mpr hrval)

/-- After translating the variables, an invertible change of coordinates
normalizes the first degrees of a spaced system. -/
theorem normalizeSpacedMoments {p B k c : ℕ} (hp : p.Prime) (hB : 0 < B) (hc : 0 < c)
    (η : ℤ) (g : Fin k → Polynomial ℤ) :
    ∃ G : Fin k → Polynomial ℤ, ∀ {m : ℕ} (x y : Fin m → ℤ),
      (∀ i : Fin k, (p : ℤ) ^ B ∣ momentDifference x y
        ((X ^ (i.val + 1) + C ((p : ℤ) ^ c) * g i).comp (X + C η))) ↔
      (∀ j : Fin k, (p : ℤ) ^ B ∣ momentDifference x y
        (X ^ (j.val + 1) + C ((p : ℤ) ^ c) * X ^ (k + 1) * G j)) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (p ^ B) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let R := ZMod (p ^ B)
  let S (i : Fin k) := (X + C η) ^ (i.val + 1)
  let T (i : Fin k) := taylor η (g i)
  let F (i : Fin k) := S i + C ((p : ℤ) ^ c) * T i
  have hdeg (i : Fin k) : (S i).natDegree ≤ k := by
    exact le_trans (by simp only [S, natDegree_pow, natDegree_X_add_C, mul_one]; rfl) i.isLt
  choose H hH using fun i => tail_split (T i) k
  let A : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j =>
    (S i).coeff (j.val + 1) + (p : ℤ) ^ c * (T i).coeff (j.val + 1)
  let M : Matrix (Fin k) (Fin k) R := A.map (Int.castRingHom R)
  let red := ZMod.castHom (dvd_pow_self p hB.ne') (ZMod p)
  let S₀ : Matrix (Fin k) (Fin k) (ZMod p) :=
    Matrix.of fun i j => (((S i).coeff (j.val + 1) : ℤ) : ZMod p)
  have hred : M.map red = S₀ := by
    ext i j
    change red ((A i j : ℤ) : R) = _
    simp only [A, Matrix.of_apply, Int.cast_add, Int.cast_mul, Int.cast_pow,
      map_add, map_mul, map_pow, map_intCast, map_natCast,
      Int.cast_natCast, ZMod.natCast_self, zero_pow hc.ne', zero_mul, add_zero]
    rfl
  have htri : S₀.IsLowerTriangular := by
    intro i j hij
    have hv : i.val + 1 < j.val + 1 := Nat.succ_lt_succ hij
    simp only [S₀, Matrix.of_apply, S, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hv,
      Nat.cast_zero, mul_zero, Int.cast_zero]
  have hunit : IsUnit M := by
    apply isUnit_of_prime_reduction hp hB
    change (M.map red).det ≠ 0
    rw [hred, Matrix.det_of_isLowerTriangular _ htri]
    simp only [S₀, Matrix.of_apply, S, coeff_X_add_C_pow, Nat.sub_self, pow_zero,
      Nat.choose_self, Nat.cast_one, mul_one, Int.cast_one, Finset.prod_const_one]
    exact one_ne_zero
  let N : Matrix (Fin k) (Fin k) R := ↑hunit.unit⁻¹
  have hNM : N * M = 1 := by
    rw [← hunit.unit_spec]
    exact Units.inv_mul _
  let G (j : Fin k) : Polynomial ℤ := ∑ i, C ((N j i).val : ℤ) * H i
  refine ⟨G, fun {m} x y => ?_⟩
  let L := momentDifferenceLinear x y
  let D : Fin k → R := fun i => (L (F i) : R)
  let V : Fin k → R := fun j => (L (X ^ (j.val + 1)) : R)
  let W : Fin k → R := fun i => (L (X ^ (k + 1) * H i) : R)
  let u : R := (p : R) ^ c
  have hF (i : Fin k) : F i = C ((S i).coeff 0 + (p : ℤ) ^ c * (T i).coeff 0) +
      (∑ j : Fin k, monomial (j.val + 1) (A i j)) +
        C ((p : ℤ) ^ c) * (X ^ (k + 1) * H i) := by
    dsimp only [F]
    conv_lhs =>
      rw [tail_split_of_natDegree_le (S i) (hdeg i), hH i]
    simp only [A, Matrix.of_apply, map_add, mul_add, C_mul_monomial, Finset.mul_sum,
      Finset.sum_add_distrib, C_mul]
    ring
  have hL (z : ℤ) (U : Polynomial ℤ) : L (C z * U) = z * L U := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have hconst (z : ℤ) : L (C z) = 0 := by
    simp [L, momentDifferenceLinear_apply, momentDifference]
  have hmon (n : ℕ) (z : ℤ) : L (monomial n z) = z * L (X ^ n) := by
    rw [← C_mul_X_pow_eq_monomial, hL]
  have hD : D = M.mulVec V + u • W := by
    funext i
    simp only [D, hF, map_add, hL, map_sum, hconst, hmon, zero_add, Int.cast_add, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast, Int.cast_sum, M, V, W, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
  have hNV : N.mulVec D = V + u • N.mulVec W := by
    rw [hD, Matrix.mulVec_add, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec, Matrix.mulVec_smul]
  have hG (j : Fin k) : (L (X ^ (j.val + 1) + C ((p : ℤ) ^ c) * X ^ (k + 1) * G j) : R) =
      N.mulVec D j := by
    rw [hNV]
    have hpoly : X ^ (k + 1) * G j = ∑ i, C ((N j i).val : ℤ) * (X ^ (k + 1) * H i) := by
      simp only [G, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [mul_assoc, hpoly, map_add, hL, map_sum]
    have hval (i : Fin k) : ((N j i).val : R) = N j i := ZMod.natCast_zmod_val _
    simp only [hL, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sum,
      V, u, W, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, hval]
  have hzero (z : ℤ) : ((z : ℤ) : R) = 0 ↔ (p : ℤ) ^ B ∣ z := by
    simpa only [Nat.cast_pow] using ZMod.intCast_zmod_eq_zero_iff_dvd z (p ^ B)
  have hform (i : Fin k) :
      (X ^ (i.val + 1) + C ((p : ℤ) ^ c) * g i).comp (X + C η) = F i := by
    simp [F, S, T, taylor_apply, add_comp, mul_comp]
  simp only [hform, ← hzero, ← momentDifferenceLinear_apply, ← show ∀ z, L z =
    momentDifferenceLinear x y z from fun _ => rfl, ← show ∀ i, D i = (L (F i) : R) from fun _ => rfl,
    hG]
  have hMN : M * N = 1 := by
    rw [← hunit.unit_spec]
    exact Units.mul_inv _
  constructor
  · intro h j
    have hz : D = 0 := funext h
    rw [hz, Matrix.mulVec_zero]
    rfl
  · intro h j
    have hz : N.mulVec D = 0 := funext h
    have heq := congrArg M.mulVec hz
    simpa only [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec, Matrix.mulVec_zero, Pi.zero_apply] using
      congrFun heq j

/-- Restriction to a progression lowers the modulus and increases the precision
of the spaced polynomial perturbation. -/
theorem transferSpacedMoments {p B k c h : ℕ} (hp : p.Prime) (hB : 0 < B)
    (hc : 0 < c) (hsize : k * h ≤ B) (η : ℤ) (g : Fin k → Polynomial ℤ) :
    ∃ G : Fin k → Polynomial ℤ, ∀ {m : ℕ} (x y : Fin m → ℤ),
      (∀ i : Fin k, (p : ℤ) ^ B ∣ momentDifference x y
        ((X ^ (i.val + 1) + C ((p : ℤ) ^ c) * g i).comp (C ((p : ℤ) ^ h) * X + C η))) →
      ∀ j : Fin k, (p : ℤ) ^ (B - k * h) ∣
        momentDifference x y (X ^ (j.val + 1) + C ((p : ℤ) ^ (c + h)) * G j) := by
  obtain ⟨H, hH⟩ := normalizeSpacedMoments hp hB hc η g
  let q : ℤ := (p : ℤ) ^ h
  let Q : Polynomial ℤ := C q * X
  let G (j : Fin k) : Polynomial ℤ :=
    C ((p : ℤ) ^ (h * (k - (j.val + 1)))) * X ^ (k + 1) * (H j).comp Q
  refine ⟨G, fun {m} x y hs j => ?_⟩
  have hx (U : Polynomial ℤ) :
      momentDifference (fun i => Q.eval (x i)) (fun i => Q.eval (y i)) U =
        momentDifference x y (U.comp Q) := by
    simp only [momentDifference, eval_comp]
  have hnorm := (hH (fun i => Q.eval (x i)) (fun i => Q.eval (y i))).mp (by
    intro i
    rw [hx, comp_assoc]
    simpa only [add_comp, X_comp, C_comp, Q, q] using hs i)
  have hdvd := hnorm j
  rw [hx] at hdvd
  have hpow (n : ℕ) : (Q : Polynomial ℤ) ^ n = C ((p : ℤ) ^ (h * n)) * X ^ n := by
    simp only [Q, q, mul_pow, ← C_pow, ← pow_mul]
  have hj : j.val + 1 ≤ k := j.isLt
  have hExp :
      h * j.val + h * 1 + (c + h + h * (k - (j.val + 1))) = c + (h * k + h * 1) := by
    have ht : j.val + 1 + (k - (j.val + 1)) = k := Nat.add_sub_of_le hj
    have ht' := congrArg (fun z => h * z) ht
    simp only [Nat.mul_add, Nat.mul_one] at ht' ⊢
    omega
  have hform :
      (X ^ (j.val + 1) + C ((p : ℤ) ^ c) * X ^ (k + 1) * H j).comp Q =
        C ((p : ℤ) ^ (h * (j.val + 1))) * (X ^ (j.val + 1) + C ((p : ℤ) ^ (c + h)) * G j) := by
    simp only [add_comp, C_comp, mul_comp, pow_comp, X_comp, hpow, G, mul_add, ← mul_assoc,
      ← C_mul, ← pow_add, hExp]
  rw [hform] at hdvd
  have hL (z : ℤ) (f : Polynomial ℤ) :
      momentDifference x y (C z * f) = z * momentDifference x y f := by
    simp [momentDifference, ← Finset.mul_sum, mul_sub]
  rw [hL] at hdvd
  have he : h * (j.val + 1) ≤ B := by
    exact (Nat.mul_le_mul_left h hj).trans (by simpa only [Nat.mul_comm h k] using hsize)
  have hsplit : (p : ℤ) ^ B =
      (p : ℤ) ^ (h * (j.val + 1)) * (p : ℤ) ^ (B - h * (j.val + 1)) := by
    rw [← pow_add, Nat.add_sub_of_le he]
  rw [hsplit] at hdvd
  have hp₀ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcancel := Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ hp₀) hdvd
  apply (pow_dvd_pow _ ?_).trans hcancel
  apply Nat.sub_le_sub_left
  simpa only [Nat.mul_comm k h] using Nat.mul_le_mul_left h hj

/-- Separated progression classes give a shift with controlled valuation. -/
theorem exists_separated_shift {p ν : ℕ} (hp : p.Prime) {ξ η : ℤ}
    (hne : ¬ ξ ≡ η [ZMOD (p : ℤ) ^ ν]) :
    ∃ γ : ℕ, γ < ν ∧ ∃ ω : ℤ, IsCoprime (p : ℤ) ω ∧ ξ = (p : ℤ) ^ γ * ω + η := by
  have hd : ¬ (p : ℤ) ^ ν ∣ ξ - η := by
    intro h
    exact hne (Int.modEq_iff_dvd.mpr (by simpa only [neg_sub] using dvd_neg.mpr h))
  have hfin : FiniteMultiplicity (p : ℤ) (ξ - η) := by
    apply Int.finiteMultiplicity_iff.mpr
    refine ⟨by simpa using hp.ne_one, fun h => hd (by rw [h]; exact dvd_zero _)⟩
  let γ := multiplicity (p : ℤ) (ξ - η)
  obtain ⟨ω, hval, hnot⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  change ξ - η = (p : ℤ) ^ γ * ω at hval
  have hγ : γ < ν := by
    by_contra! h
    apply hd
    rw [hval]
    exact (pow_dvd_pow _ h).mul_right _
  exact ⟨γ, hγ, ω, (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hnot, by omega⟩

theorem momentDifference_append_comp {m n : ℕ} (x y : Fin m → ℤ) (v w : Fin n → ℤ)
    (P Q R : Polynomial ℤ) :
    momentDifference (Fin.append (fun i => Q.eval (x i)) (fun i => R.eval (v i)))
      (Fin.append (fun i => Q.eval (y i)) (fun i => R.eval (w i))) P =
        momentDifference x y (P.comp Q) + momentDifference v w (P.comp R) := by
  simp only [momentDifference, Fin.sum_univ_add, Fin.append_left, Fin.append_right, eval_comp]
  abel

theorem momentDifference_spaced_progression {p b c k e m : ℕ} {i : Fin k}
    (he : e ≤ i.val + 1) (g : Polynomial ℤ) (x y : Fin m → ℤ) :
    (p : ℤ) ^ (e * b) ∣ momentDifference x y
      ((X ^ (i.val + 1) + C ((p : ℤ) ^ c) * X ^ (k + 1) * g).comp (C ((p : ℤ) ^ b) * X)) := by
  have hpow (z : ℤ) (j : ℕ) (hj : e ≤ j) :
      (p : ℤ) ^ (e * b) ∣ ((p : ℤ) ^ b * z) ^ j := by
    rw [Nat.mul_comm e b, pow_mul]
    apply (pow_dvd_pow _ hj).trans
    exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
  simp only [momentDifference, eval_comp, eval_add, eval_pow, eval_mul, eval_X, eval_C]
  apply dvd_sub <;> apply Finset.dvd_sum <;> intro j _
  all_goals
    apply dvd_add (hpow _ _ he)
    exact ((hpow _ _ (he.trans (Nat.succ_le_succ i.isLt.le))).mul_left _).mul_right _

/-- The separated bilinear system supplies a lower-degree spaced congruence
for the first block of variables. -/
theorem bilinearLowerMomentCongruences {p d r a b c γ B m n : ℕ}
    (hp : p.Prime) (hdeg : d + r < p) (hb : 0 < b) (hc : 0 < c)
    (ha : γ ≤ a) (hprec : d * γ ≤ a)
    (hsize : r * a + d * γ ≤ (d + 1) * b) (hB : (d + 1) * b ≤ B)
    (η ω : ℤ) (hω : IsCoprime (p : ℤ) ω) (g : Fin (d + r) → Polynomial ℤ) :
    ∃ G : Fin r → Polynomial ℤ,
      ∀ (x y : Fin m → ℤ) (v w : Fin n → ℤ),
      (∀ i : Fin (d + r), (p : ℤ) ^ B ∣
        momentDifference x y ((X ^ (i.val + 1) + C ((p : ℤ) ^ c) * g i).comp
          (C ((p : ℤ) ^ a) * X + C ((p : ℤ) ^ γ * ω + η))) +
        momentDifference v w ((X ^ (i.val + 1) + C ((p : ℤ) ^ c) * g i).comp
          (C ((p : ℤ) ^ b) * X + C η))) →
      ∀ j : Fin r, (p : ℤ) ^ ((d + 1) * b - (r * a + d * γ)) ∣
        momentDifference x y (X ^ (j.val + 1) + C ((p : ℤ) ^ (a - d * γ)) * G j) := by
  have hD : 0 < (d + 1) * b := by positivity
  obtain ⟨H, hH⟩ := normalizeSpacedMoments hp (hD.trans_le hB) hc η g
  let upper (i : Fin r) : Fin (d + r) := ⟨d + i.val, by have := i.isLt; omega⟩
  obtain ⟨G, hG⟩ := extractShiftedUpperMomentCongruences hp hdeg hc ha hprec hsize hD ω hω
    (fun i => H (upper i))
  refine ⟨G, fun x y v w hm => hG x y ?_⟩
  let P (i : Fin (d + r)) : Polynomial ℤ := X ^ (i.val + 1) + C ((p : ℤ) ^ c) * g i
  let Q : Polynomial ℤ := C ((p : ℤ) ^ a) * X + C ((p : ℤ) ^ γ * ω)
  let R : Polynomial ℤ := C ((p : ℤ) ^ b) * X
  have hs₁ : (X + C η).comp Q = C ((p : ℤ) ^ a) * X + C ((p : ℤ) ^ γ * ω + η) := by
    simp only [add_comp, X_comp, C_comp, Q, add_assoc, map_add]
  have hs₂ : (X + C η).comp R = C ((p : ℤ) ^ b) * X + C η := by
    simp only [add_comp, X_comp, C_comp, R]
  have hnorm := (hH (Fin.append (fun j => Q.eval (x j)) (fun j => R.eval (v j)))
      (Fin.append (fun j => Q.eval (y j)) (fun j => R.eval (w j)))).mp (by
    intro i
    change (p : ℤ) ^ B ∣ momentDifference _ _ ((P i).comp (X + C η))
    rw [momentDifference_append_comp, comp_assoc, comp_assoc, hs₁, hs₂]
    exact hm i)
  intro i
  let j := upper i
  let F : Polynomial ℤ := X ^ (j.val + 1) + C ((p : ℤ) ^ c) * X ^ (d + r + 1) * H j
  have h := hnorm j
  change (p : ℤ) ^ B ∣ momentDifference _ _ F at h
  rw [momentDifference_append_comp] at h
  have hright : (p : ℤ) ^ ((d + 1) * b) ∣ momentDifference v w (F.comp R) := by
    exact momentDifference_spaced_progression (i := j) (e := d + 1) (by dsimp [j, upper]; omega)
      (H j) v w
  have hleft := dvd_sub ((pow_dvd_pow (p : ℤ) hB).trans h) hright
  have hcancel (u v : ℤ) : u + v - v = u := by ring
  simpa only [hcancel, F, j, upper, Q] using hleft

/-- If the lower-degree block is nonsingular, its spaced moment congruences
determine the lifts of the prescribed individual residues. -/
theorem liftSpacedTuple_modEq {p r B c : ℕ} (hp : p.Prime) (hr : r < p) (hc : 0 < c)
    (g : Fin r → Polynomial ℤ) (x y : Fin r → ℤ)
    (hsep : Function.Injective (fun i => (x i : ZMod p)))
    (hxy : ∀ i, x i ≡ y i [ZMOD (p : ℤ)])
    (hs : ∀ j : Fin r, (p : ℤ) ^ B ∣
      momentDifference x y (X ^ (j.val + 1) + C ((p : ℤ) ^ c) * g j)) :
    ∀ i, x i ≡ y i [ZMOD (p : ℤ) ^ B] := by
  apply spacedPowerSum_modEq hp hr (fun j => C ((p : ℤ) ^ (c - 1)) * g j) x y hsep hxy
  intro j
  apply Int.modEq_iff_dvd.mpr
  have hpow : (p : ℤ) * (p : ℤ) ^ (c - 1) = (p : ℤ) ^ c := by
    rw [← pow_succ', Nat.sub_add_cancel hc]
  simpa only [momentDifference, eval_add, eval_pow, eval_X, eval_mul, eval_C, ← mul_assoc, hpow] using hs j

/-- The fibers of reduction between prime-power residue spaces are bounded
by the ratio of the moduli. -/
theorem primePowerReductionFiber_card_le {p a b : ℕ} [NeZero p] (hab : a ≤ b)
    (i : ZMod (p ^ a)) :
    (univ.filter fun j : ZMod (p ^ b) => ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) j = i).card
      ≤ p ^ (b - a) := by
  classical
  let _ : NeZero (p ^ a) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  let _ : NeZero (p ^ b) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  let red := ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a))
  have hb : p ^ (b - a) * p ^ a = p ^ b := by rw [← pow_add, Nat.sub_add_cancel hab]
  rw [← Finset.card_range (p ^ (b - a))]
  apply Finset.card_le_card_of_injOn (fun j : ZMod (p ^ b) => j.val / p ^ a)
  · intro j _
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)))).mpr
    simpa only [hb] using j.val_lt
  · intro x hx y hy hdiv
    have hred (j : ZMod (p ^ b)) : (red j).val = Nat.mod j.val (p ^ a) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val j]
      rw [map_natCast, ZMod.val_natCast]
      rfl
    have hx' : red x = i := (Finset.mem_filter.mp hx).2
    have hy' : red y = i := (Finset.mem_filter.mp hy).2
    have hm := congrArg ZMod.val (hx'.trans hy'.symm)
    rw [hred, hred] at hm
    change x.val / p ^ a = y.val / p ^ a at hdiv
    apply ZMod.val_injective (p ^ b)
    calc
      x.val = Nat.mod x.val (p ^ a) + p ^ a * (x.val / p ^ a) := (Nat.mod_add_div _ _).symm
      _ = Nat.mod y.val (p ^ a) + p ^ a * (y.val / p ^ a) := by rw [hm, hdiv]
      _ = y.val := Nat.mod_add_div _ _

/-- Integer coordinates on the progression with representative `η`. -/
def primePowerCoordinate (p a : ℕ) (η x : ℤ) : ℤ :=
  (x - η) / (p : ℤ) ^ a

theorem primePowerCoordinate_spec {p a : ℕ} {η x : ℤ}
    (hx : x ≡ η [ZMOD (p : ℤ) ^ a]) :
    x = (p : ℤ) ^ a * primePowerCoordinate p a η x + η := by
  have hd : (p : ℤ) ^ a ∣ x - η := by
    simpa only [neg_sub] using dvd_neg.mpr (Int.modEq_iff_dvd.mp hx)
  have hh := Int.ediv_mul_cancel hd
  unfold primePowerCoordinate
  rw [mul_comm]
  omega

theorem primePowerCoordinate_modEq_iff {p a h : ℕ} [NeZero p] {η x y : ℤ}
    (hx : x ≡ η [ZMOD (p : ℤ) ^ a]) (hy : y ≡ η [ZMOD (p : ℤ) ^ a]) :
    (primePowerCoordinate p a η x ≡ primePowerCoordinate p a η y [ZMOD (p : ℤ) ^ h]) ↔
      x ≡ y [ZMOD (p : ℤ) ^ (a + h)] := by
  have hdiff : y - x =
      (p : ℤ) ^ a * (primePowerCoordinate p a η y - primePowerCoordinate p a η x) := by
    conv_lhs => rw [primePowerCoordinate_spec hy, primePowerCoordinate_spec hx]
    ring
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, hdiff, pow_add]
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  exact ⟨mul_dvd_mul_left _, Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ hp)⟩

theorem intCast_primePower_eq_residue_iff {p a : ℕ} [NeZero p] {x : ℤ} (i : ZMod (p ^ a)) :
    (x : ZMod (p ^ a)) = i ↔ x ≡ (i.val : ℤ) [ZMOD (p : ℤ) ^ a] := by
  let _ : NeZero (p ^ a) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- The original mixed equations imply a spaced system on the rescaled first block. -/
theorem exists_bilinearAuxiliaryPhase {p d r a b c γ B s t : ℕ}
    (hp : p.Prime) (hdeg : d + r < p) (hb : 0 < b) (hc : 0 < c)
    (ha : γ ≤ a) (hprec : d * γ ≤ a)
    (hsize : r * a + d * γ ≤ (d + 1) * b) (hB : (d + 1) * b ≤ B)
    (η ω : ℤ) (hω : IsCoprime (p : ℤ) ω) (g : Fin (d + r) → Polynomial ℤ)
    {A D : Type*} (x : A → ℤ) (y : D → ℤ) (w : A → ℂ) (z : D → ℂ)
    (hw : ∀ i, w i ≠ 0 → x i ≡ (p : ℤ) ^ γ * ω + η [ZMOD (p : ℤ) ^ a])
    (hz : ∀ i, z i ≠ 0 → y i ≡ η [ZMOD (p : ℤ) ^ b]) :
    ∃ G : Fin r → Polynomial ℤ, ∀ (xy : MomentPairs s A) (uv : MomentPairs t D),
      tupleWeight w xy ≠ 0 → tupleWeight z uv ≠ 0 →
      tupleDifference (spacedPhase p B c (d + r) g ∘ x) xy +
        tupleDifference (spacedPhase p B c (d + r) g ∘ y) uv = 0 →
      tupleDifference (spacedPhase p ((d + 1) * b - (r * a + d * γ)) (a - d * γ) r G ∘
        primePowerCoordinate p a ((p : ℤ) ^ γ * ω + η) ∘ x) xy = 0 := by
  obtain ⟨G, hG⟩ := bilinearLowerMomentCongruences (m := s) (n := t)
    hp hdeg hb hc ha hprec hsize hB η ω hω g
  refine ⟨G, fun xy uv hxy huv hsum => ?_⟩
  obtain ⟨hl, hr⟩ := support_of_tupleWeight w xy hxy
  obtain ⟨hl', hr'⟩ := support_of_tupleWeight z uv huv
  let ξ := (p : ℤ) ^ γ * ω + η
  let f := primePowerCoordinate p a ξ ∘ x
  let f' := primePowerCoordinate p b η ∘ y
  have hleft (i : Fin s) : x (xy.1 i) = (p : ℤ) ^ a * f (xy.1 i) + ξ :=
    primePowerCoordinate_spec (hw _ (hl i))
  have hright (i : Fin s) : x (xy.2 i) = (p : ℤ) ^ a * f (xy.2 i) + ξ :=
    primePowerCoordinate_spec (hw _ (hr i))
  have hleft' (i : Fin t) : y (uv.1 i) = (p : ℤ) ^ b * f' (uv.1 i) + η :=
    primePowerCoordinate_spec (hz _ (hl' i))
  have hright' (i : Fin t) : y (uv.2 i) = (p : ℤ) ^ b * f' (uv.2 i) + η :=
    primePowerCoordinate_spec (hz _ (hr' i))
  have he := hG (f ∘ xy.1) (f ∘ xy.2) (f' ∘ uv.1) (f' ∘ uv.2) (fun j => by
    have hj := int_sub_from_phase g x y xy uv hsum j
    simp only [momentDifference, eval_comp, eval_add, eval_mul, eval_C, eval_X,
      Function.comp_apply] at hj ⊢
    simpa only [← show ξ = (p : ℤ) ^ γ * ω + η from rfl,
      ← hleft, ← hright, ← hleft', ← hright'] using hj)
  funext j
  have hj := he j
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hj
  simp only [momentDifference, eval_add, eval_pow, eval_X, eval_mul, eval_C,
    Function.comp_apply, Int.cast_sub, Int.cast_sum] at hj
  simpa only [tupleDifference, Finset.sum_apply, Pi.sub_apply, Pi.zero_apply,
    Function.comp_apply, spacedPhase, f, ξ, ← Int.cast_add, ← Int.cast_mul, ← Int.cast_pow,
    neg_sub, neg_zero] using congrArg Neg.neg hj

noncomputable def mixedClassProduct {k Q : ℕ} [NeZero Q] {A D J : Type*}
    [Fintype A] [DecidableEq D] [DecidableEq J]
    (v : A → Fin k → ZMod Q) (q : A → D) (q' : A → J) (w : A → ℂ) (m n : ℕ)
    (ij : D × J) (α : Fin k → ZMod Q) : ℝ :=
  (classMass q w ij.1 * ‖classSpectrum v q w ij.1 α‖ ^ (2 * m)) *
    (classMass q' w ij.2 * ‖classSpectrum v q' w ij.2 α‖ ^ (2 * n))

theorem separatedMixedMoment_sum {k Q : ℕ} [NeZero Q] {A D J : Type*}
    [Fintype A] [DecidableEq D] [DecidableEq J]
    (v : A → Fin k → ZMod Q) (q : A → D) (q' : A → J) (w : A → ℂ)
    (S : Finset (D × J)) (m n : ℕ) :
    separatedMixedMoment v q q' w S m n =
      (∑ α, ∑ ij ∈ S, mixedClassProduct v q q' w m n ij α) /
        (Fintype.card (Fin k → ZMod Q) : ℝ) := by
  unfold separatedMixedMoment mixedAverage
  simp_rw [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ij _ => ?_
  dsimp only [mixedClassProduct]
  ring

/-- Refining the first coordinate of a separated mixed moment costs a power
of the largest fiber size of the reduction map. -/
theorem separatedMixedMoment_refine_left {k Q : ℕ} [NeZero Q] {A D D' J : Type*}
    [Fintype A] [Fintype D'] [Fintype J] [DecidableEq D] [DecidableEq D'] [DecidableEq J]
    (v : A → Fin k → ZMod Q) (q : A → D') (q' : A → J) (u : D' → D) (w : A → ℂ)
    (S : Finset (D × J)) (m n M : ℕ)
    (hM : ∀ d, (univ.filter fun i : D' => u i = d).card ≤ M) :
    separatedMixedMoment v (u ∘ q) q' w S m n ≤
      (M : ℝ) ^ m * separatedMixedMoment v q q' w
        (univ.filter fun ij => (u ij.1, ij.2) ∈ S) m n := by
  classical
  let red (ij : D' × J) := (u ij.1, ij.2)
  let T : Finset (D' × J) := univ.filter fun ij => red ij ∈ S
  let F := mixedClassProduct v q q' w m n
  have hmaps (ij : D' × J) (hij : ij ∈ T) : red ij ∈ S := (Finset.mem_filter.mp hij).2
  have hpoint (α : Fin k → ZMod Q) (ij : D × J) (hij : ij ∈ S) :
      mixedClassProduct v (u ∘ q) q' w m n ij α ≤ (M : ℝ) ^ m *
        ∑ jl ∈ T.filter (fun jl => red jl = ij), F jl α := by
    let U : Finset D' := univ.filter fun i => u i = ij.1
    let em : D' ↪ D' × J := ⟨fun i => (i, ij.2), fun _ _ h => congrArg Prod.fst h⟩
    have hU : U.map em = T.filter (fun jl => red jl = ij) := by
      ext jl
      rw [Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hr : red (em i) = ij := by
          refine Prod.ext ?_ rfl
          exact (Finset.mem_filter.mp hi).2
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr ▸ hij⟩, hr⟩
      · rintro ⟨_, hr⟩
        exact ⟨jl.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hr⟩,
          Prod.ext rfl (congrArg Prod.snd hr).symm⟩
    let C : ℝ := classMass q' w ij.2 * ‖classSpectrum v q' w ij.2 α‖ ^ (2 * n)
    have hC : 0 ≤ C := mul_nonneg (classMass_nonneg _ _ _) (by positivity)
    have hnonneg : 0 ≤ ∑ i ∈ U, classMass q w i * ‖classSpectrum v q w i α‖ ^ (2 * m) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (classMass_nonneg _ _ _) (by positivity)
    have hcard : (U.card : ℝ) ^ m ≤ (M : ℝ) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hM ij.1) _
    have h := mul_le_mul_of_nonneg_right
      ((classSpectrum_refine v q u w ij.1 α m).trans
        (mul_le_mul_of_nonneg_right hcard hnonneg)) hC
    rw [← hU, Finset.sum_map]
    change _ ≤ (M : ℝ) ^ m * ∑ i ∈ U,
      (classMass q w i * ‖classSpectrum v q w i α‖ ^ (2 * m)) * C
    rw [← Finset.sum_mul, ← mul_assoc]
    exact h
  have htotal (α : Fin k → ZMod Q) :
      (∑ ij ∈ S, mixedClassProduct v (u ∘ q) q' w m n ij α) ≤
        (M : ℝ) ^ m * ∑ jl ∈ T, F jl α := by
    calc
      _ ≤ ∑ ij ∈ S, (M : ℝ) ^ m * ∑ jl ∈ T.filter (fun jl => red jl = ij), F jl α :=
        Finset.sum_le_sum (hpoint α)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmaps]
  rw [separatedMixedMoment_sum, separatedMixedMoment_sum, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ => htotal α

theorem separatedMixedMoment_swap {k Q : ℕ} [NeZero Q] {A D J : Type*}
    [Fintype A] [DecidableEq D] [DecidableEq J]
    (v : A → Fin k → ZMod Q) (q : A → D) (q' : A → J) (w : A → ℂ)
    (S : Finset (D × J)) (m n : ℕ) :
    separatedMixedMoment v q q' w S m n =
      separatedMixedMoment v q' q w (S.map (Equiv.prodComm D J).toEmbedding) n m := by
  simp_rw [separatedMixedMoment_sum, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ij _ => ?_
  exact mul_comm _ _

theorem separatedMixedMoment_refine_right {k Q : ℕ} [NeZero Q] {A D J J' : Type*}
    [Fintype A] [Fintype D] [Fintype J'] [DecidableEq D] [DecidableEq J] [DecidableEq J']
    (v : A → Fin k → ZMod Q) (q : A → D) (q' : A → J') (u : J' → J) (w : A → ℂ)
    (S : Finset (D × J)) (m n M : ℕ)
    (hM : ∀ j, (univ.filter fun i : J' => u i = j).card ≤ M) :
    separatedMixedMoment v q (u ∘ q') w S m n ≤
      (M : ℝ) ^ n * separatedMixedMoment v q q' w
        (univ.filter fun ij => (ij.1, u ij.2) ∈ S) m n := by
  rw [separatedMixedMoment_swap v q (u ∘ q'), separatedMixedMoment_swap v q q']
  have h := separatedMixedMoment_refine_left v q' q u w
    (S.map (Equiv.prodComm D J).toEmbedding) n m M hM
  refine h.trans_eq ?_
  congr 2
  ext ij
  simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_map,
    Equiv.toEmbedding_apply, Equiv.prodComm_apply]
  constructor
  · rintro ⟨jl, hjl, h⟩
    have hfst := congrArg Prod.fst h
    have hsnd := congrArg Prod.snd h
    change jl.2 = u ij.1 at hfst
    change jl.1 = ij.2 at hsnd
    have hj : jl = (ij.2, u ij.1) := Prod.ext hsnd hfst
    exact ⟨(ij.2, ij.1), hj ▸ hjl, rfl⟩
  · rintro ⟨jl, hjl, rfl⟩
    exact ⟨(jl.1, u jl.2), hjl, rfl⟩

theorem primePowerReduction_residue {p a b : ℕ} (hab : a ≤ b) (x : ℤ) :
    primePowerReduction hab (primePowerResidue p b x) = primePowerResidue p a x := by
  exact map_intCast (primePowerReduction (p := p) hab) x

theorem primePowerReduction_trans_apply {p a b c : ℕ} [NeZero p]
    (hab : a ≤ b) (hbc : b ≤ c) (i : ZMod (p ^ c)) :
    primePowerReduction hab (primePowerReduction hbc i) = primePowerReduction (hab.trans hbc) i := by
  let _ : NeZero (p ^ c) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  have hi : ∃ n : ℕ, (n : ZMod (p ^ c)) = i := ⟨i.val, ZMod.natCast_zmod_val i⟩
  obtain ⟨n, rfl⟩ := hi
  simp only [map_natCast]

theorem separatedResidues_swap {p ν a b : ℕ} [NeZero p] (ha : ν ≤ a) (hb : ν ≤ b) :
    (separatedResidues (p := p) ha hb).map
      (Equiv.prodComm (ZMod (p ^ a)) (ZMod (p ^ b))).toEmbedding =
        separatedResidues hb ha := by
  classical
  ext ji
  simp only [separatedResidues, Finset.mem_filter, mem_univ, true_and, Finset.mem_map,
    Equiv.toEmbedding_apply, Equiv.prodComm_apply]
  constructor
  · rintro ⟨ij, hij, rfl⟩
    exact hij.symm
  · intro h
    exact ⟨(ji.2, ji.1), h.symm, rfl⟩

theorem bilinearMoment_refine_left {p k B ν a a' b : ℕ} [NeZero p] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod (p ^ B)) (x : A → ℤ) (w : A → ℂ)
    (ha : ν ≤ a) (ha' : a ≤ a') (hb : ν ≤ b) (r : ℕ) :
    bilinearMoment v x w ha hb r ≤
      (p : ℝ) ^ ((a' - a) * criticalIndex r) * bilinearMoment v x w (ha.trans ha') hb r := by
  classical
  have hq :
      (primePowerReduction (p := p) ha') ∘ (primePowerResidue p a' ∘ x) =
        primePowerResidue p a ∘ x := by
    funext i
    exact primePowerReduction_residue ha' (x i)
  have hset :
      (univ.filter fun ij : ZMod (p ^ a') × ZMod (p ^ b) =>
          (primePowerReduction ha' ij.1, ij.2) ∈ separatedResidues ha hb) =
        separatedResidues (p := p) (ha.trans ha') hb := by
    ext ij
    simp only [separatedResidues, Finset.mem_filter, mem_univ, true_and,
      primePowerReduction_trans_apply]
  have h := separatedMixedMoment_refine_left v (primePowerResidue p a' ∘ x)
    (primePowerResidue p b ∘ x) (primePowerReduction (p := p) ha') w
    (separatedResidues ha hb) (criticalIndex r) (criticalIndex k - criticalIndex r)
    (p ^ (a' - a)) (primePowerReductionFiber_card_le ha')
  rw [hq, hset] at h
  simpa only [bilinearMoment, Nat.cast_pow, pow_mul] using h

theorem bilinearMoment_refine_right {p k B ν a b b' : ℕ} [NeZero p] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod (p ^ B)) (x : A → ℤ) (w : A → ℂ)
    (ha : ν ≤ a) (hb : ν ≤ b) (hb' : b ≤ b') (r : ℕ) :
    bilinearMoment v x w ha hb r ≤
      (p : ℝ) ^ ((b' - b) * (criticalIndex k - criticalIndex r)) *
        bilinearMoment v x w ha (hb.trans hb') r := by
  classical
  have hq :
      (primePowerReduction (p := p) hb') ∘ (primePowerResidue p b' ∘ x) =
        primePowerResidue p b ∘ x := by
    funext i
    exact primePowerReduction_residue hb' (x i)
  have hset :
      (univ.filter fun ij : ZMod (p ^ a) × ZMod (p ^ b') =>
          (ij.1, primePowerReduction hb' ij.2) ∈ separatedResidues ha hb) =
        separatedResidues (p := p) ha (hb.trans hb') := by
    ext ij
    simp only [separatedResidues, Finset.mem_filter, mem_univ, true_and,
      primePowerReduction_trans_apply]
  have h := separatedMixedMoment_refine_right v (primePowerResidue p a ∘ x)
    (primePowerResidue p b' ∘ x) (primePowerReduction (p := p) hb') w
    (separatedResidues ha hb) (criticalIndex r) (criticalIndex k - criticalIndex r)
    (p ^ (b' - b)) (primePowerReductionFiber_card_le hb')
  rw [hq, hset] at h
  simpa only [bilinearMoment, Nat.cast_pow, pow_mul] using h

/-- Conditioning and refining both separated classes gives the initial
grade-one bilinear moment at the selected starting scale. -/
theorem normalizedMoment_le_conditionedBilinear {p k B ν θ : ℕ} [NeZero p]
    {A : Type*} [Fintype A] (v : A → Fin k → ZMod (p ^ B)) (x : A → ℤ) (w : A → ℂ)
    (hw : weightEnergy w ≠ 0) (hk : 2 ≤ criticalIndex k) (hν : ν ≤ θ) :
    finiteMoment (fun α => ‖weightedSpectrum v (normalizedWeight w) α‖) (criticalIndex k) ≤
      (2 : ℝ) ^ criticalIndex k *
        (restrictedMoment v (primePowerResidue p ν ∘ x) w (criticalIndex k) +
          (p : ℝ) ^ (θ * criticalIndex k) * bilinearMoment v x w hν hν 1) := by
  classical
  let _ : NeZero (p ^ ν) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  let s := criticalIndex k
  let q := primePowerResidue p ν ∘ x
  have hrefl (i : ZMod (p ^ ν)) : primePowerReduction (p := p) le_rfl i = i := by
    conv_lhs => rw [← ZMod.natCast_zmod_val i]
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hsep :
      ((univ : Finset (ZMod (p ^ ν) × ZMod (p ^ ν))).filter fun ij => ij.1 ≠ ij.2) =
        separatedResidues (p := p) le_rfl le_rfl := by
    ext ij
    simp only [separatedResidues, hrefl]
  have hOne : criticalIndex 1 = 1 := by decide
  have hfirst := normalizedMoment_le_diagonal_add_separated v q w hw hk
  rw [hsep, ZMod.card] at hfirst
  have hfirst' :
      finiteMoment (fun α => ‖weightedSpectrum v (normalizedWeight w) α‖) s ≤
        (2 : ℝ) ^ s * (restrictedMoment v q w s +
          (p : ℝ) ^ (ν * s) * bilinearMoment v x w (ν := ν) le_rfl le_rfl 1) := by
    simpa only [s, q, Nat.cast_pow, pow_mul, bilinearMoment, hOne] using hfirst
  have hleft := bilinearMoment_refine_left v x w (ν := ν) le_rfl hν le_rfl 1
  have hright := bilinearMoment_refine_right v x w (ν := ν) hν le_rfl hν 1
  have hfactor (n : ℕ) : 0 ≤ (p : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) _
  have hmixed := hleft.trans (mul_le_mul_of_nonneg_left hright (hfactor _))
  have hscaled := mul_le_mul_of_nonneg_left hmixed (hfactor (ν * s))
  have hexp : ν * s + ((θ - ν) * criticalIndex 1 + (θ - ν) * (criticalIndex k - criticalIndex 1)) =
      θ * s := by
    change ν * s + ((θ - ν) * criticalIndex 1 + (θ - ν) * (s - criticalIndex 1)) = θ * s
    have h1s : criticalIndex 1 ≤ s := by rw [hOne]; exact (by omega : 1 ≤ 2).trans hk
    rw [← Nat.mul_add, Nat.add_sub_of_le h1s, ← Nat.add_mul, Nat.add_sub_of_le hν]
  have hscaled' :
      (p : ℝ) ^ (ν * s) * bilinearMoment v x w (ν := ν) le_rfl le_rfl 1 ≤
        (p : ℝ) ^ (θ * s) * bilinearMoment v x w hν hν 1 := by
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, add_assoc, hexp] at hscaled
    exact hscaled
  exact hfirst'.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right hscaled' _) (pow_nonneg (by norm_num) _))

theorem restrictedMoment_sum {k Q : ℕ} [NeZero Q] {A D : Type*}
    [Fintype A] [Fintype D] [DecidableEq D]
    (v : A → Fin k → ZMod Q) (q : A → D) (w : A → ℂ) (s : ℕ) :
    restrictedMoment v q w s =
      (∑ α, ∑ d : D, classMass q w d * ‖classSpectrum v q w d α‖ ^ (2 * s)) /
        (Fintype.card (Fin k → ZMod Q) : ℝ) := by
  unfold restrictedMoment finiteMoment
  simp_rw [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- A uniform bound on the number of subclasses controls refinement of
the weighted pure moment. -/
theorem restrictedMoment_refine {k Q : ℕ} [NeZero Q] {A D J : Type*}
    [Fintype A] [Fintype D] [Fintype J] [DecidableEq D] [DecidableEq J]
    (v : A → Fin k → ZMod Q) (q : A → J) (u : J → D) (w : A → ℂ) (s M : ℕ)
    (hM : ∀ d, (univ.filter fun j : J => u j = d).card ≤ M) :
    restrictedMoment v (u ∘ q) w s ≤ (M : ℝ) ^ s * restrictedMoment v q w s := by
  classical
  let F (j : J) (α : Fin k → ZMod Q) : ℝ :=
    classMass q w j * ‖classSpectrum v q w j α‖ ^ (2 * s)
  have hpoint (α : Fin k → ZMod Q) (d : D) :
      classMass (u ∘ q) w d * ‖classSpectrum v (u ∘ q) w d α‖ ^ (2 * s) ≤
        (M : ℝ) ^ s * ∑ j ∈ univ.filter (fun j => u j = d), F j α := by
    have hnonneg : 0 ≤ ∑ j ∈ univ.filter (fun j => u j = d), F j α :=
      Finset.sum_nonneg fun j _ => mul_nonneg (classMass_nonneg _ _ _) (by positivity)
    apply (classSpectrum_refine v q u w d α s).trans
    apply mul_le_mul_of_nonneg_right _ hnonneg
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hM d) _
  have htotal (α : Fin k → ZMod Q) :
      (∑ d : D, classMass (u ∘ q) w d * ‖classSpectrum v (u ∘ q) w d α‖ ^ (2 * s)) ≤
        (M : ℝ) ^ s * ∑ j : J, F j α := by
    calc
      _ ≤ ∑ d : D, (M : ℝ) ^ s * ∑ j ∈ univ.filter (fun j => u j = d), F j α :=
        Finset.sum_le_sum fun d _ => hpoint α d
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [restrictedMoment_sum, restrictedMoment_sum, ← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun α _ => htotal α) (Nat.cast_nonneg _)

theorem restrictedMoment_primePower_refine {p k B a b : ℕ} [NeZero p] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod (p ^ B)) (x : A → ℤ) (w : A → ℂ) (s : ℕ) (hab : a ≤ b) :
    restrictedMoment v (primePowerResidue p a ∘ x) w s ≤
      (p : ℝ) ^ ((b - a) * s) * restrictedMoment v (primePowerResidue p b ∘ x) w s := by
  have hq :
      (primePowerReduction (p := p) hab) ∘ (primePowerResidue p b ∘ x) =
        primePowerResidue p a ∘ x := by
    funext i
    exact primePowerReduction_residue hab (x i)
  have h := restrictedMoment_refine v (primePowerResidue p b ∘ x)
    (primePowerReduction (p := p) hab) w s (p ^ (b - a)) (primePowerReductionFiber_card_le hab)
  rw [hq] at h
  simpa only [Nat.cast_pow, pow_mul] using h

theorem restrictedMoment_primePower_zero {p k B : ℕ} [NeZero p] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod (p ^ B)) (x : A → ℤ) (w : A → ℂ) (hw : weightEnergy w ≠ 0) (s : ℕ) :
    restrictedMoment v (primePowerResidue p 0 ∘ x) w s =
      finiteMoment (fun α => ‖weightedSpectrum v (normalizedWeight w) α‖) s := by
  classical
  let q := primePowerResidue p 0 ∘ x
  have hs (j : ZMod (p ^ 0)) : j = 0 :=
    @Subsingleton.elim (ZMod 1) inferInstance j 0
  have hW : restrictWeight q w 0 = w := by
    funext i
    change (if q i = 0 then w i else 0) = w i
    rw [ite_eq_left (hs (q i))]
  unfold restrictedMoment
  change (∑ d, classMass q w d * _) = _
  rw [Finset.sum_eq_single 0]
  · change classMass q w 0 *
      finiteMoment (fun α => ‖weightedSpectrum v (normalizedWeight (restrictWeight q w 0)) α‖) s = _
    simp only [classMass, hW, div_self hw, one_mul]
  · intro j _ hj
    exact (hj (hs j)).elim
  · exact fun h => (h (mem_univ _)).elim

theorem normalizedMoment_le_primePower_refine {p k B b : ℕ} [NeZero p] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod (p ^ B)) (x : A → ℤ) (w : A → ℂ) (hw : weightEnergy w ≠ 0) (s : ℕ) :
    finiteMoment (fun α => ‖weightedSpectrum v (normalizedWeight w) α‖) s ≤
      (p : ℝ) ^ (b * s) * restrictedMoment v (primePowerResidue p b ∘ x) w s := by
  have h := restrictedMoment_primePower_refine v x w s (Nat.zero_le b)
  simpa only [restrictedMoment_primePower_zero v x w hw s, Nat.sub_zero] using h

/-- Local refinement estimates combine by partitioning the finer separated pairs. -/
theorem separatedMixedMoment_le_of_class_transfer {k Q : ℕ} [NeZero Q]
    {A D J K : Type*} [Fintype A] [Fintype J] [Fintype K]
    [DecidableEq D] [DecidableEq J] [DecidableEq K]
    (v : A → Fin k → ZMod Q) (q : A → D) (q' : A → J) (u : A → K)
    (red : J → D) (w : A → ℂ) (S : Finset (D × K)) (m n : ℕ) (C : ℝ)
    (h : ∀ ij ∈ S, classMass q w ij.1 *
      mixedMoment v v (normalizedWeight (restrictWeight q w ij.1))
        (normalizedWeight (restrictWeight u w ij.2)) m n ≤
      C * ∑ j ∈ univ.filter (fun j => red j = ij.1), classMass q' w j *
        mixedMoment v v (normalizedWeight (restrictWeight q' w j))
          (normalizedWeight (restrictWeight u w ij.2)) m n) :
    separatedMixedMoment v q u w S m n ≤ C * separatedMixedMoment v q' u w
      (univ.filter fun ij => (red ij.1, ij.2) ∈ S) m n := by
  classical
  let f (ij : J × K) := (red ij.1, ij.2)
  let T : Finset (J × K) := univ.filter fun ij => f ij ∈ S
  let F (ij : J × K) := classMass q' w ij.1 * classMass u w ij.2 *
    mixedMoment v v (normalizedWeight (restrictWeight q' w ij.1))
      (normalizedWeight (restrictWeight u w ij.2)) m n
  have hm (ij : J × K) (hij : ij ∈ T) : f ij ∈ S := (mem_filter.mp hij).2
  change (∑ ij ∈ S, classMass q w ij.1 * classMass u w ij.2 *
    mixedMoment v v (normalizedWeight (restrictWeight q w ij.1))
      (normalizedWeight (restrictWeight u w ij.2)) m n) ≤ C * ∑ ij ∈ T, F ij
  calc
    _ ≤ ∑ ij ∈ S, C * ∑ jl ∈ T.filter (fun jl => f jl = ij), F jl := by
      apply sum_le_sum
      intro ij hij
      let e : J ↪ J × K := ⟨fun j => (j, ij.2), fun _ _ h => congrArg Prod.fst h⟩
      have hL : (univ.filter (fun j => red j = ij.1)).map e =
          T.filter (fun jl => f jl = ij) := by
        ext jl
        rw [mem_map, mem_filter]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have he : f (e j) = ij := Prod.ext ((mem_filter.mp hj).2) rfl
          exact ⟨mem_filter.mpr ⟨mem_univ _, he ▸ hij⟩, he⟩
        · rintro ⟨_, he⟩
          exact ⟨jl.1, mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst he⟩,
            Prod.ext rfl (congrArg Prod.snd he).symm⟩
      have hi := mul_le_mul_of_nonneg_right (h ij hij) (classMass_nonneg u w ij.2)
      rw [← hL, sum_map]
      convert hi using 1
      · ring
      · rw [mul_assoc, sum_mul]
        congr 1
        apply sum_congr rfl
        intro j _
        change F (j, ij.2) = _
        dsimp [F]
        ring
    _ = _ := by rw [← mul_sum, sum_fiberwise_of_maps_to hm]

end GoldbachVMVT

open scoped BigOperators

namespace GoldbachVMVT

set_option maxHeartbeats 1000000 in
/-- Exact solutions contribute to the modular moment at every nonzero modulus. -/
theorem solutionCount_le_moment (k s X Q : ℕ) [NeZero Q] :
    (solutionCount k s X : ℝ) ≤ moment k s X Q := by
  classical
  let valid : (Fin s → Fin X) × (Fin s → Fin X) → Prop :=
    fun xy => (∑ i, curve k X Q (xy.1 i)) = ∑ i, curve k X Q (xy.2 i)
  let A := Finset.univ.filter valid
  have hm : moment k s X Q = (A.card : ℝ) := by
    have h := weighted_moment_eq (curve k X Q) (fun _ => 1) s
    change (∑ a, ((‖spectrum k X Q a‖ ^ (2 * s) : ℝ) : ℂ)) = _ at h
    simp only [Finset.prod_const_one, map_one, mul_one] at h
    change _ = _ * ∑ xy, if valid xy then (1 : ℂ) else 0 at h
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    change _ = _ * (A.card : ℂ) at h
    unfold moment
    apply (div_eq_iff (pow_ne_zero k (Nat.cast_ne_zero.mpr (NeZero.ne Q)))).2
    apply Complex.ofReal_injective
    push_cast
    simpa only [Complex.ofReal_pow, mul_comm (A.card : ℂ)] using h
  rw [hm]
  have hcard : solutionCount k s X ≤ A.card := by
    unfold solutionCount
    apply Finset.card_le_card
    intro xy hxy
    have hsol := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hxy).2
    change xy ∈ Finset.univ.filter valid
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold valid
    funext j
    have hj := hsol (j.val + 1)
      (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.isLt⟩)
    simpa only [Finset.sum_apply, curve, Nat.cast_sum, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one] using congrArg (fun n : ℕ => (n : ZMod Q)) hj
  exact_mod_cast hcard

/-- A prime-power progression of length at most its modulus has singleton fibers. -/
theorem terminal_residue_injective {X M : ℕ} (hXM : X ≤ M) :
    Function.Injective (fun x : Fin X => ((x.val + 1 : ℕ) : ZMod M)) := by
  intro x y hxy
  have h := congrArg (fun z : ZMod M => z - 1) hxy
  have h' : (x.val : ZMod M) = y.val := by simpa using h
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt (x.isLt.trans_le hXM),
    ZMod.val_natCast_of_lt (y.isLt.trans_le hXM)] using congrArg ZMod.val h'

/-- A normalized exponential sum over at most one point has every even moment at most one. -/
theorem terminal_weighted_spectrum_bound {α : Type*} (A : Finset α) (hA : A.card ≤ 1)
    (w z : α → ℂ) (hz : ∀ i ∈ A, ‖z i‖ = 1) (s : ℕ) :
    ‖∑ i ∈ A, w i * z i‖ ^ (2 * s) ≤ (∑ i ∈ A, ‖w i‖ ^ 2) ^ s := by
  have hn (i : α) (hi : i ∈ A) : ‖w i * z i‖ = ‖w i‖ := by
    rw [norm_mul, hz i hi, mul_one]
  have hw : (∑ i ∈ A, ‖w i‖) ^ 2 ≤ ∑ i ∈ A, ‖w i‖ ^ 2 := by
    have hcast : (A.card : ℝ) ≤ 1 := by exact_mod_cast hA
    calc
      _ ≤ (A.card : ℝ) * ∑ i ∈ A, ‖w i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_right hcast
          (Finset.sum_nonneg (fun i _ => sq_nonneg ‖w i‖))
  have hs : ‖∑ i ∈ A, w i * z i‖ ≤ ∑ i ∈ A, ‖w i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl hn)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    ((pow_le_pow_left₀ (norm_nonneg _) hs 2).trans hw) s

/-- A bound at modulus p to the power k H transfers to the exact critical count. -/
theorem solutionCount_critical_bound_of_short_moment_bound {p k H₀ : ℕ} (hp : 1 < p)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 ≤ ε)
    (hm : ∀ (H X : ℕ) [NeZero (p ^ (k * H))], H₀ ≤ H → 1 ≤ X → X ≤ p ^ H →
      moment k (criticalIndex k) X (p ^ (k * H)) ≤
        C * (((p ^ H : ℕ) : ℝ) ^ ε) * (X : ℝ) ^ criticalIndex k) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ X : ℕ, 1 ≤ X →
      (solutionCount k (criticalIndex k) X : ℝ) ≤
        C' * (X : ℝ) ^ ((criticalIndex k : ℝ) + ε) := by
  have hp0 : 0 < p := by omega
  let D : ℝ := ((p ^ (H₀ + 1) : ℕ) : ℝ)
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast pow_pos hp0 (H₀ + 1)
  refine ⟨C * D ^ ε, by positivity, ?_⟩
  intro X hX
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near hX hp
  let H := (H₀ + 1) + n
  let _ : NeZero (p ^ (k * H)) := ⟨pow_ne_zero _ hp0.ne'⟩
  have hH : H₀ ≤ H := by dsimp [H]; omega
  have hpX : X ≤ p ^ H := hhi.le.trans
    (Nat.pow_le_pow_right hp0 (by dsimp [H]; omega))
  have hPH : ((p ^ H : ℕ) : ℝ) ≤ D * X := by
    dsimp [D, H]
    rw [pow_add, Nat.cast_mul]
    gcongr
  calc
    (solutionCount k (criticalIndex k) X : ℝ) ≤ moment k (criticalIndex k) X (p ^ (k * H)) :=
      solutionCount_le_moment _ _ _ _
    _ ≤ C * (((p ^ H : ℕ) : ℝ) ^ ε) * (X : ℝ) ^ criticalIndex k := hm H X hH hX hpX
    _ ≤ C * (D * X) ^ ε * (X : ℝ) ^ criticalIndex k := by
      gcongr
    _ = C * D ^ ε * (X : ℝ) ^ ((criticalIndex k : ℝ) + ε) := by
      have hX₀ : (0 : ℝ) < X := by exact_mod_cast hX
      rw [Real.mul_rpow hD.le hX₀.le, Real.rpow_add hX₀, Real.rpow_natCast]
      ring

/-- Select a grade in the multiplicative recurrence, allowing zero mean values. -/
theorem congruencing_select_grade_nonnegative (E : ℕ → ℕ → ℕ → ℝ) (scale : ℕ → ℕ)
    {k b : ℕ} {d C D : ℝ} (hC : 1 ≤ C) (hD : 0 ≤ D) (hE : ∀ r a b, 0 ≤ E r a b)
    (base : ∀ a : ℕ, d < a → a ≤ k * b →
      E 1 a b ≤ C ^ 2 * D * E (k - 1) b (scale 1) ^ congruencingGradeWeight k 1)
    (next : ∀ r a : ℕ, 2 ≤ r → r < k → d < a → r * a ≤ (k - r + 1) * b →
      E r a b ≤ C * E (k - r) b (scale r) ^ (1 / ((k : ℝ) - r + 1)) *
        E (r - 1) (scale r) b ^ (((r : ℝ) - 1) / r))
    (hscale : ∀ r : ℕ, 2 ≤ r → r < k →
      d < scale r ∧ (r - 1) * scale r ≤ (k - (r - 1) + 1) * b)
    (r a : ℕ) (hr : 1 ≤ r) (hrk : r < k) (ha : d < a)
    (hgrade : r * a ≤ (k - r + 1) * b) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧
      E r a b ≤ C ^ (r + 1) * D ^ (1 / (r : ℝ)) *
        E (k - j) b (scale j) ^ congruencingGradeWeight k j := by
  induction r using Nat.strong_induction_on generalizing a with
  | ind r ih =>
    by_cases h1 : r = 1
    · subst r
      refine ⟨1, le_rfl, le_rfl, ?_⟩
      simpa [Nat.cast_one] using base a ha (by simpa [Nat.sub_add_cancel hrk.le] using hgrade)
    · have hr2 : 2 ≤ r := by omega
      have hprevlt : r - 1 < r := by omega
      obtain ⟨hs, hsg⟩ := hscale r hr2 hrk
      obtain ⟨j, h1j, hjr, hprev⟩ :=
        ih (r - 1) hprevlt (scale r) (by omega) (hprevlt.trans hrk) hs hsg
      let t : ℝ := ((r : ℝ) - 1) / r
      let G (l : ℕ) := E (k - l) b (scale l) ^ congruencingGradeWeight k l
      have hG l : 0 ≤ G l := Real.rpow_nonneg (hE _ _ _) _
      have hR : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have ht : 0 < t := by
        have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
        exact div_pos (by linarith) hR
      have htSum : 1 / (r : ℝ) + t = 1 := by
        dsimp only [t]
        field_simp
        ring
      have htpow : (1 / ((r - 1 : ℕ) : ℝ)) * t = 1 / (r : ℝ) := by
        rw [Nat.cast_sub hr, Nat.cast_one]
        dsimp only [t]
        have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
        field_simp
        exact div_self (by linarith)
      have hcurr : E (k - r) b (scale r) ^ (1 / ((k : ℝ) - r + 1)) =
          G r ^ (1 / (r : ℝ)) := by
        dsimp only [G]
        rw [← Real.rpow_mul (hE _ _ _)]
        congr 1
        unfold congruencingGradeWeight
        have hkr : (r : ℝ) < k := by exact_mod_cast hrk
        have hden : 0 < (k : ℝ) - r + 1 := by linarith
        field_simp
      have hct : (C ^ (r - 1 + 1)) ^ t = C ^ (r - 1) := by
        rw [Nat.sub_add_cancel hr, ← Real.rpow_natCast C r, ← Real.rpow_mul (by linarith),
          ← Real.rpow_natCast C (r - 1)]
        congr 1
        rw [Nat.cast_sub hr, Nat.cast_one]
        dsimp only [t]
        field_simp
      have hselect (l : ℕ) (hl1 : G r ≤ G l) (hl2 : G j ≤ G l) :
          E r a b ≤ C ^ (r + 1) * D ^ (1 / (r : ℝ)) * G l := by
        have hcp : 0 ≤ C := by linarith
        have hbound : E (r - 1) (scale r) b ^ t ≤
            C ^ (r - 1) * D ^ (1 / (r : ℝ)) * G l ^ t := by
          calc
            _ ≤ (C ^ (r - 1 + 1) * D ^ (1 / ((r - 1 : ℕ) : ℝ)) * G j) ^ t :=
              Real.rpow_le_rpow (hE _ _ _) hprev ht.le
            _ = C ^ (r - 1) * D ^ (1 / (r : ℝ)) * G j ^ t := by
              rw [Real.mul_rpow (by positivity) (hG j), Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul hD, htpow, hct]
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hG j) hl2 ht.le)
              (by positivity)
        calc
          E r a b ≤ C * G r ^ (1 / (r : ℝ)) * E (r - 1) (scale r) b ^ t := by
            simpa only [hcurr, t] using next r a hr2 hrk ha hgrade
          _ ≤ C * G l ^ (1 / (r : ℝ)) * (C ^ (r - 1) * D ^ (1 / (r : ℝ)) * G l ^ t) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hG r) hl1 (by positivity)) hcp)
              hbound (Real.rpow_nonneg (hE _ _ _) _)
              (mul_nonneg hcp (Real.rpow_nonneg (hG l) _))
          _ = C ^ r * D ^ (1 / (r : ℝ)) * G l := by
            have hgpow : G l ^ (1 / (r : ℝ)) * G l ^ t = G l := by
              by_cases hz : G l = 0
              · rw [hz, Real.zero_rpow (show (1 / (r : ℝ)) ≠ 0 by positivity), zero_mul]
              · rw [← Real.rpow_add (lt_of_le_of_ne (hG l) (Ne.symm hz)), htSum, Real.rpow_one]
            have hpow : C * C ^ (r - 1) = C ^ r := by
              rw [← pow_succ', Nat.sub_add_cancel hr]
            calc
              _ = (C * C ^ (r - 1)) * D ^ (1 / (r : ℝ)) *
                  (G l ^ (1 / (r : ℝ)) * G l ^ t) := by ring
              _ = _ := by rw [hpow, hgpow]
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (Nat.le_succ r)) (by positivity))
            (hG l)
      rcases le_total (G r) (G j) with h | h
      · exact ⟨j, h1j, by omega, hselect j h le_rfl⟩
      · exact ⟨r, hr, le_rfl, hselect r le_rfl h⟩

/-- Convert grade selection at a fixed second scale into the monograde bound. -/
theorem congruencing_step_of_graded (E : ℕ → ℕ → ℕ → ℝ) (scale : ℕ → ℕ)
    {k b : ℕ} {d C P L : ℝ} (hC : 1 ≤ C) (hP : 1 ≤ P) (hL : 0 ≤ L)
    (hE : ∀ r a b, 0 ≤ E r a b)
    (base : ∀ a : ℕ, d < a → a ≤ k * b →
      E 1 a b ≤ C ^ 2 * P ^ (-L * (k : ℝ) * (b : ℝ)) *
        E (k - 1) b (scale 1) ^ congruencingGradeWeight k 1)
    (next : ∀ r a : ℕ, 2 ≤ r → r < k → d < a → r * a ≤ (k - r + 1) * b →
      E r a b ≤ C * E (k - r) b (scale r) ^ (1 / ((k : ℝ) - r + 1)) *
        E (r - 1) (scale r) b ^ (((r : ℝ) - 1) / r))
    (hscale : ∀ j : ℕ, 2 ≤ j → j < k →
      d < scale j ∧ (j - 1) * scale j ≤ (k - (j - 1) + 1) * b)
    (hsc : ∀ j : ℕ, 1 ≤ j → j < k →
      (b : ℝ) ≤ congruencingGradeWeight k j * scale j ∧ scale j ≤ k * b)
    (r a : ℕ) (hr : 1 ≤ r) (hrk : r < k) (ha : d < a)
    (hgrade : r * a ≤ (k - r + 1) * b) :
    ∃ j b' : ℕ, 1 ≤ j ∧ j ≤ r ∧ (b : ℝ) ≤ congruencingGradeWeight k j * b' ∧
      b' ≤ k * b ∧ E r a b ≤ C ^ k * E (k - j) b b' ^ congruencingGradeWeight k j *
        P ^ (-L * (b : ℝ)) := by
  have hP₀ := zero_le_one.trans hP
  obtain ⟨j, hj, hjr, hbound⟩ := congruencing_select_grade_nonnegative E scale hC
    (Real.rpow_nonneg hP₀ _) hE base next hscale r a hr hrk ha hgrade
  obtain ⟨hsc₁, hsc₂⟩ := hsc j hj (hjr.trans_lt hrk)
  refine ⟨j, scale j, hj, hjr, hsc₁, hsc₂, hbound.trans ?_⟩
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrk' : (r : ℝ) ≤ k := by exact_mod_cast hrk.le
  have hg : 0 ≤ E (k - j) b (scale j) ^ congruencingGradeWeight k j :=
    Real.rpow_nonneg (hE _ _ _) _
  have hf : (P ^ (-L * (k : ℝ) * (b : ℝ))) ^ (1 / (r : ℝ)) ≤
      P ^ (-L * (b : ℝ)) := by
    rw [← Real.rpow_mul hP₀]
    apply Real.rpow_le_rpow_of_exponent_le hP
    rw [mul_one_div]
    apply (div_le_iff₀ hr₀).2
    have h := mul_le_mul_of_nonneg_left hrk' (mul_nonneg hL (Nat.cast_nonneg b))
    linarith only [h]
  simpa only [mul_right_comm (C ^ k)] using mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_right₀ hC hrk) hf (by positivity) (by positivity)) hg

theorem gradeWeight_bounds_of_nonnegative {k j : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    0 < congruencingGradeWeight k j ∧ congruencingGradeWeight k j ≤ k := by
  have hjpos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j from hj)
  have hjk' : (j : ℝ) < k := by exact_mod_cast hjk
  have hd : 0 < (k : ℝ) - j + 1 := by linarith
  refine ⟨div_pos hjpos hd, ?_⟩
  unfold congruencingGradeWeight
  apply (div_le_iff₀ hd).mpr
  have hm := mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (sub_nonneg.mpr hjk'.le)
  linarith only [hm, hjk']

theorem gradeWeight_mul_le_one_of_nonnegative {k i j : ℕ} (hij : i + j ≤ k) :
    congruencingGradeWeight k i * congruencingGradeWeight k j ≤ 1 := by
  have hij' : (i : ℝ) + (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hij
  have hi : 0 ≤ (i : ℝ) := by positivity
  have hj : 0 ≤ (j : ℝ) := by positivity
  have hki : 0 < (k : ℝ) - i + 1 := by linarith
  have hkj : 0 < (k : ℝ) - j + 1 := by linarith
  unfold congruencingGradeWeight
  rw [div_mul_div_comm, div_le_one₀ (mul_pos hki hkj)]
  simpa only [mul_comm (i : ℝ) (j : ℝ)] using
    (mul_le_mul (show (j : ℝ) ≤ (k : ℝ) - i + 1 by linarith)
      (show (i : ℝ) ≤ (k : ℝ) - j + 1 by linarith) hi hki.le)

/-- Combine two steps of the form (9.10) into the admissible recurrence (9.6)
of Wooley (2019). The lower bound relating successive scales is satisfied by
rounding each divided scale upward. -/
theorem nested_congruencing_two_steps_nonnegative (E : ℕ → ℕ → ℕ → ℝ)
    {k B : ℕ} {d C P L : ℝ} (hd : 0 ≤ d) (hC : 1 ≤ C) (hP : 1 ≤ P) (hL : 0 ≤ L)
    (hE : ∀ r a b, 0 ≤ E r a b)
    (step : ∀ r a b : ℕ, 1 ≤ r → r < k → d < a → (k : ℝ) * d < b →
      r * a ≤ (k - r + 1) * b → k * b ≤ B →
      ∃ j b' : ℕ, 1 ≤ j ∧ j ≤ r ∧ (b : ℝ) ≤ congruencingGradeWeight k j * b' ∧
        b' ≤ k * b ∧
        E r a b ≤ C * E (k - j) b b' ^ congruencingGradeWeight k j * P ^ (-L * (b : ℝ)))
    (r a b : ℕ) (hr : 1 ≤ r) (hrk : r < k) (ha : d < a) (hb : (k : ℝ) ^ 2 * d < b)
    (hgrade : r * a ≤ (k - r + 1) * b) (hB : k ^ 2 * b ≤ B) :
    ∃ r' a' b' : ℕ, ∃ ρ : ℝ, 1 ≤ r' ∧ r' < k ∧ d < a' ∧
      (k : ℝ) ^ 2 * d < b' ∧ r' * a' ≤ (k - r' + 1) * b' ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      (b : ℝ) ≤ ρ * b' ∧ b' ≤ k ^ 2 * b ∧
      E r a b ≤ C ^ (k + 1) * E r' a' b' ^ ρ * P ^ (-L * (b : ℝ)) := by
  have hk : 1 ≤ k := by omega
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hkd : (k : ℝ) * d ≤ (k : ℝ) ^ 2 * d := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk' (show 0 ≤ (k : ℝ) by positivity)) hd
    simpa [pow_two] using h
  have hbudget : k * b ≤ B := by
    calc
      k * b ≤ k * (k * b) := Nat.mul_le_mul_left k (by simpa using Nat.mul_le_mul_right b hk)
      _ = k ^ 2 * b := by ring
      _ ≤ B := hB
  have lowerScale {j x y : ℕ} (hjk : j < k)
      (hxy : (x : ℝ) ≤ congruencingGradeWeight k j * y) :
      (k - j) * x ≤ (j + 1) * y := by
    have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk.le
    have hdenom : 0 < (k : ℝ) - j + 1 := by linarith
    change (x : ℝ) ≤ ((j : ℝ) / ((k : ℝ) - j + 1)) * (y : ℝ) at hxy
    rw [div_mul_eq_mul_div] at hxy
    have hmul := (le_div_iff₀ hdenom).mp hxy
    have hx : 0 ≤ (x : ℝ) := by positivity
    have hy : 0 ≤ (y : ℝ) := by positivity
    have hreal : ((k - j : ℕ) : ℝ) * (x : ℝ) ≤ ((j : ℝ) + 1) * (y : ℝ) := by
      rw [Nat.cast_sub hjk.le]
      linarith only [hmul, hx, hy]
    exact_mod_cast hreal
  obtain ⟨i, a', hi, hir, hba', ha'up, hfirst⟩ :=
    step r a b hr hrk ha (hkd.trans_lt hb) hgrade hbudget
  have hik : i < k := hir.trans_lt hrk
  obtain ⟨hwi, hwik⟩ := gradeWeight_bounds_of_nonnegative hi hik
  have ha'low : (k : ℝ) * d < a' := by
    by_contra! hn
    have hmul := mul_le_mul hwik hn (show 0 ≤ (a' : ℝ) by positivity)
      (show 0 ≤ (k : ℝ) by positivity)
    nlinarith only [hmul, hba', hb]
  have hstepGrade : (k - i) * b ≤ (k - (k - i) + 1) * a' := by
    rw [Nat.sub_sub_self hik.le]
    exact lowerScale hik hba'
  have hstepBudget : k * a' ≤ B := by
    calc
      k * a' ≤ k * (k * b) := Nat.mul_le_mul_left k ha'up
      _ = k ^ 2 * b := by ring
      _ ≤ B := hB
  have hd' : d < (b : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hk' hd
    linarith only [h, hkd, hb]
  obtain ⟨j, b', hj, hjr, hab', hb'up, hsecond⟩ :=
    step (k - i) b a' (by omega) (by omega) hd' ha'low hstepGrade hstepBudget
  have hjk : j < k := by omega
  obtain ⟨hwj, _⟩ := gradeWeight_bounds_of_nonnegative hj hjk
  let ρ := congruencingGradeWeight k i * congruencingGradeWeight k j
  have hρ : 0 < ρ := mul_pos hwi hwj
  have hρone : ρ ≤ 1 := gradeWeight_mul_le_one_of_nonnegative (by omega)
  have hscale : (b : ℝ) ≤ ρ * (b' : ℝ) := hba'.trans (by
    dsimp [ρ]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hab' hwi.le)
  have hb'low : (k : ℝ) ^ 2 * d < b' := by
    have h := mul_le_mul_of_nonneg_right hρone (show 0 ≤ (b' : ℝ) by positivity)
    linarith only [h, hb, hscale]
  have hb'upper : b' ≤ k ^ 2 * b := by
    calc
      b' ≤ k * a' := hb'up
      _ ≤ k * (k * b) := Nat.mul_le_mul_left k ha'up
      _ = k ^ 2 * b := by ring
  have ha'd : d < (a' : ℝ) := (by
    simpa using mul_le_mul_of_nonneg_right hk' hd : d ≤ (k : ℝ) * d).trans_lt ha'low
  have hfinalGrade : (k - j) * a' ≤ (k - (k - j) + 1) * b' := by
    rw [Nat.sub_sub_self hjk.le]
    exact lowerScale hjk hab'
  refine ⟨k - j, a', b', ρ, by omega, by omega, ha'd, hb'low, hfinalGrade,
    hρ, hρone, hscale, hb'upper, ?_⟩
  let w₁ := congruencingGradeWeight k i
  let w₂ := congruencingGradeWeight k j
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hR₁ : 0 ≤ P ^ (-L * (b : ℝ)) := Real.rpow_nonneg hP₀ _
  have hR₂ : 0 ≤ P ^ (-L * (a' : ℝ)) := Real.rpow_nonneg hP₀ _
  have hCpow : C * C ^ w₁ ≤ C ^ (k + 1) := by
    have h := Real.rpow_le_rpow_of_exponent_le hC hwik
    simpa only [Real.rpow_natCast, pow_succ'] using mul_le_mul_of_nonneg_left h hC₀
  have hPpow : (P ^ (-L * (a' : ℝ))) ^ w₁ ≤ 1 := by
    rw [← Real.rpow_mul hP₀, ← Real.rpow_zero P]
    exact Real.rpow_le_rpow_of_exponent_le hP
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL)
        (Nat.cast_nonneg _)) hwi.le)
  calc
    E r a b ≤ C * E (k - i) b a' ^ w₁ * P ^ (-L * (b : ℝ)) := hfirst
    _ ≤ C * (C * E (k - j) a' b' ^ w₂ * P ^ (-L * (a' : ℝ))) ^ w₁ *
        P ^ (-L * (b : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hE _ _ _) hsecond hwi.le) hC₀) hR₁
    _ = (C * C ^ w₁) * E (k - j) a' b' ^ ρ * (P ^ (-L * (a' : ℝ))) ^ w₁ *
        P ^ (-L * (b : ℝ)) := by
      have h := Real.rpow_nonneg (hE (k - j) a' b') w₂
      rw [Real.mul_rpow (mul_nonneg hC₀ h) hR₂, Real.mul_rpow hC₀ h,
        ← Real.rpow_mul (hE _ _ _)]
      have hw : w₂ * w₁ = ρ := mul_comm _ _
      rw [hw]
      ring
    _ ≤ C ^ (k + 1) * E (k - j) a' b' ^ ρ * P ^ (-L * (b : ℝ)) := by
      have he := Real.rpow_nonneg (hE (k - j) a' b') ρ
      have hb := mul_le_mul hCpow (le_refl (E (k - j) a' b' ^ ρ)) he (pow_nonneg hC₀ _)
      have h := mul_le_mul hb hPpow (Real.rpow_nonneg hR₂ _) (mul_nonneg (pow_nonneg hC₀ _) he)
      simpa only [mul_one] using mul_le_mul_of_nonneg_right h hR₁

/-- Assemble the final contradiction on the subtype of admissible positive states. -/
theorem nested_congruencing_finish (E : ℕ → ℕ → ℕ → ℝ)
    {k B : ℕ} {d C P L A : ℝ} (hd : 0 ≤ d) (hC : 1 ≤ C) (hP : 1 < P) (hL : 0 ≤ L)
    (hE : ∀ r a b, 0 ≤ E r a b)
    (step : ∀ r a b : ℕ, 1 ≤ r → r < k → d < a → (k : ℝ) * d < b →
      r * a ≤ (k - r + 1) * b → k * b ≤ B →
      ∃ j b' : ℕ, 1 ≤ j ∧ j ≤ r ∧ (b : ℝ) ≤ congruencingGradeWeight k j * b' ∧
        b' ≤ k * b ∧
        E r a b ≤ C * E (k - j) b b' ^ congruencingGradeWeight k j * P ^ (-L * (b : ℝ)))
    (n r a b : ℕ) (hr : 1 ≤ r) (hrk : r < k) (ha : d < a)
    (hb : (k : ℝ) ^ 2 * d < b) (hgrade : r * a ≤ (k - r + 1) * b)
    (hB : (k ^ 2) ^ n * b ≤ B)
    (term : ∀ r' a' b' : ℕ, 1 ≤ r' → r' < k → d < a' → (k : ℝ) ^ 2 * d < b' →
      r' * a' ≤ (k - r' + 1) * b' → b' ≤ B → E r' a' b' ≤ P ^ (b : ℝ))
    (hinit : P ^ (-A * (b : ℝ)) ≤ E r a b)
    (hgain : (n : ℝ) * Real.log (C ^ (k + 1)) <
      (L * (n : ℝ) - A - 1) * (b : ℝ) * Real.log P) : False := by
  let State := {s : ℕ × ℕ × ℕ // 1 ≤ s.1 ∧ s.1 < k ∧ d < s.2.1 ∧
    (k : ℝ) ^ 2 * d < s.2.2 ∧ s.1 * s.2.1 ≤ (k - s.1 + 1) * s.2.2 ∧
    0 < E s.1 s.2.1 s.2.2}
  let e (s : State) := E s.val.1 s.val.2.1 s.val.2.2
  let f (s : State) : ℝ := s.val.2.2
  have hp₀ := zero_lt_one.trans hP
  have hx : 0 < E r a b := (Real.rpow_pos_of_pos hp₀ _).trans_le hinit
  let x : State := ⟨(r, a, b), hr, hrk, ha, hb, hgrade, hx⟩
  have hq : 1 ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  have hC' : 1 ≤ C ^ (k + 1) := one_le_pow₀ hC
  have htwo : ∀ x : State, (k : ℝ) ^ 2 * f x ≤ (B : ℝ) →
      ∃ y ρ, 0 < ρ ∧ ρ ≤ 1 ∧ f x ≤ ρ * f y ∧ f y ≤ (k : ℝ) ^ 2 * f x ∧
        e x ≤ C ^ (k + 1) * e y ^ ρ * P ^ (-L * f x) := by
    intro y hy
    obtain ⟨⟨r₀, a₀, b₀⟩, hyr, hyrk, hya, hyb, hyg, hye⟩ := y
    change (k : ℝ) ^ 2 * (b₀ : ℝ) ≤ B at hy
    obtain ⟨r₁, a₁, b₁, ρ, hr₁, hr₁k, ha₁, hb₁, hg₁, hρ, hρone, hl, hu, he⟩ :=
      nested_congruencing_two_steps_nonnegative E hd hC hP.le hL hE step
        r₀ a₀ b₀ hyr hyrk hya hyb hyg (by exact_mod_cast hy)
    have hy' : 0 < E r₁ a₁ b₁ := by
      by_contra! hn
      have hz := le_antisymm hn (hE _ _ _)
      rw [hz, Real.zero_rpow hρ.ne', mul_zero, zero_mul] at he
      exact (not_le_of_gt hye) he
    have hu' : (b₁ : ℝ) ≤ (k : ℝ) ^ 2 * (b₀ : ℝ) := by exact_mod_cast hu
    exact ⟨⟨(r₁, a₁, b₁), hr₁, hr₁k, ha₁, hb₁, hg₁, hy'⟩, ρ, hρ, hρone, hl, hu', he⟩
  have hterm : ∀ y : State, f y ≤ B → e y ≤ P ^ f x := by
    intro y hy
    obtain ⟨⟨r₀, a₀, b₀⟩, hyr, hyrk, hya, hyb, hyg, _⟩ := y
    change (b₀ : ℝ) ≤ B at hy
    exact term r₀ a₀ b₀ hyr hyrk hya hyb hyg (by exact_mod_cast hy)
  have hB' : ((k : ℝ) ^ 2) ^ n * (b : ℝ) ≤ B := by exact_mod_cast hB
  exact nested_congruencing_contradiction e f hq hC' hP hL
    (fun y => y.property.2.2.2.2.2) htwo n x
    ((mul_nonneg (sq_nonneg _) hd).trans_lt hb) hB' hterm hinit hgain

end GoldbachVMVT

open scoped BigOperators ComplexConjugate

namespace GoldbachVMVT

/-- Parseval splits the second moment over any coarsening of the phase fibers. -/
theorem weighted_second_moment_split {k Q : ℕ} [NeZero Q]
    {α β : Type*} [Fintype α] [Fintype β]
    (v : α → Fin k → ZMod Q) (w : α → ℂ) (π : α → β) [DecidableEq β]
    (hπ : ∀ x y, v x = v y → π x = π y) :
    (∑ a, ‖weightedSpectrum v w a‖ ^ 2) =
      ∑ c : β, ∑ a, ‖weightedSpectrum v (restrictWeight π w c) a‖ ^ 2 := by
  classical
  let e := (Equiv.funUnique (Fin 1) α).prodCongr (Equiv.funUnique (Fin 1) α)
  have hparseval (u : α → ℂ) :
      (∑ a, ((‖weightedSpectrum v u a‖ ^ 2 : ℝ) : ℂ)) =
        (Q : ℂ) ^ k *
          ∑ xy : α × α, if v xy.1 = v xy.2 then u xy.1 * conj (u xy.2) else 0 := by
    have h := weighted_moment_eq v u 1
    norm_num only [mul_one, Fin.sum_univ_one, Fin.prod_univ_one] at h
    rw [h]
    congr 1
    apply Fintype.sum_equiv e
    intro xy
    rfl
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum]
  simp_rw [hparseval, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xy _ => ?_
  by_cases hv : v xy.1 = v xy.2
  · have hc := hπ _ _ hv
    simp only [hv, ite_true, restrictWeight, ← hc]
    rw [Finset.sum_eq_single (π xy.1)]
    · simp
    · intro c _ hne
      simp [Ne.symm hne]
    · simp
  · simp [hv]

/-- Squared-mass normalization divides an order s moment by the s-th mass power. -/
theorem normalized_even_moment {k Q : ℕ} [NeZero Q]
    {α : Type*} [Fintype α] (v : α → Fin k → ZMod Q) (w : α → ℂ) (s : ℕ) :
    finiteMoment (fun a => ‖weightedSpectrum v (normalizedWeight w) a‖) s =
      finiteMoment (fun a => ‖weightedSpectrum v w a‖) s / weightEnergy w ^ s := by
  have hs (a : Fin k → ZMod Q) :
      weightedSpectrum v (normalizedWeight w) a =
        weightedSpectrum v w a / Real.sqrt (weightEnergy w) := by
    simp only [weightedSpectrum, normalizedWeight, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  unfold finiteMoment
  simp_rw [hs, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, pow_mul (Real.sqrt (weightEnergy w)) 2 s,
    Real.sq_sqrt (weightEnergy_nonneg _), ← Finset.sum_div]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem restrictedMoment_one_eq_of_fibers {k Q : ℕ} [NeZero Q]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (v : α → Fin k → ZMod Q) (w : α → ℂ) (π : α → β)
    (hπ : ∀ x y, v x = v y → π x = π y) :
    finiteMoment (fun a => ‖weightedSpectrum v (normalizedWeight w) a‖) 1 =
      restrictedMoment v π w 1 := by
  rw [normalized_even_moment, pow_one]
  unfold restrictedMoment
  have hclass (d : β) :
      classMass π w d * finiteMoment (fun a => ‖classSpectrum v π w d a‖) 1 =
        finiteMoment (fun a => ‖weightedSpectrum v (restrictWeight π w d) a‖) 1 /
          weightEnergy w := by
    unfold classSpectrum
    rw [normalized_even_moment, pow_one, classMass]
    by_cases hd : weightEnergy (restrictWeight π w d) = 0
    · have he (x : α) : restrictWeight π w d x = 0 := by
        apply norm_eq_zero.mp
        have h := (Finset.single_le_sum (f := fun y => ‖restrictWeight π w d y‖ ^ 2)
          (fun y _ => sq_nonneg ‖restrictWeight π w d y‖) (Finset.mem_univ x)).trans_eq hd
        nlinarith [norm_nonneg (restrictWeight π w d x)]
      simp [hd, finiteMoment, weightedSpectrum, he]
    · rw [div_mul_div_comm, mul_comm (weightEnergy (restrictWeight π w d)),
        mul_div_mul_right _ _ hd]
  simp_rw [hclass, ← Finset.sum_div]
  congr 1
  unfold finiteMoment
  simp only [mul_one, ← Finset.sum_div]
  rw [weighted_second_moment_split v w π hπ]

/-- The degree-one spaced system is concentrated at the full residue depth. -/
theorem spacedLinear_restrictedMoment (p B c : ℕ) [NeZero p] {α : Type*} [Fintype α]
    (x : α → ℤ) (w : α → ℂ) (g : Polynomial ℤ) (hc : 0 < c) :
    let v : α → Fin 1 → ZMod (p ^ B) :=
      fun i _ => (x i + (p : ℤ) ^ c * g.eval (x i) : ℤ)
    finiteMoment (fun a => ‖weightedSpectrum v (normalizedWeight w) a‖) 1 =
      restrictedMoment v (primePowerResidue p B ∘ x) w 1 := by
  dsimp only
  apply restrictedMoment_one_eq_of_fibers
  intro i j hij
  have h := congrFun hij (0 : Fin 1)
  have hmod := (ZMod.intCast_eq_intCast_iff _ _ _).mp h
  rw [Nat.cast_pow] at hmod
  let G := Polynomial.C ((p : ℤ) ^ (c - 1)) * g
  have hG (t : ℤ) : (p : ℤ) * G.eval t = (p : ℤ) ^ c * g.eval t := by
    simp only [G, Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hc]
  have hxy := (spacedLinear_modEq_iff (p : ℤ) (x i) (x j) B G).1 (by
    simpa only [hG] using hmod)
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by simpa only [Nat.cast_pow] using hxy)

/-- A singleton fiber contributes at most one to any normalized even moment. -/
theorem restrictedMoment_le_one_of_injective {k Q : ℕ} [NeZero Q]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (v : α → Fin k → ZMod Q) (q : α → β) (hq : Function.Injective q)
    (w : α → ℂ) (hw : weightEnergy w ≠ 0) (s : ℕ) :
    restrictedMoment v q w s ≤ 1 := by
  classical
  have hbound (d : β) (a : Fin k → ZMod Q) : ‖classSpectrum v q w d a‖ ≤ 1 := by
    by_cases hd : ∃ x, q x = d
    · obtain ⟨x, hx⟩ := hd
      have hs (y : α) : restrictWeight q w d y = if y = x then w x else 0 := by
        by_cases hy : y = x
        · simp [hy, restrictWeight, hx]
        · have hne : q y ≠ d := fun h => hy (hq (h.trans hx.symm))
          simp [hy, hne, restrictWeight]
      have he : weightEnergy (restrictWeight q w d) = ‖w x‖ ^ 2 := by
        simp only [weightEnergy, hs, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hs' : classSpectrum v q w d a =
          (w x / (‖w x‖ : ℂ)) * character a (v x) := by
        simp only [classSpectrum, weightedSpectrum, normalizedWeight, he,
          Real.sqrt_sq (norm_nonneg _), hs, ite_div, zero_div, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hs', norm_mul, norm_character, mul_one, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self_le_one _
    · have he (x : α) : restrictWeight q w d x = 0 := by
        have hx : q x ≠ d := fun h => hd ⟨x, h⟩
        simp [restrictWeight, hx]
      simp [classSpectrum, weightedSpectrum, normalizedWeight, he]
  have hm (d : β) : finiteMoment (fun a => ‖classSpectrum v q w d a‖) s ≤ 1 := by
    unfold finiteMoment
    have hc : (0 : ℝ) < Fintype.card (Fin k → ZMod Q) := by
      exact_mod_cast (Fintype.card_pos (α := Fin k → ZMod Q))
    apply (div_le_iff₀ hc).2
    rw [one_mul]
    calc
      _ ≤ ∑ _ : Fin k → ZMod Q, (1 : ℝ) := Finset.sum_le_sum fun a _ =>
        (pow_le_pow_left₀ (norm_nonneg _) (hbound d a) _).trans_eq (one_pow _)
      _ = _ := by simp
  rw [← sum_classMass q w hw]
  unfold restrictedMoment
  exact Finset.sum_le_sum fun d _ => by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hm d) (classMass_nonneg q w d)

/-- On the usual power curve the normalized moment is divided by the interval length to order s. -/
theorem normalized_curve_moment (k s X Q : ℕ) [NeZero Q] :
    finiteMoment (fun a => ‖weightedSpectrum (curve k X Q)
      (normalizedWeight (fun _ => 1)) a‖) s =
      moment k s X Q / (X : ℝ) ^ s := by
  rw [normalized_even_moment]
  simp [finiteMoment, moment, spectrum, weightEnergy, ZMod.card]

end GoldbachVMVT

namespace GoldbachVMVT

end GoldbachVMVT
