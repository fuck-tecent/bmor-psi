import Conjectures.Goldbach.Ogp12DiagonalWeighted.Core
import Conjectures.QuadraticPrimes.FiDiagonalFormLocalAndClasses

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Matrix
noncomputable section

abbrev JMat : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

def quadForm (M : Matrix (Fin 2) (Fin 2) ℤ) (z : Fin 2 → ℤ) : ℤ :=
  dotProduct z (M.mulVec z)

def adj2 (U : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![U 1 1, -U 0 1; -U 1 0, U 0 0]

lemma adj2_mul_self {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : U.det = 1) :
    adj2 U * U = 1 := by
  rw [Matrix.det_fin_two] at hU
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj2, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hU
  · ring
  · ring
  · linear_combination hU

lemma self_mul_adj2 {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : U.det = 1) :
    U * adj2 U = 1 := by
  rw [Matrix.det_fin_two] at hU
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj2, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hU
  · ring
  · ring
  · linear_combination hU

lemma adj2_det {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : U.det = 1) :
    (adj2 U).det = 1 := by
  rw [Matrix.det_fin_two] at hU ⊢
  simp [adj2]
  linear_combination hU

lemma transpose_mul_J_mul {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : U.det = 1) :
    U.transpose * JMat * U = JMat := by
  rw [Matrix.det_fin_two] at hU
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JMat, Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · linear_combination -hU
  · linear_combination hU
  · ring

lemma dot_mulVec_transpose (M : Matrix (Fin 2) (Fin 2) ℤ) (x y : Fin 2 → ℤ) :
    dotProduct x (M.transpose.mulVec y) = dotProduct (M.mulVec x) y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma quadForm_congr (M U : Matrix (Fin 2) (Fin 2) ℤ) (z : Fin 2 → ℤ) :
    quadForm (U.transpose * M * U) z = quadForm M (U.mulVec z) := by
  unfold quadForm
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_transpose, Matrix.mulVec_mulVec]

lemma quadForm_expand (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.transpose = M) (z : Fin 2 → ℤ) :
    quadForm M z = M 0 0 * z 0 ^ 2 + 2 * M 0 1 * z 0 * z 1 + M 1 1 * z 1 ^ 2 := by
  have h10 : M 1 0 = M 0 1 := congrArg (fun N => N 0 1) hM
  simp [quadForm, dotProduct, mulVec, Fin.sum_univ_two, h10]
  ring

structure IsFormQuadruple (a b : ℤ) (A B H C : Matrix (Fin 2) (Fin 2) ℤ) : Prop where
  symA : A.transpose = A
  symB : B.transpose = B
  detA : A.det = a * b
  detH : H.det = a
  comp : H.transpose * A * H = a • B
  intertwine : a • C = A * H

theorem quadruple_identities {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : Int.gcd a b = 1)
    {A B H C : Matrix (Fin 2) (Fin 2) ℤ} (hQ : IsFormQuadruple a b A B H C) :
    H.transpose * C = B ∧ C.det = b ∧ B.det = a * b ∧
    ∀ (z w : Fin 2 → ℤ) (k q : ℤ),
      let T := JMat * C
      let u := z + (k * q) • (T.mulVec w)
      quadForm A (T.mulVec w) = b * quadForm B w ∧
      quadForm A z * quadForm B w =
        a * (dotProduct z (C.mulVec w)) ^ 2 + b * (dotProduct z ((JMat * H).mulVec w)) ^ 2 ∧
      dotProduct u (C.mulVec w) = dotProduct z (C.mulVec w) ∧
      Int.ModEq q (quadForm A u) (quadForm A z) ∧
      dotProduct (T.mulVec w) ((JMat * H).mulVec w) = quadForm B w ∧
      dotProduct u ((JMat * H).mulVec w) = dotProduct z ((JMat * H).mulVec w) + k * q * quadForm B w := by
  obtain ⟨hHC, hdetC, hmain⟩ :=
    Conjectures.QuadraticPrimes.FiDiagonalFormLocalAndClasses.2.2.2.2.1 a b A B H C
      ha hb hab hQ.symA hQ.symB hQ.detA hQ.detH hQ.comp hQ.intertwine
  have hdetB : B.det = a * b := by
    have h := congrArg Matrix.det hHC
    rw [Matrix.det_mul, Matrix.det_transpose, hQ.detH, hdetC] at h
    exact h.symm
  refine ⟨hHC, hdetC, hdetB, fun z w k q => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hmain z w k q
  have hJ : JMat.transpose * JMat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have h5 : dotProduct ((JMat * C).mulVec w) ((JMat * H).mulVec w) = quadForm B w := by
    have hmul : (JMat * C).transpose * (JMat * H) = B.transpose := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc JMat.transpose JMat H,
        hJ, Matrix.one_mul, ← hHC, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      dotProduct ((JMat * C).mulVec w) ((JMat * H).mulVec w)
        = dotProduct w (((JMat * C).transpose * (JMat * H)).mulVec w) := by
          rw [← dot_mulVec_transpose, Matrix.mulVec_mulVec]
      _ = dotProduct w (B.transpose.mulVec w) := by rw [hmul]
      _ = quadForm B w := by rw [hQ.symB]; rfl
  have h6 : dotProduct (z + (k * q) • ((JMat * C).mulVec w)) ((JMat * H).mulVec w) =
      dotProduct z ((JMat * H).mulVec w) + k * q * quadForm B w := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, h5]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem quadruple_equiv {a b : ℤ} {A B H C U V : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : IsFormQuadruple a b A B H C) (hU : U.det = 1) (hV : V.det = 1) :
    IsFormQuadruple a b (U.transpose * A * U) (V.transpose * B * V)
      (adj2 U * H * V) (U.transpose * C * V) where
  symA := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQ.symA, Matrix.mul_assoc]
  symB := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQ.symB, Matrix.mul_assoc]
  detA := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hU, hQ.detA]; ring
  detH := by
    rw [Matrix.det_mul, Matrix.det_mul, adj2_det hU, hQ.detH, hV]; ring
  comp := by
    have h1 : (adj2 U * H * V).transpose * (U.transpose * A * U) * (adj2 U * H * V) =
        V.transpose * (H.transpose * ((U * adj2 U).transpose * A * (U * adj2 U)) * H) * V := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, self_mul_adj2 hU, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      hQ.comp, Matrix.mul_smul, Matrix.smul_mul]
  intertwine := by
    calc
      a • (U.transpose * C * V) = U.transpose * (a • C) * V := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = U.transpose * (A * H) * V := by rw [hQ.intertwine]
      _ = U.transpose * A * (U * adj2 U) * H * V := by
        rw [self_mul_adj2 hU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = (U.transpose * A * U) * (adj2 U * H * V) := by
        simp only [Matrix.mul_assoc]

theorem raw_factorization {a b m d u v r s : ℤ}
    (hbez : u * s - v * r = 1) (hrep : a * u ^ 2 + b * v ^ 2 = m * d) :
    let t := a * u * r + b * v * s
    let l := a * r ^ 2 + b * s ^ 2
    let A₀ : Matrix (Fin 2) (Fin 2) ℤ := !![m, t; t, d * l]
    let B₀ : Matrix (Fin 2) (Fin 2) ℤ := !![d, -t; -t, m * l]
    let H₀ : Matrix (Fin 2) (Fin 2) ℤ := !![d * s, -t * s - a * r; -v, m * s]
    let C₀ : Matrix (Fin 2) (Fin 2) ℤ := !![u, -m * r; d * r, b * s - t * r]
    IsFormQuadruple a b A₀ B₀ H₀ C₀ ∧
    quadForm A₀ ![1, 0] = m ∧
    quadForm B₀ ![1, 0] = d ∧
    dotProduct ![1, 0] (C₀.mulVec ![1, 0]) = u ∧
    dotProduct ![1, 0] ((JMat * H₀).mulVec ![1, 0]) = v := by
  intro t l A₀ B₀ H₀ C₀
  have hdet : m * (d * l) - t ^ 2 = a * b := by
    dsimp [t, l]
    linear_combination -l * hrep + a * b * (u * s - v * r + 1) * hbez
  have hinter : a • C₀ = A₀ * H₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A₀, H₀, C₀, Matrix.mul_apply, Fin.sum_univ_two, t, l]
    · linear_combination s * hrep - a * u * hbez
    · ring
    · linear_combination -a * d * r * hbez
    · linear_combination -s * hdet
  have hHC : H₀.transpose * C₀ = B₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H₀, C₀, B₀, Matrix.mul_apply, Fin.sum_univ_two, t, l]
    · linear_combination d * hbez
    · linear_combination r * s * hrep - a * u * r * hbez
    · linear_combination -r * s * hrep - b * v * s * hbez
    · ring
  have hcomp : H₀.transpose * A₀ * H₀ = a • B₀ := by
    rw [Matrix.mul_assoc, ← hinter, Matrix.mul_smul, hHC]
  have hQ : IsFormQuadruple a b A₀ B₀ H₀ C₀ := {
    symA := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    symB := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    detA := by rw [Matrix.det_fin_two]; dsimp [A₀]; linear_combination hdet
    detH := by
      rw [Matrix.det_fin_two]
      dsimp [H₀, t]
      linear_combination -s ^ 2 * hrep + a * (u * s + 1) * hbez
    comp := hcomp
    intertwine := hinter
  }
  refine ⟨hQ, ?_, ?_, ?_, ?_⟩
  · simp [quadForm, A₀, dotProduct, mulVec, Fin.sum_univ_two]
  · simp [quadForm, B₀, dotProduct, mulVec, Fin.sum_univ_two]
  · simp [C₀, dotProduct, mulVec, Fin.sum_univ_two]
  · simp [JMat, H₀, dotProduct, mulVec, Fin.sum_univ_two]

structure IsReduced (a b : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop where
  sym : M.transpose = M
  det : M.det = a * b
  pos : 0 < M 0 0
  le_diag : M 0 0 ≤ M 1 1
  mid_le : 2 * |M 0 1| ≤ M 0 0

lemma isReduced_posDef {a b : ℤ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hR : IsReduced a b M)
    (z : Fin 2 → ℤ) :
    M 0 0 * (z 0 ^ 2 + z 1 ^ 2) ≤ 2 * quadForm M z := by
  rw [quadForm_expand M hR.sym]
  have h1 : -M 0 0 * (z 0 ^ 2 + z 1 ^ 2) ≤ 4 * M 0 1 * z 0 * z 1 := by
    have hsq1 : 0 ≤ (z 0 + z 1) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (z 0 - z 1) ^ 2 := sq_nonneg _
    have h2 : 2 * |z 0 * z 1| ≤ z 0 ^ 2 + z 1 ^ 2 := by
      rcases le_total 0 (z 0 * z 1) with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_nonpos h]; nlinarith
    have h3 : |4 * M 0 1 * z 0 * z 1| ≤ M 0 0 * (z 0 ^ 2 + z 1 ^ 2) := by
      calc
        |4 * M 0 1 * z 0 * z 1| = (2 * |M 0 1|) * (2 * |z 0 * z 1|) := by
          rw [show 4 * M 0 1 * z 0 * z 1 = (2 * M 0 1) * (2 * (z 0 * z 1)) by ring,
            abs_mul, abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
        _ ≤ M 0 0 * (z 0 ^ 2 + z 1 ^ 2) :=
          mul_le_mul hR.mid_le h2 (by positivity) hR.pos.le
    linarith [(abs_le.mp h3).1]
  nlinarith [hR.le_diag, sq_nonneg (z 1)]

lemma isReduced_nonneg {a b : ℤ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hR : IsReduced a b M)
    (z : Fin 2 → ℤ) : 0 ≤ quadForm M z := by
  have h := isReduced_posDef hR z
  have hpos : 0 ≤ M 0 0 * (z 0 ^ 2 + z 1 ^ 2) := mul_nonneg hR.pos.le (by positivity)
  linarith

lemma isReduced_sq_le {a b : ℤ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hR : IsReduced a b M)
    (z : Fin 2 → ℤ) : z 0 ^ 2 + z 1 ^ 2 ≤ 2 * quadForm M z := by
  have h := isReduced_posDef hR z
  have h1 : 1 ≤ M 0 0 := hR.pos
  nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]

lemma isReduced_bounds {a b : ℤ} (ha : 0 < a) (hb : 0 < b) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hR : IsReduced a b M) :
    M 0 0 ≤ 2 * (a * b) ∧ |M 0 1| ≤ a * b ∧ M 1 1 ≤ a * b + (a * b) ^ 2 := by
  have hdet : M 0 0 * M 1 1 - M 0 1 ^ 2 = a * b := by
    have h10 : M 1 0 = M 0 1 := congrArg (fun N => N 0 1) hR.sym
    have hd := hR.det
    rw [Matrix.det_fin_two, h10] at hd
    linear_combination hd
  have hq : 4 * M 0 1 ^ 2 ≤ M 0 0 ^ 2 := by
    have := mul_le_mul hR.mid_le hR.mid_le (by positivity) hR.pos.le
    rw [mul_mul_mul_comm, ← sq, ← sq, sq_abs] at this
    linarith
  have h3 : 3 * M 0 0 ^ 2 ≤ 4 * (a * b) := by
    nlinarith [hR.le_diag, hR.pos]
  have hp : M 0 0 ≤ 2 * (a * b) := by
    have hab : 1 ≤ a * b := mul_pos ha hb
    nlinarith [hR.pos]
  have hmid : |M 0 1| ≤ a * b := by linarith [hR.mid_le]
  have hr : M 1 1 ≤ a * b + (a * b) ^ 2 := by
    have h1 : 1 ≤ M 0 0 := hR.pos
    have hq2 : M 0 1 ^ 2 ≤ (a * b) ^ 2 := by
      rw [← sq_abs, pow_two, pow_two]
      exact mul_self_le_mul_self (abs_nonneg _) hmid
    have h2 : 0 ≤ M 1 1 := by linarith [hR.pos, hR.le_diag]
    nlinarith
  exact ⟨hp, hmid, hr⟩

theorem exists_reduced_equiv {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.transpose = M) (hdet : M.det = a * b)
    (hpos : 0 < M 0 0) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧ IsReduced a b (U.transpose * M * U) := by
  suffices ∀ n : ℕ, ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      M.transpose = M → M.det = a * b → 0 < M 0 0 → M 0 0 = n →
      ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧ IsReduced a b (U.transpose * M * U) by
    exact this (M 0 0).toNat M hM hdet hpos (Int.toNat_of_nonneg hpos.le).symm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hM hdet hpos hn
    have h10 : M 1 0 = M 0 1 := congrArg (fun N => N 0 1) hM
    let p := M 0 0
    let q := M 0 1
    let k : ℤ := -((2 * q + p).ediv (2 * p))
    let T : Matrix (Fin 2) (Fin 2) ℤ := !![1, k; 0, 1]
    have hTdet : T.det = 1 := by rw [Matrix.det_fin_two]; simp [T]
    let M' := T.transpose * M * T
    have hM'sym : M'.transpose = M' := by
      simp only [M', Matrix.transpose_mul, Matrix.transpose_transpose, hM, Matrix.mul_assoc]
    have hM'det : M'.det = a * b := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hTdet, hdet]; ring
    have hM'00 : M' 0 0 = M 0 0 := by
      simp [M', T, Matrix.mul_apply, Fin.sum_univ_two]
    have hM'01 : M' 0 1 = q + k * p := by
      simp [M', T, p, q, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hmid' : 2 * |M' 0 1| ≤ M' 0 0 := by
      rw [hM'00, hM'01]
      have h2p : 0 < 2 * p := by omega
      have hrem0 : 0 ≤ (2 * q + p).emod (2 * p) := Int.emod_nonneg _ h2p.ne'
      have hrem1 : (2 * q + p).emod (2 * p) < 2 * p := Int.emod_lt_of_pos _ h2p
      have heq : 2 * (q + k * p) + p = (2 * q + p).emod (2 * p) := by
        have hdiv : (2 * q + p).emod (2 * p) = (2 * q + p) - (2 * p) * ((2 * q + p).ediv (2 * p)) :=
          Int.emod_def _ _
        dsimp [k]; linarith
      have habs : |2 * (q + k * p)| ≤ p := abs_le.mpr ⟨by linarith, by linarith⟩
      rwa [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at habs
    by_cases hle : M' 0 0 ≤ M' 1 1
    · exact ⟨T, hTdet, ⟨hM'sym, hM'det, by change 0 < M' 0 0; rw [hM'00]; exact hpos, hle, hmid'⟩⟩
    · let M'' := JMat.transpose * M' * JMat
      have hJdet : JMat.det = 1 := by rw [Matrix.det_fin_two]; decide
      have hM''sym : M''.transpose = M'' := by
        simp only [M'', Matrix.transpose_mul, Matrix.transpose_transpose, hM'sym, Matrix.mul_assoc]
      have hM''det : M''.det = a * b := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hJdet, hM'det]; ring
      have hM''00 : M'' 0 0 = M' 1 1 := by
        simp [M'', JMat, Matrix.mul_apply, Fin.sum_univ_two]
      have hM'10 : M' 1 0 = M' 0 1 := congrArg (fun N => N 0 1) hM'sym
      have hM'det' : M' 0 0 * M' 1 1 - M' 0 1 ^ 2 = a * b := by
        rw [Matrix.det_fin_two, hM'10] at hM'det; linear_combination hM'det
      have hM'11pos : 0 < M' 1 1 := by
        have hab : 0 < a * b := mul_pos ha hb
        nlinarith [sq_nonneg (M' 0 1), hM'00 ▸ hpos]
      have hlt : (M'' 0 0).toNat < n := by omega
      obtain ⟨V, hVdet, hVred⟩ := ih (M'' 0 0).toNat hlt M'' hM''sym hM''det
        (hM''00 ▸ hM'11pos) (Int.toNat_of_nonneg (hM''00 ▸ hM'11pos).le).symm
      refine ⟨T * JMat * V, ?_, ?_⟩
      · rw [Matrix.det_mul, Matrix.det_mul, hTdet, hJdet, hVdet]; ring
      · have heq : (T * JMat * V).transpose * M * (T * JMat * V) = V.transpose * M'' * V := by
          simp only [M'', M', Matrix.transpose_mul, Matrix.mul_assoc]
        rwa [heq]

theorem exists_reduced_factorization {a b m d u v : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < m) (hd : 0 < d) (hprim : Int.gcd u v = 1) (hrep : a * u ^ 2 + b * v ^ 2 = m * d) :
    ∃ (A B H C : Matrix (Fin 2) (Fin 2) ℤ) (z w : Fin 2 → ℤ),
      IsReduced a b A ∧ IsReduced a b B ∧ IsFormQuadruple a b A B H C ∧
      quadForm A z = m ∧ quadForm B w = d ∧
      dotProduct z (C.mulVec w) = u ∧ dotProduct z ((JMat * H).mulVec w) = v := by
  have hbez0 : (Int.gcd u v : ℤ) = u * Int.gcdA u v + v * Int.gcdB u v := Int.gcd_eq_gcd_ab u v
  rw [hprim, Nat.cast_one] at hbez0
  let r : ℤ := -Int.gcdB u v
  let s : ℤ := Int.gcdA u v
  have hbez : u * s - v * r = 1 := by dsimp [r, s]; linarith
  obtain ⟨hQ₀, hQm, hQd, hCu, hHv⟩ := raw_factorization (a := a) (b := b) (m := m) (d := d) hbez hrep
  set t := a * u * r + b * v * s
  set l := a * r ^ 2 + b * s ^ 2
  set A₀ : Matrix (Fin 2) (Fin 2) ℤ := !![m, t; t, d * l]
  set B₀ : Matrix (Fin 2) (Fin 2) ℤ := !![d, -t; -t, m * l]
  set H₀ : Matrix (Fin 2) (Fin 2) ℤ := !![d * s, -t * s - a * r; -v, m * s]
  set C₀ : Matrix (Fin 2) (Fin 2) ℤ := !![u, -m * r; d * r, b * s - t * r]
  have hdetB₀ : B₀.det = a * b := by
    have h := hQ₀.detA
    rw [Matrix.det_fin_two] at h ⊢
    dsimp [A₀, B₀] at h ⊢
    linear_combination h
  obtain ⟨U, hU, hRA⟩ := exists_reduced_equiv ha hb A₀ hQ₀.symA hQ₀.detA (by simpa [A₀] using hm)
  obtain ⟨V, hV, hRB⟩ := exists_reduced_equiv ha hb B₀ hQ₀.symB hdetB₀ (by simpa [B₀] using hd)
  let A := U.transpose * A₀ * U
  let B := V.transpose * B₀ * V
  let H := adj2 U * H₀ * V
  let C := U.transpose * C₀ * V
  let z := (adj2 U).mulVec ![1, 0]
  let w := (adj2 V).mulVec ![1, 0]
  have hUz : U.mulVec z = ![1, 0] := by
    dsimp [z]; rw [Matrix.mulVec_mulVec, self_mul_adj2 hU, Matrix.one_mulVec]
  have hVw : V.mulVec w = ![1, 0] := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, self_mul_adj2 hV, Matrix.one_mulVec]
  refine ⟨A, B, H, C, z, w, hRA, hRB, quadruple_equiv hQ₀ hU hV, ?_, ?_, ?_, ?_⟩
  · rw [quadForm_congr, hUz, hQm]
  · rw [quadForm_congr, hVw, hQd]
  · calc
      dotProduct z (C.mulVec w)
        = dotProduct (U.mulVec z) (C₀.mulVec (V.mulVec w)) := by
          dsimp [C]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_transpose,
            ← Matrix.mulVec_mulVec]
      _ = u := by rw [hUz, hVw, hCu]
  · calc
      dotProduct z ((JMat * H).mulVec w)
        = dotProduct ((adj2 U).mulVec ![1, 0]) ((JMat * adj2 U * H₀).mulVec (V.mulVec w)) := by
          dsimp [z, H]
          rw [← Matrix.mul_assoc JMat (adj2 U * H₀) V, ← Matrix.mul_assoc JMat (adj2 U) H₀,
            ← Matrix.mulVec_mulVec]
      _ = dotProduct ![1, 0] (((adj2 U).transpose * JMat * adj2 U * H₀).mulVec ![1, 0]) := by
          rw [hVw, ← dot_mulVec_transpose, Matrix.mulVec_mulVec]
          simp only [Matrix.mul_assoc]
      _ = dotProduct ![1, 0] ((JMat * H₀).mulVec ![1, 0]) := by
          rw [transpose_mul_J_mul (adj2_det hU)]
      _ = v := hHv

def vec2 (p : ℤ × ℤ) : Fin 2 → ℤ := ![p.1, p.2]

def formBall (M : Matrix (Fin 2) (Fin 2) ℤ) (N : ℕ) : Finset (Fin 2 → ℤ) :=
  ((Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) ×ˢ Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))).image vec2).filter
    fun z => quadForm M z ≤ N

lemma mem_formBall {a b : ℤ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hR : IsReduced a b M)
    {N : ℕ} {z : Fin 2 → ℤ} :
    z ∈ formBall M N ↔ quadForm M z ≤ N := by
  rw [formBall, mem_filter, and_iff_right_iff_imp]
  intro hle
  rw [mem_image]
  refine ⟨(z 0, z 1), mem_product.mpr ⟨mem_Icc.mpr ?_, mem_Icc.mpr ?_⟩, ?_⟩
  · have hsq : z 0 ^ 2 ≤ 2 * (N : ℤ) := by
      have := isReduced_sq_le hR z
      linarith [sq_nonneg (z 1)]
    have hN : 0 ≤ (N : ℤ) := Int.natCast_nonneg N
    constructor <;> nlinarith
  · have hsq : z 1 ^ 2 ≤ 2 * (N : ℤ) := by
      have := isReduced_sq_le hR z
      linarith [sq_nonneg (z 0)]
    have hN : 0 ≤ (N : ℤ) := Int.natCast_nonneg N
    constructor <;> nlinarith
  · ext i; fin_cases i <;> rfl

def mat2 (x : (ℤ × ℤ) × (ℤ × ℤ)) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![x.1.1, x.1.2; x.2.1, x.2.2]

def matBox (B : ℤ) : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  ((Icc (-B) B ×ˢ Icc (-B) B) ×ˢ (Icc (-B) B ×ˢ Icc (-B) B)).image mat2

lemma mem_matBox {B : ℤ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h00 : -B ≤ M 0 0 ∧ M 0 0 ≤ B) (h01 : -B ≤ M 0 1 ∧ M 0 1 ≤ B)
    (h10 : -B ≤ M 1 0 ∧ M 1 0 ≤ B) (h11 : -B ≤ M 1 1 ∧ M 1 1 ≤ B) :
    M ∈ matBox B := by
  rw [matBox, mem_image]
  refine ⟨((M 0 0, M 0 1), (M 1 0, M 1 1)), ?_, ?_⟩
  · simp only [mem_product, mem_Icc]
    exact ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl

def reducedForms (a b : ℕ) : Finset (Matrix (Fin 2) (Fin 2) ℤ) := by
  classical
  let D : ℤ := (a : ℤ) * b
  exact (matBox (D + D ^ 2)).filter fun M => IsReduced a b M

lemma mem_reducedForms {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {M : Matrix (Fin 2) (Fin 2) ℤ} :
    M ∈ reducedForms a b ↔ IsReduced a b M := by
  classical
  rw [reducedForms, mem_filter, and_iff_right_iff_imp]
  intro hR
  obtain ⟨hp, hmid, hr⟩ := isReduced_bounds (by exact_mod_cast ha) (by exact_mod_cast hb) hR
  have hD0 : (0 : ℤ) < (a : ℤ) * b := mul_pos (by exact_mod_cast ha) (by exact_mod_cast hb)
  have hD : (1 : ℤ) ≤ (a : ℤ) * b := by omega
  have h10 : M 1 0 = M 0 1 := congrArg (fun N => N 0 1) hR.sym
  have hmid' := abs_le.mp hmid
  refine mem_matBox ⟨by nlinarith [hR.pos], by nlinarith⟩
    ⟨by nlinarith, by nlinarith⟩
    ⟨by rw [h10]; nlinarith, by rw [h10]; nlinarith⟩
    ⟨by nlinarith [hR.pos, hR.le_diag], hr⟩

def reducedQuadruples (a b : ℕ) :
    Finset (Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ ×
      Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ) := by
  classical
  let D : ℤ := (a : ℤ) * b
  let B : ℤ := 2 * (a : ℤ) * (D + D ^ 2)
  let Cbox : ℤ := 2 * (D + D ^ 2) * B
  exact (reducedForms a b ×ˢ reducedForms a b ×ˢ matBox B ×ˢ matBox Cbox).filter fun q =>
    IsFormQuadruple a b q.1 q.2.1 q.2.2.1 q.2.2.2

lemma mem_reducedQuadruples {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {A B H C : Matrix (Fin 2) (Fin 2) ℤ} :
    (A, B, H, C) ∈ reducedQuadruples a b ↔
      IsReduced a b A ∧ IsReduced a b B ∧ IsFormQuadruple a b A B H C := by
  classical
  rw [reducedQuadruples, mem_filter, mem_product, mem_product, mem_product,
    mem_reducedForms ha hb, mem_reducedForms ha hb]
  constructor
  · rintro ⟨⟨hA, hB, _, _⟩, hQ⟩
    exact ⟨hA, hB, hQ⟩
  · rintro ⟨hA, hB, hQ⟩
    refine ⟨⟨hA, hB, ?_, ?_⟩, hQ⟩
    · set D : ℤ := (a : ℤ) * b
      set K : ℤ := 2 * (a : ℤ) * (D + D ^ 2)
      obtain ⟨_, _, hBr⟩ := isReduced_bounds (by exact_mod_cast ha) (by exact_mod_cast hb) hB
      have hBp : B 0 0 ≤ D + D ^ 2 := le_trans hB.le_diag hBr
      have hcol (j : Fin 2) : quadForm A (fun i => H i j) = (a : ℤ) * B j j := by
        have hcomp := congrFun (congrFun hQ.comp j) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
          Fin.sum_univ_two] at hcomp
        simp only [quadForm, dotProduct, mulVec, Fin.sum_univ_two]
        linarith
      have hsq (i j : Fin 2) : (H i j) ^ 2 ≤ K := by
        have h1 := isReduced_sq_le hA (fun k => H k j)
        rw [hcol j] at h1
        have hBjj : B j j ≤ D + D ^ 2 := by fin_cases j <;> [exact hBp; exact hBr]
        have h2 : (H i j) ^ 2 ≤ (H 0 j) ^ 2 + (H 1 j) ^ 2 := by
          fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (H 0 j), sq_nonneg (H 1 j)]
        have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
        nlinarith
      have hK0 : 0 ≤ K := by
        have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
        have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
        positivity
      have hbd (i j : Fin 2) : -K ≤ H i j ∧ H i j ≤ K := by
        have h := hsq i j
        constructor <;> nlinarith
      exact mem_matBox (hbd 0 0) (hbd 0 1) (hbd 1 0) (hbd 1 1)
    · set D : ℤ := (a : ℤ) * b
      set K : ℤ := 2 * (a : ℤ) * (D + D ^ 2)
      set L : ℤ := 2 * (D + D ^ 2) * K
      obtain ⟨_, _, hBr⟩ := isReduced_bounds (by exact_mod_cast ha) (by exact_mod_cast hb) hB
      obtain ⟨hAp, hAmid, hAr⟩ := isReduced_bounds (by exact_mod_cast ha) (by exact_mod_cast hb) hA
      have hA10 : A 1 0 = A 0 1 := congrArg (fun N => N 0 1) hA.sym
      have hD0 : (0 : ℤ) < D := mul_pos (by exact_mod_cast ha) (by exact_mod_cast hb)
      have hD : (1 : ℤ) ≤ D := by omega
      have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
      have hAabs (i k : Fin 2) : |A i k| ≤ D + D ^ 2 := by
        fin_cases i <;> fin_cases k <;> dsimp
        · rw [abs_of_pos hA.pos]; nlinarith
        · exact le_trans hAmid (by nlinarith)
        · rw [hA10]; exact le_trans hAmid (by nlinarith)
        · rw [abs_of_pos (lt_of_lt_of_le hA.pos hA.le_diag)]; exact hAr
      have hHabs (k j : Fin 2) : |H k j| ≤ K := by
        have hcol : quadForm A (fun i => H i j) = (a : ℤ) * B j j := by
          have hcomp := congrFun (congrFun hQ.comp j) j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
            Fin.sum_univ_two] at hcomp
          simp only [quadForm, dotProduct, mulVec, Fin.sum_univ_two]
          linarith
        have h1 := isReduced_sq_le hA (fun i => H i j)
        rw [hcol] at h1
        have hBjj : B j j ≤ D + D ^ 2 := by fin_cases j <;> [exact le_trans hB.le_diag hBr; exact hBr]
        have h2 : (H k j) ^ 2 ≤ (H 0 j) ^ 2 + (H 1 j) ^ 2 := by
          fin_cases k <;> dsimp <;> nlinarith [sq_nonneg (H 0 j), sq_nonneg (H 1 j)]
        have hK0 : 0 ≤ K := by positivity
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hCbd (i j : Fin 2) : -L ≤ C i j ∧ C i j ≤ L := by
        have hint := congrFun (congrFun hQ.intertwine i) j
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two] at hint
        have h1 : |(a : ℤ) * C i j| ≤ L := by
          rw [hint]
          have h0 : |A i 0 * H 0 j| ≤ (D + D ^ 2) * K := by
            rw [abs_mul]; exact mul_le_mul (hAabs i 0) (hHabs 0 j) (abs_nonneg _) (by positivity)
          have h1' : |A i 1 * H 1 j| ≤ (D + D ^ 2) * K := by
            rw [abs_mul]; exact mul_le_mul (hAabs i 1) (hHabs 1 j) (abs_nonneg _) (by positivity)
          linarith [abs_add_le (A i 0 * H 0 j) (A i 1 * H 1 j)]
        have h2 : |C i j| ≤ |(a : ℤ) * C i j| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast ha : (0 : ℤ) < a)]
          exact le_mul_of_one_le_left (abs_nonneg _) ha1
        exact abs_le.mp (le_trans h2 h1)
      exact mem_matBox (hCbd 0 0) (hCbd 0 1) (hCbd 1 0) (hCbd 1 1)

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
