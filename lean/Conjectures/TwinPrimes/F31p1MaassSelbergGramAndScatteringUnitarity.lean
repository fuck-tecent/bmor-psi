import Mathlib

namespace GramP
open scoped ComplexConjugate
open Finset

noncomputable section

private lemma gramAlg (A b u : ℂ) (hb : b^2 = A) (hu : u ≠ 0) :
    (A+1)*(A+1) - b*(u+u⁻¹)*(b*(u+u⁻¹)) = (A-u^2)*(A-(u⁻¹)^2) := by
  rw [← hb]
  field_simp <;> ring

set_option maxHeartbeats 600000 in
private lemma gram : ((∀ (Q q_sqrt : ℝ) (d_r : ℕ) (z : ℂ),
    1 < Q → q_sqrt ^ 2 = Q → ‖z‖ = 1 →
    let G : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![(Q : ℂ) + 1, (q_sqrt : ℂ) * (z ^ d_r + (z⁻¹) ^ d_r)],
                  ![(q_sqrt : ℂ) * (z ^ d_r + (z⁻¹) ^ d_r), (Q : ℂ) + 1]];
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]];
    W * W = 1 ∧
    W * G * W = G ∧
    G.det = ((Q : ℂ) - z ^ (2 * d_r)) * ((Q : ℂ) - (z⁻¹) ^ (2 * d_r)) ∧
    (G.det).im = 0 ∧
    (Q - 1) ^ 2 ≤ (G.det).re ∧
    (G.det).re ≤ (Q + 1) ^ 2 ∧
    G.det ≠ 0) ∧
 (∀ (P lam : ℝ),
    3 ≤ P → |lam| ≤ 2 →
    (1 / 4 : ℝ) ≤ ((P - 1) / (P + 1)) ^ 2 ∧
    ((P - 1) / (P + 1)) ^ 2 ≤ 1 - P * lam ^ 2 / (P + 1) ^ 2)) := by
  constructor
  · intro Q q d z hQ hq hz G W
    have hz0 : z ≠ 0 := by
      intro he
      simp [he] at hz
    have hc : (q:ℂ)^2 = (Q:ℂ) := by exact_mod_cast hq
    have hd : G.det = ((Q:ℂ) - z^(2*d)) * ((Q:ℂ) - (z⁻¹)^(2*d)) := by
      rw [Matrix.det_fin_two]
      change ((Q:ℂ)+1)*((Q:ℂ)+1) -
        (q:ℂ)*(z^d+(z⁻¹)^d)*((q:ℂ)*(z^d+(z⁻¹)^d)) = _
      rw [mul_comm 2 d, pow_mul z, pow_mul (z⁻¹), inv_pow z d]
      exact gramAlg _ _ _ hc (pow_ne_zero d hz0)
    have hs : G.det = ((‖(Q:ℂ) - z^(2*d)‖^2 : ℝ) : ℂ) := by
      have hconj : (Q:ℂ) - (z⁻¹)^(2*d) = conj ((Q:ℂ) - z^(2*d)) := by
        rw [map_sub, Complex.conj_ofReal, map_pow, Complex.inv_eq_conj hz]
      rw [hd, hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hn : ‖(Q:ℂ)‖ = Q := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < Q)]
    have hnz : ‖z^(2*d)‖ = 1 := by rw [norm_pow, hz, one_pow]
    have hl := norm_sub_norm_le (Q:ℂ) (z^(2*d))
    have hu := norm_sub_le (Q:ℂ) (z^(2*d))
    rw [hn, hnz] at hl hu
    have hp : 0 < ‖(Q:ℂ) - z^(2*d)‖ := lt_of_lt_of_le (by linarith) hl
    refine ⟨?_, ?_, hd, ?_, ?_, ?_, ?_⟩
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [G, W, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hs, Complex.ofReal_im]
    · rw [hs, Complex.ofReal_re]
      exact pow_le_pow_left₀ (by linarith) hl 2
    · rw [hs, Complex.ofReal_re]
      exact pow_le_pow_left₀ hp.le hu 2
    · rw [hs]
      exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hp.ne')
  · intro P lam hP hlam
    have hp : 0 < P+1 := by linarith
    have hl : lam^2 ≤ (2:ℝ)^2 := sq_le_sq.mpr (hlam.trans (le_abs_self _))
    rw [div_pow]
    constructor
    · rw [le_div_iff₀ (pow_pos hp 2)]
      nlinarith [mul_nonneg (show 0 ≤ P-3 by linarith) (show 0 ≤ 3*P-1 by linarith)]
    · rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ (pow_pos hp 2)]
      nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ P by linarith)]

set_option maxHeartbeats 600000 in
private lemma scatter : (∀ (Q q_sqrt : ℝ) (d_r : ℕ) (z : ℂ),
  1 < Q → q_sqrt ^ 2 = Q → ‖z‖ = 1 →
  let w : ℂ := z ^ (2 * d_r);
  let A_sc : ℂ := ((Q : ℂ) - 1) / ((Q : ℂ) - w);
  let C_sc : ℂ := (1 - w) / ((Q : ℂ) - w);
  let S_sc : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![A_sc, (q_sqrt : ℂ) * C_sc],
                ![(q_sqrt : ℂ) * C_sc, A_sc * w]];
  let S_adj : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (fun i j => star (S_sc j i));
  (2 / 3 : ℝ) ≤ ‖(1 : ℂ) - (1 / 3 : ℂ) * z ^ 2‖ ∧
  (Q : ℂ) - w ≠ 0 ∧
  ‖A_sc‖ ^ 2 + Q * ‖C_sc‖ ^ 2 = 1 ∧
  S_sc * S_adj = 1) := by
  intro Q q d z hQ hq hz w A C S T
  have hw : ‖w‖ = 1 := by unfold w; rw [norm_pow, hz, one_pow]
  have hwc : w * conj w = 1 := by rw [Complex.mul_conj', hw]; norm_num
  have hqc : (q:ℂ)^2 = Q := by exact_mod_cast hq
  have hd (b : ℂ) (hb : ‖b‖ = 1) : (Q:ℂ) - b ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < Q)] at hb
    exact hQ.ne hb.symm
  have h₁ := hd w hw
  have h₂ := hd (conj w) (by simpa only [Complex.norm_conj] using hw)
  have hp := mul_ne_zero h₁ h₂
  have e : A * conj A + (Q:ℂ) * (C * conj C) = 1 := by
    unfold A C
    simp only [map_div₀, map_sub, map_one, Complex.conj_ofReal]
    rw [div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc,
      ← add_div, div_eq_iff hp, one_mul]
    linear_combination ((Q:ℂ) - 1) * hwc
  have o : A * conj C + C * conj A * conj w = 0 := by
    unfold A C
    simp only [map_div₀, map_sub, map_one, Complex.conj_ofReal]
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_eq_mul_div,
      ← add_div, div_eq_iff hp, zero_mul]
    linear_combination (1 - (Q:ℂ)) * hwc
  have p : C * conj A + A * conj C * w = 0 := by
    unfold A C
    simp only [map_div₀, map_sub, map_one, Complex.conj_ofReal]
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_eq_mul_div,
      ← add_div, div_eq_iff hp, zero_mul]
    linear_combination (1 - (Q:ℂ)) * hwc
  refine ⟨?_, h₁, ?_, ?_⟩
  · have h := norm_sub_norm_le (1:ℂ) ((1/3:ℂ) * z^2)
    rw [norm_one, norm_mul, norm_pow, hz, norm_div, norm_one, Complex.norm_ofNat] at h
    norm_num at h ⊢
    linarith only [h]
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_pow, Complex.ofReal_one, ← Complex.mul_conj', ← Complex.mul_conj']
    exact e
  · have diag : (q:ℂ)*C * conj ((q:ℂ)*C) = (Q:ℂ) * (C*conj C) := by
      rw [map_mul, Complex.conj_ofReal, ← hqc]
      ring
    have diag' : A*w * conj (A*w) = A*conj A := by
      rw [map_mul, mul_mul_mul_comm A w, hwc, mul_one]
    have e00 : A*conj A + (q:ℂ)*C * conj ((q:ℂ)*C) = 1 := by rw [diag, e]
    have e11 : (q:ℂ)*C * conj ((q:ℂ)*C) + A*w * conj (A*w) = 1 := by
      rw [diag', add_comm, e00]
    have e01 : A * conj ((q:ℂ)*C) + (q:ℂ)*C * conj (A*w) = 0 := by
      rw [map_mul, Complex.conj_ofReal, map_mul]
      linear_combination (q:ℂ) * o
    have e10 : (q:ℂ)*C * conj A + A*w * conj ((q:ℂ)*C) = 0 := by
      rw [map_mul, Complex.conj_ofReal]
      linear_combination (q:ℂ) * p
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [T, S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.star_def] using e00
    · simpa [T, S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.star_def] using e01
    · simpa [T, S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.star_def] using e10
    · simpa [T, S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.star_def] using e11

private lemma serBase (Q u v : ℂ) (hQ : Q ≠ 0) (hu : Q-u ≠ 0) (hv : Q-v ≠ 0)
    (hq : Q^2-1 ≠ 0) (hp : u*v = 1) :
    1 / ((Q-u)*(Q-v)) - (Q^2-1)⁻¹ =
      (Q^2-1)⁻¹ * Q⁻¹ * (Q*u/(Q-u) + Q*v/(Q-v)) := by
  have hpoly : Q^2-1 = (Q-u)*(Q-v)+u*(Q-v)+v*(Q-u) := by
    linear_combination hp
  have hsum : 1 + u/(Q-u) + v/(Q-v) = (Q^2-1)/((Q-u)*(Q-v)) := by
    rw [hpoly]
    field_simp <;> ring
  have hid : 1 / ((Q-u)*(Q-v)) = (Q^2-1)⁻¹ * (1 + u/(Q-u) + v/(Q-v)) := by
    rw [hsum, ← mul_div_assoc, inv_mul_cancel₀ hq]
  rw [hid]
  field_simp <;> ring

private lemma serStep (Q u v a b c r s k : ℂ)
    (hQ : Q ≠ 0) (hu : Q-u ≠ 0) (hv : Q-v ≠ 0)
    (ih : k - r*(1+s) = r*c*(Q*a/(Q-u) + Q*b/(Q-v))) :
    k - r*(1+(s + c*(a+b))) =
      r*(c*Q⁻¹)*(Q*(a*u)/(Q-u) + Q*(b*v)/(Q-v)) := by
  rw [← add_assoc 1 s, mul_add r (1+s), ← sub_sub, ih]
  field_simp <;> ring

private lemma series : ∀ (Q w : ℂ) (M : ℕ),
    Q ≠ 0 → w ≠ 0 → Q - w ≠ 0 → Q - w⁻¹ ≠ 0 → Q ^ 2 - 1 ≠ 0 →
    1 / ((Q - w) * (Q - w⁻¹)) -
        ((Q ^ 2 - 1)⁻¹) *
          (1 + (Finset.range M).sum (fun j =>
            (Q⁻¹) ^ (j + 1) * (w ^ (j + 1) + (w⁻¹) ^ (j + 1)))) =
      ((Q ^ 2 - 1)⁻¹) * (Q⁻¹) ^ (M + 1) *
        (Q * w ^ (M + 1) / (Q - w) + Q * (w⁻¹) ^ (M + 1) / (Q - w⁻¹)) := by
  intro Q w M hQ hw hu hv hq
  induction M with
  | zero =>
    simpa only [sum_range_zero, zero_add, add_zero, mul_one, pow_one] using
      serBase Q w w⁻¹ hQ hu hv hq (mul_inv_cancel₀ hw)
  | succ M ih =>
    rw [sum_range_succ, pow_succ (Q⁻¹) (M+1), pow_succ w (M+1),
      pow_succ (w⁻¹) (M+1)]
    exact serStep Q w w⁻¹ (w^(M+1)) ((w⁻¹)^(M+1)) ((Q⁻¹)^(M+1))
      ((Q^2-1)⁻¹) _ _ hQ hu hv ih

private lemma remainderBound (Q : ℝ) (u : ℂ) (M : ℕ)
    (hQ : 1 < Q) (hu : ‖u‖ = 1) :
    ‖1 / (((Q : ℂ) - u) * ((Q : ℂ) - u⁻¹)) -
        (((Q : ℂ) ^ 2 - 1)⁻¹) *
          (1 + (Finset.range M).sum (fun j =>
            (((Q : ℂ)⁻¹) ^ (j + 1)) * (u ^ (j + 1) + (u⁻¹) ^ (j + 1))))‖ ≤
      (2 * Q / ((Q ^ 2 - 1) * (Q - 1))) * (Q⁻¹) ^ (M + 1) := by
  have qp : 0 < Q := by linarith
  have qn : ‖(Q:ℂ)‖ = Q := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos qp]
  have q2 : 0 < Q^2 - 1 := by nlinarith
  have qs : ‖(Q:ℂ)^2 - 1‖ = Q^2 - 1 := by
    rw [show (Q:ℂ)^2 - 1 = ((Q^2-1:ℝ):ℂ) by push_cast <;> rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos q2]
  have ui : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
  have lo (v : ℂ) (hv : ‖v‖ = 1) : Q - 1 ≤ ‖(Q:ℂ) - v‖ := by
    simpa only [qn, hv] using norm_sub_norm_le (Q:ℂ) v
  have ne (v : ℂ) (hv : ‖v‖ = 1) : (Q:ℂ) - v ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (lo v hv))
  have up (v : ℂ) (hv : ‖v‖ = 1) :
      ‖(Q:ℂ) * v ^ (M+1) / ((Q:ℂ) - v)‖ ≤ Q / (Q - 1) := by
    rw [norm_div, norm_mul, qn, norm_pow, hv, one_pow, mul_one]
    exact div_le_div_of_nonneg_left qp.le (by linarith) (lo v hv)
  have nzq : (Q:ℂ) ≠ 0 := norm_pos_iff.mp (by rw [qn]; exact qp)
  have nzu : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  have nzs : (Q:ℂ)^2 - 1 ≠ 0 := norm_pos_iff.mp (by rw [qs]; exact q2)
  rw [series _ _ _ nzq nzu (ne _ hu) (ne _ ui) nzs, norm_mul, norm_mul, norm_inv,
    qs, norm_pow, norm_inv, qn]
  calc
    _ ≤ (Q^2-1)⁻¹ * (Q⁻¹)^(M+1) * (Q/(Q-1) + Q/(Q-1)) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (up _ hu) (up _ ui))) (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv]; ring

end
end GramP



theorem Conjectures.TwinPrimes.F31p1MaassSelbergGramAndScatteringUnitarity : (((∀ (Q q_sqrt : ℝ) (d_r : ℕ) (z : ℂ),
    1 < Q → q_sqrt ^ 2 = Q → ‖z‖ = 1 →
    let G : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![(Q : ℂ) + 1, (q_sqrt : ℂ) * (z ^ d_r + (z⁻¹) ^ d_r)],
                  ![(q_sqrt : ℂ) * (z ^ d_r + (z⁻¹) ^ d_r), (Q : ℂ) + 1]];
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]];
    W * W = 1 ∧
    W * G * W = G ∧
    G.det = ((Q : ℂ) - z ^ (2 * d_r)) * ((Q : ℂ) - (z⁻¹) ^ (2 * d_r)) ∧
    (G.det).im = 0 ∧
    (Q - 1) ^ 2 ≤ (G.det).re ∧
    (G.det).re ≤ (Q + 1) ^ 2 ∧
    G.det ≠ 0) ∧
 (∀ (P lam : ℝ),
    3 ≤ P → |lam| ≤ 2 →
    (1 / 4 : ℝ) ≤ ((P - 1) / (P + 1)) ^ 2 ∧
    ((P - 1) / (P + 1)) ^ 2 ≤ 1 - P * lam ^ 2 / (P + 1) ^ 2)) ∧
(∀ (Q q_sqrt : ℝ) (d_r : ℕ) (z : ℂ),
  1 < Q → q_sqrt ^ 2 = Q → ‖z‖ = 1 →
  let w : ℂ := z ^ (2 * d_r);
  let A_sc : ℂ := ((Q : ℂ) - 1) / ((Q : ℂ) - w);
  let C_sc : ℂ := (1 - w) / ((Q : ℂ) - w);
  let S_sc : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![A_sc, (q_sqrt : ℂ) * C_sc],
                ![(q_sqrt : ℂ) * C_sc, A_sc * w]];
  let S_adj : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (fun i j => star (S_sc j i));
  (2 / 3 : ℝ) ≤ ‖(1 : ℂ) - (1 / 3 : ℂ) * z ^ 2‖ ∧
  (Q : ℂ) - w ≠ 0 ∧
  ‖A_sc‖ ^ 2 + Q * ‖C_sc‖ ^ 2 = 1 ∧
  S_sc * S_adj = 1) ∧
((∀ (Q w : ℂ) (M : ℕ),
    Q ≠ 0 → w ≠ 0 → Q - w ≠ 0 → Q - w⁻¹ ≠ 0 → Q ^ 2 - 1 ≠ 0 →
    1 / ((Q - w) * (Q - w⁻¹)) -
        ((Q ^ 2 - 1)⁻¹) *
          (1 + (Finset.range M).sum (fun j =>
            (Q⁻¹) ^ (j + 1) * (w ^ (j + 1) + (w⁻¹) ^ (j + 1)))) =
      ((Q ^ 2 - 1)⁻¹) * (Q⁻¹) ^ (M + 1) *
        (Q * w ^ (M + 1) / (Q - w) + Q * (w⁻¹) ^ (M + 1) / (Q - w⁻¹))) ∧
 (∀ (Qr : ℝ) (u : ℂ) (M : ℕ),
    1 < Qr → ‖u‖ = 1 →
    ‖1 / (((Qr : ℂ) - u) * ((Qr : ℂ) - u⁻¹)) -
        (((Qr : ℂ) ^ 2 - 1)⁻¹) *
          (1 + (Finset.range M).sum (fun j =>
            (((Qr : ℂ)⁻¹) ^ (j + 1)) * (u ^ (j + 1) + (u⁻¹) ^ (j + 1))))‖ ≤
      (2 * Qr / ((Qr ^ 2 - 1) * (Qr - 1))) * (Qr⁻¹) ^ (M + 1)))) := by
  exact ⟨GramP.gram, GramP.scatter, GramP.series, GramP.remainderBound⟩
