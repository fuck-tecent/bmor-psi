import Mathlib
/- Adapted from Tomasz Tarłowski, atiyah-sutcliffe-counterexamples,
6240556d8c00507a36dcc2083ce8a2d22ca21701, Apache-2.0.
Extracted the planar 63-point proof, split modules, adjusted for Mathlib 4.36. -/


namespace Matematyka.MalkounCounterexample

open Complex Real

section GeneralDefinitions

variable {n : ℕ}

def ConfigSpace (G : SimpleGraph (Fin n)) : Type :=
  { x : Fin n → Fin 3 → ℝ // ∀ u v, G.Adj u v → x u ≠ x v }

noncomputable def euclidNorm (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)

lemma euclidNorm_pos_of_ne {a b : Fin 3 → ℝ} (h : a ≠ b) :
    0 < euclidNorm (fun k => b k - a k) := by
  rw [euclidNorm, Real.sqrt_pos]
  by_contra hle
  push Not at hle
  have h0 : b 0 - a 0 = 0 := by
    nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1), sq_nonneg (b 2 - a 2)]
  have h1 : b 1 - a 1 = 0 := by
    nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1), sq_nonneg (b 2 - a 2)]
  have h2 : b 2 - a 2 = 0 := by
    nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1), sq_nonneg (b 2 - a 2)]
  apply h
  ext k
  fin_cases k <;> dsimp <;> linarith

noncomputable def unitDir (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => (b k - a k) / euclidNorm (fun j => b j - a j)

lemma unitDir_norm_sq {a b : Fin 3 → ℝ} (h : a ≠ b) :
    (unitDir a b 0) ^ 2 + (unitDir a b 1) ^ 2 + (unitDir a b 2) ^ 2 = 1 := by
  have hpos : 0 < euclidNorm (fun j => b j - a j) := euclidNorm_pos_of_ne h
  have hne : euclidNorm (fun j => b j - a j) ≠ 0 := hpos.ne'
  have hsq : euclidNorm (fun j => b j - a j) ^ 2 =
      (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2 := by
    rw [euclidNorm, Real.sq_sqrt]
    positivity
  unfold unitDir
  field_simp [hne]
  linarith

lemma unitDir_swap (a b : Fin 3 → ℝ) :
    unitDir b a = fun k => -unitDir a b k := by
  ext k
  have hnorm : euclidNorm (fun j => a j - b j) = euclidNorm (fun j => b j - a j) := by
    simp only [euclidNorm]
    congr 1
    ring
  simp only [unitDir, hnorm]
  ring

def pauliDot (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(v 2 : ℂ), (v 0 : ℂ) - Complex.I * (v 1 : ℂ);
     (v 0 : ℂ) + Complex.I * (v 1 : ℂ), -(v 2 : ℂ)]

def IsPosSpinor (v : Fin 3 → ℝ) (ψ : Fin 2 → ℂ) : Prop :=
  ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1 ∧ (pauliDot v).mulVec ψ = ψ

def omega (ψ φ : Fin 2 → ℂ) : ℂ :=
  ψ 0 * φ 1 - ψ 1 * φ 0

lemma omega_swap (ψ φ : Fin 2 → ℂ) : omega φ ψ = -omega ψ φ := by
  simp only [omega]; ring

lemma omega_smul (c₁ c₂ : ℂ) (ψ φ : Fin 2 → ℂ) :
    omega (fun k => c₁ * ψ k) (fun k => c₂ * φ k) = (c₁ * c₂) * omega ψ φ := by
  simp only [omega]; ring

lemma pauliDot_neg (v : Fin 3 → ℝ) :
    pauliDot (fun k => -v k) = -pauliDot v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliDot] <;> ring

lemma omega_eq_zero_of_mulVec {v : Fin 3 → ℝ} {ψ φ : Fin 2 → ℂ}
    (hψ : (pauliDot v).mulVec ψ = ψ) (hφ : (pauliDot v).mulVec φ = φ) :
    omega ψ φ = 0 := by
  have hψ0 := congr_fun hψ 0
  have hψ1 := congr_fun hψ 1
  have hφ0 := congr_fun hφ 0
  have hφ1 := congr_fun hφ 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliDot, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hψ0 hψ1 hφ0 hφ1
  have hA : ((v 2 : ℂ) - 1) * omega ψ φ = 0 := by
    unfold omega
    linear_combination (φ 1) * hψ0 - (ψ 1) * hφ0
  have hB : (-(v 2 : ℂ) - 1) * omega ψ φ = 0 := by
    unfold omega
    linear_combination (ψ 0) * hφ1 - (φ 0) * hψ1
  have hsum : (-2 : ℂ) * omega ψ φ = 0 := by linear_combination hA + hB
  exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)

lemma isPosSpinor_collinear {v : Fin 3 → ℝ} {ψ φ : Fin 2 → ℂ}
    (hψ : IsPosSpinor v ψ) (hφ : IsPosSpinor v φ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ k, φ k = c * ψ k := by
  have hom := omega_eq_zero_of_mulVec hψ.2 hφ.2
  have hψ_nz : ψ 0 ≠ 0 ∨ ψ 1 ≠ 0 := by
    by_contra h
    push Not at h
    have hn := hψ.1
    rw [h.1, h.2] at hn
    norm_num at hn
  have hφ_nz : φ 0 ≠ 0 ∨ φ 1 ≠ 0 := by
    by_contra h
    push Not at h
    have hn := hφ.1
    rw [h.1, h.2] at hn
    norm_num at hn
  have heq : ψ 0 * φ 1 = ψ 1 * φ 0 := sub_eq_zero.mp hom
  rcases hψ_nz with h0 | h1
  · refine ⟨φ 0 / ψ 0, ?_, ?_⟩
    · intro hc
      have hφ0 : φ 0 = 0 := (div_eq_zero_iff.mp hc).resolve_right h0
      rw [hφ0, mul_zero] at heq
      have hφ1 : φ 1 = 0 := (mul_eq_zero.mp heq).resolve_left h0
      rcases hφ_nz with h' | h'
      · exact h' hφ0
      · exact h' hφ1
    · intro k
      fin_cases k <;> dsimp
      · field_simp [h0]
      · field_simp [h0]; linear_combination heq
  · refine ⟨φ 1 / ψ 1, ?_, ?_⟩
    · intro hc
      have hφ1 : φ 1 = 0 := (div_eq_zero_iff.mp hc).resolve_right h1
      rw [hφ1, mul_zero] at heq
      have hφ0 : φ 0 = 0 := (mul_eq_zero.mp heq.symm).resolve_left h1
      rcases hφ_nz with h' | h'
      · exact h' hφ0
      · exact h' hφ1
    · intro k
      fin_cases k <;> dsimp
      · field_simp [h1]; linear_combination -heq
      · field_simp [h1]

lemma omega_opp_ne_zero {v : Fin 3 → ℝ} {ψ φ : Fin 2 → ℂ}
    (hψ : IsPosSpinor v ψ) (hφ : IsPosSpinor (fun k => -v k) φ) :
    omega ψ φ ≠ 0 := by
  intro hom
  have hψ_nz : ψ 0 ≠ 0 ∨ ψ 1 ≠ 0 := by
    by_contra h; push Not at h; have hn := hψ.1; rw [h.1, h.2] at hn; norm_num at hn
  have hφ_nz : φ 0 ≠ 0 ∨ φ 1 ≠ 0 := by
    by_contra h; push Not at h; have hn := hφ.1; rw [h.1, h.2] at hn; norm_num at hn
  have heq : ψ 0 * φ 1 = ψ 1 * φ 0 := sub_eq_zero.mp hom
  have hφ_neg : (pauliDot v).mulVec φ = -φ := by
    have hneg : -(pauliDot v).mulVec φ = φ := by
      simpa [pauliDot_neg, Matrix.neg_mulVec] using hφ.2
    ext k
    have hk := congr_fun hneg k
    simp only [Pi.neg_apply] at hk ⊢
    linear_combination -hk
  have hmul : (pauliDot v).mulVec φ = φ := by
    rcases hψ_nz with h0 | h1
    · have hrel : φ = (φ 0 / ψ 0) • ψ := by
        ext k; fin_cases k <;> dsimp
        · field_simp [h0]
        · field_simp [h0]; linear_combination heq
      rw [hrel, Matrix.mulVec_smul, hψ.2]
    · have hrel : φ = (φ 1 / ψ 1) • ψ := by
        ext k; fin_cases k <;> dsimp
        · field_simp [h1]; linear_combination -heq
        · field_simp [h1]
      rw [hrel, Matrix.mulVec_smul, hψ.2]
  have hcontra : φ = 0 := by
    ext k
    have hk := (congr_fun hmul k).symm.trans (congr_fun hφ_neg k)
    simp only [Pi.neg_apply] at hk
    exact CharZero.eq_neg_self_iff.mp hk
  rcases hφ_nz with h0 | h1
  · exact h0 (congr_fun hcontra 0)
  · exact h1 (congr_fun hcontra 1)

def unnormPos (v : Fin 3 → ℝ) (i : Fin 2) : ℂ :=
  if i = 0 then ((1 + v 2 : ℝ) : ℂ) else (v 0 : ℂ) + Complex.I * (v 1 : ℂ)

def unnormNeg (v : Fin 3 → ℝ) (i : Fin 2) : ℂ :=
  if i = 0 then (v 0 : ℂ) - Complex.I * (v 1 : ℂ) else ((1 - v 2 : ℝ) : ℂ)

lemma pauliDot_unnormPos {v : Fin 3 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    (pauliDot v).mulVec (unnormPos v) = unnormPos v := by
  ext k
  simp only [unnormPos, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliDot, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases k <;> dsimp <;> apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> nlinarith

lemma pauliDot_unnormNeg {v : Fin 3 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    (pauliDot v).mulVec (unnormNeg v) = unnormNeg v := by
  ext k
  simp only [unnormNeg, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliDot, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases k <;> dsimp <;> apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> nlinarith

noncomputable def canonicalSpinor (v : Fin 3 → ℝ) : Fin 2 → ℂ :=
  if 0 ≤ v 2 then
    ((1 / Real.sqrt (2 * (1 + v 2)) : ℝ) : ℂ) • unnormPos v
  else
    ((1 / Real.sqrt (2 * (1 - v 2)) : ℝ) : ℂ) • unnormNeg v

lemma isPosSpinor_canonicalSpinor {v : Fin 3 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    IsPosSpinor v (canonicalSpinor v) := by
  have hv2_ge : -1 ≤ v 2 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2 + 1)]
  have hv2_le : v 2 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2 - 1)]
  by_cases h : 0 ≤ v 2
  · have hpos : 0 < 2 * (1 + v 2) := by linarith
    have hs_sq : Real.sqrt (2 * (1 + v 2)) ^ 2 = 2 * (1 + v 2) := Real.sq_sqrt hpos.le
    have hnorm0 : ‖(((1 / Real.sqrt (2 * (1 + v 2)) : ℝ) : ℂ) • unnormPos v) 0‖ ^ 2 =
        (1 + v 2) ^ 2 / (2 * (1 + v 2)) := by
      simp only [Pi.smul_apply, smul_eq_mul, unnormPos, ↓reduceIte, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow, hs_sq]
      ring
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hnorm1 : ‖(((1 / Real.sqrt (2 * (1 + v 2)) : ℝ) : ℂ) • unnormPos v) 1‖ ^ 2 =
        (v 0 ^ 2 + v 1 ^ 2) / (2 * (1 + v 2)) := by
      simp only [Pi.smul_apply, smul_eq_mul, unnormPos, h10, ↓reduceIte, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow, hs_sq]
      have hsq : ‖(v 0 : ℂ) + Complex.I * (v 1 : ℂ)‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        ring
      rw [hsq]; ring
    refine ⟨?_, ?_⟩
    · simp only [canonicalSpinor, h, ↓reduceIte]
      rw [hnorm0, hnorm1, ← add_div, div_eq_one_iff_eq hpos.ne']
      linarith
    · simp only [canonicalSpinor, h, ↓reduceIte, Matrix.mulVec_smul, pauliDot_unnormPos hv]
  · push Not at h
    have hpos : 0 < 2 * (1 - v 2) := by linarith
    have hs_sq : Real.sqrt (2 * (1 - v 2)) ^ 2 = 2 * (1 - v 2) := Real.sq_sqrt hpos.le
    have hnorm0 : ‖(((1 / Real.sqrt (2 * (1 - v 2)) : ℝ) : ℂ) • unnormNeg v) 0‖ ^ 2 =
        (v 0 ^ 2 + v 1 ^ 2) / (2 * (1 - v 2)) := by
      simp only [Pi.smul_apply, smul_eq_mul, unnormNeg, ↓reduceIte, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow, hs_sq]
      have hsq : ‖(v 0 : ℂ) - Complex.I * (v 1 : ℂ)‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
        ring
      rw [hsq]; ring
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hnorm1 : ‖(((1 / Real.sqrt (2 * (1 - v 2)) : ℝ) : ℂ) • unnormNeg v) 1‖ ^ 2 =
        (1 - v 2) ^ 2 / (2 * (1 - v 2)) := by
      simp only [Pi.smul_apply, smul_eq_mul, unnormNeg, h10, ↓reduceIte, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow, hs_sq]
      ring
    refine ⟨?_, ?_⟩
    · simp only [canonicalSpinor, not_le.mpr h, ↓reduceIte]
      rw [hnorm0, hnorm1, ← add_div, div_eq_one_iff_eq hpos.ne']
      linarith
    · simp only [canonicalSpinor, not_le.mpr h, ↓reduceIte, Matrix.mulVec_smul, pauliDot_unnormNeg hv]

end GeneralDefinitions

end Matematyka.MalkounCounterexample
namespace Matematyka.AtiyahSutcliffe

open Complex Real Matrix Polynomial
open Matematyka.MalkounCounterexample

section FixedPointIntervals

structure FpIv where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

namespace FpIv

def zmin (x y : ℤ) : ℤ := if x ≤ y then x else y
def zmax (x y : ℤ) : ℤ := if x ≤ y then y else x

lemma zmin_le_left (x y : ℤ) : zmin x y ≤ x := by unfold zmin; split_ifs <;> omega
lemma zmin_le_right (x y : ℤ) : zmin x y ≤ y := by unfold zmin; split_ifs <;> omega
lemma le_zmax_left (x y : ℤ) : x ≤ zmax x y := by unfold zmax; split_ifs <;> omega
lemma le_zmax_right (x y : ℤ) : y ≤ zmax x y := by unfold zmax; split_ifs <;> omega

def FpMem (S : ℤ) (a : FpIv) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ (S : ℝ) * x ∧ (S : ℝ) * x ≤ (a.hi : ℝ)

def zero : FpIv := ⟨0, 0⟩
def ofInt (S z : ℤ) : FpIv := ⟨S * z, S * z⟩
def add (a b : FpIv) : FpIv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def sub (a b : FpIv) : FpIv := ⟨a.lo - b.hi, a.hi - b.lo⟩
def neg (a : FpIv) : FpIv := ⟨-a.hi, -a.lo⟩

def mulRaw (a b : FpIv) : FpIv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨zmin (zmin p1 p2) (zmin p3 p4), zmax (zmax p1 p2) (zmax p3 p4)⟩

def mulFp (S : ℤ) (a b : FpIv) : FpIv :=
  let m := mulRaw a b
  ⟨m.lo / S, (m.hi + S - 1) / S⟩

lemma zero_mem (S : ℤ) : FpMem S zero 0 := by
  simp [FpMem, zero]

lemma ofInt_mem (S z : ℤ) : FpMem S (ofInt S z) (z : ℝ) := by
  simp only [FpMem, ofInt, Int.cast_mul]
  exact ⟨le_rfl, le_rfl⟩

lemma add_mem {S : ℤ} {a b : FpIv} {x y : ℝ}
    (ha : FpMem S a x) (hb : FpMem S b y) : FpMem S (add a b) (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [add, Int.cast_add] <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma sub_mem {S : ℤ} {a b : FpIv} {x y : ℝ}
    (ha : FpMem S a x) (hb : FpMem S b y) : FpMem S (sub a b) (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp only [sub, Int.cast_sub] <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma neg_mem {S : ℤ} {a : FpIv} {x : ℝ}
    (ha : FpMem S a x) : FpMem S (neg a) (-x) := by
  refine ⟨?_, ?_⟩ <;> simp only [neg, Int.cast_neg] <;> linarith [ha.1, ha.2]

lemma mul_mem_bounds {c y l h : ℝ} (hy : l ≤ y ∧ y ≤ h) :
    min (c * l) (c * h) ≤ c * y ∧ c * y ≤ max (c * l) (c * h) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 hc),
           le_trans (mul_le_mul_of_nonneg_left hy.2 hc) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 hc),
           le_trans (mul_le_mul_of_nonpos_left hy.1 hc) (le_max_left _ _)⟩

lemma mulRaw_mem {a b : FpIv} {u v : ℝ}
    (hu : (a.lo : ℝ) ≤ u ∧ u ≤ (a.hi : ℝ))
    (hv : (b.lo : ℝ) ≤ v ∧ v ≤ (b.hi : ℝ)) :
    ((mulRaw a b).lo : ℝ) ≤ u * v ∧ u * v ≤ ((mulRaw a b).hi : ℝ) := by
  have hvu := mul_mem_bounds (c := v) (y := u) hu
  have hal := mul_mem_bounds (c := (a.lo : ℝ)) (y := v) hv
  have hah := mul_mem_bounds (c := (a.hi : ℝ)) (y := v) hv
  have hc1 : v * (a.lo : ℝ) = (a.lo : ℝ) * v := mul_comm _ _
  have hc2 : v * (a.hi : ℝ) = (a.hi : ℝ) * v := mul_comm _ _
  have hc3 : v * u = u * v := mul_comm _ _
  rw [hc1, hc2, hc3] at hvu
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  have hp1 : ((zmin (zmin p1 p2) (zmin p3 p4) : ℤ) : ℝ) ≤ (a.lo : ℝ) * (b.lo : ℝ) := by
    exact_mod_cast le_trans (zmin_le_left _ _) (zmin_le_left _ _)
  have hp2 : ((zmin (zmin p1 p2) (zmin p3 p4) : ℤ) : ℝ) ≤ (a.lo : ℝ) * (b.hi : ℝ) := by
    exact_mod_cast le_trans (zmin_le_left _ _) (zmin_le_right _ _)
  have hp3 : ((zmin (zmin p1 p2) (zmin p3 p4) : ℤ) : ℝ) ≤ (a.hi : ℝ) * (b.lo : ℝ) := by
    exact_mod_cast le_trans (zmin_le_right _ _) (zmin_le_left _ _)
  have hp4 : ((zmin (zmin p1 p2) (zmin p3 p4) : ℤ) : ℝ) ≤ (a.hi : ℝ) * (b.hi : ℝ) := by
    exact_mod_cast le_trans (zmin_le_right _ _) (zmin_le_right _ _)
  have hq1 : (a.lo : ℝ) * (b.lo : ℝ) ≤ ((zmax (zmax p1 p2) (zmax p3 p4) : ℤ) : ℝ) := by
    exact_mod_cast le_trans (le_zmax_left _ _) (le_zmax_left _ _)
  have hq2 : (a.lo : ℝ) * (b.hi : ℝ) ≤ ((zmax (zmax p1 p2) (zmax p3 p4) : ℤ) : ℝ) := by
    exact_mod_cast le_trans (le_zmax_right _ _) (le_zmax_left _ _)
  have hq3 : (a.hi : ℝ) * (b.lo : ℝ) ≤ ((zmax (zmax p1 p2) (zmax p3 p4) : ℤ) : ℝ) := by
    exact_mod_cast le_trans (le_zmax_left _ _) (le_zmax_right _ _)
  have hq4 : (a.hi : ℝ) * (b.hi : ℝ) ≤ ((zmax (zmax p1 p2) (zmax p3 p4) : ℤ) : ℝ) := by
    exact_mod_cast le_trans (le_zmax_right _ _) (le_zmax_right _ _)
  refine ⟨?_, ?_⟩
  · exact le_trans (le_min (le_trans (le_min hp1 hp2) hal.1) (le_trans (le_min hp3 hp4) hah.1)) hvu.1
  · exact le_trans hvu.2 (max_le (le_trans hal.2 (max_le hq1 hq2)) (le_trans hah.2 (max_le hq3 hq4)))

lemma ediv_floor_mul_le (S z : ℤ) (hS : 0 < S) : S * (z / S) ≤ z := by
  have hmod : 0 ≤ z % S := Int.emod_nonneg z hS.ne'
  have hid := Int.mul_ediv_add_emod z S
  omega

lemma le_ediv_ceil_mul (S z : ℤ) (hS : 0 < S) : z ≤ S * ((z + S - 1) / S) := by
  have hlt : (z + S - 1) % S < S := Int.emod_lt_of_pos (z + S - 1) hS
  have hid := Int.mul_ediv_add_emod (z + S - 1) S
  omega

lemma mulFp_mem {S : ℤ} (hS : 0 < S) {a b : FpIv} {x y : ℝ}
    (ha : FpMem S a x) (hb : FpMem S b y) : FpMem S (mulFp S a b) (x * y) := by
  have hraw := mulRaw_mem ha hb
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hprod : ((S : ℝ) * x) * ((S : ℝ) * y) = (S : ℝ) * ((S : ℝ) * (x * y)) := by ring
  rw [hprod] at hraw
  have hloZ : ((S : ℝ) * (((mulRaw a b).lo / S : ℤ) : ℝ)) ≤ ((mulRaw a b).lo : ℝ) := by
    exact_mod_cast ediv_floor_mul_le S (mulRaw a b).lo hS
  have hhiZ : ((mulRaw a b).hi : ℝ) ≤ (S : ℝ) * ((((mulRaw a b).hi + S - 1) / S : ℤ) : ℝ) := by
    exact_mod_cast le_ediv_ceil_mul S (mulRaw a b).hi hS
  refine ⟨?_, ?_⟩
  · have h1 : (S : ℝ) * (((mulRaw a b).lo / S : ℤ) : ℝ) ≤ (S : ℝ) * ((S : ℝ) * (x * y)) :=
      le_trans hloZ hraw.1
    exact le_of_mul_le_mul_left h1 hSR
  · have h2 : (S : ℝ) * ((S : ℝ) * (x * y)) ≤ (S : ℝ) * ((((mulRaw a b).hi + S - 1) / S : ℤ) : ℝ) :=
      le_trans hraw.2 hhiZ
    exact le_of_mul_le_mul_left h2 hSR

def slopeIv (S dx dz rhoLo : ℤ) : FpIv :=
  let denLo := S * dz + rhoLo
  let denHi := S * dz + rhoLo + 1
  if 0 ≤ dx then
    ⟨(S * S * dx) / denHi, (S * S * dx + denLo - 1) / denLo⟩
  else
    ⟨-((S * S * (-dx) + denLo - 1) / denLo), -((S * S * (-dx)) / denHi)⟩

lemma slopeIv_mem {S dx dz rhoLo : ℤ} (hS : 0 < S) (hdz : 0 < dz)
    (hrho : 0 ≤ rhoLo ∧ rhoLo * rhoLo ≤ S * S * (dx * dx + dz * dz) ∧
      S * S * (dx * dx + dz * dz) ≤ (rhoLo + 1) * (rhoLo + 1)) :
    FpMem S (slopeIv S dx dz rhoLo)
      ((dx : ℝ) / ((dz : ℝ) + Real.sqrt ((dx : ℝ) ^ 2 + (dz : ℝ) ^ 2))) := by
  set r : ℝ := Real.sqrt ((dx : ℝ) ^ 2 + (dz : ℝ) ^ 2)
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hdzR : (0 : ℝ) < (dz : ℝ) := by exact_mod_cast hdz
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = (dx : ℝ) ^ 2 + (dz : ℝ) ^ 2 := by
    dsimp [r]; exact Real.sq_sqrt (by positivity)
  have hSr_sq : ((S : ℝ) * r) ^ 2 = ((S : ℝ) ^ 2) * ((dx : ℝ) ^ 2 + (dz : ℝ) ^ 2) := by
    rw [mul_pow, hr_sq]
  have hloR : (rhoLo : ℝ) ≤ (S : ℝ) * r := by
    have hsq : (rhoLo : ℝ) ^ 2 ≤ ((S : ℝ) * r) ^ 2 := by
      rw [hSr_sq]; exact_mod_cast by nlinarith [hrho.2.1]
    have hrho_nn : (0 : ℝ) ≤ (rhoLo : ℝ) := by exact_mod_cast hrho.1
    nlinarith [mul_nonneg hSR.le hr_nonneg]
  have hhiR : (S : ℝ) * r ≤ ((rhoLo + 1 : ℤ) : ℝ) := by
    have hsq : ((S : ℝ) * r) ^ 2 ≤ ((rhoLo + 1 : ℤ) : ℝ) ^ 2 := by
      rw [hSr_sq]; exact_mod_cast by nlinarith [hrho.2.2]
    have hp_nn : (0 : ℝ) ≤ ((rhoLo + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ rhoLo + 1)
    nlinarith [mul_nonneg hSR.le hr_nonneg]
  set denLo : ℤ := S * dz + rhoLo
  set denHi : ℤ := S * dz + rhoLo + 1
  have hdenLo_pos : 0 < denLo := by
    have : 0 < S * dz := mul_pos hS hdz
    omega
  have hdenHi_pos : 0 < denHi := by omega
  have hdenLo_R : (0 : ℝ) < (denLo : ℝ) := by exact_mod_cast hdenLo_pos
  have hdenHi_R : (0 : ℝ) < (denHi : ℝ) := by exact_mod_cast hdenHi_pos
  have hden_bounds : (denLo : ℝ) ≤ (S : ℝ) * ((dz : ℝ) + r) ∧
      (S : ℝ) * ((dz : ℝ) + r) ≤ (denHi : ℝ) := by
    have hlo' : (denLo : ℝ) ≤ (S : ℝ) * (dz : ℝ) + (S : ℝ) * r := by
      simp only [denLo, Int.cast_add, Int.cast_mul]; linarith
    have hhi' : (S : ℝ) * (dz : ℝ) + (S : ℝ) * r ≤ (denHi : ℝ) := by
      simp only [denHi, Int.cast_add, Int.cast_mul, Int.cast_one]
      have : (rhoLo : ℝ) + 1 = ((rhoLo + 1 : ℤ) : ℝ) := by push_cast; ring
      linarith
    exact ⟨by linarith, by linarith⟩
  have hSden_pos : (0 : ℝ) < (S : ℝ) * ((dz : ℝ) + r) := lt_of_lt_of_le hdenLo_R hden_bounds.1
  have hdz_r_pos : 0 < (dz : ℝ) + r := by linarith
  have hfrac : (S : ℝ) * ((dx : ℝ) / ((dz : ℝ) + r)) =
      ((S * S * dx : ℤ) : ℝ) / ((S : ℝ) * ((dz : ℝ) + r)) := by
    push_cast; field_simp [hSR.ne', hdz_r_pos.ne']
  unfold FpMem slopeIv
  split_ifs with hdx
  · have hdxR : (0 : ℝ) ≤ (dx : ℝ) := by exact_mod_cast hdx
    have hnum_nn : (0 : ℝ) ≤ ((S * S * dx : ℤ) : ℝ) := by
      push_cast; positivity
    have hlo_ediv : (denHi : ℝ) * (((S * S * dx) / denHi : ℤ) : ℝ) ≤ ((S * S * dx : ℤ) : ℝ) := by
      exact_mod_cast ediv_floor_mul_le denHi (S * S * dx) hdenHi_pos
    have hhi_ediv : ((S * S * dx : ℤ) : ℝ) ≤
        (denLo : ℝ) * ((((S * S * dx + denLo - 1) / denLo : ℤ) : ℝ)) := by
      exact_mod_cast le_ediv_ceil_mul denLo (S * S * dx) hdenLo_pos
    refine ⟨?_, ?_⟩
    · rw [hfrac, le_div_iff₀ hSden_pos]
      have hq_nn : (0 : ℝ) ≤ (((S * S * dx) / denHi : ℤ) : ℝ) := by
        exact_mod_cast Int.ediv_nonneg (mul_nonneg (mul_nonneg hS.le hS.le) hdx) hdenHi_pos.le
      nlinarith [hden_bounds.2, hlo_ediv]
    · rw [hfrac, div_le_iff₀ hSden_pos]
      have hq_nn : (0 : ℝ) ≤ ((((S * S * dx + denLo - 1) / denLo : ℤ) : ℝ)) := by
        exact_mod_cast Int.ediv_nonneg (by
          have : 0 ≤ S * S * dx := mul_nonneg (mul_nonneg hS.le hS.le) hdx
          omega) hdenLo_pos.le
      nlinarith [hden_bounds.1, hhi_ediv]
  · have hdx_neg : 0 < -dx := by omega
    have hfrac_neg : -((S : ℝ) * ((dx : ℝ) / ((dz : ℝ) + r))) =
        ((S * S * (-dx) : ℤ) : ℝ) / ((S : ℝ) * ((dz : ℝ) + r)) := by
      push_cast; field_simp [hSR.ne', hdz_r_pos.ne']
    have hlo_ediv : (denHi : ℝ) * (((S * S * (-dx)) / denHi : ℤ) : ℝ) ≤ ((S * S * (-dx) : ℤ) : ℝ) := by
      exact_mod_cast ediv_floor_mul_le denHi (S * S * (-dx)) hdenHi_pos
    have hhi_ediv : ((S * S * (-dx) : ℤ) : ℝ) ≤
        (denLo : ℝ) * ((((S * S * (-dx) + denLo - 1) / denLo : ℤ) : ℝ)) := by
      exact_mod_cast le_ediv_ceil_mul denLo (S * S * (-dx)) hdenLo_pos
    refine ⟨?_, ?_⟩
    · simp only [Int.cast_neg]
      have hle : -((S : ℝ) * ((dx : ℝ) / ((dz : ℝ) + r))) ≤
          ((((S * S * (-dx) + denLo - 1) / denLo : ℤ) : ℝ)) := by
        rw [hfrac_neg, div_le_iff₀ hSden_pos]
        have hq_nn : (0 : ℝ) ≤ ((((S * S * (-dx) + denLo - 1) / denLo : ℤ) : ℝ)) := by
          exact_mod_cast Int.ediv_nonneg (by
            have : 0 ≤ S * S * (-dx) := mul_nonneg (mul_nonneg hS.le hS.le) hdx_neg.le
            omega) hdenLo_pos.le
        nlinarith [hden_bounds.1, hhi_ediv]
      linarith
    · simp only [Int.cast_neg]
      have hge : (((S * S * (-dx)) / denHi : ℤ) : ℝ) ≤
          -((S : ℝ) * ((dx : ℝ) / ((dz : ℝ) + r))) := by
        rw [hfrac_neg, le_div_iff₀ hSden_pos]
        have hq_nn : (0 : ℝ) ≤ (((S * S * (-dx)) / denHi : ℤ) : ℝ) := by
          exact_mod_cast Int.ediv_nonneg (mul_nonneg (mul_nonneg hS.le hS.le) hdx_neg.le) hdenHi_pos.le
        nlinarith [hden_bounds.2, hlo_ediv]
      linarith

end FpIv

end FixedPointIntervals

section AtiyahDefinitions

def DistinctPoints (n : ℕ) : Type :=
  { x : Fin n → Fin 3 → ℝ // ∀ i j : Fin n, i ≠ j → x i ≠ x j }

noncomputable def atiyahPoly {n : ℕ} (ψ : Fin n → Fin n → Fin 2 → ℂ) (i : Fin n) : Polynomial ℂ :=
  ∏ j ∈ Finset.univ.erase i, (Polynomial.C (ψ i j 0) + Polynomial.C (ψ i j 1) * Polynomial.X)

noncomputable def atiyahMat {n : ℕ} (ψ : Fin n → Fin n → Fin 2 → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i k => (atiyahPoly ψ i).coeff k

def atiyahDen {n : ℕ} (ψ : Fin n → Fin n → Fin 2 → ℂ) : ℂ :=
  ∏ e : { p : Fin n × Fin n // p.1 < p.2 }, omega (ψ e.1.1 e.1.2) (ψ e.1.2 e.1.1)

noncomputable def atiyahDetOfSpinors {n : ℕ} (ψ : Fin n → Fin n → Fin 2 → ℂ) : ℂ :=
  (atiyahMat ψ).det / atiyahDen ψ

noncomputable def atiyahDet {n : ℕ} (x : DistinctPoints n) : ℂ :=
  atiyahDetOfSpinors (fun i j => canonicalSpinor (unitDir (x.1 i) (x.1 j)))

def AtiyahConjecture1Prop : Prop :=
  ∀ (n : ℕ) (_ : 2 ≤ n) (x : DistinctPoints n),
    LinearIndependent ℂ (fun i : Fin n =>
      atiyahPoly (fun u v => canonicalSpinor (unitDir (x.1 u) (x.1 v))) i)

def AtiyahDetNonzeroProp : Prop :=
  ∀ (n : ℕ) (_ : 2 ≤ n) (x : DistinctPoints n), atiyahDet x ≠ 0

def AtiyahSutcliffeConjecture2Prop : Prop :=
  ∀ (n : ℕ) (_ : 2 ≤ n) (x : DistinctPoints n), 1 ≤ ‖atiyahDet x‖

def deletePoint {n : ℕ} (x : DistinctPoints (n + 1)) (k : Fin (n + 1)) : DistinctPoints n :=
  ⟨fun i => x.1 (k.succAbove i),
    fun i j hij => x.2 (k.succAbove i) (k.succAbove j) ((Fin.succAbove_right_injective).ne hij)⟩

def AtiyahSutcliffeConjecture3Prop : Prop :=
  ∀ (m : ℕ) (_ : 2 ≤ m) (x : DistinctPoints (m + 1)),
    (∏ k : Fin (m + 1), ‖atiyahDet (deletePoint x k)‖) ≤ ‖atiyahDet x‖ ^ (m - 1)

def ltSumEquiv (n : ℕ) :
    { p : Fin n × Fin n // p.1 < p.2 } ⊕ { p : Fin n × Fin n // p.1 < p.2 } ≃
      { p : Fin n × Fin n // p.1 ≠ p.2 } where
  toFun
    | .inl e => ⟨e.1, ne_of_lt e.2⟩
    | .inr e => ⟨(e.1.2, e.1.1), ne_of_gt e.2⟩
  invFun p :=
    if h : p.1.1 < p.1.2 then .inl ⟨p.1, h⟩
    else .inr ⟨(p.1.2, p.1.1), lt_of_le_of_ne (not_lt.mp h) p.2.symm⟩
  left_inv x := by
    cases x with
    | inl e => simp [e.2]
    | inr e => simp [not_lt.mpr e.2.le]
  right_inv p := by
    by_cases h : p.1.1 < p.1.2 <;> simp [h]

def offDiagEquiv (n : ℕ) :
    { p : Fin n × Fin n // p.1 ≠ p.2 } ≃ Σ i : Fin n, { j : Fin n // j ∈ Finset.univ.erase i } where
  toFun p := ⟨p.1.1, ⟨p.1.2, Finset.mem_erase.mpr ⟨p.2.symm, Finset.mem_univ _⟩⟩⟩
  invFun q := ⟨(q.1, q.2.1), (Finset.mem_erase.mp q.2.2).1.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma mulVec_eq_self_collinear {v : Fin 3 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1)
    {ψ : Fin 2 → ℂ} (hψ_ne : ψ 0 ≠ 0 ∨ ψ 1 ≠ 0) (hψ_mul : (pauliDot v).mulVec ψ = ψ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ k, ψ k = c * canonicalSpinor v k := by
  have hcan := isPosSpinor_canonicalSpinor hv
  have hom := omega_eq_zero_of_mulVec hcan.2 hψ_mul
  have hcan_nz : canonicalSpinor v 0 ≠ 0 ∨ canonicalSpinor v 1 ≠ 0 := by
    by_contra h
    push Not at h
    have hn := hcan.1
    rw [h.1, h.2] at hn
    norm_num at hn
  have heq : canonicalSpinor v 0 * ψ 1 = canonicalSpinor v 1 * ψ 0 := sub_eq_zero.mp hom
  rcases hcan_nz with h0 | h1
  · refine ⟨ψ 0 / canonicalSpinor v 0, ?_, ?_⟩
    · intro hc
      have hψ0 : ψ 0 = 0 := (div_eq_zero_iff.mp hc).resolve_right h0
      rw [hψ0, mul_zero] at heq
      have hψ1 : ψ 1 = 0 := (mul_eq_zero.mp heq).resolve_left h0
      rcases hψ_ne with h' | h'
      · exact h' hψ0
      · exact h' hψ1
    · intro k; fin_cases k <;> dsimp
      · field_simp [h0]
      · field_simp [h0]; linear_combination heq
  · refine ⟨ψ 1 / canonicalSpinor v 1, ?_, ?_⟩
    · intro hc
      have hψ1 : ψ 1 = 0 := (div_eq_zero_iff.mp hc).resolve_right h1
      rw [hψ1, mul_zero] at heq
      have hψ0 : ψ 0 = 0 := (mul_eq_zero.mp heq.symm).resolve_left h1
      rcases hψ_ne with h' | h'
      · exact h' hψ0
      · exact h' hψ1
    · intro k; fin_cases k <;> dsimp
      · field_simp [h1]; linear_combination -heq
      · field_simp [h1]

theorem atiyahDet_eq_of_posSpinors {n : ℕ} (x : DistinctPoints n)
    (ψ : Fin n → Fin n → Fin 2 → ℂ)
    (hψ_ne : ∀ i j, i ≠ j → ψ i j 0 ≠ 0 ∨ ψ i j 1 ≠ 0)
    (hψ_mul : ∀ i j, i ≠ j → (pauliDot (unitDir (x.1 i) (x.1 j))).mulVec (ψ i j) = ψ i j) :
    atiyahDet x = atiyahDetOfSpinors ψ := by
  let ψ0 := fun i j => canonicalSpinor (unitDir (x.1 i) (x.1 j))
  have hcol : ∀ i j, i ≠ j → ∃ c : ℂ, c ≠ 0 ∧ ∀ k, ψ i j k = c * ψ0 i j k := fun i j hij =>
    mulVec_eq_self_collinear (unitDir_norm_sq (x.2 i j hij)) (hψ_ne i j hij) (hψ_mul i j hij)
  choose c hc_ne hc_eq using fun (p : { p : Fin n × Fin n // p.1 ≠ p.2 }) => hcol p.1.1 p.1.2 p.2
  let cFull : Fin n → Fin n → ℂ := fun i j => if h : i ≠ j then c ⟨(i, j), h⟩ else 1
  have hcFull_ne : ∀ i j, i ≠ j → cFull i j ≠ 0 := by
    intro i j hij; dsimp only [cFull]; split_ifs; exact hc_ne ⟨(i, j), hij⟩
  have hcFull_eq : ∀ i j, i ≠ j → ∀ k, ψ i j k = cFull i j * ψ0 i j k := by
    intro i j hij k; dsimp only [cFull]; split_ifs; exact hc_eq ⟨(i, j), hij⟩ k
  have hpoly : ∀ i, atiyahPoly ψ i =
      Polynomial.C (∏ j ∈ Finset.univ.erase i, cFull i j) * atiyahPoly ψ0 i := by
    intro i
    simp only [atiyahPoly]
    calc
      ∏ j ∈ Finset.univ.erase i, (Polynomial.C (ψ i j 0) + Polynomial.C (ψ i j 1) * Polynomial.X)
        = ∏ j ∈ Finset.univ.erase i,
            (Polynomial.C (cFull i j) * (Polynomial.C (ψ0 i j 0) + Polynomial.C (ψ0 i j 1) * Polynomial.X)) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          rw [hcFull_eq i j hij 0, hcFull_eq i j hij 1]
          simp only [Polynomial.C_mul]; ring
      _ = (∏ j ∈ Finset.univ.erase i, Polynomial.C (cFull i j)) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.C (ψ0 i j 0) + Polynomial.C (ψ0 i j 1) * Polynomial.X) :=
          Finset.prod_mul_distrib
      _ = Polynomial.C (∏ j ∈ Finset.univ.erase i, cFull i j) * atiyahPoly ψ0 i := by
          rw [← map_prod Polynomial.C (fun j => cFull i j)]; rfl
  have hmat : atiyahMat ψ = Matrix.of (fun i k =>
      (∏ j ∈ Finset.univ.erase i, cFull i j) * atiyahMat ψ0 i k) := by
    ext i k
    simp only [atiyahMat, Matrix.of_apply, hpoly i, Polynomial.coeff_C_mul]
  have hdet : (atiyahMat ψ).det =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, cFull i j) * (atiyahMat ψ0).det := by
    rw [hmat, Matrix.det_mul_column]
  have hden : atiyahDen ψ =
      (∏ e : { p : Fin n × Fin n // p.1 < p.2 }, cFull e.1.1 e.1.2 * cFull e.1.2 e.1.1) *
        atiyahDen ψ0 := by
    simp only [atiyahDen]
    calc
      ∏ e : { p : Fin n × Fin n // p.1 < p.2 }, omega (ψ e.1.1 e.1.2) (ψ e.1.2 e.1.1)
        = ∏ e : { p : Fin n × Fin n // p.1 < p.2 },
            ((cFull e.1.1 e.1.2 * cFull e.1.2 e.1.1) * omega (ψ0 e.1.1 e.1.2) (ψ0 e.1.2 e.1.1)) := by
          refine Finset.prod_congr rfl fun e _ => ?_
          have hlt := e.2
          have h0 : ψ e.1.1 e.1.2 = fun k => cFull e.1.1 e.1.2 * ψ0 e.1.1 e.1.2 k :=
            funext (hcFull_eq e.1.1 e.1.2 (ne_of_lt hlt))
          have h1 : ψ e.1.2 e.1.1 = fun k => cFull e.1.2 e.1.1 * ψ0 e.1.2 e.1.1 k :=
            funext (hcFull_eq e.1.2 e.1.1 (ne_of_gt hlt))
          rw [h0, h1, omega_smul]
      _ = (∏ e : { p : Fin n × Fin n // p.1 < p.2 }, cFull e.1.1 e.1.2 * cFull e.1.2 e.1.1) *
            ∏ e : { p : Fin n × Fin n // p.1 < p.2 }, omega (ψ0 e.1.1 e.1.2) (ψ0 e.1.2 e.1.1) :=
          Finset.prod_mul_distrib
  have hprod_eq :
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, cFull i j) =
        ∏ e : { p : Fin n × Fin n // p.1 < p.2 }, cFull e.1.1 e.1.2 * cFull e.1.2 e.1.1 := by
    have hsigma :
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, cFull i j) =
          ∏ q : (Σ i : Fin n, { j : Fin n // j ∈ Finset.univ.erase i }), cFull q.1 q.2.1 := by
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (Finset.prod_coe_sort (Finset.univ.erase i) (fun j => cFull i j)).symm
    calc
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, cFull i j)
        = ∏ q : (Σ i : Fin n, { j : Fin n // j ∈ Finset.univ.erase i }), cFull q.1 q.2.1 := hsigma
      _ = ∏ p : { p : Fin n × Fin n // p.1 ≠ p.2 }, cFull p.1.1 p.1.2 :=
          Fintype.prod_equiv (offDiagEquiv n).symm _ _ fun _ => rfl
      _ = ∏ s : { p : Fin n × Fin n // p.1 < p.2 } ⊕ { p : Fin n × Fin n // p.1 < p.2 },
            cFull (ltSumEquiv n s).1.1 (ltSumEquiv n s).1.2 :=
          (Fintype.prod_equiv (ltSumEquiv n) _ _ fun _ => rfl).symm
      _ = (∏ e : { p : Fin n × Fin n // p.1 < p.2 }, cFull e.1.1 e.1.2) *
            (∏ e : { p : Fin n × Fin n // p.1 < p.2 }, cFull e.1.2 e.1.1) := by
          simp only [Fintype.prod_sum_type, ltSumEquiv]; rfl
      _ = ∏ e : { p : Fin n × Fin n // p.1 < p.2 }, cFull e.1.1 e.1.2 * cFull e.1.2 e.1.1 :=
          Finset.prod_mul_distrib.symm
  have hS_ne : (∏ e : { p : Fin n × Fin n // p.1 < p.2 }, cFull e.1.1 e.1.2 * cFull e.1.2 e.1.1) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun e _ => mul_ne_zero
      (hcFull_ne _ _ (ne_of_lt e.2)) (hcFull_ne _ _ (ne_of_gt e.2))
  have hden0_ne : atiyahDen ψ0 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun e _ => ?_
    have hij := x.2 e.1.1 e.1.2 (ne_of_lt e.2)
    have hpos1 : IsPosSpinor (unitDir (x.1 e.1.1) (x.1 e.1.2)) (ψ0 e.1.1 e.1.2) :=
      isPosSpinor_canonicalSpinor (unitDir_norm_sq hij)
    have hpos2 : IsPosSpinor (fun k => -unitDir (x.1 e.1.1) (x.1 e.1.2) k) (ψ0 e.1.2 e.1.1) := by
      rw [← unitDir_swap]
      exact isPosSpinor_canonicalSpinor (unitDir_norm_sq hij.symm)
    exact omega_opp_ne_zero hpos1 hpos2
  change atiyahDetOfSpinors ψ0 = atiyahDetOfSpinors ψ
  simp only [atiyahDetOfSpinors, hdet, hden, hprod_eq]
  field_simp [hS_ne, hden0_ne]

lemma atiyahDet_den_ne_zero {n : ℕ} (x : DistinctPoints n) :
    atiyahDen (fun i j => canonicalSpinor (unitDir (x.1 i) (x.1 j))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun e _ => ?_
  have hij := x.2 e.1.1 e.1.2 (ne_of_lt e.2)
  have hpos1 := isPosSpinor_canonicalSpinor (unitDir_norm_sq hij)
  have hpos2 : IsPosSpinor (fun k => -unitDir (x.1 e.1.1) (x.1 e.1.2) k)
      (canonicalSpinor (unitDir (x.1 e.1.2) (x.1 e.1.1))) := by
    rw [← unitDir_swap]; exact isPosSpinor_canonicalSpinor (unitDir_norm_sq hij.symm)
  exact omega_opp_ne_zero hpos1 hpos2

lemma natDegree_atiyahPoly_le {n : ℕ} (_hn : 1 ≤ n) (ψ : Fin n → Fin n → Fin 2 → ℂ)
    (i : Fin n) : (atiyahPoly ψ i).natDegree ≤ n - 1 := by
  have hcard : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  unfold atiyahPoly
  calc
    (∏ j ∈ Finset.univ.erase i, (Polynomial.C (ψ i j 0) + Polynomial.C (ψ i j 1) * Polynomial.X)).natDegree
      ≤ ∑ j ∈ Finset.univ.erase i, (Polynomial.C (ψ i j 0) + Polynomial.C (ψ i j 1) * Polynomial.X).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        compute_degree!
    _ = n - 1 := by simp [hcard]

theorem not_linearIndependent_of_atiyahDet_eq_zero {n : ℕ} (hn : 1 ≤ n) (x : DistinctPoints n)
    (h0 : atiyahDet x = 0) :
    ¬ LinearIndependent ℂ (fun i : Fin n =>
      atiyahPoly (fun u v => canonicalSpinor (unitDir (x.1 u) (x.1 v))) i) := by
  let ψ := fun u v => canonicalSpinor (unitDir (x.1 u) (x.1 v))
  have hden := atiyahDet_den_ne_zero x
  have hdet : (atiyahMat ψ).det = 0 := (div_eq_zero_iff.mp h0).resolve_right hden
  have hdetT : (atiyahMat ψ)ᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet
  obtain ⟨w, hw_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  intro hlin
  have hsum : ∑ i : Fin n, w i • atiyahPoly ψ i = 0 := by
    ext k
    change (Polynomial.lcoeff ℂ k) (∑ i : Fin n, w i • atiyahPoly ψ i) = 0
    rw [map_sum]
    simp only [map_smul, Polynomial.lcoeff_apply, smul_eq_mul]
    by_cases hk : k < n
    · have hk' := congr_fun hmul ⟨k, hk⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hk'
      rw [← hk']
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [atiyahMat, mul_comm]
    · have hkge : n - 1 < k := by omega
      refine Finset.sum_eq_zero fun i _ => ?_
      have hdeg : (atiyahPoly ψ i).natDegree < k := lt_of_le_of_lt (natDegree_atiyahPoly_le hn ψ i) hkge
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
  have hw0 := (Fintype.linearIndependent_iff.mp hlin) w hsum
  apply hw_ne
  ext i
  exact hw0 i

end AtiyahDefinitions

section PlanarOrderedReduction

noncomputable def planarSlope {n : ℕ} (p : Fin n → Fin 3 → ℝ) (i j : Fin n) : ℝ :=
  (p j 0 - p i 0) / ((p j 2 - p i 2) + euclidNorm (fun c => p j c - p i c))

noncomputable def planarOrderedSpinor {n : ℕ} (p : Fin n → Fin 3 → ℝ) (i j : Fin n) : Fin 2 → ℂ :=
  if i < j then ![1, (planarSlope p i j : ℂ)]
  else if j < i then ![(-(planarSlope p j i : ℂ)), 1]
  else ![1, 0]

lemma pauliDot_planarOrdered_pos {a b : Fin 3 → ℝ}
    (ha1 : a 1 = 0) (hb1 : b 1 = 0) (hz : a 2 < b 2) :
    let dx := b 0 - a 0
    let dz := b 2 - a 2
    let r := euclidNorm (fun c => b c - a c)
    let c := dx / (dz + r)
    0 < dz + r ∧ (pauliDot (unitDir a b)).mulVec ![1, (c : ℂ)] = ![1, (c : ℂ)] := by
  intro dx dz r c
  have hdz_pos : 0 < dz := sub_pos.mpr hz
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hden_pos : 0 < dz + r := by linarith
  have hne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hz
  have hr_pos : 0 < r := euclidNorm_pos_of_ne hne
  have hr_sq : r ^ 2 = dx ^ 2 + dz ^ 2 := by
    dsimp [r, euclidNorm, dx, dz]
    rw [Real.sq_sqrt (by positivity), ha1, hb1]
    ring
  have hquad : c * (dz + r) = dx := div_mul_cancel₀ dx hden_pos.ne'
  have hc_ident : (1 - c ^ 2) * r = (1 + c ^ 2) * dz := by
    have h1 : (dz + r) ^ 2 * c ^ 2 = dx ^ 2 := by
      calc (dz + r) ^ 2 * c ^ 2 = (c * (dz + r)) ^ 2 := by ring
      _ = dx ^ 2 := by rw [hquad]
    have h2 : dx ^ 2 = r ^ 2 - dz ^ 2 := by linarith [hr_sq]
    have h3 : (dz + r) * ((dz + r) * c ^ 2 - (r - dz)) = 0 := by
      calc (dz + r) * ((dz + r) * c ^ 2 - (r - dz)) = (dz + r) ^ 2 * c ^ 2 - (r ^ 2 - dz ^ 2) := by ring
      _ = 0 := by rw [h1, h2, sub_self]
    have h4 : (dz + r) * c ^ 2 - (r - dz) = 0 := (mul_eq_zero.mp h3).resolve_left hden_pos.ne'
    linarith
  have hrow0 : dz / r + (dx / r) * c = 1 := by
    have hnum : dz + dx * c = r := by
      have h5 : (dz + r) * (dz + dx * c - r) = 0 := by
        have : dx * c = c ^ 2 * (dz + r) := by
          calc dx * c = (c * (dz + r)) * c := by rw [hquad]
          _ = c ^ 2 * (dz + r) := by ring
        calc (dz + r) * (dz + dx * c - r)
          = (dz + r) * (dz - r) + (dz + r) * (dx * c) := by ring
        _ = (dz ^ 2 - r ^ 2) + (dz + r) ^ 2 * c ^ 2 := by rw [this]; ring
        _ = -(dx ^ 2) + dx ^ 2 := by
          have h1' : (dz + r) ^ 2 * c ^ 2 = dx ^ 2 := by
            calc (dz + r) ^ 2 * c ^ 2 = (c * (dz + r)) ^ 2 := by ring
            _ = dx ^ 2 := by rw [hquad]
          have h2' : dz ^ 2 - r ^ 2 = -(dx ^ 2) := by linarith [hr_sq]
          linarith [h1', h2']
        _ = 0 := by ring
      have h6 : dz + dx * c - r = 0 := (mul_eq_zero.mp h5).resolve_left hden_pos.ne'
      linarith
    field_simp [hr_pos.ne']
    exact hnum
  have hrow1 : dx / r - (dz / r) * c = c := by
    have hnum : dx - dz * c = r * c := by
      have h7 : dx = c * (dz + r) := hquad.symm
      linarith
    field_simp [hr_pos.ne']
    exact hnum
  have h0_mul : dz / r * 1 + dx / r * c = 1 := by linarith [hrow0]
  have h1_mul : dx / r * 1 + -(dz / r) * c = c := by linarith [hrow1]
  refine ⟨hden_pos, ?_⟩
  ext k
  have hu0 : unitDir a b 0 = dx / r := rfl
  have hu1 : unitDir a b 1 = 0 := by simp [unitDir, ha1, hb1]
  have hu2 : unitDir a b 2 = dz / r := rfl
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliDot, hu0, hu1, hu2,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_zero, mul_zero, sub_zero, add_zero]
  fin_cases k <;> dsimp
  · exact_mod_cast h0_mul
  · exact_mod_cast h1_mul

lemma pauliDot_planarOrdered_neg {a b : Fin 3 → ℝ}
    (ha1 : a 1 = 0) (hb1 : b 1 = 0) (hz : a 2 < b 2) :
    let dx := b 0 - a 0
    let dz := b 2 - a 2
    let r := euclidNorm (fun c => b c - a c)
    let c := dx / (dz + r)
    (pauliDot (unitDir b a)).mulVec ![-(c : ℂ), 1] = ![-(c : ℂ), 1] := by
  intro dx dz r c
  obtain ⟨_, hpos⟩ := pauliDot_planarOrdered_pos ha1 hb1 hz
  have hneg : (pauliDot (unitDir b a)).mulVec ![-(c : ℂ), 1] =
      -((pauliDot (unitDir a b)).mulVec ![-(c : ℂ), 1]) := by
    rw [unitDir_swap, pauliDot_neg, Matrix.neg_mulVec]
  have hu1 : unitDir a b 1 = 0 := by simp [unitDir, ha1, hb1]
  have h0 := congr_fun hpos 0
  have h1 := congr_fun hpos 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliDot, hu1,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_zero, mul_zero, sub_zero, add_zero] at h0 h1
  rw [hneg]
  ext k
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliDot, hu1,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_zero, mul_zero, sub_zero, add_zero]
  fin_cases k <;> dsimp
  · linear_combination -h1
  · linear_combination h0

noncomputable def planarPoly {n : ℕ} (p : Fin n → Fin 3 → ℝ) (i : Fin n) : Polynomial ℝ :=
  ∏ j ∈ Finset.univ.erase i,
    if j < i then (-Polynomial.C (planarSlope p j i) + Polynomial.X)
    else (1 + Polynomial.C (planarSlope p i j) * Polynomial.X)

noncomputable def planarMat {n : ℕ} (p : Fin n → Fin 3 → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => (planarPoly p i).coeff k

noncomputable def planarDen {n : ℕ} (p : Fin n → Fin 3 → ℝ) : ℝ :=
  ∏ e : { q : Fin n × Fin n // q.1 < q.2 }, (1 + planarSlope p e.1.1 e.1.2 ^ 2)

lemma planarDen_pos {n : ℕ} (p : Fin n → Fin 3 → ℝ) : 0 < planarDen p := by
  refine Finset.prod_pos fun e _ => by positivity

theorem atiyahDet_eq_planarMat_div {n : ℕ} (x : DistinctPoints n)
    (hy : ∀ i, x.1 i 1 = 0) (hz : StrictMono (fun i => x.1 i 2)) :
    atiyahDet x = (((planarMat x.1).det / planarDen x.1 : ℝ) : ℂ) := by
  let ψ := planarOrderedSpinor x.1
  have hne : ∀ i j, i ≠ j → ψ i j 0 ≠ 0 ∨ ψ i j 1 ≠ 0 := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · left; simp [ψ, planarOrderedSpinor, hlt]
    · exact absurd heq hij
    · right; simp [ψ, planarOrderedSpinor, not_lt.mpr hgt.le, hgt]
  have hmul : ∀ i j, i ≠ j → (pauliDot (unitDir (x.1 i) (x.1 j))).mulVec (ψ i j) = ψ i j := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · simp only [ψ, planarOrderedSpinor, hlt, ↓reduceIte]
      exact (pauliDot_planarOrdered_pos (hy i) (hy j) (hz hlt)).2
    · exact absurd heq hij
    · simp only [ψ, planarOrderedSpinor, not_lt.mpr hgt.le, hgt, ↓reduceIte]
      exact pauliDot_planarOrdered_neg (hy j) (hy i) (hz hgt)
  rw [atiyahDet_eq_of_posSpinors x ψ hne hmul]
  have hpoly : ∀ i, atiyahPoly ψ i = (planarPoly x.1 i).map (algebraMap ℝ ℂ) := by
    intro i
    simp only [atiyahPoly, planarPoly, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hij : j ≠ i := (Finset.mem_erase.mp hj).1
    rcases lt_trichotomy j i with hji | heq | hij_lt
    · have hnot : ¬ (i < j) := not_lt.mpr hji.le
      simp only [ψ, planarOrderedSpinor, hnot, hji, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Polynomial.map_add, Polynomial.map_neg, Polynomial.map_C,
        Polynomial.map_X, Polynomial.C_neg, Polynomial.C_1, Complex.coe_algebraMap]
      ring
    · exact absurd heq hij
    · simp only [ψ, planarOrderedSpinor, hij_lt, ↓reduceIte, not_lt.mpr hij_lt.le,
        Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.map_add, Polynomial.map_one,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.C_1,
        Complex.coe_algebraMap]
  have hmat : atiyahMat ψ = (planarMat x.1).map Complex.ofRealHom := by
    ext i k
    simp only [atiyahMat, planarMat, Matrix.map_apply, hpoly i, Polynomial.coeff_map,
      Complex.coe_algebraMap]
    rfl
  have hdet : (atiyahMat ψ).det = ((planarMat x.1).det : ℂ) := by
    rw [hmat]
    exact (RingHom.map_det Complex.ofRealHom (planarMat x.1)).symm
  have hden : atiyahDen ψ = (planarDen x.1 : ℂ) := by
    simp only [atiyahDen, planarDen, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    have hlt := e.2
    have hnot : ¬ (e.1.2 < e.1.1) := not_lt.mpr hlt.le
    simp only [ψ, planarOrderedSpinor, hlt, hnot, ↓reduceIte, omega, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
    ring
  simp only [atiyahDetOfSpinors, hdet, hden, Complex.ofReal_div]

noncomputable def planarPath {n : ℕ} (ptsX ptsZ : Fin n → ℤ)
    (hz : StrictMono ptsZ) (s : ℝ) : DistinctPoints n :=
  ⟨fun i => ![s * (ptsX i : ℝ), 0, (ptsZ i : ℝ)], fun i j hij => by
    intro heq
    have hz_eq : (ptsZ i : ℝ) = (ptsZ j : ℝ) := congr_fun heq 2
    have hzi : ptsZ i = ptsZ j := Int.cast_injective hz_eq
    exact hij (hz.injective hzi)⟩

lemma planarPath_zero_eq_one {n : ℕ} (ptsX ptsZ : Fin n → ℤ) (hz : StrictMono ptsZ) :
    atiyahDet (planarPath ptsX ptsZ hz 0) = 1 := by
  have hy : ∀ i, (planarPath ptsX ptsZ hz 0).1 i 1 = 0 := fun _ => rfl
  have hz' : StrictMono (fun i => (planarPath ptsX ptsZ hz 0).1 i 2) :=
    fun _ _ h => Int.cast_lt.mpr (hz h)
  rw [atiyahDet_eq_planarMat_div _ hy hz']
  have hslope : ∀ i j, planarSlope (planarPath ptsX ptsZ hz 0).1 i j = 0 := by
    intro i j; simp [planarSlope, planarPath]
  have hpoly : ∀ i, planarPoly (planarPath ptsX ptsZ hz 0).1 i = Polynomial.X ^ i.val := by
    intro i
    have hprod : planarPoly (planarPath ptsX ptsZ hz 0).1 i =
        ∏ j ∈ Finset.univ.erase i, if j < i then Polynomial.X else (1 : Polynomial ℝ) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [hslope]
    rw [hprod]
    have hsplit : (Finset.univ.erase i).filter (· < i) = (Finset.univ : Finset (Fin n)).filter (· < i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
    calc
      (∏ j ∈ Finset.univ.erase i, if j < i then Polynomial.X else (1 : Polynomial ℝ))
        = ∏ j ∈ (Finset.univ.erase i).filter (· < i), Polynomial.X := by
          rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i) (· < i)]
          have h1 : ∏ j ∈ (Finset.univ.erase i).filter (· < i),
              (if j < i then Polynomial.X else (1 : Polynomial ℝ)) =
              ∏ _j ∈ (Finset.univ.erase i).filter (· < i), Polynomial.X :=
            Finset.prod_congr rfl fun j hj => by
              have hlt := (Finset.mem_filter.mp hj).2
              simp [hlt]
          have h2 : ∏ j ∈ (Finset.univ.erase i).filter (fun j => ¬ j < i),
              (if j < i then Polynomial.X else (1 : Polynomial ℝ)) = 1 :=
            Finset.prod_eq_one fun j hj => by
              have hnot := (Finset.mem_filter.mp hj).2
              simp [hnot]
          rw [h1, h2, mul_one]
      _ = ∏ _j ∈ (Finset.univ : Finset (Fin n)).filter (· < i), Polynomial.X := by rw [hsplit]
      _ = Polynomial.X ^ ((Finset.univ : Finset (Fin n)).filter (· < i)).card := Finset.prod_const _
      _ = Polynomial.X ^ i.val := by
          congr 1
          have hcard : ((Finset.univ : Finset (Fin n)).filter (· < i)).card = i.val := by
            have hbi : (Finset.univ : Finset (Fin n)).filter (· < i) =
                Finset.image (fun k : Fin i.val => ⟨k.1, lt_trans k.2 i.2⟩) Finset.univ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
              · rintro ⟨k, rfl⟩; exact k.2
            rw [hbi, Finset.card_image_of_injective _ (fun a b h => by ext; simpa using congr_arg Fin.val h),
              Finset.card_fin]
          exact hcard
  have hmat : planarMat (planarPath ptsX ptsZ hz 0).1 = 1 := by
    ext i k
    simp only [planarMat, hpoly i, Polynomial.coeff_X_pow, Matrix.one_apply]
    by_cases h : k.1 = i.1
    · have hik : i = k := Fin.ext h.symm
      simp [h, hik]
    · have hik : i ≠ k := fun he => h (by subst he; rfl)
      simp [h, hik]
  have hden : planarDen (planarPath ptsX ptsZ hz 0).1 = 1 := by
    simp [planarDen, hslope]
  simp [hmat, hden]

lemma continuous_planarPath_re {n : ℕ} (ptsX ptsZ : Fin n → ℤ) (hz : StrictMono ptsZ) :
    Continuous (fun s => (atiyahDet (planarPath ptsX ptsZ hz s)).re) := by
  have heq : (fun s => (atiyahDet (planarPath ptsX ptsZ hz s)).re) =
      fun s => (planarMat (planarPath ptsX ptsZ hz s).1).det /
        planarDen (planarPath ptsX ptsZ hz s).1 := by
    ext s
    have hy : ∀ i, (planarPath ptsX ptsZ hz s).1 i 1 = 0 := fun _ => rfl
    have hz' : StrictMono (fun i => (planarPath ptsX ptsZ hz s).1 i 2) :=
      fun _ _ h => Int.cast_lt.mpr (hz h)
    rw [atiyahDet_eq_planarMat_div _ hy hz']
    rfl
  rw [heq]
  have hslope_cont : ∀ i j, i < j → Continuous (fun s => planarSlope (planarPath ptsX ptsZ hz s).1 i j) := by
    intro i j hij
    have hdz : (0 : ℝ) < (ptsZ j : ℝ) - (ptsZ i : ℝ) := sub_pos.mpr (Int.cast_lt.mpr (hz hij))
    unfold planarSlope planarPath euclidNorm
    refine Continuous.div ?_ ?_ fun s => ?_
    · continuity
    · continuity
    · change ((ptsZ j : ℝ) - (ptsZ i : ℝ)) +
          Real.sqrt ((s * (ptsX j : ℝ) - s * (ptsX i : ℝ)) ^ 2 + ((0 : ℝ) - 0) ^ 2 +
            ((ptsZ j : ℝ) - (ptsZ i : ℝ)) ^ 2) ≠ 0
      have hr : 0 ≤ Real.sqrt ((s * (ptsX j : ℝ) - s * (ptsX i : ℝ)) ^ 2 + ((0 : ℝ) - 0) ^ 2 +
          ((ptsZ j : ℝ) - (ptsZ i : ℝ)) ^ 2) := Real.sqrt_nonneg _
      linarith [hr, hdz]
  have hpoly_cont : ∀ i k, Continuous (fun s => ((planarPoly (planarPath ptsX ptsZ hz s).1 i).coeff k)) := by
    have hfin : ∀ (S : Finset (Fin n)) (i : Fin n), (∀ j ∈ S, j ≠ i) →
        ∀ k, Continuous (fun s => (∏ j ∈ S,
          if j < i then (-Polynomial.C (planarSlope (planarPath ptsX ptsZ hz s).1 j i) + Polynomial.X)
          else (1 + Polynomial.C (planarSlope (planarPath ptsX ptsZ hz s).1 i j) * Polynomial.X)).coeff k) := by
      intro S i hSi
      induction S using Finset.induction_on with
      | empty => intro k; simp only [Finset.prod_empty, Polynomial.coeff_one]; exact continuous_const
      | @insert a S ha ih =>
        intro k
        have ha_ne : a ≠ i := hSi a (Finset.mem_insert_self a S)
        have hS' : ∀ j ∈ S, j ≠ i := fun j hj => hSi j (Finset.mem_insert_of_mem hj)
        have hfac : ∀ m, Continuous (fun s =>
            (if a < i then (-Polynomial.C (planarSlope (planarPath ptsX ptsZ hz s).1 a i) + Polynomial.X)
             else (1 + Polynomial.C (planarSlope (planarPath ptsX ptsZ hz s).1 i a) * Polynomial.X)).coeff m) := by
          intro m
          by_cases hlt : a < i
          · simp only [hlt, ↓reduceIte, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C,
              Polynomial.coeff_X]
            by_cases hm0 : m = 0
            · simp [hm0]; exact hslope_cont a i hlt
            · simp [hm0]; exact continuous_const
          · have hgt : i < a := lt_of_le_of_ne (not_lt.mp hlt) ha_ne.symm
            simp only [hlt, ↓reduceIte, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
            by_cases hm1 : m = 1
            · simpa [hm1] using hslope_cont i a hgt
            · simp [hm1]; exact continuous_const
        have hprod_rw : (fun s => (∏ j ∈ insert a S,
            if j < i then (-Polynomial.C (planarSlope (planarPath ptsX ptsZ hz s).1 j i) + Polynomial.X)
            else (1 + Polynomial.C (planarSlope (planarPath ptsX ptsZ hz s).1 i j) * Polynomial.X)).coeff k) =
            fun s => ∑ xy ∈ Finset.HasAntidiagonal.antidiagonal k,
              (if a < i then (-Polynomial.C (planarSlope (planarPath ptsX ptsZ hz s).1 a i) + Polynomial.X)
               else (1 + Polynomial.C (planarSlope (planarPath ptsX ptsZ hz s).1 i a) * Polynomial.X)).coeff xy.1 *
              (∏ j ∈ S, if j < i then (-Polynomial.C (planarSlope (planarPath ptsX ptsZ hz s).1 j i) + Polynomial.X)
               else (1 + Polynomial.C (planarSlope (planarPath ptsX ptsZ hz s).1 i j) * Polynomial.X)).coeff xy.2 := by
          ext s; rw [Finset.prod_insert ha, Polynomial.coeff_mul]
        rw [hprod_rw]
        have hxy : ∀ xy ∈ Finset.HasAntidiagonal.antidiagonal k,
            Continuous fun s =>
              (if a < i then (-Polynomial.C (planarSlope (planarPath ptsX ptsZ hz s).1 a i) + Polynomial.X)
               else (1 + Polynomial.C (planarSlope (planarPath ptsX ptsZ hz s).1 i a) * Polynomial.X)).coeff xy.1 *
              (∏ j ∈ S, if j < i then (-Polynomial.C (planarSlope (planarPath ptsX ptsZ hz s).1 j i) + Polynomial.X)
               else (1 + Polynomial.C (planarSlope (planarPath ptsX ptsZ hz s).1 i j) * Polynomial.X)).coeff xy.2 :=
          fun xy _ => (hfac xy.1).mul (ih hS' xy.2)
        fun_prop
    intro i k
    exact hfin (Finset.univ.erase i) i (fun j hj => (Finset.mem_erase.mp hj).1) k
  refine Continuous.div ?_ ?_ fun s => (planarDen_pos _).ne'
  · refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun k => hpoly_cont i k.1)
  · change Continuous fun s => ∏ e : { q : Fin n × Fin n // q.1 < q.2 },
        (1 + planarSlope (planarPath ptsX ptsZ hz s).1 e.1.1 e.1.2 ^ 2)
    have hterm : ∀ e : { q : Fin n × Fin n // q.1 < q.2 },
        Continuous fun s => 1 + planarSlope (planarPath ptsX ptsZ hz s).1 e.1.1 e.1.2 ^ 2 :=
      fun e => continuous_const.add ((hslope_cont e.1.1 e.1.2 e.2).pow 2)
    fun_prop

end PlanarOrderedReduction

section BandedAxialElimination

def splitFinEquiv (a b : ℕ) : (Fin a ⊕ Fin 2) ⊕ Fin b ≃ Fin (a + 2 + b) where
  toFun
    | .inl (.inl i) => ⟨i.1, by omega⟩
    | .inl (.inr m) => ⟨a + m.1, by omega⟩
    | .inr j => ⟨a + 2 + j.1, by omega⟩
  invFun k :=
    if h1 : k.1 < a then .inl (.inl ⟨k.1, h1⟩)
    else if h2 : k.1 < a + 2 then .inl (.inr ⟨k.1 - a, by omega⟩)
    else .inr ⟨k.1 - (a + 2), by omega⟩
  left_inv x := by
    rcases x with (i | m) | j
    · simp [i.2]
    · have hm : ¬ a + m.1 < a := by omega
      have hm2 : a + m.1 < a + 2 := by omega
      simp [hm, hm2]
    · have hj1 : ¬ a + 2 + j.1 < a := by omega
      have hj2 : ¬ a + 2 + j.1 < a + 2 := by omega
      simp [hj1, hj2]
  right_inv k := by
    by_cases h1 : k.1 < a
    · simp [h1]
    · by_cases h2 : k.1 < a + 2
      · simp [h1, h2]; ext; dsimp; omega
      · simp [h1, h2]; ext; dsimp; omega

theorem det_eq_two_by_two_of_banded {a b : ℕ} (M : Matrix (Fin (a + 2 + b)) (Fin (a + 2 + b)) ℝ)
    (hL_diag : ∀ i : Fin a, M ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ = 1)
    (hL_zero : ∀ i j : Fin a, j < i → M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = 0)
    (hM_zeroL : ∀ (m : Fin 2) (j : Fin a), M ⟨a + m.1, by omega⟩ ⟨j.1, by omega⟩ = 0)
    (hM_zeroU : ∀ (m : Fin 2) (j : Fin b), M ⟨a + m.1, by omega⟩ ⟨a + 2 + j.1, by omega⟩ = 0)
    (hU_diag : ∀ j : Fin b, M ⟨a + 2 + j.1, by omega⟩ ⟨a + 2 + j.1, by omega⟩ = 1)
    (hU_zero : ∀ i j : Fin b, i < j → M ⟨a + 2 + i.1, by omega⟩ ⟨a + 2 + j.1, by omega⟩ = 0)
    (hLU_zero : ∀ (i : Fin a) (j : Fin b), M ⟨i.1, by omega⟩ ⟨a + 2 + j.1, by omega⟩ = 0) :
    M.det =
      M ⟨a, by omega⟩ ⟨a, by omega⟩ * M ⟨a + 1, by omega⟩ ⟨a + 1, by omega⟩ -
      M ⟨a, by omega⟩ ⟨a + 1, by omega⟩ * M ⟨a + 1, by omega⟩ ⟨a, by omega⟩ := by
  let e := splitFinEquiv a b
  let N := Matrix.reindex e.symm e.symm M
  have hdetN : N.det = M.det := Matrix.det_reindex_self e.symm M
  let A_L : Matrix (Fin a) (Fin a) ℝ := fun i j => M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  let B_L : Matrix (Fin a) (Fin 2) ℝ := fun i m => M ⟨i.1, by omega⟩ ⟨a + m.1, by omega⟩
  let D_M : Matrix (Fin 2) (Fin 2) ℝ := fun m₁ m₂ => M ⟨a + m₁.1, by omega⟩ ⟨a + m₂.1, by omega⟩
  let C_U : Matrix (Fin b) (Fin a ⊕ Fin 2) ℝ := fun j x => match x with
    | .inl i => M ⟨a + 2 + j.1, by omega⟩ ⟨i.1, by omega⟩
    | .inr m => M ⟨a + 2 + j.1, by omega⟩ ⟨a + m.1, by omega⟩
  let D_U : Matrix (Fin b) (Fin b) ℝ := fun i j => M ⟨a + 2 + i.1, by omega⟩ ⟨a + 2 + j.1, by omega⟩
  let TL : Matrix (Fin a ⊕ Fin 2) (Fin a ⊕ Fin 2) ℝ := Matrix.fromBlocks A_L B_L 0 D_M
  have hN_eq : N = Matrix.fromBlocks TL 0 C_U D_U := by
    ext r c
    rcases r with (i | m₁) | j₁
    · rcases c with (j | m₂) | j₂
      · dsimp [N, Matrix.reindex_apply, e, splitFinEquiv, TL, Matrix.fromBlocks, A_L]
      · dsimp [N, Matrix.reindex_apply, e, splitFinEquiv, TL, Matrix.fromBlocks, B_L]
      · dsimp [N, Matrix.reindex_apply, e, splitFinEquiv, Matrix.fromBlocks]
        exact hLU_zero i j₂
    · rcases c with (j | m₂) | j₂
      · dsimp [N, Matrix.reindex_apply, e, splitFinEquiv, TL, Matrix.fromBlocks]
        exact hM_zeroL m₁ j
      · dsimp [N, Matrix.reindex_apply, e, splitFinEquiv, TL, Matrix.fromBlocks, D_M]
      · dsimp [N, Matrix.reindex_apply, e, splitFinEquiv, Matrix.fromBlocks]
        exact hM_zeroU m₁ j₂
    · rcases c with (j | m₂) | j₂
      · dsimp [N, Matrix.reindex_apply, e, splitFinEquiv, Matrix.fromBlocks, C_U]
      · dsimp [N, Matrix.reindex_apply, e, splitFinEquiv, Matrix.fromBlocks, C_U]
      · dsimp [N, Matrix.reindex_apply, e, splitFinEquiv, Matrix.fromBlocks, D_U]
  have hAL_tri : A_L.IsUpperTriangular := fun i j hij => hL_zero i j hij
  have hAL_det : A_L.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hAL_tri]
    exact Finset.prod_eq_one fun i _ => hL_diag i
  have hDU_tri : D_U.IsLowerTriangular := fun i j hij => hU_zero i j hij
  have hDU_det : D_U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular D_U hDU_tri]
    exact Finset.prod_eq_one fun j _ => hU_diag j
  rw [← hdetN, hN_eq, Matrix.det_fromBlocks_zero₁₂, show TL.det = A_L.det * D_M.det from
    Matrix.det_fromBlocks_zero₂₁ A_L B_L D_M, hAL_det, hDU_det, one_mul, mul_one]
  rw [Matrix.det_fin_two]
  simp [D_M]

end BandedAxialElimination

section ListPolyAndDet

noncomputable def evalListR : List ℝ → Polynomial ℝ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * evalListR cs

lemma coeff_evalListR (ps : List ℝ) (k : ℕ) : (evalListR ps).coeff k = ps.getD k 0 := by
  induction ps generalizing k with
  | nil => simp [evalListR]
  | cons c cs ih =>
    cases k with
    | zero => simp [evalListR]
    | succ k => simp [evalListR, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, ih]

def scaleListR (s : ℝ) : List ℝ → List ℝ
  | [] => []
  | c :: cs => (s * c) :: scaleListR s cs

def addListR : List ℝ → List ℝ → List ℝ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addListR as bs

def mulLinListR (a b : ℝ) (ps : List ℝ) : List ℝ :=
  addListR (scaleListR a ps) (0 :: scaleListR b ps)

lemma evalListR_scaleListR (s : ℝ) (ps : List ℝ) :
    evalListR (scaleListR s ps) = Polynomial.C s * evalListR ps := by
  induction ps with
  | nil => simp [scaleListR, evalListR]
  | cons c cs ih =>
    simp only [scaleListR, evalListR, map_mul, ih]
    ring

lemma evalListR_addListR (as bs : List ℝ) :
    evalListR (addListR as bs) = evalListR as + evalListR bs := by
  induction as generalizing bs with
  | nil => simp [addListR, evalListR]
  | cons a as ih =>
    cases bs with
    | nil => simp [addListR, evalListR]
    | cons b bs =>
      simp only [addListR, evalListR, map_add, ih]
      ring

lemma evalListR_mulLinListR (a b : ℝ) (ps : List ℝ) :
    evalListR (mulLinListR a b ps) = evalListR ps * (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
  unfold mulLinListR
  rw [evalListR_addListR, evalListR_scaleListR]
  simp only [evalListR, map_zero, zero_add, evalListR_scaleListR]
  ring

def ListFpMem (S : ℤ) (ivs : List FpIv) (rs : List ℝ) : Prop :=
  ∀ k : ℕ, FpIv.FpMem S (ivs.getD k FpIv.zero) (rs.getD k 0)

lemma fpMem_zero_eq_zero {S : ℤ} (hS : 0 < S) {x : ℝ}
    (hx : FpIv.FpMem S FpIv.zero x) : x = 0 := by
  have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have h0 : (S : ℝ) * x = 0 := by
    simp only [FpIv.FpMem, FpIv.zero, Int.cast_zero] at hx
    linarith
  exact (mul_eq_zero.mp h0).resolve_left hSR

lemma fpIv_add_zero_left (a : FpIv) : FpIv.add FpIv.zero a = a := by
  cases a; simp [FpIv.add, FpIv.zero]

lemma fpIv_add_zero_right (a : FpIv) : FpIv.add a FpIv.zero = a := by
  cases a; simp [FpIv.add, FpIv.zero]

lemma getD_scaleListR (s : ℝ) (ps : List ℝ) (k : ℕ) :
    (scaleListR s ps).getD k 0 = s * ps.getD k 0 := by
  induction ps generalizing k with
  | nil => simp [scaleListR]
  | cons c cs ih =>
    cases k with
    | zero => simp [scaleListR]
    | succ k => rw [scaleListR, List.getD_cons_succ, List.getD_cons_succ, ih]

lemma getD_addListR (as bs : List ℝ) (k : ℕ) :
    (addListR as bs).getD k 0 = as.getD k 0 + bs.getD k 0 := by
  induction as generalizing bs k with
  | nil => simp [addListR]
  | cons a as ih =>
    cases bs with
    | nil => simp [addListR]
    | cons b bs =>
      cases k with
      | zero => simp [addListR]
      | succ k => rw [addListR, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, ih]

def scaleListIv (S : ℤ) (c : FpIv) : List FpIv → List FpIv
  | [] => []
  | iv :: ivs => FpIv.mulFp S c iv :: scaleListIv S c ivs

def addListIv : List FpIv → List FpIv → List FpIv
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => FpIv.add a b :: addListIv as bs

def mulLinListIv (S : ℤ) (f0 f1 : FpIv) (ivs : List FpIv) : List FpIv :=
  addListIv (scaleListIv S f0 ivs) (FpIv.zero :: scaleListIv S f1 ivs)

lemma getD_addListIv (as bs : List FpIv) (k : ℕ) :
    (addListIv as bs).getD k FpIv.zero = FpIv.add (as.getD k FpIv.zero) (bs.getD k FpIv.zero) := by
  induction as generalizing bs k with
  | nil => simp [addListIv, fpIv_add_zero_left]
  | cons a as ih =>
    cases bs with
    | nil => simp [addListIv, fpIv_add_zero_right]
    | cons b bs =>
      cases k with
      | zero => simp [addListIv]
      | succ k => rw [addListIv, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, ih]

lemma scaleListIv_mem {S : ℤ} (hS : 0 < S) {cIv : FpIv} {c : ℝ}
    (hc : FpIv.FpMem S cIv c) {ivs : List FpIv} {ps : List ℝ} (hps : ListFpMem S ivs ps) :
    ListFpMem S (scaleListIv S cIv ivs) (scaleListR c ps) := by
  induction ivs generalizing ps with
  | nil =>
    intro k
    have hk := hps k
    rw [List.getD_nil] at hk
    rw [getD_scaleListR, fpMem_zero_eq_zero hS hk, mul_zero, scaleListIv, List.getD_nil]
    exact FpIv.zero_mem S
  | cons iv ivs ih =>
    intro k
    cases k with
    | zero =>
      rw [getD_scaleListR, scaleListIv, List.getD_cons_zero]
      exact FpIv.mulFp_mem hS hc (by simpa using hps 0)
    | succ k =>
      have hps_tail : ListFpMem S ivs (ps.drop 1) := by
        intro m
        have hm := hps (m + 1)
        rw [List.getD_cons_succ] at hm
        cases ps with
        | nil => simpa using hm
        | cons _ _ => simpa using hm
      have hsub := ih hps_tail k
      rw [getD_scaleListR] at hsub ⊢
      rw [scaleListIv, List.getD_cons_succ]
      have hdrop : (ps.drop 1).getD k 0 = ps.getD (k + 1) 0 := by
        cases ps with
        | nil => simp
        | cons _ _ => simp
      simpa [hdrop] using hsub

lemma addListIv_mem {S : ℤ} {asIv bsIv : List FpIv} {asR bsR : List ℝ}
    (ha : ListFpMem S asIv asR) (hb : ListFpMem S bsIv bsR) :
    ListFpMem S (addListIv asIv bsIv) (addListR asR bsR) := by
  intro k
  rw [getD_addListIv, getD_addListR]
  exact FpIv.add_mem (ha k) (hb k)

lemma mulLinListIv_mem {S : ℤ} (hS : 0 < S) {f0Iv f1Iv : FpIv} {f0 f1 : ℝ}
    (hf0 : FpIv.FpMem S f0Iv f0) (hf1 : FpIv.FpMem S f1Iv f1)
    {ivs : List FpIv} {ps : List ℝ} (hps : ListFpMem S ivs ps) :
    ListFpMem S (mulLinListIv S f0Iv f1Iv ivs) (mulLinListR f0 f1 ps) := by
  refine addListIv_mem (scaleListIv_mem hS hf0 hps) ?_
  intro k
  cases k with
  | zero => simp [FpIv.zero_mem S]
  | succ k =>
    rw [List.getD_cons_succ, List.getD_cons_succ]
    exact scaleListIv_mem hS hf1 hps k

noncomputable def factorPolyR {n : ℕ} (c : Fin n → Fin n → ℝ) (i j : Fin n) : Polynomial ℝ :=
  if j < i then (-Polynomial.C (c j i) + Polynomial.X)
  else (1 + Polynomial.C (c i j) * Polynomial.X)

def stepPolyR {n : ℕ} (c : Fin n → Fin n → ℝ) (i : Fin n) (ps : List ℝ) (j : Fin n) : List ℝ :=
  if j = i then ps
  else if j < i then mulLinListR (-(c j i)) 1 ps
  else mulLinListR 1 (c i j) ps

def polyListR {n : ℕ} (c : Fin n → Fin n → ℝ) (i : Fin n) : List ℝ :=
  (List.finRange n).foldl (stepPolyR c i) [1]

def stepPolyIv {n : ℕ} (S : ℤ) (cIv : Fin n → Fin n → FpIv) (i : Fin n)
    (ivs : List FpIv) (j : Fin n) : List FpIv :=
  if j = i then ivs
  else if j < i then mulLinListIv S (FpIv.neg (cIv j i)) (FpIv.ofInt S 1) ivs
  else mulLinListIv S (FpIv.ofInt S 1) (cIv i j) ivs

def polyListIv {n : ℕ} (S : ℤ) (cIv : Fin n → Fin n → FpIv) (i : Fin n) : List FpIv :=
  (List.finRange n).foldl (stepPolyIv S cIv i) [FpIv.ofInt S 1]

lemma foldl_stepPolyR_eq {n : ℕ} (c : Fin n → Fin n → ℝ) (i : Fin n)
    (l : List (Fin n)) (ps : List ℝ) :
    evalListR (l.foldl (stepPolyR c i) ps) =
      evalListR ps * (l.map fun j => if j = i then 1 else factorPolyR c i j).prod := by
  induction l generalizing ps with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]
    by_cases hji : j = i
    · simp [stepPolyR, hji]
    · by_cases hlt : j < i
      · have hfac : (if j = i then (1 : Polynomial ℝ) else factorPolyR c i j) =
            Polynomial.C (-(c j i)) + Polynomial.C 1 * Polynomial.X := by
          simp [factorPolyR, hji, hlt]
        have hstep : stepPolyR c i ps j = mulLinListR (-(c j i)) 1 ps := by
          simp [stepPolyR, hji, hlt]
        rw [hstep, evalListR_mulLinListR, hfac]
        ring
      · have hfac : (if j = i then (1 : Polynomial ℝ) else factorPolyR c i j) =
            Polynomial.C 1 + Polynomial.C (c i j) * Polynomial.X := by
          simp [factorPolyR, hji, hlt]
        have hstep : stepPolyR c i ps j = mulLinListR 1 (c i j) ps := by
          simp [stepPolyR, hji, hlt]
        rw [hstep, evalListR_mulLinListR, hfac]
        ring

lemma evalListR_polyListR_eq_planarPoly {n : ℕ} (p : Fin n → Fin 3 → ℝ) (i : Fin n) :
    evalListR (polyListR (planarSlope p) i) = planarPoly p i := by
  unfold polyListR
  rw [foldl_stepPolyR_eq]
  have h1 : evalListR ([1] : List ℝ) = 1 := by simp [evalListR]
  rw [h1, one_mul]
  have hlist :
      ((List.finRange n).map fun j => if j = i then (1 : Polynomial ℝ) else factorPolyR (planarSlope p) i j).prod =
        ∏ j : Fin n, if j = i then (1 : Polynomial ℝ) else factorPolyR (planarSlope p) i j := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe]
    exact (Finset.prod_eq_multiset_prod Finset.univ _).symm
  rw [hlist]
  have hsplit :
      (∏ j : Fin n, if j = i then (1 : Polynomial ℝ) else factorPolyR (planarSlope p) i j) =
        (if i = i then (1 : Polynomial ℝ) else factorPolyR (planarSlope p) i i) *
          ∏ j ∈ Finset.univ.erase i,
            if j = i then (1 : Polynomial ℝ) else factorPolyR (planarSlope p) i j :=
    (Finset.mul_prod_erase Finset.univ
      (fun j => if j = i then (1 : Polynomial ℝ) else factorPolyR (planarSlope p) i j)
      (Finset.mem_univ i)).symm
  rw [hsplit]
  simp only [↓reduceIte, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hij : j ≠ i := (Finset.mem_erase.mp hj).1
  simp only [hij, ↓reduceIte, factorPolyR]

lemma polyListIv_mem {n : ℕ} {S : ℤ} (hS : 0 < S)
    {cIv : Fin n → Fin n → FpIv} {c : Fin n → Fin n → ℝ}
    (hc : ∀ i j : Fin n, i < j → FpIv.FpMem S (cIv i j) (c i j))
    (i : Fin n) :
    ListFpMem S (polyListIv S cIv i) (polyListR c i) := by
  have hinit : ListFpMem S [FpIv.ofInt S 1] [1] := by
    intro k
    cases k with
    | zero => simpa using FpIv.ofInt_mem S 1
    | succ k => simp [FpIv.zero_mem S]
  have hfold : ∀ (l : List (Fin n)) (ivs : List FpIv) (ps : List ℝ),
      ListFpMem S ivs ps →
      ListFpMem S (l.foldl (stepPolyIv S cIv i) ivs) (l.foldl (stepPolyR c i) ps) := by
    intro l
    induction l with
    | nil => intro ivs ps h; exact h
    | cons j js ih =>
      intro ivs ps h
      apply ih
      by_cases hji : j = i
      · simp [stepPolyIv, stepPolyR, hji, h]
      · by_cases hlt : j < i
        · simp only [stepPolyIv, stepPolyR, hji, hlt, ↓reduceIte]
          exact mulLinListIv_mem hS (FpIv.neg_mem (hc j i hlt))
            (by simpa using FpIv.ofInt_mem S 1) h
        · have hij : i < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hji)
          simp only [stepPolyIv, stepPolyR, hji, hlt, ↓reduceIte]
          exact mulLinListIv_mem hS (by simpa using FpIv.ofInt_mem S 1) (hc i j hij) h
  exact hfold (List.finRange n) [FpIv.ofInt S 1] [1] hinit

lemma planarMat_mem_of_polyListIv {n : ℕ} {S : ℤ} (hS : 0 < S)
    {p : Fin n → Fin 3 → ℝ} {cIv : Fin n → Fin n → FpIv}
    (hc : ∀ i j : Fin n, i < j → FpIv.FpMem S (cIv i j) (planarSlope p i j))
    (i k : Fin n) :
    FpIv.FpMem S ((polyListIv S cIv i).getD k.1 FpIv.zero) (planarMat p i k) := by
  have hcoeff : planarMat p i k = (polyListR (planarSlope p) i).getD k.1 0 := by
    unfold planarMat
    rw [← evalListR_polyListR_eq_planarPoly, coeff_evalListR]
  rw [hcoeff]
  exact polyListIv_mem hS hc i k.1

def sumFinIv : ∀ {m : ℕ}, (Fin m → FpIv) → FpIv
  | 0, _ => FpIv.zero
  | _ + 1, f => FpIv.add (f 0) (sumFinIv fun j => f j.succ)

lemma sumFinIv_mem {S : ℤ} : ∀ {m : ℕ} {fIv : Fin m → FpIv} {f : Fin m → ℝ},
    (∀ j, FpIv.FpMem S (fIv j) (f j)) → FpIv.FpMem S (sumFinIv fIv) (∑ j : Fin m, f j)
  | 0, _, _, _ => by simp only [Finset.univ_eq_empty, Finset.sum_empty]; exact FpIv.zero_mem S
  | _ + 1, _, _, hf => by
    rw [Fin.sum_univ_succ]
    exact FpIv.add_mem (hf 0) (sumFinIv_mem fun j => hf j.succ)

def detRecIv (S : ℤ) : ∀ {m : ℕ}, (Fin m → Fin m → FpIv) → FpIv
  | 0, _ => FpIv.ofInt S 1
  | _ + 1, A =>
    sumFinIv fun j =>
      let term := FpIv.mulFp S (A 0 j) (detRecIv S fun r c => A r.succ (j.succAbove c))
      if j.1 % 2 = 0 then term else FpIv.neg term

lemma detRecIv_mem {S : ℤ} (hS : 0 < S) :
    ∀ {m : ℕ} {AIv : Fin m → Fin m → FpIv} {A : Matrix (Fin m) (Fin m) ℝ},
      (∀ i j, FpIv.FpMem S (AIv i j) (A i j)) →
      FpIv.FpMem S (detRecIv S AIv) A.det
  | 0, _, A, _ => by
    rw [Matrix.det_fin_zero]
    simpa [detRecIv] using FpIv.ofInt_mem S 1
  | _ + 1, AIv, A, hA => by
    rw [Matrix.det_succ_row_zero]
    refine sumFinIv_mem fun j => ?_
    have hsub : FpIv.FpMem S (detRecIv S fun r c => AIv r.succ (j.succAbove c))
        (A.submatrix Fin.succ j.succAbove).det :=
      detRecIv_mem hS fun r c => hA r.succ (j.succAbove c)
    have hterm : FpIv.FpMem S
        (FpIv.mulFp S (AIv 0 j) (detRecIv S fun r c => AIv r.succ (j.succAbove c)))
        (A 0 j * (A.submatrix Fin.succ j.succAbove).det) :=
      FpIv.mulFp_mem hS (hA 0 j) hsub
    by_cases he : j.1 % 2 = 0
    · have hpow : (-1 : ℝ) ^ (j : ℕ) = 1 := by
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero he
        rw [hk]; simp [pow_mul]
      simpa [he, hpow] using hterm
    · have hpow : (-1 : ℝ) ^ (j : ℕ) = -1 := by
        have hm : (j : ℕ) % 2 = 1 := by omega
        rw [← Nat.div_add_mod j.1 2, hm, pow_add, pow_mul]
        norm_num
      have heq : (-1 : ℝ) ^ (j : ℕ) * A 0 j * (A.submatrix Fin.succ j.succAbove).det =
          -(A 0 j * (A.submatrix Fin.succ j.succAbove).det) := by
        rw [hpow]; ring
      simp only [he, ↓reduceIte, heq]
      exact FpIv.neg_mem hterm

lemma planarSlope_planarPath_one {n : ℕ} (ptsX ptsZ : Fin n → ℤ)
    (hz : StrictMono ptsZ) (i j : Fin n) :
    planarSlope (planarPath ptsX ptsZ hz 1).1 i j =
      ((ptsX j - ptsX i : ℤ) : ℝ) /
        (((ptsZ j - ptsZ i : ℤ) : ℝ) +
          Real.sqrt (((ptsX j - ptsX i : ℤ) : ℝ) ^ 2 + ((ptsZ j - ptsZ i : ℤ) : ℝ) ^ 2)) := by
  unfold planarSlope planarPath euclidNorm
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Int.cast_sub]

def rhoCheck (S dx dz rhoLo : ℤ) : Bool :=
  decide (0 ≤ rhoLo ∧ rhoLo * rhoLo ≤ S * S * (dx * dx + dz * dz) ∧
    S * S * (dx * dx + dz * dz) ≤ (rhoLo + 1) * (rhoLo + 1))

lemma slopeIv_planarPath_one_mem {n : ℕ} {S : ℤ} (hS : 0 < S)
    (ptsX ptsZ : Fin n → ℤ) (hz : StrictMono ptsZ) {i j : Fin n} (hij : i < j)
    {rhoLo : ℤ} (hrho : rhoCheck S (ptsX j - ptsX i) (ptsZ j - ptsZ i) rhoLo = true) :
    FpIv.FpMem S (FpIv.slopeIv S (ptsX j - ptsX i) (ptsZ j - ptsZ i) rhoLo)
      (planarSlope (planarPath ptsX ptsZ hz 1).1 i j) := by
  rw [planarSlope_planarPath_one]
  have hdz : 0 < ptsZ j - ptsZ i := sub_pos.mpr (hz hij)
  have hr : 0 ≤ rhoLo ∧
      rhoLo * rhoLo ≤ S * S * ((ptsX j - ptsX i) * (ptsX j - ptsX i) + (ptsZ j - ptsZ i) * (ptsZ j - ptsZ i)) ∧
      S * S * ((ptsX j - ptsX i) * (ptsX j - ptsX i) + (ptsZ j - ptsZ i) * (ptsZ j - ptsZ i)) ≤
        (rhoLo + 1) * (rhoLo + 1) := of_decide_eq_true hrho
  exact FpIv.slopeIv_mem hS hdz hr

end ListPolyAndDet
end Matematyka.AtiyahSutcliffe
