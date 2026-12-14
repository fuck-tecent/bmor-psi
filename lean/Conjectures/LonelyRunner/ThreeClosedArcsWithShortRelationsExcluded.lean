import Mathlib
import Conjectures.LonelyRunner.ThreeClosedArcsWithShortRelationsExcluded.Majorant
import Conjectures.LonelyRunner.CosineTripleProductTwoCutoffs
import Conjectures.LonelyRunner.RelationPlaneTwoShellCount

-- Adapted from Conjectures.LonelyRunner.ClosedArcTrigonometricSandwich,
-- Conjectures.LonelyRunner.CosineTripleProductTwoCutoffs, and
-- Conjectures.LonelyRunner.RelationPlaneTwoShellCount (Apache-2.0).

namespace Conjectures.LonelyRunner.ThreeClosedArcsWithShortRelationsExcludedAux

open scoped BigOperators

private noncomputable def rho (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

private noncomputable def cCoef (k : ℕ) : ℝ :=
  if k = 0 then 3 / 20 else
    ((1 - (k : ℝ) / 20) * (1 + 2 * Real.cos (Real.pi * (k : ℝ) / 10)) +
      Real.sin (Real.pi * (k : ℝ) / 10) / Real.pi) / 20

private noncomputable def F_complex (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-19 : ℤ) 19,
    (cCoef k.natAbs : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))

private noncomputable def F_real (x : ℝ) : ℝ :=
  (F_complex x).re

private lemma rho_le_iff_fract_shift (x : ℝ) :
    rho x ≤ 1 / 20 ↔ Int.fract (x + 1 / 20) ≤ (2 : ℝ) / (20 : ℝ) := by
  unfold rho
  set f : ℝ := Int.fract x
  have hf0 : 0 ≤ f := Int.fract_nonneg x
  have hf1 : f < 1 := Int.fract_lt_one x
  have hx_eq : x + 1 / 20 = (f + 1 / 20) + ((⌊x⌋ : ℤ) : ℝ) := by
    simp only [f, Int.fract]
    ring
  have hfr : Int.fract (x + 1 / 20) = Int.fract (f + 1 / 20) := by
    rw [hx_eq, Int.fract_add_intCast]
  rw [hfr]
  by_cases h : f + 1 / 20 < 1
  · have hfr' : Int.fract (f + 1 / 20) = f + 1 / 20 :=
      Int.fract_eq_self.mpr ⟨by linarith, h⟩
    rw [hfr', min_le_iff]
    constructor
    · rintro (h1 | h2) <;> linarith
    · intro h1
      left
      linarith
  · have hge : 1 ≤ f + 1 / 20 := not_lt.mp h
    have hshift : f + 1 / 20 = (f + 1 / 20 - 1) + ((1 : ℤ) : ℝ) := by
      push_cast
      ring
    have hfr' : Int.fract (f + 1 / 20) = f + 1 / 20 - 1 := by
      calc
        Int.fract (f + 1 / 20) = Int.fract ((f + 1 / 20 - 1) + ((1 : ℤ) : ℝ)) := congrArg Int.fract hshift
        _ = Int.fract (f + 1 / 20 - 1) := Int.fract_add_intCast _ _
        _ = f + 1 / 20 - 1 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr', min_le_iff]
    constructor
    · intro _
      linarith
    · intro _
      right
      linarith

private lemma v0_add_q0_shift (k : ℤ) (hk : k ∈ Finset.Icc (-19 : ℤ) 19) (x : ℝ) :
    (ThreeClosedArcsMajorantAux.v0 20 2 k + ThreeClosedArcsMajorantAux.q0 20 2 k) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((x + 1 / 20 : ℝ) : ℂ)) =
      (cCoef k.natAbs : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) := by
  have hk_bounds : -19 ≤ k ∧ k ≤ 19 := Finset.mem_Icc.mp hk
  have hk_lt : k.natAbs < 20 := by omega
  have hexp :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((x + 1 / 20 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ) / 10) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, ← mul_assoc]
  congr 1
  by_cases hk0 : k = 0
  · subst hk0
    rw [ThreeClosedArcsMajorantAux.v0_zero, ThreeClosedArcsMajorantAux.q0_zero 20 2 (by norm_num)]
    simp only [Int.natAbs_zero, Int.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
      cCoef, ↓reduceIte]
    push_cast
    ring
  · set m : ℕ := k.natAbs
    have hm_ne : m ≠ 0 := Int.natAbs_ne_zero.mpr hk0
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm_ne
    have hm19 : m ≤ 19 := by omega
    have hv_term :
        ThreeClosedArcsMajorantAux.v0 20 2 k *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ) / 10) =
        ((((1 - (m : ℝ) / 20) * (1 + Real.cos (Real.pi * (m : ℝ) / 10)) +
          Real.sin (Real.pi * (m : ℝ) / 10) / Real.pi) / 20 : ℝ) : ℂ) := by
      unfold ThreeClosedArcsMajorantAux.v0
      have hlt_k : k.natAbs < 20 := hk_lt
      simp only [hk0, hlt_k, ↓reduceIte]
      rw [mul_assoc]
      have hcancel :
          Complex.exp (-(Complex.I * (Real.pi : ℂ) * (k : ℂ) * (((2 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ) / 10) = 1 := by
        rw [← Complex.exp_add]
        convert Complex.exp_zero
        push_cast
        ring
      rw [hcancel, mul_one]
      congr 1
      set θ : ℝ := Real.pi * (m : ℝ) / 20
      have hθ_pos : 0 < θ := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        positivity
      have hθ_lt : θ < Real.pi := by
        have hm_le : (m : ℝ) ≤ 19 := by exact_mod_cast hm19
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        dsimp [θ]
        nlinarith
      have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
      have h2θ : Real.pi * (m : ℝ) / 10 = 2 * θ := by dsimp [θ]; ring
      have h2θ' : Real.pi * (m : ℝ) * (((2 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) = 2 * θ := by
        dsimp [θ]; push_cast; ring
      have hθ_eq : Real.pi * (m : ℝ) / ((20 : ℕ) : ℝ) = θ := by simp [θ]
      have htrig : Real.cos θ / Real.sin θ * Real.sin (2 * θ) = 1 + Real.cos (2 * θ) := by
        rw [Real.sin_two_mul, Real.cos_two_mul]
        field_simp [hsin_ne]
        ring
      change (1 / ((20 : ℕ) : ℝ)) *
          ((1 - (m : ℝ) / ((20 : ℕ) : ℝ)) *
              (Real.cos (Real.pi * (m : ℝ) / ((20 : ℕ) : ℝ)) /
                Real.sin (Real.pi * (m : ℝ) / ((20 : ℕ) : ℝ))) +
            1 / Real.pi) *
          Real.sin (Real.pi * (m : ℝ) * (((2 : ℕ) : ℝ) / ((20 : ℕ) : ℝ))) =
        ((1 - (m : ℝ) / 20) * (1 + Real.cos (Real.pi * (m : ℝ) / 10)) +
          Real.sin (Real.pi * (m : ℝ) / 10) / Real.pi) / 20
      rw [hθ_eq, h2θ', h2θ]
      have hstep :
          (1 / ((20 : ℕ) : ℝ)) *
            ((1 - (m : ℝ) / ((20 : ℕ) : ℝ)) * (Real.cos θ / Real.sin θ) + 1 / Real.pi) *
            Real.sin (2 * θ) =
          ((1 - (m : ℝ) / 20) * (Real.cos θ / Real.sin θ * Real.sin (2 * θ)) +
            Real.sin (2 * θ) / Real.pi) / 20 := by
        push_cast
        ring
      rw [hstep, htrig]
    have hq_term :
        ThreeClosedArcsMajorantAux.q0 20 2 k *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ) / 10) =
        ((((1 - (m : ℝ) / 20) * Real.cos (Real.pi * (m : ℝ) / 10)) / 20 : ℝ) : ℂ) := by
      unfold ThreeClosedArcsMajorantAux.q0
      have hlt_k : k.natAbs < 20 := hk_lt
      simp only [hlt_k, ↓reduceIte]
      rw [mul_assoc]
      have hexp_sum :
          (1 + Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (((2 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) : ℂ)))) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ) / 10) =
          ((2 * Real.cos (Real.pi * (k : ℝ) / 10) : ℝ) : ℂ) := by
        rw [add_mul, one_mul, ← Complex.exp_add]
        have h1 : Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ) / 10) =
            Complex.cos ((Real.pi * (k : ℝ) / 10 : ℝ) : ℂ) +
              Complex.sin ((Real.pi * (k : ℝ) / 10 : ℝ) : ℂ) * Complex.I := by
          rw [show Complex.I * (Real.pi : ℂ) * (k : ℂ) / 10 =
              (((Real.pi * (k : ℝ) / 10 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.exp_mul_I]
        have h2 :
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (((2 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) : ℂ)) +
              Complex.I * (Real.pi : ℂ) * (k : ℂ) / 10) =
            Complex.cos ((Real.pi * (k : ℝ) / 10 : ℝ) : ℂ) -
              Complex.sin ((Real.pi * (k : ℝ) / 10 : ℝ) : ℂ) * Complex.I := by
          rw [show -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (((2 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) : ℂ)) +
                Complex.I * (Real.pi : ℂ) * (k : ℂ) / 10 =
              ((-(Real.pi * (k : ℝ) / 10) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
          ring
        rw [h1, h2, ← Complex.ofReal_cos]
        push_cast
        ring
      rw [hexp_sum]
      have hcos_abs : Real.cos (Real.pi * (k : ℝ) / 10) = Real.cos (Real.pi * (m : ℝ) / 10) := by
        rcases Int.natAbs_eq k with hpos | hneg
        · have hk_r : (k : ℝ) = (m : ℝ) := by
            conv_lhs => rw [hpos]
            norm_cast
          rw [hk_r]
        · have hk_r : (k : ℝ) = -(m : ℝ) := by
            rw [hneg, Int.cast_neg, Int.cast_natCast]
          rw [hk_r, show Real.pi * -(m : ℝ) / 10 = -(Real.pi * (m : ℝ) / 10) by ring, Real.cos_neg]
      rw [hcos_abs, ← Complex.ofReal_mul]
      congr 1
      change (1 / (2 * ((20 : ℕ) : ℝ)) * (1 - (m : ℝ) / ((20 : ℕ) : ℝ))) *
          (2 * Real.cos (Real.pi * (m : ℝ) / 10)) =
        (1 - (m : ℝ) / 20) * Real.cos (Real.pi * (m : ℝ) / 10) / 20
      push_cast
      ring
    rw [add_mul, hv_term, hq_term, ← Complex.ofReal_add]
    congr 1
    change ((1 - (m : ℝ) / 20) * (1 + Real.cos (Real.pi * (m : ℝ) / 10)) +
        Real.sin (Real.pi * (m : ℝ) / 10) / Real.pi) / 20 +
      (1 - (m : ℝ) / 20) * Real.cos (Real.pi * (m : ℝ) / 10) / 20 = cCoef m
    unfold cCoef
    simp only [hm_ne, ↓reduceIte]
    ring

private lemma F_complex_im_zero (x : ℝ) : (F_complex x).im = 0 := by
  have hneg : (F_complex x).im = -(F_complex x).im := by
    unfold F_complex
    rw [Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun k : ℤ => -k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k1 _ k2 _ h
      dsimp only at h
      omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨-k, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, neg_neg k⟩
    · intro k _
      rw [Int.natAbs_neg]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) =
          (((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      have harg' : 2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ) =
          (((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, harg', Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, mul_neg, neg_neg]
  linarith

private lemma F_complex_eq_ofReal (x : ℝ) : F_complex x = (F_real x : ℂ) := by
  apply Complex.ext
  · simp [F_real]
  · simp [F_complex_im_zero x]

private lemma explicit_majorant_bound (x : ℝ) :
    (if rho x ≤ 1 / 20 then (1 : ℝ) else 0) ≤ F_real x := by
  have hpb := ThreeClosedArcsMajorantAux.pointwise_bounds_zero 20 2 (by norm_num) (by norm_num)
    (x + 1 / 20)
  dsimp only at hpb
  have hsum_eq :
      ThreeClosedArcsMajorantAux.trigPoly 20 (ThreeClosedArcsMajorantAux.v0 20 2) (x + 1 / 20) +
        ThreeClosedArcsMajorantAux.trigPoly 20 (ThreeClosedArcsMajorantAux.q0 20 2) (x + 1 / 20) =
      F_real x := by
    unfold ThreeClosedArcsMajorantAux.trigPoly F_real F_complex
    rw [← Complex.add_re, ← Finset.sum_add_distrib]
    apply congrArg Complex.re
    have hIcc : Finset.Icc (1 - ((20 : ℕ) : ℤ)) (((20 : ℕ) : ℤ) - 1) = Finset.Icc (-19 : ℤ) 19 := rfl
    rw [hIcc]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← add_mul]
    exact v0_add_q0_shift k hk x
  have hineq :
      (if Int.fract (x + 1 / 20) ≤ ((2 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) then (1 : ℝ) else 0) ≤ F_real x := by
    have habs :
        (if Int.fract (x + 1 / 20) ≤ ((2 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) then (1 : ℝ) else 0) -
          ThreeClosedArcsMajorantAux.trigPoly 20 (ThreeClosedArcsMajorantAux.v0 20 2) (x + 1 / 20) ≤
        ThreeClosedArcsMajorantAux.trigPoly 20 (ThreeClosedArcsMajorantAux.q0 20 2) (x + 1 / 20) :=
      (abs_le.mp hpb.2.2).2
    linarith
  have hiff : rho x ≤ 1 / 20 ↔ Int.fract (x + 1 / 20) ≤ ((2 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) := by
    simpa using rho_le_iff_fract_shift x
  by_cases hr : rho x ≤ 1 / 20
  · have hr' : Int.fract (x + 1 / 20) ≤ ((2 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) := hiff.mp hr
    simp only [hr, ↓reduceIte]
    simp only [hr', ↓reduceIte] at hineq
    exact hineq
  · have hr' : ¬ Int.fract (x + 1 / 20) ≤ ((2 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) := fun h => hr (hiff.mpr h)
    simp only [hr, ↓reduceIte]
    simp only [hr', ↓reduceIte] at hineq
    exact hineq

private lemma F_real_nonneg (x : ℝ) : 0 ≤ F_real x := by
  have h := explicit_majorant_bound x
  by_cases hr : rho x ≤ 1 / 20
  · simp only [hr, ↓reduceIte] at h
    linarith
  · simp only [hr, ↓reduceIte] at h
    exact h

private lemma F_complex_eq_fin39 (x : ℝ) :
    F_complex x =
      ∑ m : Fin 39,
        (cCoef (((m.val : ℤ) - 19).natAbs) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m.val : ℤ) - 19 : ℤ) : ℂ) * (x : ℂ)) := by
  unfold F_complex
  symm
  refine Finset.sum_nbij (fun m : Fin 39 => (m.val : ℤ) - 19) ?_ ?_ ?_ ?_
  · intro m _
    have hm := m.isLt
    simp only [Finset.mem_Icc]
    omega
  · intro m1 _ m2 _ h
    dsimp only at h
    exact Fin.ext (by omega)
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    refine ⟨⟨(k + 19).toNat, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    dsimp only
    omega
  · intro _ _
    rfl

private noncomputable def psi {p : ℕ} (y : ZMod p) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (p : ℂ))

private lemma psi_zero {p : ℕ} [NeZero p] : psi (0 : ZMod p) = 1 := by
  simp [psi]

private lemma psi_add {p : ℕ} [NeZero p] (x y : ZMod p) :
    psi (x + y) = psi x * psi y := by
  unfold psi
  rw [← Complex.exp_add]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hdiv : ((x.val + y.val : ℕ) : ℂ) =
      (p : ℂ) * (((x.val + y.val) / p : ℕ) : ℂ) + (((x + y).val : ℕ) : ℂ) := by
    rw [ZMod.val_add]
    exact_mod_cast (Nat.div_add_mod (x.val + y.val) p).symm
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (p : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (p : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((x + y).val : ℂ) / (p : ℂ) +
        (((x.val + y.val) / p : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hxy : (x.val : ℂ) + (y.val : ℂ) =
        (p : ℂ) * (((x.val + y.val) / p : ℕ) : ℂ) + ((x + y).val : ℂ) := by
      simpa [Nat.cast_add] using hdiv
    rw [← add_div, ← mul_add, hxy]
    field_simp [hp_ne]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma psi_sum {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    psi (∑ i ∈ s, f i) = ∏ i ∈ s, psi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psi_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, psi_add, ih]

private lemma exp_int_zmod_val {p : ℕ} [NeZero p] (k : ℤ) (y : ZMod p) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((((y.val : ℝ) / (p : ℝ)) : ℝ) : ℂ)) =
      psi ((k : ZMod p) * y) := by
  unfold psi
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hmod : (((k * (y.val : ℤ) - (((k : ZMod p) * y).val : ℤ)) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
  have hdvd : (p : ℤ) ∣ (k * (y.val : ℤ) - (((k : ZMod p) * y).val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
  obtain ⟨q, hq⟩ := hdvd
  have hqC : (k : ℂ) * (y.val : ℂ) = (((k : ZMod p) * y).val : ℂ) + (p : ℂ) * (q : ℂ) := by
    have hq' : k * (y.val : ℤ) = (((k : ZMod p) * y).val : ℤ) + (p : ℤ) * q := by omega
    exact_mod_cast hq'
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((((y.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (((k : ZMod p) * y).val : ℂ) / (p : ℂ) +
        (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    have hstep : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((y.val : ℂ) / (p : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * (y.val : ℂ)) / (p : ℂ) := by ring
    rw [hstep, hqC]
    field_simp [hp_ne]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma psi_one_ne_one {p : ℕ} [NeZero p] (hp : 2 ≤ p) :
    psi (1 : ZMod p) ≠ 1 := by
  have : Fact (1 < p) := ⟨by omega⟩
  intro h1
  unfold psi at h1
  rw [ZMod.val_one] at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1np : (1 : ℂ) = (n : ℂ) * (p : ℂ) := by
    have hdiv : (1 : ℂ) / (p : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ h2pi_ne
      calc
        2 * (Real.pi : ℂ) * Complex.I * ((1 : ℂ) / (p : ℂ))
            = 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / (p : ℂ) := by
              push_cast; ring
        _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
        _ = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by ring
    field_simp [hp_ne] at hdiv
    rw [mul_comm] at hdiv
    exact hdiv
  have h1np_int : (1 : ℤ) = n * (p : ℤ) := by
    exact_mod_cast h1np
  have hdvd : (p : ℤ) ∣ ((1 : ℕ) : ℤ) := ⟨n, by push_cast; linarith⟩
  have hle : p ≤ 1 := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp hdvd)
  omega

private lemma sum_psi_mul {p : ℕ} [NeZero p] (hp : p.Prime) (c : ZMod p) :
    ∑ l : ZMod p, psi (l * c) = if c = 0 then (p : ℂ) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hc : c = 0
  · subst hc
    simp [psi_zero, ZMod.card]
  · simp only [hc, ↓reduceIte]
    set S : ℂ := ∑ l : ZMod p, psi (l * c)
    have hshift : S = S * psi (1 : ZMod p) := by
      have h1 : S = ∑ l : ZMod p, psi ((l + c⁻¹) * c) :=
        (Fintype.sum_equiv (Equiv.addRight c⁻¹) (fun l => psi ((l + c⁻¹) * c))
          (fun l => psi (l * c)) (fun _ => rfl)).symm
      have h2 : ∑ l : ZMod p, psi ((l + c⁻¹) * c) = ∑ l : ZMod p, psi (l * c) * psi (1 : ZMod p) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [add_mul, inv_mul_cancel₀ hc, psi_add]
      calc
        S = ∑ l : ZMod p, psi ((l + c⁻¹) * c) := h1
        _ = ∑ l : ZMod p, psi (l * c) * psi (1 : ZMod p) := h2
        _ = S * psi (1 : ZMod p) := (Finset.sum_mul _ _ _).symm
    have hmul : S * (psi (1 : ZMod p) - 1) = 0 := by
      linear_combination -hshift
    have hne : psi (1 : ZMod p) - 1 ≠ 0 := sub_ne_zero.mpr (psi_one_ne_one hp.two_le)
    exact (mul_eq_zero.mp hmul).resolve_right hne

private lemma base29_zero {p : ℕ} (hp : p.Prime) (hp_ge : 2390413893210433 ≤ p)
    (U : ZMod p) (hU : U ≠ 0) (c0 c1 c2 : ℤ)
    (hc0 : |c0| ≤ 19) (hc1 : |c1| ≤ 19) (hc2 : |c2| ≤ 19)
    (hrel : ((c0 + 29 * c1 + 841 * c2 : ℤ) : ZMod p) * U = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : ((c0 + 29 * c1 + 841 * c2 : ℤ) : ZMod p) = 0 :=
    (mul_eq_zero.mp hrel).resolve_right hU
  have hdvd : (p : ℤ) ∣ (c0 + 29 * c1 + 841 * c2) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
  obtain ⟨k, hk⟩ := hdvd
  have hbd : |c0 + 29 * c1 + 841 * c2| ≤ 16549 := by
    rw [abs_le] at hc0 hc1 hc2 ⊢
    omega
  have hk0 : k = 0 := by
    have hp_int : (16550 : ℤ) ≤ (p : ℤ) := by omega
    have hmul : (p : ℤ) * |k| ≤ 16549 := by
      rw [hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)] at hbd
      exact hbd
    have habs0 : |k| = 0 := by nlinarith [abs_nonneg k]
    exact abs_eq_zero.mp habs0
  have hsum0 : c0 + 29 * c1 + 841 * c2 = 0 := by
    rw [hk, hk0, mul_zero]
  rw [abs_le] at hc0 hc1 hc2
  omega

private lemma u1_ne_pm_u2 {p : ℕ} (u : Fin 3 → ZMod p)
    (hshort : ∀ h : Fin 3 → ℤ, (∑ i, h i ^ 2) ≤ (362 : ℤ) →
      (∑ i, (h i : ZMod p) * u i) = 0 → ∀ i, h i = 0) :
    u 1 ≠ u 2 ∧ u 1 ≠ -u 2 := by
  constructor
  · intro heq
    have h0 := hshort ![0, 1, -1] (by simp [Fin.sum_univ_three]) (by
      simp [Fin.sum_univ_three, heq]) 1
    norm_num at h0
  · intro heq
    have h0 := hshort ![0, 1, 1] (by simp [Fin.sum_univ_three]) (by
      simp [Fin.sum_univ_three, heq]) 1
    norm_num at h0

private lemma double_exceptional_no_rel {p : ℕ} (hp : p.Prime) (hp_ge : 2390413893210433 ≤ p)
    (u : Fin 3 → ZMod p) (hu : ∀ i, u i ≠ 0)
    (hshort : ∀ h : Fin 3 → ℤ, (∑ i, h i ^ 2) ≤ (362 : ℤ) →
      (∑ i, (h i : ZMod p) * u i) = 0 → ∀ i, h i = 0)
    (hex1 : u 0 = 29 * u 1 ∨ u 0 = -(29 * u 1) ∨ u 1 = 29 * u 0 ∨ u 1 = -(29 * u 0))
    (hex2 : u 0 = 29 * u 2 ∨ u 0 = -(29 * u 2) ∨ u 2 = 29 * u 0 ∨ u 2 = -(29 * u 0))
    (v : Fin 3 → ℤ) (hv : ∀ i, |v i| ≤ 19)
    (hrel : (∑ i : Fin 3, (v i : ZMod p) * u i) = 0) :
    ∀ i : Fin 3, v i = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have ⟨hne_eq, hne_neg⟩ := u1_ne_pm_u2 u hshort
  have h29ne : (29 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 29 := (ZMod.natCast_eq_zero_iff 29 p).mp (by simpa using h0)
    have hle : p ≤ 29 := Nat.le_of_dvd (by decide) hdvd
    omega
  rw [Fin.sum_univ_three] at hrel
  have hv0 : |v 0| ≤ 19 := hv 0
  have hv1 : |v 1| ≤ 19 := hv 1
  have hv2 : |v 2| ≤ 19 := hv 2
  have hfinish : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 → ∀ i : Fin 3, v i = 0 := by
    rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> assumption
  apply hfinish
  rcases hex1 with h1 | h1 | h1 | h1 <;> rcases hex2 with h2 | h2 | h2 | h2
  · exfalso; apply hne_eq; apply mul_left_cancel₀ h29ne; rw [← h1, h2]
  · exfalso; apply hne_neg; apply mul_left_cancel₀ h29ne
    rw [mul_neg]; linear_combination -h1 + h2
  · have hlin : ((v 1 + 29 * v 0 + 841 * v 2 : ℤ) : ZMod p) * u 1 = 0 := by
      push_cast; rw [h2, h1] at hrel; linear_combination hrel
    have h0 := base29_zero hp hp_ge (u 1) (hu 1) (v 1) (v 0) (v 2) hv1 hv0 hv2 hlin
    exact ⟨h0.2.1, h0.1, h0.2.2⟩
  · have hlin : ((v 1 + 29 * v 0 + 841 * (-v 2) : ℤ) : ZMod p) * u 1 = 0 := by
      push_cast; rw [h2, h1] at hrel; linear_combination hrel
    have h0 := base29_zero hp hp_ge (u 1) (hu 1) (v 1) (v 0) (-v 2) hv1 hv0 (by simpa using hv2) hlin
    exact ⟨h0.2.1, h0.1, neg_eq_zero.mp h0.2.2⟩
  · exfalso; apply hne_neg; apply mul_left_cancel₀ h29ne
    rw [mul_neg]; linear_combination h1 - h2
  · exfalso; apply hne_eq; apply mul_left_cancel₀ h29ne
    linear_combination h1 - h2
  · have hlin : ((v 1 + 29 * (-v 0) + 841 * (-v 2) : ℤ) : ZMod p) * u 1 = 0 := by
      push_cast; rw [h2, h1] at hrel; linear_combination hrel
    have h0 := base29_zero hp hp_ge (u 1) (hu 1) (v 1) (-v 0) (-v 2) hv1 (by simpa using hv0)
      (by simpa using hv2) hlin
    exact ⟨neg_eq_zero.mp h0.2.1, h0.1, neg_eq_zero.mp h0.2.2⟩
  · have hlin : ((v 1 + 29 * (-v 0) + 841 * v 2 : ℤ) : ZMod p) * u 1 = 0 := by
      push_cast; rw [h2, h1] at hrel; linear_combination hrel
    have h0 := base29_zero hp hp_ge (u 1) (hu 1) (v 1) (-v 0) (v 2) hv1 (by simpa using hv0) hv2 hlin
    exact ⟨neg_eq_zero.mp h0.2.1, h0.1, h0.2.2⟩
  · have hlin : ((v 2 + 29 * v 0 + 841 * v 1 : ℤ) : ZMod p) * u 2 = 0 := by
      push_cast; rw [h1, h2] at hrel; linear_combination hrel
    have h0 := base29_zero hp hp_ge (u 2) (hu 2) (v 2) (v 0) (v 1) hv2 hv0 hv1 hlin
    exact ⟨h0.2.1, h0.2.2, h0.1⟩
  · have hlin : ((v 2 + 29 * (-v 0) + 841 * (-v 1) : ℤ) : ZMod p) * u 2 = 0 := by
      push_cast; rw [h1, h2] at hrel; linear_combination hrel
    have h0 := base29_zero hp hp_ge (u 2) (hu 2) (v 2) (-v 0) (-v 1) hv2 (by simpa using hv0)
      (by simpa using hv1) hlin
    exact ⟨neg_eq_zero.mp h0.2.1, neg_eq_zero.mp h0.2.2, h0.1⟩
  · exfalso; apply hne_eq; rw [h1, h2]
  · exfalso; apply hne_neg; rw [h1, h2, neg_neg]
  · have hlin : ((v 2 + 29 * v 0 + 841 * (-v 1) : ℤ) : ZMod p) * u 2 = 0 := by
      push_cast; rw [h1, h2] at hrel; linear_combination hrel
    have h0 := base29_zero hp hp_ge (u 2) (hu 2) (v 2) (v 0) (-v 1) hv2 hv0 (by simpa using hv1) hlin
    exact ⟨h0.2.1, neg_eq_zero.mp h0.2.2, h0.1⟩
  · have hlin : ((v 2 + 29 * (-v 0) + 841 * v 1 : ℤ) : ZMod p) * u 2 = 0 := by
      push_cast; rw [h1, h2] at hrel; linear_combination hrel
    have h0 := base29_zero hp hp_ge (u 2) (hu 2) (v 2) (-v 0) (v 1) hv2 (by simpa using hv0) hv1 hlin
    exact ⟨neg_eq_zero.mp h0.2.1, h0.2.2, h0.1⟩
  · exfalso; apply hne_neg; rw [h1, h2]
  · exfalso; apply hne_eq; rw [h1, h2]

end Conjectures.LonelyRunner.ThreeClosedArcsWithShortRelationsExcludedAux

open Conjectures.LonelyRunner.ThreeClosedArcsWithShortRelationsExcludedAux in
theorem Conjectures.LonelyRunner.ThreeClosedArcsWithShortRelationsExcluded : (by
  classical
  exact
    ∀ (p : ℕ) (hp : p.Prime), 2390413893210433 ≤ p →
      letI : NeZero p := ⟨hp.ne_zero⟩
      ∀ (u : Fin 3 → ZMod p), (∀ i, u i ≠ 0) →
        (∀ h : Fin 3 → ℤ, (∑ i, h i ^ 2) ≤ (362 : ℤ) →
          (∑ i, (h i : ZMod p) * u i) = 0 → ∀ i, h i = 0) →
        ∀ z : Fin 3 → ℝ,
          let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
          let exceptional : ZMod p → ZMod p → Prop := fun x y =>
        x = 29 * y ∨ x = -(29 * y) ∨ y = 29 * x ∨ y = -(29 * x)
          let mass : ℝ := ((Finset.univ.filter (fun l : ZMod p =>
            ∀ i, ρ (z i + ((l * u i).val : ℝ) / (p : ℝ)) ≤ 1 / 20)).card : ℝ) / (p : ℝ)
          mass ≤ (3 / 20) ^ 3 + 308 / 1000000 ∧
            (exceptional (u 0) (u 1) → exceptional (u 0) (u 2) → mass ≤ (3 / 20) ^ 3)) := by
  classical
  intro p hp hp_ge
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  intro u hu hshort z ρ exceptional mass
  let a : (Fin 3 → Fin 39) → Fin 3 → ℤ := fun h i => ((h i).val : ℤ) - 19
  let w : (Fin 3 → Fin 39) → ℤ := fun h => ∑ i : Fin 3, a h i ^ 2
  let R : Finset (Fin 3 → Fin 39) := Finset.univ.filter (fun h : Fin 3 → Fin 39 =>
    0 < w h ∧ (∑ i : Fin 3, (a h i : ZMod p) * u i) = 0)
  let T : (Fin 3 → Fin 39) → ℂ := fun h =>
    ∏ i : Fin 3, (cCoef (a h i).natAbs : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a h i : ℂ) * (z i : ℂ))
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpointwise : ∀ l : ZMod p,
      (if ∀ i : Fin 3, ρ (z i + ((l * u i).val : ℝ) / (p : ℝ)) ≤ 1 / 20 then (1 : ℝ) else 0) ≤
        ∏ i : Fin 3, F_real (z i + ((l * u i).val : ℝ) / (p : ℝ)) := by
    intro l
    split_ifs with hl
    · have hge1 : ∀ i : Fin 3, (1 : ℝ) ≤ F_real (z i + ((l * u i).val : ℝ) / (p : ℝ)) := by
        intro i
        have hb := explicit_majorant_bound (z i + ((l * u i).val : ℝ) / (p : ℝ))
        have hli : rho (z i + ((l * u i).val : ℝ) / (p : ℝ)) ≤ 1 / 20 := hl i
        simp only [hli, ↓reduceIte] at hb
        exact hb
      rw [Fin.prod_univ_three]
      have h0 := hge1 0
      have h1 := hge1 1
      have h2 := hge1 2
      have h01 : (1 : ℝ) ≤ F_real (z 0 + ((l * u 0).val : ℝ) / (p : ℝ)) *
          F_real (z 1 + ((l * u 1).val : ℝ) / (p : ℝ)) := by nlinarith
      nlinarith
    · exact Finset.prod_nonneg fun i _ => F_real_nonneg _
  have hcard_le :
      ((Finset.univ.filter (fun l : ZMod p =>
        ∀ i, ρ (z i + ((l * u i).val : ℝ) / (p : ℝ)) ≤ 1 / 20)).card : ℝ) ≤
      ∑ l : ZMod p, ∏ i : Fin 3, F_real (z i + ((l * u i).val : ℝ) / (p : ℝ)) := by
    have hsum_ind :
        ((Finset.univ.filter (fun l : ZMod p =>
          ∀ i, ρ (z i + ((l * u i).val : ℝ) / (p : ℝ)) ≤ 1 / 20)).card : ℝ) =
        ∑ l : ZMod p,
          (if ∀ i : Fin 3, ρ (z i + ((l * u i).val : ℝ) / (p : ℝ)) ≤ 1 / 20 then (1 : ℝ) else 0) := by
      simp [Finset.sum_boole]
    rw [hsum_ind]
    exact Finset.sum_le_sum fun l _ => hpointwise l
  have hsum_complex :
      ∑ l : ZMod p, ∏ i : Fin 3, (F_real (z i + ((l * u i).val : ℝ) / (p : ℝ)) : ℂ) =
        (p : ℂ) * ((((3 / 20 : ℝ) ^ 3 : ℝ) : ℂ) + ∑ h ∈ R, T h) := by
    have hterm : ∀ l : ZMod p,
        ∏ i : Fin 3, (F_real (z i + ((l * u i).val : ℝ) / (p : ℝ)) : ℂ) =
        ∑ h : Fin 3 → Fin 39, T h * psi (l * ∑ i : Fin 3, (a h i : ZMod p) * u i) := by
      intro l
      have hfactor : ∀ i : Fin 3,
          (F_real (z i + ((l * u i).val : ℝ) / (p : ℝ)) : ℂ) =
          ∑ m : Fin 39,
            ((cCoef (((m.val : ℤ) - 19).natAbs) : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m.val : ℤ) - 19 : ℤ) : ℂ) * (z i : ℂ))) *
              psi ((((m.val : ℤ) - 19 : ℤ) : ZMod p) * (l * u i)) := by
        intro i
        rw [← F_complex_eq_ofReal, F_complex_eq_fin39]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hexp_split :
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m.val : ℤ) - 19 : ℤ) : ℂ) *
              ((z i + ((l * u i).val : ℝ) / (p : ℝ) : ℝ) : ℂ)) =
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m.val : ℤ) - 19 : ℤ) : ℂ) * (z i : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m.val : ℤ) - 19 : ℤ) : ℂ) *
                ((((l * u i).val : ℝ) / (p : ℝ) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hexp_split, ← mul_assoc]
        congr 1
        exact exp_int_zmod_val ((m.val : ℤ) - 19) (l * u i)
      simp_rw [hfactor]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.prod_mul_distrib, ← psi_sum]
      congr 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner :
        ∑ h : Fin 3 → Fin 39, ∑ l : ZMod p, T h * psi (l * ∑ i : Fin 3, (a h i : ZMod p) * u i) =
        ∑ h : Fin 3 → Fin 39,
          if (∑ i : Fin 3, (a h i : ZMod p) * u i) = 0 then (p : ℂ) * T h else 0 := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.mul_sum, sum_psi_mul hp]
      split_ifs <;> ring
    rw [hinner, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    let h0 : Fin 3 → Fin 39 := fun _ => ⟨19, by omega⟩
    have hh0_not_R : h0 ∉ R := by
      simp [R, w, a, h0]
    have hsplit_set :
        Finset.univ.filter (fun h : Fin 3 → Fin 39 => (∑ i : Fin 3, (a h i : ZMod p) * u i) = 0) =
          insert h0 R := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, R]
      constructor
      · intro hrel
        by_cases hw0 : 0 < w h
        · right; exact ⟨hw0, hrel⟩
        · left
          funext i
          have hsq_zero : a h i ^ 2 = 0 := by
            have hi_le : a h i ^ 2 ≤ w h :=
              Finset.single_le_sum (fun j _ => sq_nonneg (a h j)) (Finset.mem_univ i)
            linarith [sq_nonneg (a h i), not_lt.mp hw0]
          have hai0 : a h i = 0 := sq_eq_zero_iff.mp hsq_zero
          apply Fin.ext
          dsimp only [a, h0] at hai0 ⊢
          omega
      · rintro (rfl | ⟨_, hrel⟩)
        · simp [a, h0]
        · exact hrel
    rw [hsplit_set, Finset.sum_insert hh0_not_R]
    have hT0 : T h0 = (((3 / 20 : ℝ) ^ 3 : ℝ) : ℂ) := by
      simp [T, a, h0, cCoef, Fin.prod_univ_three]
      ring
    rw [hT0]
  have hsum_real :
      ∑ l : ZMod p, ∏ i : Fin 3, F_real (z i + ((l * u i).val : ℝ) / (p : ℝ)) =
        (p : ℝ) * ((3 / 20 : ℝ) ^ 3 + ∑ h ∈ R, (T h).re) := by
    have hre := congrArg Complex.re hsum_complex
    have hlhs :
        (∑ l : ZMod p, ∏ i : Fin 3, (F_real (z i + ((l * u i).val : ℝ) / (p : ℝ)) : ℂ)).re =
        ∑ l : ZMod p, ∏ i : Fin 3, F_real (z i + ((l * u i).val : ℝ) / (p : ℝ)) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Complex.ofReal_prod, Complex.ofReal_re]
    have hrhs :
        ((p : ℂ) * ((((3 / 20 : ℝ) ^ 3 : ℝ) : ℂ) + ∑ h ∈ R, T h)).re =
        (p : ℝ) * ((3 / 20 : ℝ) ^ 3 + ∑ h ∈ R, (T h).re) := by
      have hpC : (p : ℂ) = ((p : ℝ) : ℂ) := by norm_cast
      rw [hpC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re, Complex.ofReal_re, Complex.re_sum]
    rw [hlhs, hrhs] at hre
    exact hre
  have hmass_le : mass ≤ (3 / 20 : ℝ) ^ 3 + ∑ h ∈ R, (T h).re := by
    dsimp only [mass]
    rw [div_le_iff₀ hp_pos]
    have h1 := hcard_le.trans (le_of_eq hsum_real)
    linarith
  have hT_re_le : ∀ h ∈ R,
      (T h).re ≤ |cCoef (a h 0).natAbs * cCoef (a h 1).natAbs * cCoef (a h 2).natAbs| := by
    intro h _
    calc
      (T h).re ≤ ‖T h‖ := Complex.re_le_norm (T h)
      _ = ∏ i : Fin 3,
            ‖(cCoef (a h i).natAbs : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a h i : ℂ) * (z i : ℂ))‖ := by
        simp [T, norm_prod]
      _ = ∏ i : Fin 3, |cCoef (a h i).natAbs| := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real]
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (a h i : ℂ) * (z i : ℂ) =
            (((2 * Real.pi * (a h i : ℝ) * z i : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
      _ = |cCoef (a h 0).natAbs * cCoef (a h 1).natAbs * cCoef (a h 2).natAbs| := by
        rw [Fin.prod_univ_three, abs_mul, abs_mul]
  have ha_abs : ∀ h : Fin 3 → Fin 39, ∀ i : Fin 3, |a h i| ≤ 19 := by
    intro h i
    have hi := (h i).isLt
    dsimp only [a]
    rw [abs_le]
    omega
  have ha_natAbs : ∀ h : Fin 3 → Fin 39, ∀ i : Fin 3, (a h i).natAbs ≤ 19 := by
    intro h i
    have hi := (h i).isLt
    dsimp only [a]
    omega
  constructor
  · have hshell := Conjectures.LonelyRunner.RelationPlaneTwoShellCount p hp hp_ge u hu hshort
    dsimp only at hshell
    have hR_le14 : R.card ≤ 14 := hshell.1
    have hR724_le6 : (R.filter (fun h => w h ≤ 724)).card ≤ 6 := hshell.2
    let R1 := R.filter (fun h => w h ≤ 724)
    let R2 := R.filter (fun h => ¬ w h ≤ 724)
    have hsum_split :
        ∑ h ∈ R, (T h).re = (∑ h ∈ R1, (T h).re) + (∑ h ∈ R2, (T h).re) :=
      (Finset.sum_filter_add_sum_filter_not R (fun h => w h ≤ 724) (fun h => (T h).re)).symm
    have hcard_split : R1.card + R2.card = R.card :=
      Finset.card_filter_add_card_filter_not (s := R) (p := fun h => w h ≤ 724)
    have hw_eq_nat : ∀ h : Fin 3 → Fin 39,
        w h = (((a h 0).natAbs ^ 2 + (a h 1).natAbs ^ 2 + (a h 2).natAbs ^ 2 : ℕ) : ℤ) := by
      intro h
      simp only [w, Fin.sum_univ_three, Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]
    have hR_gt362 : ∀ h ∈ R,
        362 < (a h 0).natAbs ^ 2 + (a h 1).natAbs ^ 2 + (a h 2).natAbs ^ 2 := by
      intro h hh
      have ⟨hwpos, hrel⟩ := (Finset.mem_filter.mp hh).2
      by_contra hle
      have hw_le : w h ≤ 362 := by
        rw [hw_eq_nat h]
        omega
      have hall0 := hshort (a h) hw_le hrel
      have hw0 : w h = 0 := by
        simp [w, hall0]
      omega
    have hR1_bound : ∑ h ∈ R1, (T h).re ≤ (R1.card : ℝ) * (50 / 1000000 : ℝ) := by
      calc
        ∑ h ∈ R1, (T h).re ≤ ∑ _h ∈ R1, (50 / 1000000 : ℝ) := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hhR : h ∈ R := (Finset.mem_filter.mp hh).1
          have hcut := Conjectures.LonelyRunner.CosineTripleProductTwoCutoffs
            (a h 0).natAbs (a h 1).natAbs (a h 2).natAbs
            (ha_natAbs h 0) (ha_natAbs h 1) (ha_natAbs h 2)
          dsimp only at hcut
          exact (hT_re_le h hhR).trans (hcut.1 (hR_gt362 h hhR))
        _ = (R1.card : ℝ) * (50 / 1000000 : ℝ) := by simp
    have hR2_bound : ∑ h ∈ R2, (T h).re ≤ (R2.card : ℝ) * (1 / 1000000 : ℝ) := by
      calc
        ∑ h ∈ R2, (T h).re ≤ ∑ _h ∈ R2, (1 / 1000000 : ℝ) := by
          refine Finset.sum_le_sum fun h hh => ?_
          have ⟨hhR, hw_gt⟩ := Finset.mem_filter.mp hh
          have hw724 : 724 < (a h 0).natAbs ^ 2 + (a h 1).natAbs ^ 2 + (a h 2).natAbs ^ 2 := by
            have := hw_eq_nat h
            omega
          have hcut := Conjectures.LonelyRunner.CosineTripleProductTwoCutoffs
            (a h 0).natAbs (a h 1).natAbs (a h 2).natAbs
            (ha_natAbs h 0) (ha_natAbs h 1) (ha_natAbs h 2)
          dsimp only at hcut
          exact (hT_re_le h hhR).trans (hcut.2 hw724)
        _ = (R2.card : ℝ) * (1 / 1000000 : ℝ) := by simp
    have hR1_r : (R1.card : ℝ) ≤ 6 := by exact_mod_cast hR724_le6
    have hR_r : (R.card : ℝ) ≤ 14 := by exact_mod_cast hR_le14
    have hsplit_r : (R1.card : ℝ) + (R2.card : ℝ) = (R.card : ℝ) := by exact_mod_cast hcard_split
    linarith [hmass_le, hsum_split, hR1_bound, hR2_bound, hR1_r, hR_r, hsplit_r]
  · intro hex1 hex2
    have hR_empty : R = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro h hh
      have ⟨hwpos, hrel⟩ := (Finset.mem_filter.mp hh).2
      have hall0 := double_exceptional_no_rel hp hp_ge u hu hshort hex1 hex2 (a h) (ha_abs h) hrel
      have hw0 : w h = 0 := by simp [w, hall0]
      omega
    rw [hR_empty, Finset.sum_empty, add_zero] at hmass_le
    exact hmass_le
