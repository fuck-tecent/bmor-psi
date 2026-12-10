import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.GRHBounds
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ParityAux1
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ParityAux5

/-!
Family PARITY: functional equations and the parity twist (paper Section 3.1), the kernel
identities behind (3.9)-(3.11), and bounds for the pieces of the main term (3.10).
-/

namespace GouB2

private lemma gamma_ratio_aux {N M den D S : ℂ} (h1 : N * M = D)
    (h2 : den * M = (Real.pi : ℂ) / S) (hM : M ≠ 0) (hden : den ≠ 0) :
    N / den = D * S / (Real.pi : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hS : S ≠ 0 := by
    rintro rfl
    rw [div_zero] at h2
    exact (mul_ne_zero hden hM) h2
  have h3 : den * M * S = (Real.pi : ℂ) := by rw [h2]; field_simp
  rw [div_eq_div_iff hden hpi, ← h1, ← h3]; ring

/-- Closed form of the functional-equation factor (display after (3.11)):
`X_{q,e}(s) = 2 q^(1/2-s) (2π)^(s-1) Γ(1-s) sin(π(s+e)/2)` for `e = 0, 1` and `0 < Re s < 1`.
Proof: Legendre duplication and reflection (Mathlib `Complex.Gamma_mul_Gamma_add_half`,
`Complex.Gamma_mul_Gamma_one_sub`). Gives (3.4) and (3.11). -/
theorem Xqe_closed_form (q e : ℕ) (hq : 0 < q) (he : e = 0 ∨ e = 1) (s : ℂ)
    (h0 : 0 < s.re) (h1 : s.re < 1) :
    Xqe q e s = 2 * (q : ℂ) ^ (1 / 2 - s) * (2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.Gamma (1 - s) *
      Complex.sin ((Real.pi : ℂ) * (s + (e : ℂ)) / 2) := by
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set sp : ℂ := ((Real.sqrt Real.pi : ℝ) : ℂ) with hsp
  have hsp2 : sp * sp = (Real.pi : ℂ) := by
    rw [hsp, ← Complex.ofReal_mul, Real.mul_self_sqrt hpi0.le]
  have hsp_cpow : (Real.pi : ℂ) ^ ((1 : ℂ) / 2) = sp := by
    rw [hsp, Real.sqrt_eq_rpow, Complex.ofReal_cpow hpi0.le]
    norm_num
  have hP1 : ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) =
      (q : ℂ) ^ (1 / 2 - s) * ((Real.pi : ℂ) ^ (s - 1) * sp) := by
    have e1 : ((q : ℂ) / (Real.pi : ℂ)) = ((q : ℝ) : ℂ) * ((Real.pi⁻¹ : ℝ) : ℂ) := by
      push_cast
      rw [div_eq_mul_inv]
    rw [e1, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg q) (inv_nonneg.mpr hpi0.le)]
    congr 1
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _
      (by rw [Complex.arg_ofReal_of_nonneg hpi0.le]; exact hpi0.ne), ← Complex.cpow_neg,
      ← hsp_cpow, ← Complex.cpow_add _ _ hpiC]
    congr 1
    ring
  have hP2 : (2 * (Real.pi : ℂ)) ^ (s - 1) = (2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1) := by
    have := Complex.mul_cpow_ofReal_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hpi0.le (s - 1)
    simpa using this
  have h2s : (2 : ℂ) ^ s = 2 * (2 : ℂ) ^ (s - 1) := by
    rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one]
    field_simp
  have hdup := Complex.Gamma_mul_Gamma_add_half ((1 - s) / 2)
  have e2 : (1 : ℂ) - 2 * ((1 - s) / 2) = s := by ring
  have e3 : 2 * ((1 - s) / 2) = 1 - s := by ring
  rw [e2, e3] at hdup
  have hspdiv : sp * sp / (Real.pi : ℂ) = 1 := by rw [hsp2]; exact div_self hpiC
  have hre1 : (0 : ℝ) < ((1 - s) / 2).re := by
    have : ((1 - s) / 2).re = (1 - s.re) / 2 := by simp
    rw [this]; linarith
  have hre2 : (0 : ℝ) < ((1 - s) / 2 + 1 / 2).re := by
    have : ((1 - s) / 2 + 1 / 2).re = (1 - s.re) / 2 + 1 / 2 := by simp
    rw [this]; linarith
  rcases he with rfl | rfl
  · have hrefl := Complex.Gamma_mul_Gamma_one_sub (s / 2)
    have e4 : 1 - s / 2 = (1 - s) / 2 + 1 / 2 := by ring
    rw [e4] at hrefl
    have hden : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
      have : (s / 2).re = s.re / 2 := by simp
      rw [this]; linarith)
    have hr := gamma_ratio_aux hdup hrefl (Complex.Gamma_ne_zero_of_re_pos hre2) hden
    unfold Xqe
    simp only [Nat.cast_zero, add_zero]
    rw [mul_div_assoc, hr, hP1, hP2, h2s]
    have e5 : (Real.pi : ℂ) * (s / 2) = (Real.pi : ℂ) * s / 2 := by ring
    rw [e5]
    linear_combination ((q : ℂ) ^ (1 / 2 - s) * (Real.pi : ℂ) ^ (s - 1) * Complex.Gamma (1 - s) * 2 *
      (2 : ℂ) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2)) * hspdiv
  · have hrefl := Complex.Gamma_mul_Gamma_one_sub ((s + 1) / 2)
    have e4 : 1 - (s + 1) / 2 = (1 - s) / 2 := by ring
    rw [e4] at hrefl
    have hden : Complex.Gamma ((s + 1) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
      have : ((s + 1) / 2).re = (s.re + 1) / 2 := by simp
      rw [this]; linarith)
    have hr := gamma_ratio_aux ((mul_comm _ _).trans hdup) hrefl
      (Complex.Gamma_ne_zero_of_re_pos hre1) hden
    unfold Xqe
    simp only [Nat.cast_one]
    have e6 : (1 - s + 1) / 2 = (1 - s) / 2 + 1 / 2 := by ring
    rw [e6, mul_div_assoc, hr, hP1, hP2, h2s]
    have e5 : (Real.pi : ℂ) * ((s + 1) / 2) = (Real.pi : ℂ) * (s + 1) / 2 := by ring
    rw [e5]
    linear_combination ((q : ℂ) ^ (1 / 2 - s) * (Real.pi : ℂ) ^ (s - 1) * Complex.Gamma (1 - s) * 2 *
      (2 : ℂ) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * (s + 1) / 2)) * hspdiv

private lemma div_pi_cpow (q : ℕ) (r : ℂ) :
    ((q : ℂ) / (Real.pi : ℂ)) ^ r = (q : ℂ) ^ r * (Real.pi : ℂ) ^ (-r) := by
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have e1 : ((q : ℂ) / (Real.pi : ℂ)) = ((q : ℝ) : ℂ) * ((Real.pi⁻¹ : ℝ) : ℂ) := by
    push_cast
    rw [div_eq_mul_inv]
  rw [e1, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg q) (inv_nonneg.mpr hpi0.le)]
  congr 1
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _
    (by rw [Complex.arg_ofReal_of_nonneg hpi0.le]; exact hpi0.ne), ← Complex.cpow_neg]

/-- Functional equation of a primitive character in asymmetric form. -/
private lemma L_one_sub_eq (q : ℕ) [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (e : ℕ) (he : (e = 0 ∧ χ.Even) ∨ (e = 1 ∧ χ.Odd)) (w : ℂ)
    (hw : 0 < w.re) (_hw1 : w.re < 1) :
    DirichletCharacter.LFunction χ (1 - w) =
      Xqe q e (1 - w) * DirichletCharacter.rootNumber χ * DirichletCharacter.LFunction χ⁻¹ w := by
  have hq1 : q ≠ 1 := hq.ne'
  have hγ : ∀ u : ℂ, DirichletCharacter.gammaFactor χ u = Complex.Gammaℝ (u + e) ∧
      DirichletCharacter.gammaFactor χ⁻¹ u = Complex.Gammaℝ (u + e) := by
    intro u
    rcases he with ⟨rfl, hev⟩ | ⟨rfl, hod⟩
    · have hev' : (χ⁻¹).Even := by
        show χ⁻¹ (-1) = 1
        rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from hev, inv_one]
      rw [hev.gammaFactor_def, hev'.gammaFactor_def]
      simp
    · have hod' : (χ⁻¹).Odd := by
        show χ⁻¹ (-1) = -1
        rw [MulChar.inv_apply_eq_inv', show χ (-1) = -1 from hod]
        norm_num
      rw [hod.gammaFactor_def, hod'.gammaFactor_def]
      simp
  have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ (1 - w) (Or.inr hq1)
  have h2 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ w (Or.inr hq1)
  have h3 := hχ.completedLFunction_one_sub w
  rw [(hγ _).1] at h1
  rw [(hγ _).2] at h2
  have hG0 : Complex.Gammaℝ (w + e) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by
    rw [Complex.add_re, Complex.natCast_re]
    exact add_pos_of_pos_of_nonneg hw (Nat.cast_nonneg e))
  have h2' : DirichletCharacter.completedLFunction χ⁻¹ w =
      DirichletCharacter.LFunction χ⁻¹ w * Complex.Gammaℝ (w + e) := by
    rw [h2]; field_simp
  rw [h1, h3, h2']
  unfold Xqe
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, div_pi_cpow]
  have e1 : (1 : ℂ) / 2 - (1 - w) = w - 1 / 2 := by ring
  have e2 : (1 - (1 - w) + (e : ℂ)) / 2 = (w + e) / 2 := by ring
  rw [e1, e2]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e3 : (Real.pi : ℂ) ^ (-(w + e) / 2) =
      (Real.pi : ℂ) ^ (-(w - 1 / 2)) * (Real.pi : ℂ) ^ (-(1 - w + e) / 2) := by
    rw [← Complex.cpow_add _ _ hpi]
    congr 1
    ring
  rw [e3]
  have hne : (Real.pi : ℂ) ^ (-(1 - w + e) / 2) ≠ 0 := by
    intro h
    rw [Complex.cpow_eq_zero_iff] at h
    exact hpi h.1
  have key : ∀ (A ε L C P G1 G2 : ℂ), P ≠ 0 →
      A * ε * (L * (C * P * G1)) / (P * G2) = A * C * G1 / G2 * ε * L := by
    intro A ε L C P G1 G2 hP
    rw [show A * ε * (L * (C * P * G1)) = P * (A * C * G1 * ε * L) by ring,
      mul_div_mul_left _ _ hP]
    ring
  exact key _ _ _ _ _ _ _ hne

private lemma L_pair_eq (q : ℕ) [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (e : ℕ) (he : (e = 0 ∧ χ.Even) ∨ (e = 1 ∧ χ.Odd)) (a b : ℂ)
    (ha0 : 0 < a.re) (ha1 : a.re < 1) (hb0 : 0 < b.re) (hb1 : b.re < 1) :
    DirichletCharacter.LFunction χ (1 - b) * DirichletCharacter.LFunction χ⁻¹ (1 - a) =
      Xqe q e (1 - b) * Xqe q e (1 - a) *
        (DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction χ⁻¹ b) := by
  have he' : (e = 0 ∧ (χ⁻¹).Even) ∨ (e = 1 ∧ (χ⁻¹).Odd) := by
    rcases he with ⟨h, hev⟩ | ⟨h, hod⟩
    · refine Or.inl ⟨h, ?_⟩
      show χ⁻¹ (-1) = 1
      rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from hev, inv_one]
    · refine Or.inr ⟨h, ?_⟩
      show χ⁻¹ (-1) = -1
      rw [MulChar.inv_apply_eq_inv', show χ (-1) = -1 from hod]
      norm_num
  have h1 := L_one_sub_eq q hq χ hχ e he b hb0 hb1
  have h2 := L_one_sub_eq q hq χ⁻¹ hχ.inv e he' a ha0 ha1
  rw [inv_inv] at h2
  have h3 := DirichletCharacter.rootNumber_mul_rootNumber_inv hχ
  rw [h1, h2]
  linear_combination (Xqe q e (1 - b) * Xqe q e (1 - a) * DirichletCharacter.LFunction χ⁻¹ b *
    DirichletCharacter.LFunction χ a) * h3

/-- Paper (3.3): the parity-weighted ratios sum from the two untwisted sums,
`(h_0 - h_1) Rsgn = 2 R^∨ - (h_0 + h_1) R`. Proof: functional equation of primitive characters
(Mathlib `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`) for `χ` and `star χ`; the
two root numbers multiply to 1; split the sum by parity. -/
theorem parity_identity (q : ℕ) [NeZero q] (hq : 1 < q) (a b s t : ℂ)
    (ha0 : 0 < a.re) (ha1 : a.re < 1) (hb0 : 0 < b.re) (hb1 : b.re < 1) :
    hdiff q a b * Rsgn q a b s t =
      2 * Rsum q (1 - b) (1 - a) s t - hsum q a b * Rsum q a b s t := by
  classical
  unfold Rsgn Rsum
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun χ hχ => ?_)
  have hprim : χ.IsPrimitive := by
    have h := hχ
    simp only [prim, Finset.mem_filter] at h
    exact h.2
  rw [MulChar.star_eq_inv χ]
  rcases χ.even_or_odd with hev | hod
  · have hp := L_pair_eq q hq χ hprim 0 (Or.inl ⟨rfl, hev⟩) a b ha0 ha1 hb0 hb1
    have h1 : χ (-1 : ZMod q) = 1 := hev
    rw [h1, hp]
    unfold hdiff hsum
    ring
  · have hp := L_pair_eq q hq χ hprim 1 (Or.inr ⟨rfl, hod⟩) a b ha0 ha1 hb0 hb1
    have h1 : χ (-1 : ZMod q) = -1 := hod
    rw [h1, hp]
    unfold hdiff hsum
    ring

private lemma Xqe_one_sub (q e : ℕ) (hq : 0 < q) (he : e = 0 ∨ e = 1) (a : ℂ)
    (h0 : 0 < a.re) (h1 : a.re < 1) :
    Xqe q e (1 - a) = 2 * (q : ℂ) ^ (a - 1 / 2) * (2 * (Real.pi : ℂ)) ^ (-a) * Complex.Gamma a *
      Complex.sin ((Real.pi : ℂ) * (1 - a + (e : ℂ)) / 2) := by
  have hre : (1 - a).re = 1 - a.re := by rw [Complex.sub_re, Complex.one_re]
  rw [Xqe_closed_form q e hq he (1 - a) (by rw [hre]; linarith) (by rw [hre]; linarith)]
  have e1 : (1 : ℂ) / 2 - (1 - a) = a - 1 / 2 := by ring
  have e2 : (1 - a) - 1 = -a := by ring
  have e3 : 1 - (1 - a) = a := by ring
  rw [e1, e2, e3]

/-- The factor common to `h_0` and `h_1`, one variable. -/
private noncomputable def afac (q : ℕ) (a : ℂ) : ℂ :=
  (q : ℂ) ^ (a - 1 / 2) * (2 * (Real.pi : ℂ)) ^ (-a) * Complex.Gamma a

private lemma hdiff_hsum_closed (q : ℕ) (hq : 0 < q) (a b : ℂ)
    (ha0 : 0 < a.re) (ha1 : a.re < 1) (hb0 : 0 < b.re) (hb1 : b.re < 1) :
    hdiff q a b = 4 * afac q a * afac q b * Complex.cos ((Real.pi : ℂ) * (a + b) / 2) ∧
    hsum q a b = 4 * afac q a * afac q b * Complex.cos ((Real.pi : ℂ) * (a - b) / 2) := by
  have s0 : ∀ c : ℂ, Complex.sin ((Real.pi : ℂ) * (1 - c + ((0 : ℕ) : ℂ)) / 2) =
      Complex.cos ((Real.pi : ℂ) * c / 2) := by
    intro c
    rw [Nat.cast_zero, add_zero, show (Real.pi : ℂ) * (1 - c) / 2 =
      (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * c / 2 by ring, Complex.sin_pi_div_two_sub]
  have s1 : ∀ c : ℂ, Complex.sin ((Real.pi : ℂ) * (1 - c + ((1 : ℕ) : ℂ)) / 2) =
      Complex.sin ((Real.pi : ℂ) * c / 2) := by
    intro c
    rw [Nat.cast_one, show (Real.pi : ℂ) * (1 - c + 1) / 2 =
      (Real.pi : ℂ) - (Real.pi : ℂ) * c / 2 by ring, Complex.sin_pi_sub]
  have ca : Complex.cos ((Real.pi : ℂ) * (a + b) / 2) =
      Complex.cos ((Real.pi : ℂ) * a / 2) * Complex.cos ((Real.pi : ℂ) * b / 2) -
        Complex.sin ((Real.pi : ℂ) * a / 2) * Complex.sin ((Real.pi : ℂ) * b / 2) := by
    rw [show (Real.pi : ℂ) * (a + b) / 2 = (Real.pi : ℂ) * a / 2 + (Real.pi : ℂ) * b / 2 by ring,
      Complex.cos_add]
  have cs : Complex.cos ((Real.pi : ℂ) * (a - b) / 2) =
      Complex.cos ((Real.pi : ℂ) * a / 2) * Complex.cos ((Real.pi : ℂ) * b / 2) +
        Complex.sin ((Real.pi : ℂ) * a / 2) * Complex.sin ((Real.pi : ℂ) * b / 2) := by
    rw [show (Real.pi : ℂ) * (a - b) / 2 = (Real.pi : ℂ) * a / 2 - (Real.pi : ℂ) * b / 2 by ring,
      Complex.cos_sub]
  unfold hdiff hsum afac
  rw [Xqe_one_sub q 0 hq (Or.inl rfl) a ha0 ha1, Xqe_one_sub q 0 hq (Or.inl rfl) b hb0 hb1,
    Xqe_one_sub q 1 hq (Or.inr rfl) a ha0 ha1, Xqe_one_sub q 1 hq (Or.inr rfl) b hb0 hb1,
    s0, s0, s1, s1, ca, cs]
  constructor <;> ring

private lemma sg_add_bounds (η : ℝ) (x : ℝ) (u : ℂ) (hu : ‖u‖ ≤ η / 8) :
    1 / 2 + 7 * η / 8 ≤ (sg η x + u).re ∧ (sg η x + u).re ≤ 1 / 2 + 9 * η / 8 ∧
      |(sg η x + u).im - x| ≤ η / 8 := by
  have h1 := abs_le.mp ((Complex.abs_re_le_norm u).trans hu)
  have h2 := (Complex.abs_im_le_norm u).trans hu
  have hre : (sg η x + u).re = 1 / 2 + η + u.re := by simp [sg]
  have him : (sg η x + u).im = x + u.im := by simp [sg]
  rw [hre, him]
  refine ⟨by linarith [h1.1], by linarith [h1.2], ?_⟩
  rw [add_sub_cancel_left]
  exact h2

private lemma afac_lower_pt (c : ℝ) (hc : 0 < c)
    (hΓ : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ t : ℝ,
      c * Real.exp (-(Real.pi / 2) * |t|) ≤ ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
    (q : ℕ) (hq : 0 < q) (a : ℂ) (x : ℝ) (hr1 : 1 / 2 ≤ a.re) (hr2 : a.re ≤ 1)
    (him : |a.im - x| ≤ 1) :
    (2 * Real.pi) ^ (-1 : ℝ) * (c * Real.exp (-(Real.pi / 2))) * Real.exp (-(Real.pi / 2) * |x|) ≤
      ‖afac q a‖ := by
  unfold afac
  rw [norm_mul, norm_mul]
  have h1 : 1 ≤ ‖(q : ℂ) ^ (a - 1 / 2)‖ := by
    rw [Complex.norm_natCast_cpow_of_pos hq]
    apply Real.one_le_rpow (by exact_mod_cast hq)
    have : (a - 1 / 2).re = a.re - 1 / 2 := by simp
    rw [this]; linarith
  have h2 : (2 * Real.pi) ^ (-1 : ℝ) ≤ ‖(2 * (Real.pi : ℂ)) ^ (-a)‖ := by
    have : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
  have h3 : c * Real.exp (-(Real.pi / 2) * (|x| + 1)) ≤ ‖Complex.Gamma a‖ := by
    have h := hΓ a.re ⟨hr1, hr2⟩ a.im
    rw [Complex.re_add_im] at h
    refine le_trans ?_ h
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.exp_le_exp.mpr
    have h' : |a.im| ≤ |x| + 1 := by
      have := abs_sub_abs_le_abs_sub a.im x
      linarith
    nlinarith [Real.pi_pos]
  calc (2 * Real.pi) ^ (-1 : ℝ) * (c * Real.exp (-(Real.pi / 2))) * Real.exp (-(Real.pi / 2) * |x|)
      = 1 * (2 * Real.pi) ^ (-1 : ℝ) * (c * Real.exp (-(Real.pi / 2) * (|x| + 1))) := by
        rw [show -(Real.pi / 2) * (|x| + 1) = -(Real.pi / 2) + -(Real.pi / 2) * |x| by ring,
          Real.exp_add]
        ring
    _ ≤ ‖(q : ℂ) ^ (a - 1 / 2)‖ * ‖(2 * (Real.pi : ℂ)) ^ (-a)‖ * ‖Complex.Gamma a‖ :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) (norm_nonneg _)) h3 (by positivity)
          (by positivity)

private lemma cos_sum_lower (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (a b : ℂ) (x y : ℝ)
    (ha1 : 1 / 2 + 7 * η / 8 ≤ a.re) (ha2 : a.re ≤ 1 / 2 + 9 * η / 8)
    (hb1 : 1 / 2 + 7 * η / 8 ≤ b.re) (hb2 : b.re ≤ 1 / 2 + 9 * η / 8)
    (ha3 : |a.im - x| ≤ η / 8) (hb3 : |b.im - y| ≤ η / 8) :
    7 * η / 8 * Real.exp (-1) * Real.exp (Real.pi / 2 * |x + y|) ≤
      ‖Complex.cos ((Real.pi : ℂ) * (a + b) / 2)‖ := by
  have hpi := Real.pi_pos
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have ew : (Real.pi : ℂ) * (a + b) / 2 = ((Real.pi / 2 : ℝ) : ℂ) * (a + b) := by
    push_cast; ring
  rw [ew]
  have hwre : (((Real.pi / 2 : ℝ) : ℂ) * (a + b)).re = Real.pi / 2 * (a.re + b.re) := by
    rw [Complex.re_ofReal_mul, Complex.add_re]
  have hwim : (((Real.pi / 2 : ℝ) : ℂ) * (a + b)).im = Real.pi / 2 * (a.im + b.im) := by
    rw [Complex.im_ofReal_mul, Complex.add_im]
  have hcre : ∀ w : ℂ, (Complex.cos w).re = Real.cos w.re * Real.cosh w.im := by
    intro w
    conv_lhs => rw [Complex.cos_eq w]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
    simp
    exact Or.inl (Complex.cos_ofReal_re _)
  have hcos : Real.cos (Real.pi / 2 * (a.re + b.re)) =
      -Real.sin (Real.pi / 2 * (a.re + b.re - 1)) := by
    rw [show Real.pi / 2 * (a.re + b.re) = Real.pi / 2 * (a.re + b.re - 1) + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two]
  have hsin : 7 * η / 4 ≤ Real.sin (Real.pi / 2 * (a.re + b.re - 1)) := by
    have h := Real.mul_le_sin (x := Real.pi / 2 * (a.re + b.re - 1))
      (mul_nonneg (by positivity) (by linarith))
      (mul_le_of_le_one_right (by positivity) (by linarith))
    have e : 2 / Real.pi * (Real.pi / 2 * (a.re + b.re - 1)) = a.re + b.re - 1 := by field_simp
    rw [e] at h
    linarith
  have hcosh : Real.exp (-1) * Real.exp (Real.pi / 2 * |x + y|) / 2 ≤
      Real.cosh (Real.pi / 2 * (a.im + b.im)) := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have h1 : Real.pi / 2 * |x + y| - 1 ≤ |Real.pi / 2 * (a.im + b.im)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
      have h' : |x + y - (a.im + b.im)| ≤ η / 4 := by
        have e : x + y - (a.im + b.im) = -(a.im - x) + -(b.im - y) := by ring
        rw [e]
        calc |-(a.im - x) + -(b.im - y)| ≤ |-(a.im - x)| + |-(b.im - y)| := abs_add_le _ _
          _ ≤ η / 8 + η / 8 := by rw [abs_neg, abs_neg]; linarith
          _ = η / 4 := by ring
      have h'' : |x + y| - η / 4 ≤ |a.im + b.im| := by
        have h := abs_sub_abs_le_abs_sub (x + y) (a.im + b.im)
        linarith
      have hA := mul_le_mul_of_nonneg_left h'' (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      have hB : Real.pi * η ≤ 4 * (1 / 16) := mul_le_mul hpi4 hη'.le hη.le (by norm_num)
      nlinarith
    have h2 : Real.exp (-1) * Real.exp (Real.pi / 2 * |x + y|) ≤
        Real.exp |Real.pi / 2 * (a.im + b.im)| := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    have h3 : 0 < Real.exp (-|Real.pi / 2 * (a.im + b.im)|) := Real.exp_pos _
    linarith
  calc 7 * η / 8 * Real.exp (-1) * Real.exp (Real.pi / 2 * |x + y|)
      = (7 * η / 4) * (Real.exp (-1) * Real.exp (Real.pi / 2 * |x + y|) / 2) := by ring
    _ ≤ Real.sin (Real.pi / 2 * (a.re + b.re - 1)) * Real.cosh (Real.pi / 2 * (a.im + b.im)) :=
        mul_le_mul hsin hcosh (by positivity) (by linarith)
    _ = |(Complex.cos (((Real.pi / 2 : ℝ) : ℂ) * (a + b))).re| := by
        rw [hcre, hwre, hwim, hcos, neg_mul, abs_neg,
          abs_of_nonneg (mul_nonneg (by linarith) (Real.cosh_pos _).le)]
    _ ≤ ‖Complex.cos (((Real.pi / 2 : ℝ) : ℂ) * (a + b))‖ := Complex.abs_re_le_norm _

private lemma cos_diff_upper (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (a b : ℂ) (x y : ℝ)
    (ha3 : |a.im - x| ≤ η / 8) (hb3 : |b.im - y| ≤ η / 8) :
    ‖Complex.cos ((Real.pi : ℂ) * (a - b) / 2)‖ ≤
      Real.exp 1 * Real.exp (Real.pi / 2 * |x - y|) := by
  have hpi := Real.pi_pos
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have ew : (Real.pi : ℂ) * (a - b) / 2 = ((Real.pi / 2 : ℝ) : ℂ) * (a - b) := by
    push_cast; ring
  rw [ew]
  refine (norm_cos_le _).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Complex.im_ofReal_mul, Complex.sub_im, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
  have h1 : |a.im - b.im| ≤ |x - y| + η / 4 := by
    have e : a.im - b.im = (x - y) + ((a.im - x) + -(b.im - y)) := by ring
    rw [e]
    calc |(x - y) + ((a.im - x) + -(b.im - y))| ≤ |x - y| + |(a.im - x) + -(b.im - y)| :=
          abs_add_le _ _
      _ ≤ |x - y| + (|a.im - x| + |-(b.im - y)|) := by
          have := abs_add_le (a.im - x) (-(b.im - y))
          linarith
      _ ≤ |x - y| + η / 4 := by rw [abs_neg]; linarith
  have hA := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Real.pi / 2)
  have hB : Real.pi * η ≤ 4 * (1 / 16) := mul_le_mul hpi4 hη'.le hη.le (by norm_num)
  nlinarith

private lemma parity_coeff_core (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (c : ℝ) (hc : 0 < c)
    (q : ℕ) (hq : 0 < q) (a b : ℂ) (x y : ℝ)
    (ha1 : 1 / 2 + 7 * η / 8 ≤ a.re) (ha2 : a.re ≤ 1 / 2 + 9 * η / 8)
    (hb1 : 1 / 2 + 7 * η / 8 ≤ b.re) (hb2 : b.re ≤ 1 / 2 + 9 * η / 8)
    (ha3 : |a.im - x| ≤ η / 8) (hb3 : |b.im - y| ≤ η / 8)
    (hAa : c * Real.exp (-(Real.pi / 2) * |x|) ≤ ‖afac q a‖)
    (hAb : c * Real.exp (-(Real.pi / 2) * |y|) ≤ ‖afac q b‖) :
    hdiff q a b ≠ 0 ∧
    ‖(hdiff q a b)⁻¹‖ ≤ (4 * c * c * (7 * η / 8 * Real.exp (-1)))⁻¹ *
      Real.exp (Real.pi / 2 * (|x| + |y| - |x + y|)) ∧
    ‖hsum q a b / hdiff q a b‖ ≤ ((7 * η / 8 * Real.exp (-1))⁻¹ * Real.exp 1) *
      Real.exp (Real.pi / 2 * (|x| + |y| - |x + y|)) := by
  obtain ⟨hd, hs⟩ := hdiff_hsum_closed q hq a b (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hcs := cos_sum_lower η hη hη' a b x y ha1 ha2 hb1 hb2 ha3 hb3
  have hcd := cos_diff_upper η hη hη' a b x y ha3 hb3
  have hxa : 0 < c * Real.exp (-(Real.pi / 2) * |x|) := by positivity
  have hyb : 0 < c * Real.exp (-(Real.pi / 2) * |y|) := by positivity
  have hk : 0 < 7 * η / 8 * Real.exp (-1) := by positivity
  have hcsn : 0 < 7 * η / 8 * Real.exp (-1) * Real.exp (Real.pi / 2 * |x + y|) := by positivity
  have hcospos : 0 < ‖Complex.cos ((Real.pi : ℂ) * (a + b) / 2)‖ := lt_of_lt_of_le hcsn hcs
  have hApos : 0 < ‖afac q a‖ := lt_of_lt_of_le hxa hAa
  have hBpos : 0 < ‖afac q b‖ := lt_of_lt_of_le hyb hAb
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  have hE : Real.exp (-(Real.pi / 2 * (|x| + |y| - |x + y|))) =
      Real.exp (-(Real.pi / 2) * |x|) * Real.exp (-(Real.pi / 2) * |y|) *
        Real.exp (Real.pi / 2 * |x + y|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hlow : 4 * c * c * (7 * η / 8 * Real.exp (-1)) *
      Real.exp (-(Real.pi / 2 * (|x| + |y| - |x + y|))) ≤ ‖hdiff q a b‖ := by
    rw [hd, norm_mul, norm_mul, norm_mul, h4, hE]
    have s1 : 4 * (c * Real.exp (-(Real.pi / 2) * |x|)) ≤ 4 * ‖afac q a‖ :=
      mul_le_mul_of_nonneg_left hAa (by norm_num)
    have s2 := mul_le_mul s1 hAb hyb.le (by positivity)
    have s3 := mul_le_mul s2 hcs hcsn.le (by positivity)
    calc _ = 4 * (c * Real.exp (-(Real.pi / 2) * |x|)) * (c * Real.exp (-(Real.pi / 2) * |y|)) *
          (7 * η / 8 * Real.exp (-1) * Real.exp (Real.pi / 2 * |x + y|)) := by ring
      _ ≤ _ := s3
  have hlowpos : 0 < 4 * c * c * (7 * η / 8 * Real.exp (-1)) *
      Real.exp (-(Real.pi / 2 * (|x| + |y| - |x + y|))) := by positivity
  have hne : hdiff q a b ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hlowpos hlow)
  refine ⟨hne, ?_, ?_⟩
  · rw [norm_inv]
    calc ‖hdiff q a b‖⁻¹ ≤ (4 * c * c * (7 * η / 8 * Real.exp (-1)) *
          Real.exp (-(Real.pi / 2 * (|x| + |y| - |x + y|))))⁻¹ := inv_anti₀ hlowpos hlow
      _ = _ := by rw [mul_inv, ← Real.exp_neg, neg_neg]
  · have h4AB : 4 * afac q a * afac q b ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_
      · exact norm_pos_iff.mp hApos
      · exact norm_pos_iff.mp hBpos
    rw [hs, hd, mul_div_mul_left _ _ h4AB, norm_div, div_le_iff₀ hcospos]
    have hsplit : Real.exp (Real.pi / 2 * (|x| + |y|)) =
        Real.exp (Real.pi / 2 * (|x| + |y| - |x + y|)) * Real.exp (Real.pi / 2 * |x + y|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hxy : |x - y| ≤ |x| + |y| := by
      have := abs_add_le x (-y)
      rwa [abs_neg, ← sub_eq_add_neg] at this
    calc ‖Complex.cos ((Real.pi : ℂ) * (a - b) / 2)‖
        ≤ Real.exp 1 * Real.exp (Real.pi / 2 * |x - y|) := hcd
      _ ≤ Real.exp 1 * Real.exp (Real.pi / 2 * (|x| + |y|)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left hxy (by positivity)
      _ = ((7 * η / 8 * Real.exp (-1))⁻¹ * Real.exp 1) *
            Real.exp (Real.pi / 2 * (|x| + |y| - |x + y|)) *
            (7 * η / 8 * Real.exp (-1) * Real.exp (Real.pi / 2 * |x + y|)) := by
          rw [hsplit]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hcs (by positivity)

/-- Paper (3.4) and the bounds below it: on the numerator discs `h_0 - h_1 ≠ 0`, and both
`1/(h_0 - h_1)` and `(h_0 + h_1)/(h_0 - h_1)` are `≪ exp((π/2)(|x| + |y| - |x+y|))`, uniformly in `q`.
Proof: `Xqe_closed_form` gives `h_0 - h_1 = -4 q^z (2π)^(-z-1) Γ(a) Γ(b) sin(πz/2)` and
`(h_0 + h_1)/(h_0 - h_1) = -cos(π(a-b)/2)/sin(πz/2)`, `z = a + b - 1`; Stirling lower bound. -/
theorem parity_coeff_bounds (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ (x y : ℝ) (u v : ℂ), ‖u‖ ≤ η / 8 → ‖v‖ ≤ η / 8 →
      hdiff q (sg η x + u) (sg η y + v) ≠ 0 ∧
      ‖(hdiff q (sg η x + u) (sg η y + v))⁻¹‖ ≤
        C * Real.exp (Real.pi / 2 * (|x| + |y| - |x + y|)) ∧
      ‖hsum q (sg η x + u) (sg η y + v) / hdiff q (sg η x + u) (sg η y + v)‖ ≤
        C * Real.exp (Real.pi / 2 * (|x| + |y| - |x + y|)) := by
  obtain ⟨c0, hc0, hΓ⟩ := gamma_lower_strip (1 / 2) 1 le_rfl
  have hcpos : 0 < (2 * Real.pi) ^ (-1 : ℝ) * (c0 * Real.exp (-(Real.pi / 2))) := by positivity
  have hk : 0 < 7 * η / 8 * Real.exp (-1) := by positivity
  refine ⟨(4 * ((2 * Real.pi) ^ (-1 : ℝ) * (c0 * Real.exp (-(Real.pi / 2)))) *
      ((2 * Real.pi) ^ (-1 : ℝ) * (c0 * Real.exp (-(Real.pi / 2)))) *
      (7 * η / 8 * Real.exp (-1)))⁻¹ + (7 * η / 8 * Real.exp (-1))⁻¹ * Real.exp 1,
    by positivity, ?_⟩
  intro q hq x y u v hu hv
  obtain ⟨ha1, ha2, ha3⟩ := sg_add_bounds η x u hu
  obtain ⟨hb1, hb2, hb3⟩ := sg_add_bounds η y v hv
  have hAa := afac_lower_pt c0 hc0 hΓ q hq (sg η x + u) x (by linarith) (by linarith)
    (by linarith)
  have hAb := afac_lower_pt c0 hc0 hΓ q hq (sg η y + v) y (by linarith) (by linarith)
    (by linarith)
  obtain ⟨h1, h2, h3⟩ := parity_coeff_core η hη hη' _ hcpos q hq (sg η x + u) (sg η y + v) x y
    ha1 ha2 hb1 hb2 ha3 hb3 hAa hAb
  have hEpos : 0 < Real.exp (Real.pi / 2 * (|x| + |y| - |x + y|)) := Real.exp_pos _
  have hpos1 : 0 ≤ (4 * ((2 * Real.pi) ^ (-1 : ℝ) * (c0 * Real.exp (-(Real.pi / 2)))) *
      ((2 * Real.pi) ^ (-1 : ℝ) * (c0 * Real.exp (-(Real.pi / 2)))) *
      (7 * η / 8 * Real.exp (-1)))⁻¹ := by positivity
  have hpos2 : 0 ≤ (7 * η / 8 * Real.exp (-1))⁻¹ * Real.exp 1 := by positivity
  refine ⟨h1, h2.trans ?_, h3.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hEpos.le
  · exact mul_le_mul_of_nonneg_right (by linarith) hEpos.le

/-- The regular part of the reflected kernel: `F(u,v) = u v kPhi(u,v)` on the torus. -/
private noncomputable def kPhi (q : ℕ) [NeZero q] (s t u v : ℂ) : ℂ :=
  gq q u * gq q v * (Xdiff q (s + u) (t + v) *
    (zetaQ q (1 - (t + v) + (1 - (s + u))) * zetaQ q (s + t) *
      Aq q (1 - (t + v)) (1 - (s + u)) s t))

private lemma kPhi_diff_right (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q : ℕ)
    [NeZero q] (s t : ℂ) (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η) (u v : ℂ)
    (hu : ‖u‖ ≤ η / 8) (hv : ‖v‖ ≤ η / 8) :
    DifferentiableAt ℂ (fun v => kPhi q s t u v) v := by
  have hur := abs_le.mp ((Complex.abs_re_le_norm u).trans hu)
  have hvr := abs_le.mp ((Complex.abs_re_le_norm v).trans hv)
  have d1 : DifferentiableAt ℂ (gq q) v := differentiableAt_gq hGRH q v (by linarith)
  have dadd : DifferentiableAt ℂ (fun v : ℂ => t + v) v :=
    (differentiableAt_const _).add differentiableAt_id
  have d2 : DifferentiableAt ℂ (fun v => Xdiff q (s + u) (t + v)) v :=
    (differentiableAt_Xdiff_right q (s + u) (t + v)
      (by rw [Complex.add_re, ht]; linarith [hvr.2])).comp v dadd
  have d3 : DifferentiableAt ℂ (fun v => zetaQ q (1 - (t + v) + (1 - (s + u)))) v := by
    have hne : 1 - (t + v) + (1 - (s + u)) ≠ 1 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, hs, ht] at h'
      linarith [hur.1, hvr.1]
    have hin : DifferentiableAt ℂ (fun v : ℂ => 1 - (t + v) + (1 - (s + u))) v :=
      ((differentiableAt_const _).sub dadd).add (differentiableAt_const _)
    exact (differentiableAt_zetaQ q _ hne).comp v hin
  have d4 : DifferentiableAt ℂ (fun v => Aq q (1 - (t + v)) (1 - (s + u)) s t) v :=
    differentiableAt_Aq q (A := fun v => 1 - (t + v)) (B := fun _ => 1 - (s + u)) s t
      ((differentiable_const _).sub ((differentiable_const _).add differentiable_id))
      (differentiable_const _)
      (by rw [Complex.add_re, hs, ht]; linarith) v
      (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith [hvr.2])
      (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith [hur.2])
  unfold kPhi
  exact ((differentiableAt_const _).mul d1).mul
    (d2.mul ((d3.mul (differentiableAt_const _)).mul d4))

private lemma kPhi_diff_left (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q : ℕ)
    [NeZero q] (s t : ℂ) (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η) (u v : ℂ)
    (hu : ‖u‖ ≤ η / 8) (hv : ‖v‖ ≤ η / 8) :
    DifferentiableAt ℂ (fun u => kPhi q s t u v) u := by
  have hur := abs_le.mp ((Complex.abs_re_le_norm u).trans hu)
  have hvr := abs_le.mp ((Complex.abs_re_le_norm v).trans hv)
  have d1 : DifferentiableAt ℂ (gq q) u := differentiableAt_gq hGRH q u (by linarith)
  have dadd : DifferentiableAt ℂ (fun u : ℂ => s + u) u :=
    (differentiableAt_const _).add differentiableAt_id
  have d2 : DifferentiableAt ℂ (fun u => Xdiff q (s + u) (t + v)) u :=
    (differentiableAt_Xdiff_left q (t + v) (s + u)
      (by rw [Complex.add_re, hs]; linarith [hur.2])).comp u dadd
  have d3 : DifferentiableAt ℂ (fun u => zetaQ q (1 - (t + v) + (1 - (s + u)))) u := by
    have hne : 1 - (t + v) + (1 - (s + u)) ≠ 1 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, hs, ht] at h'
      linarith [hur.1, hvr.1]
    have hin : DifferentiableAt ℂ (fun u : ℂ => 1 - (t + v) + (1 - (s + u))) u :=
      (differentiableAt_const _).add ((differentiableAt_const _).sub dadd)
    exact (differentiableAt_zetaQ q _ hne).comp u hin
  have d4 : DifferentiableAt ℂ (fun u => Aq q (1 - (t + v)) (1 - (s + u)) s t) u :=
    differentiableAt_Aq q (A := fun _ => 1 - (t + v)) (B := fun u => 1 - (s + u)) s t
      (differentiable_const _)
      ((differentiable_const _).sub ((differentiable_const _).add differentiable_id))
      (by rw [Complex.add_re, hs, ht]; linarith) u
      (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith [hvr.2])
      (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith [hur.2])
  unfold kPhi
  exact (d1.mul (differentiableAt_const _)).mul
    (d2.mul ((d3.mul (differentiableAt_const _)).mul d4))

private lemma kernel_mix_core (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q : ℕ)
    [NeZero q] (s t : ℂ) (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η) :
    mixCoeff (η / 8) (fun u v => Xdiff q (s + u) (t + v) *
        Zq q (1 - (t + v)) (1 - (s + u)) s t) = Xdiff q s t * Cq q (s + t - 1) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hr : 0 < η / 8 := by positivity
  have hf : ∀ u v : ℂ, ‖u‖ = η / 8 → ‖v‖ = η / 8 →
      Xdiff q (s + u) (t + v) * Zq q (1 - (t + v)) (1 - (s + u)) s t =
        u * v * kPhi q s t u v := by
    intro u v hu hv
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, norm_zero] at hu
      linarith
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, norm_zero] at hv
      linarith
    have e1 : 1 - (t + v) + t = 1 - v := by ring
    have e2 : 1 - (s + u) + s = 1 - u := by ring
    unfold Zq kPhi
    rw [e1, e2, div_eq_mul_inv, mul_inv, inv_zetaQ_one_sub q v hv0, inv_zetaQ_one_sub q u hu0]
    ring
  have h1 : ∀ u : ℂ, ‖u‖ = η / 8 →
      DiffContOnCl ℂ (fun v => kPhi q s t u v) (Metric.ball 0 (η / 8)) := by
    intro u hu
    refine DifferentiableOn.diffContOnCl_ball (U := Metric.closedBall 0 (η / 8)) ?_ subset_rfl
    intro v hv
    exact (kPhi_diff_right hGRH η hη hη' q s t hs ht u v hu.le
      (mem_closedBall_zero_iff.mp hv)).differentiableWithinAt
  have h2 : DiffContOnCl ℂ (fun u => kPhi q s t u 0) (Metric.ball 0 (η / 8)) := by
    refine DifferentiableOn.diffContOnCl_ball (U := Metric.closedBall 0 (η / 8)) ?_ subset_rfl
    intro u hu
    exact (kPhi_diff_left hGRH η hη hη' q s t hs ht u 0 (mem_closedBall_zero_iff.mp hu)
      (by rw [norm_zero]; exact hr.le)).differentiableWithinAt
  rw [mixCoeff_eq (η / 8) hr
    (fun u v => Xdiff q (s + u) (t + v) * Zq q (1 - (t + v)) (1 - (s + u)) s t)
    (fun u v => kPhi q s t u v) hf h1 h2]
  show kPhi q s t 0 0 = _
  unfold kPhi Cq
  simp only [add_zero]
  have e1 : (1 : ℂ) - t + (1 - s) = 1 - (s + t - 1) := by ring
  have hE := euler_identity q hq0 s t (by rw [Complex.add_re, hs, ht]; linarith)
  have hZ : zetaQ q (1 - (s + t - 1)) = riemannZeta (1 - (s + t - 1)) *
      ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (s + t - 1 - 1)) := by
    have e2 : -(1 - (s + t - 1)) = s + t - 1 - 1 := by ring
    unfold zetaQ
    rw [e2]
  rw [e1, hZ, ← gq_zero_sq q hq0, ← hE]
  ring

/-- Kernel identity of Section 2.1 behind (3.10): the mixed coefficient at `u = v = 0` of the
reflected term of (3.9) is `(M_0 X_0(s) X_0(t) - M_1 X_1(s) X_1(t)) C_q(s+t-1)`.
Proof: `1/ζ_q(1-u)` and `1/ζ_q(1-v)` vanish at 0 with derivative `-q/φ(q)` (RH for holomorphy on
the disc), so by the one-variable Cauchy formula applied twice only the value of the remaining
factor at `(0,0)` survives; there `ζ_q(1+z) A_q(1-t,1-s;s,t) = Gq q z` (Euler product). -/
theorem kernel_mix (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q : ℕ) [NeZero q]
    (hq : 1 < q) (x y : ℝ) :
    mixCoeff (η / 8) (fun u v => Xdiff q (sg η x + u) (sg η y + v) *
        Zq q (1 - (sg η y + v)) (1 - (sg η x + u)) (sg η x) (sg η y)) =
      Xdiff q (sg η x) (sg η y) * Cq q (sg η x + sg η y - 1) := by
  have hsre : (sg η x).re = 1 / 2 + η := by simp [sg]
  have htre : (sg η y).re = 1 / 2 + η := by simp [sg]
  exact kernel_mix_core hGRH η hη hη' q (sg η x) (sg η y) hsre htre

/-- The diagonal mixed coefficient is bounded (it is `P_q(z) ≪_η 1`, paper after (3.10)).
Proof: on the torus all four zeta arguments have real part `≥ 1 + 7η/4`, so
`|Z_q| ≤ ζ(1+7η/4)^4 exp(Σ_p 16/p^2)`; then the trivial bound for circle integrals. -/
theorem Zmix_bound (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ x y : ℝ, ‖Zmix η q (sg η x) (sg η y)‖ ≤ C := by
  obtain ⟨M, hM, hZ⟩ := norm_zetaQ_le (1 + 7 * η / 4) (by linarith)
  have hr : 0 < η / 8 := by positivity
  have hex : ∃ B : ℝ, 0 < B ∧ ∀ (q : ℕ) (x y : ℝ) (u v : ℂ), ‖u‖ = η / 8 → ‖v‖ = η / 8 →
      ‖Zq q (sg η x + u) (sg η y + v) (sg η x) (sg η y)‖ ≤ B := by
    refine ⟨M * M * (M * M) * Real.exp (∑' n : ℕ, 25 * (n : ℝ) ^ (-(3 / 2 : ℝ))),
      by positivity, ?_⟩
    intro q x y u v hu hv
    have hsre : (sg η x).re = 1 / 2 + η := by simp [sg]
    have htre : (sg η y).re = 1 / 2 + η := by simp [sg]
    have hur := abs_le.mp ((Complex.abs_re_le_norm u).trans hu.le)
    have hvr := abs_le.mp ((Complex.abs_re_le_norm v).trans hv.le)
    have r1 : (sg η x + u + (sg η y + v)).re = 1 + 2 * η + u.re + v.re := by
      simp only [Complex.add_re, hsre, htre]; ring
    have r2 : (sg η x + sg η y).re = 1 + 2 * η := by
      simp only [Complex.add_re, hsre, htre]; ring
    have r3 : (sg η x + u + sg η y).re = 1 + 2 * η + u.re := by
      simp only [Complex.add_re, hsre, htre]; ring
    have r4 : (sg η y + v + sg η x).re = 1 + 2 * η + v.re := by
      simp only [Complex.add_re, hsre, htre]; ring
    have z1 := (hZ q _ (by rw [r1]; linarith [hur.1, hvr.1])).1
    have z2 := (hZ q _ (by rw [r2]; linarith)).1
    have z3 := (hZ q _ (by rw [r3]; linarith [hur.1])).2
    have z4 := (hZ q _ (by rw [r4]; linarith [hvr.1])).2
    have zA := norm_Aq_le q (sg η x + u) (sg η y + v) (sg η x) (sg η y) (by rw [r2]; linarith)
      (by rw [r3]; linarith [hur.1]) (by rw [r4]; linarith [hvr.1])
    unfold Zq
    rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul]
    gcongr
  obtain ⟨B, hBpos, hB⟩ := hex
  refine ⟨((2 * Real.pi)⁻¹) ^ 2 * (2 * Real.pi * (η / 8) * (2 * Real.pi * (η / 8) *
    (B / ((η / 8) ^ 2 * (η / 8) ^ 2)))), by positivity, ?_⟩
  intro q _ x y
  unfold Zmix mixCoeff
  rw [norm_mul]
  have hnorm : ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ 2‖ = ((2 * Real.pi)⁻¹) ^ 2 := by
    rw [norm_pow, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [hnorm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply circleIntegral.norm_integral_le_of_norm_le_const hr.le
  intro u hu
  apply circleIntegral.norm_integral_le_of_norm_le_const hr.le
  intro v hv
  have hu' : ‖u‖ = η / 8 := mem_sphere_zero_iff_norm.mp hu
  have hv' : ‖v‖ = η / 8 := mem_sphere_zero_iff_norm.mp hv
  beta_reduce
  rw [norm_div, norm_mul, norm_pow, norm_pow, hu', hv']
  gcongr
  exact hB q x y u v hu' hv'

/-- Stirling bound for the functional-equation factor on the line (paper after (3.10)):
`|X_{q,e}(1/2+η+ix)| ≪_η q^(-η)`. Proof: library `norm_complex_gamma_strip_bounds` for `|x| ≥ 2`,
continuity on the compact part. -/
theorem Xqe_line_bound (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ q e : ℕ, 0 < q → (e = 0 ∨ e = 1) → ∀ x : ℝ,
      ‖Xqe q e (sg η x)‖ ≤ C * (q : ℝ) ^ (-η) := by
  obtain ⟨CG, hCG, hG⟩ := gamma_upper_line (1 / 2 - η) (by linarith) (by linarith)
  refine ⟨2 * (2 * Real.pi) ^ (η - 1 / 2) * CG, by positivity, ?_⟩
  intro q e hq he x
  have hre : (sg η x).re = 1 / 2 + η := by simp [sg]
  have him : (sg η x).im = x := by simp [sg]
  rw [Xqe_closed_form q e hq he (sg η x) (by rw [hre]; linarith) (by rw [hre]; linarith)]
  have h1 : ‖(q : ℂ) ^ (1 / 2 - sg η x)‖ = (q : ℝ) ^ (-η) := by
    rw [Complex.norm_natCast_cpow_of_pos hq]
    congr 1
    have : (1 / 2 - sg η x).re = 1 / 2 - (sg η x).re := by simp
    rw [this, hre]; ring
  have h2 : ‖(2 * (Real.pi : ℂ)) ^ (sg η x - 1)‖ = (2 * Real.pi) ^ (η - 1 / 2) := by
    have : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    congr 1
    have : (sg η x - 1).re = (sg η x).re - 1 := by simp
    rw [this, hre]; ring
  have h3 : ‖Complex.Gamma (1 - sg η x)‖ ≤ CG * Real.exp (-(Real.pi / 2) * |x|) := by
    have : 1 - sg η x = ((1 / 2 - η : ℝ) : ℂ) + ((-x : ℝ) : ℂ) * Complex.I := by
      unfold sg; push_cast; ring
    rw [this]
    simpa using hG (-x)
  have h4 : ‖Complex.sin ((Real.pi : ℂ) * (sg η x + (e : ℂ)) / 2)‖ ≤
      Real.exp (Real.pi / 2 * |x|) := by
    refine (norm_sin_le _).trans (le_of_eq ?_)
    have e1 : (Real.pi : ℂ) * (sg η x + (e : ℂ)) / 2 =
        ((Real.pi / 2 : ℝ) : ℂ) * (sg η x + (e : ℂ)) := by push_cast; ring
    have e2 : (sg η x + (e : ℂ)).im = x := by simp [him]
    rw [e1, Complex.im_ofReal_mul, e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
  have hprod : ‖Complex.Gamma (1 - sg η x)‖ *
      ‖Complex.sin ((Real.pi : ℂ) * (sg η x + (e : ℂ)) / 2)‖ ≤ CG := by
    calc _ ≤ (CG * Real.exp (-(Real.pi / 2) * |x|)) * Real.exp (Real.pi / 2 * |x|) :=
          mul_le_mul h3 h4 (norm_nonneg _) (by positivity)
      _ = CG := by rw [mul_assoc, ← Real.exp_add]; simp
  have h20 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_mul, norm_mul, norm_mul, norm_mul, h1, h2, h20]
  calc 2 * (q : ℝ) ^ (-η) * (2 * Real.pi) ^ (η - 1 / 2) * ‖Complex.Gamma (1 - sg η x)‖ *
        ‖Complex.sin ((Real.pi : ℂ) * (sg η x + (e : ℂ)) / 2)‖
      = (2 * (2 * Real.pi) ^ (η - 1 / 2) * (q : ℝ) ^ (-η)) * (‖Complex.Gamma (1 - sg η x)‖ *
        ‖Complex.sin ((Real.pi : ℂ) * (sg η x + (e : ℂ)) / 2)‖) := by ring
    _ ≤ (2 * (2 * Real.pi) ^ (η - 1 / 2) * (q : ℝ) ^ (-η)) * CG :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 2 * (2 * Real.pi) ^ (η - 1 / 2) * CG * (q : ℝ) ^ (-η) := by ring

/-- Bound for `C_q` on `Re z = 2η` (paper after (3.10), from (2.6)): `|C_q(z)| ≪_{η,ε} q^ε (1+|Im z|)`.
Proof: `zeta_poly_bound` at `1 - z`, absolute convergence of `Gq`, `q/φ(q) ≪ q^ε`, `2^ω(q) ≪ q^ε`. -/
theorem Cq_line_bound (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ w : ℝ,
      ‖Cq q (zl η w)‖ ≤ C * (q : ℝ) ^ ε * (1 + |w|) := by
  intro ε hε
  obtain ⟨Cz, hCz, hz⟩ := zeta_poly_bound
  obtain ⟨CG, hCG, hG⟩ := norm_Gq_le (2 * η) (by linarith) (by linarith)
  obtain ⟨Cw, hCw, hw⟩ := pow_card_primeFactors_le 8 (by norm_num) ε hε
  have hzre : ∀ w : ℝ, (zl η w).re = 2 * η := by intro w; simp [zl]
  have hzim : ∀ w : ℝ, (zl η w).im = w := by intro w; simp [zl]
  have hcont : ContinuousOn (fun w : ℝ => riemannZeta (1 - zl η w))
      (Set.Icc (-(1 / 4) : ℝ) (1 / 4)) := by
    intro w _
    have hne : 1 - zl η w ≠ 1 := by
      intro h
      have h' := congrArg Complex.re h
      rw [Complex.sub_re, hzre, Complex.one_re] at h'
      linarith
    have h1 : ContinuousAt riemannZeta (1 - zl η w) :=
      (differentiableAt_riemannZeta hne).continuousAt
    have h2 : ContinuousAt (fun w : ℝ => 1 - zl η w) w := by unfold zl; fun_prop
    exact (h1.comp_of_eq h2 rfl).continuousWithinAt
  obtain ⟨Ck, hk⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hzeta : ∀ w : ℝ, ‖riemannZeta (1 - zl η w)‖ ≤ (2 * Cz + |Ck|) * (1 + |w|) := by
    intro w
    have hre : (1 - zl η w).re = 1 - 2 * η := by rw [Complex.sub_re, hzre, Complex.one_re]
    have him : (1 - zl η w).im = -w := by rw [Complex.sub_im, hzim, Complex.one_im]; ring
    by_cases hw4 : 1 / 4 ≤ |w|
    · have h1 := hz (1 - zl η w) (by rw [hre]; linarith) (by
        have : (1 - zl η w) - 1 = -(zl η w) := by ring
        rw [this, norm_neg]
        calc (1 / 4 : ℝ) ≤ |w| := hw4
          _ = |(zl η w).im| := by rw [hzim]
          _ ≤ ‖zl η w‖ := Complex.abs_im_le_norm _)
      have hn : ‖1 - zl η w‖ ≤ 1 + |w| := by
        calc ‖1 - zl η w‖ ≤ |(1 - zl η w).re| + |(1 - zl η w).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ ≤ 1 + |w| := by
              rw [hre, him, abs_neg, abs_of_nonneg (by linarith)]; linarith
      calc _ ≤ Cz * (1 + ‖1 - zl η w‖) := h1
        _ ≤ Cz * (1 + (1 + |w|)) := by gcongr
        _ ≤ (2 * Cz + |Ck|) * (1 + |w|) := by nlinarith [abs_nonneg w, abs_nonneg Ck]
    · rw [not_le] at hw4
      have := hk w (abs_le.mp hw4.le)
      calc _ ≤ Ck := this
        _ ≤ |Ck| := le_abs_self _
        _ ≤ (2 * Cz + |Ck|) * (1 + |w|) := by nlinarith [abs_nonneg w, abs_nonneg Ck]
  refine ⟨(2 * Cz + |Ck|) * CG * Cw, by positivity, ?_⟩
  intro q hq w
  unfold Cq
  rw [norm_mul, norm_mul, norm_mul]
  have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqf : ‖qfac q‖ ≤ 4 ^ q.primeFactors.card := by
    unfold qfac
    rw [norm_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have h1 : (q : ℝ) / (Nat.totient q : ℝ) ≤ 2 ^ q.primeFactors.card := by
      rw [div_le_iff₀ hφ]; exact nat_le_two_pow_mul_totient q
    calc ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ q.primeFactors.card) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = 4 ^ q.primeFactors.card := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hprod : ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (zl η w - 1))‖ ≤ 2 ^ q.primeFactors.card := by
    rw [norm_prod, ← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
    have h1 : ‖(p : ℂ) ^ (zl η w - 1)‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hpp.pos]
      apply Real.rpow_le_one_of_one_le_of_nonpos hp1
      rw [Complex.sub_re, hzre, Complex.one_re]; linarith
    calc ‖1 - (p : ℂ) ^ (zl η w - 1)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (zl η w - 1)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hG' := hG q (zl η w) (hzre w)
  have h8 : (4 : ℝ) ^ q.primeFactors.card * 2 ^ q.primeFactors.card = 8 ^ q.primeFactors.card := by
    rw [← mul_pow]; norm_num
  calc ‖qfac q‖ * ‖riemannZeta (1 - zl η w)‖ * ‖Gq q (zl η w)‖ *
        ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (zl η w - 1))‖
      ≤ 4 ^ q.primeFactors.card * ((2 * Cz + |Ck|) * (1 + |w|)) * CG * 2 ^ q.primeFactors.card := by
        gcongr
        exact hzeta w
    _ = (2 * Cz + |Ck|) * CG * (8 ^ q.primeFactors.card) * (1 + |w|) := by rw [← h8]; ring
    _ ≤ (2 * Cz + |Ck|) * CG * (Cw * (q : ℝ) ^ ε) * (1 + |w|) := by
        gcongr
        exact hw q hq
    _ = (2 * Cz + |Ck|) * CG * Cw * (q : ℝ) ^ ε * (1 + |w|) := by ring

end GouB2
