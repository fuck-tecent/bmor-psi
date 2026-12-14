import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicSingular

namespace Conjectures.Goldbach.GreenTao2013

private lemma ofReal_sin_exp (x : ℝ) :
    (Real.sin x : ℂ) = (Complex.exp (Complex.I * x) - Complex.exp (-(Complex.I * x))) / (2 * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin, show (x : ℂ) * Complex.I = Complex.I * x by ring,
    show -(x : ℂ) * Complex.I = -(Complex.I * x) by ring]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hI]; rw [Complex.I_sq]; ring

private lemma ofReal_cos_exp (x : ℝ) :
    (Real.cos x : ℂ) = (Complex.exp (Complex.I * x) + Complex.exp (-(Complex.I * x))) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos, show (x : ℂ) * Complex.I = Complex.I * x by ring,
    show -(x : ℂ) * Complex.I = -(Complex.I * x) by ring]

lemma acnodal_det_trig (a b c : ℝ) :
    det3 (Real.cos a, Real.sin a, -Real.sin (3 * a))
         (Real.cos b, Real.sin b, -Real.sin (3 * b))
         (Real.cos c, Real.sin c, -Real.sin (3 * c)) =
    4 * Real.sin (a - b) * Real.sin (b - c) * Real.sin (c - a) * Real.sin (a + b + c) := by
  apply Complex.ofReal_injective
  simp only [det3, dot3, cross3, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  rw [ofReal_cos_exp a, ofReal_sin_exp a, ofReal_sin_exp (3 * a),
      ofReal_cos_exp b, ofReal_sin_exp b, ofReal_sin_exp (3 * b),
      ofReal_cos_exp c, ofReal_sin_exp c, ofReal_sin_exp (3 * c),
      ofReal_sin_exp (a - b), ofReal_sin_exp (b - c), ofReal_sin_exp (c - a), ofReal_sin_exp (a + b + c)]
  set ua := Complex.exp (Complex.I * (a : ℂ))
  set ub := Complex.exp (Complex.I * (b : ℂ))
  set uc := Complex.exp (Complex.I * (c : ℂ))
  have hua : ua ≠ 0 := Complex.exp_ne_zero _
  have hub : ub ≠ 0 := Complex.exp_ne_zero _
  have huc : uc ≠ 0 := Complex.exp_ne_zero _
  have h3a : Complex.exp (Complex.I * ((3 * a : ℝ) : ℂ)) = ua ^ 3 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h3b : Complex.exp (Complex.I * ((3 * b : ℝ) : ℂ)) = ub ^ 3 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h3c : Complex.exp (Complex.I * ((3 * c : ℝ) : ℂ)) = uc ^ 3 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hab : Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) = ua * ub⁻¹ := by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv]
  have hbc : Complex.exp (Complex.I * ((b - c : ℝ) : ℂ)) = ub * uc⁻¹ := by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv]
  have hca : Complex.exp (Complex.I * ((c - a : ℝ) : ℂ)) = uc * ua⁻¹ := by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv]
  have habc : Complex.exp (Complex.I * ((a + b + c : ℝ) : ℂ)) = ua * ub * uc := by
    rw [Complex.ofReal_add, Complex.ofReal_add, mul_add, mul_add, Complex.exp_add, Complex.exp_add]
  simp only [Complex.exp_neg, h3a, h3b, h3c, hab, hbc, hca, habc, mul_inv, inv_inv]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hua, hub, huc, hI]
  ring_nf; rw [Complex.I_sq]; ring

lemma acnodal_cross_tangent_trig (a : ℝ) :
    cross3 (Real.cos a, Real.sin a, -Real.sin (3 * a))
           (Real.cos (-2 * a), Real.sin (-2 * a), -Real.sin (3 * (-2 * a))) =
    smul3 (-Real.sin (3 * a))
      (8 * Real.cos a * Real.sin a ^ 3,
       3 * Real.cos a ^ 4 - 6 * Real.cos a ^ 2 * Real.sin a ^ 2 - Real.sin a ^ 4,
       (Real.cos a ^ 2 + Real.sin a ^ 2) ^ 2) := by
  have h1 : Real.sin (3 * (-2 * a)) = -2 * Real.sin (3 * a) * Real.cos (3 * a) := by
    rw [show 3 * (-2 * a) = -(2 * (3 * a)) by ring, Real.sin_neg, Real.sin_two_mul]; ring
  have h2 : Real.cos (-2 * a) = 2 * Real.cos a ^ 2 - 1 := by
    rw [show -2 * a = -(2 * a) by ring, Real.cos_neg, Real.cos_two_mul]
  have h3 : Real.sin (-2 * a) = -2 * Real.sin a * Real.cos a := by
    rw [show -2 * a = -(2 * a) by ring, Real.sin_neg, Real.sin_two_mul]; ring
  have hcs : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := by linarith [Real.cos_sq_add_sin_sq a]
  have hcs4 : Real.cos a ^ 4 = (1 - Real.sin a ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hcs]
  simp only [cross3, smul3]; rw [h1, h2, h3, Real.cos_three_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [show Real.cos a ^ 3 = Real.cos a * (1 - Real.sin a ^ 2) by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, hcs]; ring]; ring
  · ring_nf; rw [hcs4, hcs]; ring
  · rw [Real.cos_sq_add_sin_sq, Real.sin_three_mul]; ring_nf; rw [hcs]; ring

lemma acnodal_vec_ne_zero (a : ℝ) :
    (Real.cos a, Real.sin a, -Real.sin (3 * a)) ≠ (0, 0, 0) := by
  intro h
  have hc : Real.cos a = 0 := congrArg (fun v : Vec3 => v.1) h
  have hs : Real.sin a = 0 := congrArg (fun v : Vec3 => v.2.1) h
  have := Real.cos_sq_add_sin_sq a; rw [hc, hs] at this; norm_num at this

noncomputable def acnodalCircleMap (t : AddCircle (1 : ℝ)) : RP2 :=
  Quotient.liftOn t
    (fun r : ℝ => mkRP2 (Real.cos (Real.pi * r), Real.sin (Real.pi * r), -Real.sin (3 * (Real.pi * r)))
      (acnodal_vec_ne_zero (Real.pi * r)))
    (by
      intro r1 r2 h
      obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff r1 r2).mp (Quotient.sound h)
      have harg : Real.pi * r2 = Real.pi * r1 + k * Real.pi := by
        have : r2 = r1 + k := by linarith
        rw [this]; ring
      have harg3 : 3 * (Real.pi * r2) = 3 * (Real.pi * r1) + ((3 * k : ℤ) : ℝ) * Real.pi := by
        push_cast; rw [harg]; ring
      have hpow : (-1 : ℝ) ^ (3 * k) = (-1 : ℝ) ^ k := by rw [zpow_mul]; norm_num
      refine (mkRP2_eq_iff _ _).mpr ⟨(-1 : ℝ) ^ k, zpow_ne_zero k (by norm_num), ?_⟩
      rw [harg3, harg, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi, hpow]
      simp only [smul3]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

lemma acnodalCircleMap_coe (r : ℝ) :
    acnodalCircleMap (r : AddCircle (1 : ℝ)) =
    mkRP2 (Real.cos (Real.pi * r), Real.sin (Real.pi * r), -Real.sin (3 * (Real.pi * r)))
      (acnodal_vec_ne_zero (Real.pi * r)) := rfl

lemma sin_pi_eq_zero_iff (r : ℝ) :
    Real.sin (Real.pi * r) = 0 ↔ (r : AddCircle (1 : ℝ)) = 0 := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hr : r = k := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    rw [show (0 : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) from rfl, addCircle_coe_eq_iff]
    exact ⟨-k, by push_cast; linarith⟩
  · intro h
    rw [show (0 : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) from rfl, addCircle_coe_eq_iff] at h
    obtain ⟨k, hk⟩ := h
    exact ⟨-k, by push_cast; rw [show r = -(k : ℝ) by linarith]; ring⟩

lemma addCircle_eq_of_sin_pi_sub {r1 r2 : ℝ} (h : Real.sin (Real.pi * (r1 - r2)) = 0) :
    (r1 : AddCircle (1 : ℝ)) = (r2 : AddCircle (1 : ℝ)) := by
  have hz := (sin_pi_eq_zero_iff (r1 - r2)).mp h
  rw [show (0 : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) from rfl, addCircle_coe_eq_iff] at hz
  obtain ⟨k, hk⟩ := hz; rw [addCircle_coe_eq_iff]; exact ⟨k, by linarith⟩

lemma cos_pi_ne_zero_of_ne_half {r : ℝ}
    (hne : (r : AddCircle (1 : ℝ)) ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) :
    Real.cos (Real.pi * r) ≠ 0 := by
  intro h0; apply hne
  exact addCircle_eq_of_sin_pi_sub (by
    rw [mul_sub, Real.sin_sub, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, Real.cos_pi_div_two]; linarith)

lemma addCircle_three_smul_card_le_nine (h0 : AddCircle (1 : ℝ)) (S : Finset (AddCircle (1 : ℝ)))
    (hS : ∀ h ∈ S, 3 • h + h0 = 0) : S.card ≤ 9 := by
  induction h0 using Quotient.ind with
  | _ a0 =>
    let T : Finset (AddCircle (1 : ℝ)) :=
      (Finset.range 3).image (fun i : ℕ => (((((⌈a0⌉ + (i : ℤ) : ℤ) : ℝ) - a0) / 3 : ℝ) : AddCircle (1 : ℝ)))
    have hsub : S ⊆ T := by
      intro h hh
      have heq := hS h hh
      induction h using Quotient.ind with
      | _ t =>
        let r := t - (⌊t⌋ : ℝ)
        have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le t)
        have hr1 : r < 1 := by linarith [Int.lt_floor_add_one t]
        have htr : (t : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ)) := by
          rw [addCircle_coe_eq_iff]; exact ⟨-⌊t⌋, by push_cast; ring⟩
        change 3 • (t : AddCircle (1 : ℝ)) + (a0 : AddCircle (1 : ℝ)) = 0 at heq
        change (t : AddCircle (1 : ℝ)) ∈ T
        rw [htr] at heq ⊢
        have h3 : (((3 * r + a0 : ℝ) : AddCircle (1 : ℝ))) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
          have : (3 : ℕ) • (r : AddCircle (1 : ℝ)) + (a0 : AddCircle (1 : ℝ)) =
            ((3 * r + a0 : ℝ) : AddCircle (1 : ℝ)) := by
            rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_add]; congr 1; simp [nsmul_eq_mul]
          rwa [← this]
        obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff _ _).mp h3
        have hk_ge : ⌈a0⌉ ≤ -k := Int.ceil_le.mpr (by push_cast; linarith)
        have hk_lt : -k < ⌈a0⌉ + 3 := by
          have h3' : ((-k : ℤ) : ℝ) < ((⌈a0⌉ + 3 : ℤ) : ℝ) := by push_cast; linarith [Int.le_ceil a0]
          exact_mod_cast h3'
        let i : ℕ := (-k - ⌈a0⌉).toNat
        have hi_lt : i < 3 := by omega
        have hi_eq : (i : ℤ) = -k - ⌈a0⌉ := Int.toNat_of_nonneg (by omega)
        simp only [T, Finset.mem_image, Finset.mem_range]
        refine ⟨i, hi_lt, ?_⟩; congr 1
        have hki : ((⌈a0⌉ + (i : ℤ) : ℤ) : ℝ) = -(k : ℝ) := by
          exact_mod_cast (show ⌈a0⌉ + (i : ℤ) = -k by omega)
        rw [hki]; linarith
    have hle : S.card ≤ T.card := Finset.card_le_card hsub
    have hT : T.card ≤ 3 := le_trans Finset.card_image_le (by simp)
    omega

end Conjectures.Goldbach.GreenTao2013
