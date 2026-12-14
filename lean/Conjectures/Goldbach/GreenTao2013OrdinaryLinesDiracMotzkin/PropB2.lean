import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.ConicCircleMap
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.DiracMotzkinCubic

namespace Conjectures.Goldbach.GreenTao2013

/-- The finite subgroup of `m`-th roots of unity in `AddCircle (1 : ℝ)`. -/
noncomputable def rootsSubgroup (m : ℕ) : Finset (AddCircle (1 : ℝ)) :=
  (Finset.range m).image (fun k : ℕ => (((k : ℝ) / (m : ℝ)) : AddCircle (1 : ℝ)))

lemma rootsSubgroup_card {m : ℕ} (hm : 0 < m) : (rootsSubgroup m).card = m := by
  rw [rootsSubgroup, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb heq
  rw [Finset.mem_coe, Finset.mem_range] at ha hb
  obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff _ _).mp heq
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : ((b : ℝ) - (a : ℝ)) = (k : ℝ) * (m : ℝ) := by
    have := congrArg (· * (m : ℝ)) hk
    field_simp [ne_of_gt hmR] at this
    linarith
  have hk0 : k = 0 := by
    have hlt : -(m : ℝ) < (b : ℝ) - (a : ℝ) := by
      have : (a : ℝ) < m := Nat.cast_lt.mpr ha
      have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      linarith
    have hgt : (b : ℝ) - (a : ℝ) < m := by
      have : (b : ℝ) < m := Nat.cast_lt.mpr hb
      have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      linarith
    have hklt : (k : ℝ) < 1 := by nlinarith
    have hkgt : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have hkltZ : k < 1 := by exact_mod_cast hklt
    have hkgtZ : -1 < k := by exact_mod_cast hkgt
    omega
  rw [hk0, Int.cast_zero, zero_mul] at h1
  have hab : (a : ℝ) = (b : ℝ) := by linarith
  exact_mod_cast hab

/-- Every finite subgroup `H : Finset (AddCircle (1 : ℝ))` equals `rootsSubgroup H.card`. -/
lemma finite_addSubgroup_addCircle_eq_rootsSubgroup (H : Finset (AddCircle (1 : ℝ)))
    (h0 : (0 : AddCircle (1 : ℝ)) ∈ H)
    (hsub : ∀ u ∈ H, ∀ v ∈ H, u - v ∈ H) :
    H = rootsSubgroup H.card := by
  set m := H.card
  have hm : 0 < m := Finset.card_pos.mpr ⟨0, h0⟩
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hHsub_inc : H ⊆ rootsSubgroup m := by
    intro x hx
    let Hgrp := finsetAddSubgroup H h0 hsub
    let : Fintype Hgrp := Finset.fintypeCoeSort H
    have hcard_eq : Fintype.card Hgrp = m := Fintype.card_coe H
    have hmx : m • x = (0 : AddCircle (1 : ℝ)) := by
      have h1 : Fintype.card Hgrp • (⟨x, hx⟩ : Hgrp) = 0 := card_nsmul_eq_zero (x := (⟨x, hx⟩ : Hgrp))
      have h2 := congrArg Subtype.val h1
      simpa [hcard_eq] using h2
    induction x using Quotient.ind with
    | _ r =>
      have hcoe : (((m : ℝ) * r : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
        simpa [nsmul_eq_mul, QuotientAddGroup.mk_nsmul] using hmx
      obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff ((m : ℝ) * r) 0).mp hcoe
      have hmr : (m : ℝ) * r = (-k : ℤ) := by push_cast; linarith
      set K : ℤ := -k
      set q : ℤ := K / (m : ℤ)
      set rem : ℤ := K - (m : ℤ) * q
      have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
      have hrem_eq : rem = K.emod (m : ℤ) := by
        dsimp only [rem, q]; exact sub_eq_of_eq_add' (Int.mul_ediv_add_emod K (m : ℤ)).symm
      have hrem_nn : 0 ≤ rem := by rw [hrem_eq]; exact Int.emod_nonneg K (ne_of_gt hmZ)
      have hrem_lt : rem < (m : ℤ) := by rw [hrem_eq]; exact Int.emod_lt_of_pos K hmZ
      let j : ℕ := rem.toNat
      have hj_lt : j < m := by omega
      have hj_eq : (j : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
      refine (addCircle_coe_eq_iff ((j : ℝ) / (m : ℝ)) r).mpr ⟨q, ?_⟩
      have hjR : (j : ℝ) = (K : ℝ) - (m : ℝ) * (q : ℝ) := by
        have : (j : ℤ) = K - (m : ℤ) * q := hj_eq
        exact_mod_cast this
      field_simp [ne_of_gt hmR]
      linarith
  exact Finset.eq_of_subset_of_card_le hHsub_inc (by rw [rootsSubgroup_card hm])

/-- A nonzero quadratic over `ℂ` has at most 2 distinct roots. -/
lemma complex_quadratic_card_le_two (A B C : ℂ) (hAB : A ≠ 0 ∨ B ≠ 0) (S : Finset ℂ)
    (hS : ∀ z ∈ S, A * z ^ 2 + B * z + C = 0) : S.card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨z1, hz1, z2, hz2, z3, hz3, h12, h13, h23⟩ := Finset.two_lt_card.mp h
  have e1 := hS z1 hz1
  have e2 := hS z2 hz2
  have e3 := hS z3 hz3
  have d12 : (z2 - z1) * (A * (z2 + z1) + B) = 0 := by linear_combination e2 - e1
  have d13 : (z3 - z1) * (A * (z3 + z1) + B) = 0 := by linear_combination e3 - e1
  have l12 : A * (z2 + z1) + B = 0 := (mul_eq_zero.mp d12).resolve_left (sub_ne_zero.mpr h12.symm)
  have l13 : A * (z3 + z1) + B = 0 := (mul_eq_zero.mp d13).resolve_left (sub_ne_zero.mpr h13.symm)
  have d23 : A * (z3 - z2) = 0 := by linear_combination l13 - l12
  have hA0 : A = 0 := (mul_eq_zero.mp d23).resolve_right (sub_ne_zero.mpr h23.symm)
  rw [hA0, zero_mul, zero_add] at l12
  rcases hAB with hA | hB
  · exact hA hA0
  · exact hB l12

/-- `a * cos φ + b * sin φ + c = 0` with `(a, b) ≠ (0, 0)` has at most 2 solutions in `[0, 2π)`. -/
lemma trig_linear_zeros_le_two (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) (S : Finset ℝ)
    (hI : ∀ φ ∈ S, 0 ≤ φ ∧ φ < 2 * Real.pi)
    (hZ : ∀ φ ∈ S, a * Real.cos φ + b * Real.sin φ + c = 0) : S.card ≤ 2 := by
  let f : ℝ → ℂ := fun φ => Complex.exp (φ * Complex.I)
  have hinj : Set.InjOn f (S : Set ℝ) := by
    intro x hx y hy heq
    have hxy := Complex.exp_eq_exp_iff_exists_int.mp heq
    obtain ⟨k, hk⟩ := hxy
    have h1 : (x : ℂ) * Complex.I = ((y : ℂ) + (k : ℂ) * (2 * Real.pi)) * Complex.I := by
      linear_combination hk
    have h2 : (x : ℂ) = (y : ℂ) + (k : ℂ) * (2 * Real.pi) := mul_right_cancel₀ Complex.I_ne_zero h1
    have hR : x = y + (k : ℝ) * (2 * Real.pi) := by exact_mod_cast h2
    have hxI := hI x hx
    have hyI := hI y hy
    have hpi := Real.pi_pos
    have hk0 : k = 0 := by
      have hlt : (k : ℝ) < 1 := by nlinarith
      have hgt : (-1 : ℝ) < (k : ℝ) := by nlinarith
      have hltZ : k < 1 := by exact_mod_cast hlt
      have hgtZ : -1 < k := by exact_mod_cast hgt
      omega
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hR; exact hR
  have hcard : S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
  rw [hcard]
  let A : ℂ := ⟨a, -b⟩
  let B : ℂ := ⟨2 * c, 0⟩
  let C : ℂ := ⟨a, b⟩
  have hA : A ≠ 0 := by
    intro h0
    have hre : a = 0 := congrArg Complex.re h0
    have him : -b = 0 := congrArg Complex.im h0
    rcases hab with ha | hb
    · exact ha hre
    · exact hb (by linarith)
  apply complex_quadratic_card_le_two A B C (Or.inl hA) (S.image f)
  intro z hz
  obtain ⟨φ, hφS, rfl⟩ := Finset.mem_image.mp hz
  have hzero := hZ φ hφS
  have he : f φ = ⟨Real.cos φ, Real.sin φ⟩ := by
    dsimp only [f]; exact Complex.ext (Complex.exp_ofReal_mul_I_re φ) (Complex.exp_ofReal_mul_I_im φ)
  rw [he, sq]
  apply Complex.ext
  · simp only [A, B, C, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.zero_re]
    have hsc := Real.sin_sq_add_cos_sq φ
    linear_combination 2 * Real.cos φ * hzero - a * hsc
  · simp only [A, B, C, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.zero_im]
    have hsc := Real.sin_sq_add_cos_sq φ
    linear_combination 2 * Real.sin φ * hzero - b * hsc

/-- For fixed `pc ≠ 0`, `‖pc‖ ≠ 1`, `w = exp(i α) ≠ 1`, and fixed angle `ψ`, at most 2 unit
    complex numbers `z` satisfy `Im(exp(-i ψ) * (w*z - pc) * conj(z - pc)) = 0`. -/
lemma chord_angle_diff_card_le_two (px py α ψ : ℝ)
    (hp0 : px ≠ 0 ∨ py ≠ 0) (hp1 : px ^ 2 + py ^ 2 ≠ 1)
    (hw1 : Complex.exp (α * Complex.I) ≠ 1) (S : Finset ℂ)
    (_hunit : ∀ z ∈ S, z * starRingEnd ℂ z = 1)
    (heq : ∀ z ∈ S,
      Complex.exp (-(ψ * Complex.I)) * (Complex.exp (α * Complex.I) * z - ⟨px, py⟩) *
        (1 - starRingEnd ℂ (⟨px, py⟩ : ℂ) * z) =
      Complex.exp (ψ * Complex.I) * (starRingEnd ℂ (Complex.exp (α * Complex.I)) -
        starRingEnd ℂ (⟨px, py⟩ : ℂ) * z) * (z - ⟨px, py⟩)) : S.card ≤ 2 := by
  let pc : ℂ := ⟨px, py⟩
  let w : ℂ := Complex.exp (α * Complex.I)
  let u : ℂ := Complex.exp (ψ * Complex.I)
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hu_inv : Complex.exp (-(ψ * Complex.I)) = u⁻¹ := Complex.exp_neg _
  have hw_conj : starRingEnd ℂ w = w⁻¹ := by
    dsimp only [w]
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]
  have hpc_ne : pc ≠ 0 := by
    intro h0
    rcases hp0 with h | h
    · exact h (congrArg Complex.re h0)
    · exact h (congrArg Complex.im h0)
  have hpc_conj_ne : starRingEnd ℂ pc ≠ 0 := by
    intro h0; exact hpc_ne ((map_eq_zero (starRingEnd ℂ)).mp h0)
  have hpc_norm : pc * starRingEnd ℂ pc ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    simp only [pc, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
    exact hp1 (by linarith)
  let A : ℂ := starRingEnd ℂ pc * (u - u⁻¹ * w)
  let B : ℂ := u⁻¹ * (w + pc * starRingEnd ℂ pc) - u * (w⁻¹ + pc * starRingEnd ℂ pc)
  let C : ℂ := pc * (u * w⁻¹ - u⁻¹)
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_cases hu2 : u ^ 2 = w
    · right
      have h1 : u⁻¹ * w = u := by rw [← hu2, sq, inv_mul_cancel_left₀ hu_ne]
      have h2 : u * w⁻¹ = u⁻¹ := by
        rw [← hu2, sq, mul_inv, mul_inv_cancel_left₀ hu_ne]
      have hBeq : B = (1 - pc * starRingEnd ℂ pc) * (u - u⁻¹) := by
        dsimp only [B]
        linear_combination h1 - h2
      rw [hBeq]
      apply mul_ne_zero (sub_ne_zero.mpr hpc_norm.symm)
      intro hsub
      have huu : u = u⁻¹ := sub_eq_zero.mp hsub
      have : u ^ 2 = 1 := by calc u ^ 2 = u * u := sq u
          _ = u⁻¹ * u := by rw [← huu]
          _ = 1 := inv_mul_cancel₀ hu_ne
      exact hw1 (hu2.symm.trans this)
    · left
      apply mul_ne_zero hpc_conj_ne
      intro hsub
      have : u = u⁻¹ * w := sub_eq_zero.mp hsub
      apply hu2
      calc u ^ 2 = u * u := sq u
        _ = u * (u⁻¹ * w) := by conv_rhs => rw [← this]
        _ = w := mul_inv_cancel_left₀ hu_ne w
  apply complex_quadratic_card_le_two A B C hAB S
  intro z hz
  have h0 := heq z hz
  rw [hu_inv, hw_conj] at h0
  dsimp only [A, B, C, pc, w, u] at h0 ⊢
  linear_combination h0

/-- Derivative of `φ ↦ Real.arctan ((Real.sin φ - py) / (Real.cos φ - px))`. -/
lemma hasDerivAt_arctan_circle (px py φ : ℝ) (hcos : Real.cos φ - px ≠ 0) :
    HasDerivAt (fun t => Real.arctan ((Real.sin t - py) / (Real.cos t - px)))
      ((1 - px * Real.cos φ - py * Real.sin φ) / ((Real.cos φ - px) ^ 2 + (Real.sin φ - py) ^ 2)) φ := by
  have hnum : HasDerivAt (fun t => Real.sin t - py) (Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).sub_const py
  have hden : HasDerivAt (fun t => Real.cos t - px) (-Real.sin φ) φ :=
    (Real.hasDerivAt_cos φ).sub_const px
  have hdiv := hnum.div hden hcos
  have hatan := hdiv.arctan
  have hpos : (Real.cos φ - px) ^ 2 + (Real.sin φ - py) ^ 2 ≠ 0 := by
    have : 0 < (Real.cos φ - px) ^ 2 := sq_pos_of_ne_zero hcos
    nlinarith [sq_nonneg (Real.sin φ - py)]
  convert hatan using 1
  simp only [Pi.div_apply]
  have hsc := Real.sin_sq_add_cos_sq φ
  field_simp [hcos, hpos]
  nlinarith only [hsc]

/-- Collinearity of `p = (px, py, 1)` with `unitCircleMap (j/m)` and `unitCircleMap (k/m)`
    forces `arctan ((sin φ_j - py) / (cos φ_j - px)) - π (j + k) / m ∈ π/2 + ℤ π`. -/
lemma arctan_mod_pi_of_collinear {m j k : ℕ} {px py : ℝ} (hm : 0 < m)
    (hj : j < m) (hk : k < m) (hjk : k ≠ j)
    (hcos : Real.cos (2 * Real.pi * ((j : ℝ) / m)) - px ≠ 0)
    (hcol : collinear3 (mkRP2 (px, py, 1) (fun h => one_ne_zero (congrArg (fun v : Vec3 => v.2.2) h)))
      (unitCircleMap (((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ)))
      (unitCircleMap (((k : ℝ) / m : ℝ) : AddCircle (1 : ℝ)))) :
    ∃ n : ℤ, Real.arctan ((Real.sin (2 * Real.pi * ((j : ℝ) / m)) - py) /
      (Real.cos (2 * Real.pi * ((j : ℝ) / m)) - px)) =
      Real.pi * ((j + k : ℕ) : ℝ) / m + Real.pi / 2 + (n : ℝ) * Real.pi := by
  set α := 2 * Real.pi * ((j : ℝ) / m)
  set β := 2 * Real.pi * ((k : ℝ) / m)
  have hne_uv : unitCircleMap (((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ)) ≠
      unitCircleMap (((k : ℝ) / m : ℝ) : AddCircle (1 : ℝ)) := by
    intro h
    have h1 : (((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ)) = (((k : ℝ) / m : ℝ) : AddCircle (1 : ℝ)) := by
      apply unitCircleMap_bijective.1
      exact Subtype.ext h
    obtain ⟨q, hq⟩ := (addCircle_coe_eq_iff _ _).mp h1
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h2 : (k : ℝ) - (j : ℝ) = (q : ℝ) * m := by
      have := congrArg (· * (m : ℝ)) hq; field_simp [ne_of_gt hmR] at this; linarith
    have hq0 : q = 0 := by
      have hlt : (q : ℝ) < 1 := by
        have : (k : ℝ) < m := Nat.cast_lt.mpr hk
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith
      have hgt : (-1 : ℝ) < (q : ℝ) := by
        have : (j : ℝ) < m := Nat.cast_lt.mpr hj
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      have : q < 1 := by exact_mod_cast hlt
      have : -1 < q := by exact_mod_cast hgt
      omega
    rw [hq0, Int.cast_zero, zero_mul] at h2
    exact hjk (by exact_mod_cast (by linarith : (k : ℝ) = (j : ℝ)))
  have hcol' : collinear3 (unitCircleMap (((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ)))
      (unitCircleMap (((k : ℝ) / m : ℝ) : AddCircle (1 : ℝ)))
      (mkRP2 (px, py, 1) (fun h => one_ne_zero (congrArg (fun v : Vec3 => v.2.2) h))) := by
    obtain ⟨l, h1, h2, h3⟩ := hcol; exact ⟨l, h2, h3, h1⟩
  change collinear3 (mkRP2 (Real.cos α, Real.sin α, 1) _) (mkRP2 (Real.cos β, Real.sin β, 1) _)
    (mkRP2 (px, py, 1) _) at hcol'
  rw [collinear3_mkRP2_iff _ _ _ hne_uv] at hcol'
  have hdet : (Real.sin α - py) * (Real.cos α - Real.cos β) =
      (Real.cos α - px) * (Real.sin α - Real.sin β) := by
    simp only [det3, dot3, cross3] at hcol'; linarith
  have hss : Real.sin α - Real.sin β = 2 * Real.cos ((α + β) / 2) * Real.sin ((α - β) / 2) := by
    have := Real.sin_sub_sin α β; linarith
  have hcc : Real.cos α - Real.cos β = -2 * Real.sin ((α + β) / 2) * Real.sin ((α - β) / 2) := by
    have := Real.cos_sub_cos α β; linarith
  have hsin_ne : Real.sin ((α - β) / 2) ≠ 0 := by
    intro hs0
    obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.mp hs0
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hpi := Real.pi_pos
    have hdiff : (j : ℝ) - (k : ℝ) = (q : ℝ) * m := by
      have : (α - β) / 2 = Real.pi * ((j : ℝ) - (k : ℝ)) / m := by dsimp only [α, β]; ring
      rw [this] at hq
      have h1 : (q : ℝ) = ((j : ℝ) - (k : ℝ)) / m := by rw [mul_div_assoc] at hq; exact mul_right_cancel₀ (ne_of_gt hpi) (by linarith)
      field_simp [ne_of_gt hmR] at h1; linarith
    have hq0 : q = 0 := by
      have hlt : (q : ℝ) < 1 := by
        have : (j : ℝ) < m := Nat.cast_lt.mpr hj
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      have hgt : (-1 : ℝ) < (q : ℝ) := by
        have : (k : ℝ) < m := Nat.cast_lt.mpr hk
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith
      have : q < 1 := by exact_mod_cast hlt
      have : -1 < q := by exact_mod_cast hgt
      omega
    rw [hq0, Int.cast_zero, zero_mul] at hdiff
    exact hjk (by exact_mod_cast (by linarith : (k : ℝ) = (j : ℝ)))
  have hperp : (Real.sin α - py) * Real.sin ((α + β) / 2) +
      (Real.cos α - px) * Real.cos ((α + β) / 2) = 0 := by
    rw [hcc, hss] at hdet
    have hfac : 2 * Real.sin ((α - β) / 2) *
        ((Real.sin α - py) * Real.sin ((α + β) / 2) + (Real.cos α - px) * Real.cos ((α + β) / 2)) = 0 := by
      linarith
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) hsin_ne)
  set θ := Real.arctan ((Real.sin α - py) / (Real.cos α - px))
  have htan : Real.sin θ / Real.cos θ = (Real.sin α - py) / (Real.cos α - px) := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hcos_θ : Real.cos θ ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩)
  have hcos0 : Real.cos (θ - (α + β) / 2) = 0 := by
    rw [Real.cos_sub]
    have h1 : Real.sin θ * (Real.cos α - px) = (Real.sin α - py) * Real.cos θ := by
      field_simp [hcos, hcos_θ] at htan; linarith
    have h2 : (Real.cos α - px) * (Real.cos θ * Real.cos ((α + β) / 2) + Real.sin θ * Real.sin ((α + β) / 2)) =
        Real.cos θ * ((Real.cos α - px) * Real.cos ((α + β) / 2) + (Real.sin α - py) * Real.sin ((α + β) / 2)) := by
      linear_combination Real.sin ((α + β) / 2) * h1
    rw [show (Real.cos α - px) * Real.cos ((α + β) / 2) + (Real.sin α - py) * Real.sin ((α + β) / 2) = 0 by linarith,
      mul_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hcos
  obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.mp hcos0
  refine ⟨n, ?_⟩
  have hab : (α + β) / 2 = Real.pi * ((j + k : ℕ) : ℝ) / m := by
    dsimp only [α, β]; push_cast; ring
  linarith

/-- Collinearity of `p = (px, py, 1)` with `unitCircleMap (j/m)` and `lineZ0CircleMap (k/m)`
    forces `arctan ((sin φ_j - py) / (cos φ_j - px)) = π * (-k) / m + π/2 + n * π`. -/
lemma arctan_mod_pi_of_collinear_lineZ0 {m j k : ℕ} {px py : ℝ} (_hm : 0 < m)
    (hcos : Real.cos (2 * Real.pi * ((j : ℝ) / m)) - px ≠ 0)
    (hcol : collinear3 (mkRP2 (px, py, 1) (fun h => one_ne_zero (congrArg (fun v : Vec3 => v.2.2) h)))
      (unitCircleMap (((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ)))
      (lineZ0CircleMap (((k : ℝ) / m : ℝ) : AddCircle (1 : ℝ)))) :
    ∃ n : ℤ, Real.arctan ((Real.sin (2 * Real.pi * ((j : ℝ) / m)) - py) /
      (Real.cos (2 * Real.pi * ((j : ℝ) / m)) - px)) =
      Real.pi * (-(k : ℤ) : ℝ) / m + Real.pi / 2 + (n : ℝ) * Real.pi := by
  set α := 2 * Real.pi * ((j : ℝ) / m)
  set β := Real.pi * ((k : ℝ) / m)
  have hne_uv : unitCircleMap (((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ)) ≠
      lineZ0CircleMap (((k : ℝ) / m : ℝ) : AddCircle (1 : ℝ)) := by
    intro h
    have h1 := congrArg (fun q => incident q lineZ0) h
    have hnot : ¬ incident (unitCircleMap (((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ))) lineZ0 := by
      change ¬ incident (mkRP2 (Real.cos α, Real.sin α, 1) _) lineZ0
      rw [lineZ0, incident_mkRP2]; simp [dot3]
    have hyes : incident (lineZ0CircleMap (((k : ℝ) / m : ℝ) : AddCircle (1 : ℝ))) lineZ0 := by
      change incident (mkRP2 (Real.sin β, Real.cos β, 0) _) lineZ0
      rw [lineZ0, incident_mkRP2]; simp [dot3]
    exact hnot (h1.mpr hyes)
  have hcol' : collinear3 (unitCircleMap (((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ)))
      (lineZ0CircleMap (((k : ℝ) / m : ℝ) : AddCircle (1 : ℝ)))
      (mkRP2 (px, py, 1) (fun h => one_ne_zero (congrArg (fun v : Vec3 => v.2.2) h))) := by
    obtain ⟨l, h1, h2, h3⟩ := hcol; exact ⟨l, h2, h3, h1⟩
  change collinear3 (mkRP2 (Real.cos α, Real.sin α, 1) _) (mkRP2 (Real.sin β, Real.cos β, 0) _)
    (mkRP2 (px, py, 1) _) at hcol'
  rw [collinear3_mkRP2_iff _ _ _ hne_uv] at hcol'
  have hdet : (Real.sin α - py) * Real.sin β = (Real.cos α - px) * Real.cos β := by
    simp only [det3, dot3, cross3] at hcol'; linarith only [hcol']
  have hsin_ne : Real.sin β ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet
    have hc0 : Real.cos β = 0 := (mul_eq_zero.mp hdet.symm).resolve_left hcos
    have := Real.sin_sq_add_cos_sq β
    rw [h0, hc0] at this; norm_num at this
  have htan : Real.tan (Real.arctan ((Real.sin α - py) / (Real.cos α - px))) =
      Real.tan (Real.pi / 2 - β) := by
    rw [Real.tan_arctan, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    field_simp [hcos, hsin_ne]; linarith only [hdet]
  have hcos_ne1 : Real.cos (Real.arctan ((Real.sin α - py) / (Real.cos α - px))) ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩)
  have hcos_ne2 : Real.cos (Real.pi / 2 - β) ≠ 0 := by
    rw [Real.cos_pi_div_two_sub]; exact hsin_ne
  have hsin_diff : Real.sin (Real.arctan ((Real.sin α - py) / (Real.cos α - px)) - (Real.pi / 2 - β)) = 0 := by
    rw [Real.sin_sub]
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at htan
    have hmul := (div_eq_div_iff hcos_ne1 hcos_ne2).mp htan
    linarith only [hmul]
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin_diff
  refine ⟨n, ?_⟩
  dsimp only [β] at hn; push_cast; linear_combination -hn

open Classical in
/-- Elementary Proposition B.2 (Green-Tao Appendix B): for `m ≥ 2 ^ 56` and any point `p`
    not on `lineZ0`, not the origin, and not on the unit circle, at most `m / 10` vertices
    of the regular `m`-gon lie on a chord through `p` and another vertex. -/
theorem prop_B2_chords_bound {m : ℕ} (hm : 2 ^ 56 ≤ m) (p : RP2)
    (hp_ne_origin : p ≠ mkRP2 (0, 0, 1) unit_z_ne_zero)
    (hp_not_z0 : ¬ incident p lineZ0)
    (hp_not_circle : (repVec p).1 ^ 2 + (repVec p).2.1 ^ 2 ≠ (repVec p).2.2 ^ 2) :
    ((Finset.range m).filter (fun j =>
      (∃ k ∈ Finset.range m, k ≠ j ∧
        collinear3 p (unitCircleMap (((j : ℝ) / (m : ℝ)) : AddCircle (1 : ℝ)))
                     (unitCircleMap (((k : ℝ) / (m : ℝ)) : AddCircle (1 : ℝ)))) ∨
      (∃ k ∈ Finset.range m,
        collinear3 p (unitCircleMap (((j : ℝ) / (m : ℝ)) : AddCircle (1 : ℝ)))
                     (lineZ0CircleMap (((k : ℝ) / (m : ℝ)) : AddCircle (1 : ℝ)))))).card * 10 ≤ m := by
  classical
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  -- Write p = mkRP2 (px, py, 1)
  have hpz : (repVec p).2.2 ≠ 0 := by
    intro hz0; apply hp_not_z0
    rw [← mkRP2_repVec p, lineZ0, incident_mkRP2]; simp [dot3, hz0]
  set px : ℝ := (repVec p).1 / (repVec p).2.2
  set py : ℝ := (repVec p).2.1 / (repVec p).2.2
  have hp_eq : p = mkRP2 (px, py, 1) (fun h => one_ne_zero (congrArg (fun v : Vec3 => v.2.2) h)) := by
    rw [← mkRP2_repVec p]
    refine (mkRP2_eq_iff _ _).mpr ⟨(repVec p).2.2⁻¹, inv_ne_zero hpz, ?_⟩
    simp only [smul3, px, py]; refine Prod.ext (by field_simp [hpz]) (Prod.ext (by field_simp [hpz]) (by field_simp [hpz]))
  have hp0 : px ≠ 0 ∨ py ≠ 0 := by
    by_contra h; push Not at h
    apply hp_ne_origin; rw [hp_eq]
    refine (mkRP2_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
    simp [smul3, h.1, h.2]
  have hp1 : px ^ 2 + py ^ 2 ≠ 1 := by
    intro h1; apply hp_not_circle
    dsimp only [px, py] at h1
    field_simp [hpz] at h1; linarith
  -- Suppose for contradiction that J.card * 10 > m
  set J := (Finset.range m).filter (fun j =>
    (∃ k ∈ Finset.range m, k ≠ j ∧
      collinear3 p (unitCircleMap (((j : ℝ) / (m : ℝ)) : AddCircle (1 : ℝ)))
                   (unitCircleMap (((k : ℝ) / (m : ℝ)) : AddCircle (1 : ℝ)))) ∨
    (∃ k ∈ Finset.range m,
      collinear3 p (unitCircleMap (((j : ℝ) / (m : ℝ)) : AddCircle (1 : ℝ)))
                   (lineZ0CircleMap (((k : ℝ) / (m : ℝ)) : AddCircle (1 : ℝ)))))
  by_contra hJbig
  push Not at hJbig
  -- Collect zeros of f_x(φ) = cos φ - px and f_t(φ) = 1 - px cos φ - py sin φ in [0, 2π)
  let fx : ℝ → ℝ := fun φ => Real.cos φ - px
  let ft : ℝ → ℝ := fun φ => 1 - px * Real.cos φ - py * Real.sin φ
  have hZx_fin : {φ : ℝ | 0 ≤ φ ∧ φ < 2 * Real.pi ∧ fx φ = 0}.Finite := by
    by_contra hinf
    obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf 3
    have hle := trig_linear_zeros_le_two 1 0 (-px) (Or.inl one_ne_zero) S
      (fun φ hφ => ⟨(hSsub hφ).1, (hSsub hφ).2.1⟩)
      (fun φ hφ => by have := (hSsub hφ).2.2; dsimp only [fx] at this; linarith)
    omega
  have hZt_fin : {φ : ℝ | 0 ≤ φ ∧ φ < 2 * Real.pi ∧ ft φ = 0}.Finite := by
    by_contra hinf
    obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf 3
    have hle := trig_linear_zeros_le_two (-px) (-py) 1
      (hp0.imp neg_ne_zero.mpr neg_ne_zero.mpr) S
      (fun φ hφ => ⟨(hSsub hφ).1, (hSsub hφ).2.1⟩)
      (fun φ hφ => by have := (hSsub hφ).2.2; dsimp only [ft] at this; linarith)
    omega
  let Zx := hZx_fin.toFinset
  let Zt := hZt_fin.toFinset
  have hZx_le : Zx.card ≤ 2 := trig_linear_zeros_le_two 1 0 (-px) (Or.inl one_ne_zero) Zx
    (fun φ hφ => by have h := hZx_fin.mem_toFinset.mp hφ; exact ⟨h.1, h.2.1⟩)
    (fun φ hφ => by have h := (hZx_fin.mem_toFinset.mp hφ).2.2; dsimp only [fx] at h; linarith)
  have hZt_le : Zt.card ≤ 2 := trig_linear_zeros_le_two (-px) (-py) 1
    (hp0.imp neg_ne_zero.mpr neg_ne_zero.mpr) Zt
    (fun φ hφ => by have h := hZt_fin.mem_toFinset.mp hφ; exact ⟨h.1, h.2.1⟩)
    (fun φ hφ => by have h := (hZt_fin.mem_toFinset.mp hφ).2.2; dsimp only [ft] at h; linarith)
  let Z : Finset ℝ := {0, 2 * Real.pi} ∪ Zx ∪ Zt
  have hZ_le : Z.card ≤ 6 := by
    have h1 := Finset.card_union_le ({0, 2 * Real.pi} ∪ Zx) Zt
    have h2 := Finset.card_union_le ({0, 2 * Real.pi} : Finset ℝ) Zx
    have h3 : ({0, 2 * Real.pi} : Finset ℝ).card ≤ 2 := Finset.card_le_two
    dsimp only [Z]; omega
  -- Partition J \ (preimage of Z) by the ≤ 5 intervals between consecutive elements of Z.sort
  let L : List ℝ := Z.sort (· ≤ ·)
  have hL_len : L.length = Z.card := Z.length_sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := ((Z.pairwise_sort (· ≤ ·)).and (List.nodup_iff_pairwise_ne.mp (Z.sort_nodup (· ≤ ·)))).imp fun h => lt_of_le_of_ne h.1 h.2
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ Z := fun x => Z.mem_sort (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ Z := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have h2pi_mem : 2 * Real.pi ∈ Z :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hL_ge2 : 2 ≤ L.length := by
    rw [hL_len]
    have hne : (0 : ℝ) ≠ 2 * Real.pi := by linarith [Real.pi_pos]
    have hsub : ({0, 2 * Real.pi} : Finset ℝ) ⊆ Z := fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
  -- Every j ∈ J with 2π j / m ∉ Z lands in some open interval (L[r], L[r+1]) for r < L.length - 1
  let φ_of : ℕ → ℝ := fun j => 2 * Real.pi * ((j : ℝ) / m)
  have hφ_inj : Set.InjOn φ_of (Finset.range m : Set ℕ) := by
    intro a _ b _ h
    dsimp only [φ_of] at h
    have h1 : (a : ℝ) / m = (b : ℝ) / m := mul_left_cancel₀ (by linarith [Real.pi_pos]) h
    have h2 : (a : ℝ) = (b : ℝ) := by field_simp [ne_of_gt hmR] at h1; exact h1
    exact_mod_cast h2
  let J0 := J.filter (fun j => φ_of j ∉ Z)
  have hJ0_card : J.card ≤ J0.card + 6 := by
    have hbad : (J.filter (fun j => φ_of j ∈ Z)).card ≤ Z.card :=
      Finset.card_le_card_of_injOn φ_of (fun j hj => (Finset.mem_filter.mp hj).2)
        (hφ_inj.mono fun j hj => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1)
    have hsplit := Finset.card_filter_add_card_filter_not (s := J) (p := fun j => φ_of j ∈ Z)
    change (J.filter (fun j => φ_of j ∈ Z)).card + J0.card = J.card at hsplit
    omega
  -- Map each j ∈ J0 to the largest index r < L.length - 1 with L[r] < φ_of j
  let slot (r : ℕ) : Finset ℕ :=
    if hr : r + 1 < L.length then J0.filter (fun j => L[r] < φ_of j ∧ φ_of j < L[r + 1]) else ∅
  have hJ0_cov : J0 ⊆ (Finset.range (L.length - 1)).biUnion slot := by
    intro j hj
    have hjJ := (Finset.mem_filter.mp hj).1
    have hj_notZ := (Finset.mem_filter.mp hj).2
    have hj_lt : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hjJ).1
    have hφ_pos : 0 < φ_of j := by
      have hj0 : j ≠ 0 := by
        intro h0; apply hj_notZ; rw [h0]; simp only [φ_of, Nat.cast_zero, zero_div, mul_zero]; exact h0_mem
      have : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
      have := Real.pi_pos; dsimp only [φ_of]; positivity
    have hφ_lt2pi : φ_of j < 2 * Real.pi := by
      have : (j : ℝ) / m < 1 := (div_lt_one hmR).mpr (Nat.cast_lt.mpr hj_lt)
      dsimp only [φ_of]; nlinarith [Real.pi_pos]
    -- Find largest index r with L[r] < φ_of j
    let S_lt := (Finset.range L.length).filter (fun i => ∃ hi : i < L.length, L[i] < φ_of j)
    have h0_in_L : L[0]'(by omega) = 0 := by
      have h0L : (0 : ℝ) ∈ L := (hL_mem 0).mpr h0_mem
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h0L
      by_cases hi0 : i = 0
      · subst hi0; exact heq
      · exfalso
        have hlt : L[0]'(by omega) < L[i] := List.pairwise_iff_getElem.mp hL_sorted 0 i (by omega) hi (Nat.pos_of_ne_zero hi0)
        rw [heq] at hlt
        have hm0 : L[0]'(by omega) ∈ Z := (hL_mem _).mp (List.getElem_mem _)
        rcases Finset.mem_union.mp hm0 with h1 | h2
        · rcases Finset.mem_union.mp h1 with h11 | h12
          · rcases Finset.mem_insert.mp h11 with h0' | h2pi'
            · linarith
            · rw [Finset.mem_singleton.mp h2pi'] at hlt; linarith [Real.pi_pos]
          · have := (hZx_fin.mem_toFinset.mp h12).1; linarith
        · have := (hZt_fin.mem_toFinset.mp h2).1; linarith
    have hlast_in_L : L[L.length - 1]'(by omega) = 2 * Real.pi := by
      have h2L : 2 * Real.pi ∈ L := (hL_mem _).mpr h2pi_mem
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h2L
      by_cases hil : i = L.length - 1
      · subst hil; exact heq
      · exfalso
        have hlt : L[i] < L[L.length - 1]'(by omega) :=
          List.pairwise_iff_getElem.mp hL_sorted i (L.length - 1) hi (by omega) (by omega)
        rw [heq] at hlt
        have hml : L[L.length - 1]'(by omega) ∈ Z := (hL_mem _).mp (List.getElem_mem _)
        rcases Finset.mem_union.mp hml with h1 | h2
        · rcases Finset.mem_union.mp h1 with h11 | h12
          · rcases Finset.mem_insert.mp h11 with h0' | h2pi'
            · rw [h0'] at hlt; linarith [Real.pi_pos]
            · rw [Finset.mem_singleton.mp h2pi'] at hlt; linarith
          · have := (hZx_fin.mem_toFinset.mp h12).2.1; linarith
        · have := (hZt_fin.mem_toFinset.mp h2).2.1; linarith
    have hSne : S_lt.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, by rw [h0_in_L]; exact hφ_pos⟩⟩⟩
    set r := S_lt.max' hSne
    have hr_mem : r ∈ S_lt := Finset.max'_mem S_lt hSne
    obtain ⟨hr_lt, hLr_lt⟩ := (Finset.mem_filter.mp hr_mem).2
    have hr1_lt : r + 1 < L.length := by
      by_contra hge
      have hreq : r = L.length - 1 := by omega
      have hLr_eq : L[r] = L[L.length - 1]'(by omega) := by congr 1
      rw [hLr_eq, hlast_in_L] at hLr_lt; linarith
    have hLr1_gt : φ_of j < L[r + 1] := by
      by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hr1_in : r + 1 ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1_lt, ⟨hr1_lt, hlt⟩⟩
        have := Finset.le_max' S_lt (r + 1) hr1_in; omega
      · exact hj_notZ (heq ▸ (hL_mem _).mp (List.getElem_mem hr1_lt))
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp only [slot]; rw [dif_pos hr1_lt]
    exact Finset.mem_filter.mpr ⟨hj, hLr_lt, hLr1_gt⟩
  -- Pigeonhole over r < L.length - 1 ≤ 5: pick r with (slot r).card ≥ m / 100
  have hex_r : ∃ r ∈ Finset.range (L.length - 1), m ≤ 100 * (slot r).card := by
    by_contra hall; push Not at hall
    have hsum : J0.card ≤ ∑ r ∈ Finset.range (L.length - 1), (slot r).card :=
      (Finset.card_le_card hJ0_cov).trans Finset.card_biUnion_le
    have h100 : 100 * J0.card ≤ ∑ r ∈ Finset.range (L.length - 1), 100 * (slot r).card := by
      rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 100 hsum
    have hlt : ∑ r ∈ Finset.range (L.length - 1), 100 * (slot r).card ≤ (L.length - 1) * m := by
      calc ∑ r ∈ Finset.range (L.length - 1), 100 * (slot r).card
        _ ≤ ∑ _r ∈ Finset.range (L.length - 1), m := Finset.sum_le_sum fun r hr => le_of_lt (hall r hr)
        _ = (L.length - 1) * m := by simp
    have hL5 : (L.length - 1) * m ≤ 5 * m := Nat.mul_le_mul_right m (by omega)
    omega
  obtain ⟨r, hr_mem, hJ'_card⟩ := hex_r
  have hr1_lt : r + 1 < L.length := by have := Finset.mem_range.mp hr_mem; omega
  set a_end := L[r]'(by omega)
  set b_end := L[r + 1]
  have hab_lt : a_end < b_end := List.pairwise_iff_getElem.mp hL_sorted r (r + 1) (by omega) hr1_lt (by omega)
  set J' := slot r
  have hJ'_mem : ∀ j ∈ J', j ∈ J ∧ a_end < φ_of j ∧ φ_of j < b_end := by
    intro j hj
    dsimp only [J', slot] at hj; rw [dif_pos hr1_lt] at hj
    obtain ⟨hj0, h1, h2⟩ := Finset.mem_filter.mp hj
    exact ⟨(Finset.mem_filter.mp hj0).1, h1, h2⟩
  -- No element of Z lies strictly between a_end and b_end
  have hnoZ : ∀ φ : ℝ, a_end < φ → φ < b_end → φ ∉ Z := by
    intro φ h1 h2 hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((hL_mem φ).mpr hmem)
    have hlt1 : r < i := by
      by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · have := List.pairwise_iff_getElem.mp hL_sorted i r hi (by omega) hlt; linarith
      · linarith
    have hlt2 : i < r + 1 := by
      by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · have := List.pairwise_iff_getElem.mp hL_sorted (r + 1) i hr1_lt hi hlt; linarith
      · linarith
    omega
  have ha_nn : 0 ≤ a_end := by
    have hmZ : a_end ∈ Z := (hL_mem _).mp (List.getElem_mem _)
    rcases Finset.mem_union.mp hmZ with h1 | h2
    · rcases Finset.mem_union.mp h1 with h11 | h12
      · rcases Finset.mem_insert.mp h11 with h0' | h2pi'
        · linarith
        · rw [Finset.mem_singleton.mp h2pi']; linarith [Real.pi_pos]
      · exact (hZx_fin.mem_toFinset.mp h12).1
    · exact (hZt_fin.mem_toFinset.mp h2).1
  have hb_le2pi : b_end ≤ 2 * Real.pi := by
    have hmZ : b_end ∈ Z := (hL_mem _).mp (List.getElem_mem _)
    rcases Finset.mem_union.mp hmZ with h1 | h2
    · rcases Finset.mem_union.mp h1 with h11 | h12
      · rcases Finset.mem_insert.mp h11 with h0' | h2pi'
        · rw [h0']; linarith [Real.pi_pos]
        · rw [Finset.mem_singleton.mp h2pi']
      · exact le_of_lt (hZx_fin.mem_toFinset.mp h12).2.1
    · exact le_of_lt (hZt_fin.mem_toFinset.mp h2).2.1
  -- On (a_end, b_end), fx ≠ 0 and ft has constant nonzero sign!
  have hfx_ne : ∀ φ ∈ Set.Ioo a_end b_end, fx φ ≠ 0 := fun φ hφ h0 =>
    hnoZ φ hφ.1 hφ.2 (Finset.mem_union_left _ (Finset.mem_union_right _
      (hZx_fin.mem_toFinset.mpr ⟨by linarith [hφ.1], by linarith [hφ.2], h0⟩)))
  have hft_ne : ∀ φ ∈ Set.Ioo a_end b_end, ft φ ≠ 0 := fun φ hφ h0 =>
    hnoZ φ hφ.1 hφ.2 (Finset.mem_union_right _
      (hZt_fin.mem_toFinset.mpr ⟨by linarith [hφ.1], by linarith [hφ.2], h0⟩))
  let g : ℝ → ℝ := fun φ => Real.arctan ((Real.sin φ - py) / (Real.cos φ - px))
  have hg_mono : StrictMonoOn g (Set.Ioo a_end b_end) ∨ StrictAntiOn g (Set.Ioo a_end b_end) := by
    have hcont_ft : Continuous ft := by dsimp only [ft]; fun_prop
    set mid := (a_end + b_end) / 2
    have hmid : mid ∈ Set.Ioo a_end b_end := ⟨by dsimp only [mid]; linarith only [hab_lt], by dsimp only [mid]; linarith only [hab_lt]⟩
    have hsign : (∀ φ ∈ Set.Ioo a_end b_end, 0 < ft φ) ∨ (∀ φ ∈ Set.Ioo a_end b_end, ft φ < 0) := by
      rcases lt_or_gt_of_ne (hft_ne mid hmid) with hneg | hpos
      · right; intro φ hφ
        by_contra hge; push Not at hge
        have hpos' : 0 < ft φ := lt_of_le_of_ne hge (hft_ne φ hφ).symm
        rcases le_or_gt mid φ with hle | hgt
        · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hle hcont_ft.continuousOn ⟨le_of_lt hneg, le_of_lt hpos'⟩
          exact hft_ne c ⟨by linarith [hmid.1, hc.1], by linarith [hφ.2, hc.2]⟩ hc0
        · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (le_of_lt hgt) hcont_ft.continuousOn ⟨le_of_lt hneg, le_of_lt hpos'⟩
          exact hft_ne c ⟨by linarith [hφ.1, hc.1], by linarith [hmid.2, hc.2]⟩ hc0
      · left; intro φ hφ
        by_contra hle; push Not at hle
        have hneg' : ft φ < 0 := lt_of_le_of_ne hle (hft_ne φ hφ)
        rcases le_or_gt φ mid with hle' | hgt'
        · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hle' hcont_ft.continuousOn ⟨le_of_lt hneg', le_of_lt hpos⟩
          exact hft_ne c ⟨by linarith [hφ.1, hc.1], by linarith [hmid.2, hc.2]⟩ hc0
        · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (le_of_lt hgt') hcont_ft.continuousOn ⟨le_of_lt hneg', le_of_lt hpos⟩
          exact hft_ne c ⟨by linarith [hmid.1, hc.1], by linarith [hφ.2, hc.2]⟩ hc0
    have hcont_g : ContinuousOn g (Set.Ioo a_end b_end) := fun φ hφ =>
      (hasDerivAt_arctan_circle px py φ (hfx_ne φ hφ)).continuousAt.continuousWithinAt
    rcases hsign with hpos | hneg
    · left
      apply strictMonoOn_of_deriv_pos (convex_Ioo a_end b_end) hcont_g
      intro φ hφ
      rw [interior_Ioo] at hφ
      rw [(hasDerivAt_arctan_circle px py φ (hfx_ne φ hφ)).deriv]
      exact div_pos (hpos φ hφ) (by have := sq_pos_of_ne_zero (hfx_ne φ hφ); nlinarith [sq_nonneg (Real.sin φ - py)])
    · right
      apply strictAntiOn_of_deriv_neg (convex_Ioo a_end b_end) hcont_g
      intro φ hφ
      rw [interior_Ioo] at hφ
      rw [(hasDerivAt_arctan_circle px py φ (hfx_ne φ hφ)).deriv]
      exact div_neg_of_neg_of_pos (hneg φ hφ) (by have := sq_pos_of_ne_zero (hfx_ne φ hφ); nlinarith [sq_nonneg (Real.sin φ - py)])
  -- Cauchy-Schwarz in blocks of length 400 to find 0 < a < 400 with many pairs (j, j+a) in J'
  let B := m / 400 + 1
  let block (b : ℕ) : Finset ℕ := J'.filter (fun j => j / 400 = b)
  have hJ'_blocks : ∑ b ∈ Finset.range B, (block b).card = J'.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.card_eq_of_equiv (by
      refine Equiv.ofBijective (fun x => ⟨x.1, (Finset.mem_filter.mp x.2).1⟩) ⟨fun _ _ h => Subtype.ext (congrArg (fun z : {x // x ∈ J'} => z.1) h), fun y => ?_⟩
      have hy_lt : y.1 < m := Finset.mem_range.mp (Finset.mem_filter.mp (hJ'_mem y.1 y.2).1).1
      exact ⟨⟨y.1, Finset.mem_filter.mpr ⟨y.2, Finset.mem_range.mpr (by dsimp only [B]; omega)⟩⟩, rfl⟩)
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range B) (f := fun b => ((block b).card : ℝ))
  rw [← Nat.cast_sum, hJ'_blocks, Finset.card_range] at hcs
  -- Count ordered pairs (j1, j2) in same block with j1 < j2
  let closePairs := (J' ×ˢ J').filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < 400)
  have hclose_ge : ∑ b ∈ Finset.range B, ((block b).card : ℝ) * ((block b).card - 1) ≤ 2 * (closePairs.card : ℝ) := by
    have hnat : ∑ b ∈ Finset.range B, ((block b).card * (block b).card - (block b).card) ≤ 2 * closePairs.card := by
      have h1 : ∀ b ∈ Finset.range B, (block b).card * (block b).card - (block b).card = ((block b).offDiag).card := fun b _ => by
        rw [Finset.offDiag_card]
      rw [Finset.sum_congr rfl h1]
      have hdisj : Set.PairwiseDisjoint (Finset.range B : Set ℕ) (fun b => (block b).offDiag) := by
        intro b1 _ b2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp (Finset.mem_offDiag.mp hp1).1).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_offDiag.mp hp2).1).2)
      rw [← Finset.card_biUnion hdisj]
      let U := (Finset.range B).biUnion (fun b => (block b).offDiag)
      let U1 := U.filter (fun p => p.1 < p.2)
      let U2 := U.filter (fun p => p.2 < p.1)
      have hU_sub : U ⊆ U1 ∪ U2 := fun p hp => by
        obtain ⟨b, _, hpb⟩ := Finset.mem_biUnion.mp hp
        have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hpb).2.2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hlt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hgt⟩)
      have hU1_le : U1.card ≤ closePairs.card := Finset.card_le_card fun p hp => by
        obtain ⟨hpU, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨b, _, hpb⟩ := Finset.mem_biUnion.mp hpU
        obtain ⟨h1, h2, _⟩ := Finset.mem_offDiag.mp hpb
        obtain ⟨h1J, hb1⟩ := Finset.mem_filter.mp h1
        obtain ⟨h2J, hb2⟩ := Finset.mem_filter.mp h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1J, h2J⟩, hlt, by omega⟩
      have hU2_le : U2.card ≤ closePairs.card := Finset.card_le_card_of_injOn Prod.swap
        (fun p hp => by
          obtain ⟨hpU, hgt⟩ := Finset.mem_filter.mp hp
          obtain ⟨b, _, hpb⟩ := Finset.mem_biUnion.mp hpU
          obtain ⟨h1, h2, _⟩ := Finset.mem_offDiag.mp hpb
          obtain ⟨h1J, hb1⟩ := Finset.mem_filter.mp h1
          obtain ⟨h2J, hb2⟩ := Finset.mem_filter.mp h2
          change (p.2, p.1) ∈ closePairs
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2J, h1J⟩, hgt, by omega⟩)
        (fun _ _ _ _ h => Prod.swap_injective h)
      have hU_le : U.card ≤ U1.card + U2.card := (Finset.card_le_card hU_sub).trans (Finset.card_union_le _ _)
      change U.card ≤ 2 * closePairs.card; omega
    have hR : ((∑ b ∈ Finset.range B, ((block b).card * (block b).card - (block b).card) : ℕ) : ℝ) ≤ 2 * (closePairs.card : ℝ) := by
      exact_mod_cast hnat
    have heq : ((∑ b ∈ Finset.range B, ((block b).card * (block b).card - (block b).card) : ℕ) : ℝ) =
        ∑ b ∈ Finset.range B, ((block b).card : ℝ) * ((block b).card - 1) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hle : (block b).card ≤ (block b).card * (block b).card := Nat.le_mul_self _
      rw [Nat.cast_sub hle, Nat.cast_mul]; ring
    linarith only [hR, heq]
  have hclose_card : m ≤ 200 * closePairs.card := by
    have hsum_sq : ∑ b ∈ Finset.range B, ((block b).card : ℝ) ^ 2 - (J'.card : ℝ) ≤ 2 * (closePairs.card : ℝ) := by
      have heq : ∑ b ∈ Finset.range B, ((block b).card : ℝ) * ((block b).card - 1) =
          ∑ b ∈ Finset.range B, ((block b).card : ℝ) ^ 2 - (J'.card : ℝ) := by
        rw [← hJ'_blocks, Nat.cast_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      linarith only [hclose_ge, heq]
    have hBR : (B : ℝ) ≤ (m : ℝ) / 400 + 1 := by
      have h1 : B * 400 ≤ m + 400 := by dsimp only [B]; omega
      have h1R : (B : ℝ) * 400 ≤ (m : ℝ) + 400 := by exact_mod_cast h1
      linarith only [h1R]
    have hJ'R : (m : ℝ) ≤ 100 * (J'.card : ℝ) := by exact_mod_cast hJ'_card
    have h1 : (J'.card : ℝ) ^ 2 ≤ ((m : ℝ) / 400 + 1) * (2 * (closePairs.card : ℝ) + (J'.card : ℝ)) := by
      have hnn : 0 ≤ ∑ b ∈ Finset.range B, ((block b).card : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith only [hcs, hBR, hsum_sq, hnn]
    have hm1000 : (100000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 100000 ≤ m)
    have hfinal : (m : ℝ) ≤ 200 * (closePairs.card : ℝ) := by nlinarith only [h1, hJ'R, hm1000]
    exact_mod_cast hfinal
  -- Pigeonhole over a ∈ {1, ..., 399}
  let shiftSet (a : ℕ) : Finset ℕ := J'.filter (fun j => j + a ∈ J')
  have hclose_sum : closePairs.card ≤ ∑ a ∈ Finset.Ico 1 400, (shiftSet a).card := by
    have hmaps : ∀ p ∈ closePairs, p.2 - p.1 ∈ Finset.Ico 1 400 := fun p hp => by
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp; exact Finset.mem_Ico.mpr ⟨by omega, h2⟩
    rw [← Finset.filter_true_of_mem hmaps, ← Finset.sum_card_fiberwise_eq_card_filter closePairs (Finset.Ico 1 400) (fun p => p.2 - p.1)]
    refine Finset.sum_le_sum fun a _ => Finset.card_le_card_of_injOn Prod.fst
      (fun p hp => by
        obtain ⟨hpC, hdiff⟩ := Finset.mem_filter.mp hp
        obtain ⟨hprod, hlt, _⟩ := Finset.mem_filter.mp hpC
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
        exact Finset.mem_filter.mpr ⟨h1, by rwa [show p.1 + a = p.2 by omega]⟩)
      (fun p1 hp1 p2 hp2 h => by
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2.1
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2.1
        have d1 := (Finset.mem_filter.mp hp1).2
        have d2 := (Finset.mem_filter.mp hp2).2
        exact Prod.ext h (by omega))
  have hex_a : ∃ a ∈ Finset.Ico 1 400, m ≤ 80000 * (shiftSet a).card := by
    by_contra hall; push Not at hall
    have h1 : 80000 * closePairs.card ≤ ∑ a ∈ Finset.Ico 1 400, 80000 * (shiftSet a).card := by
      rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 80000 hclose_sum
    have h2 : ∑ a ∈ Finset.Ico 1 400, 80000 * (shiftSet a).card ≤ 399 * m := by
      calc ∑ a ∈ Finset.Ico 1 400, 80000 * (shiftSet a).card
        _ ≤ ∑ _a ∈ Finset.Ico 1 400, m := Finset.sum_le_sum fun a ha => le_of_lt (hall a ha)
        _ = 399 * m := by simp
    omega
  obtain ⟨a, ha_mem, ha_card⟩ := hex_a
  have ha_pos : 0 < a := (Finset.mem_Ico.mp ha_mem).1
  have ha_lt : a < 400 := (Finset.mem_Ico.mp ha_mem).2
  -- Pigeonhole over residue classes mod (2 * a) to get well-separated subset I ⊆ shiftSet a
  let resClass (c : ℕ) : Finset ℕ := (shiftSet a).filter (fun j => Nat.mod j (2 * a) = c)
  have hres_sum : (shiftSet a).card = ∑ c ∈ Finset.range (2 * a), (resClass c).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem fun j _ =>
      Finset.mem_range.mpr (show Nat.mod j (2 * a) < 2 * a from Nat.mod_lt j (by omega))]
  have hex_c : ∃ c ∈ Finset.range (2 * a), m ≤ 64000000 * (resClass c).card := by
    by_contra hall; push Not at hall
    have h1 : 64000000 * (shiftSet a).card = ∑ c ∈ Finset.range (2 * a), 64000000 * (resClass c).card := by
      rw [hres_sum, Finset.mul_sum]
    have h2 : ∑ c ∈ Finset.range (2 * a), 64000000 * (resClass c).card < (2 * a) * m := by
      calc ∑ c ∈ Finset.range (2 * a), 64000000 * (resClass c).card
        _ < ∑ _c ∈ Finset.range (2 * a), m := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun c hc => hall c hc)
        _ = (2 * a) * m := by simp
    have h3 : 2 * a ≤ 800 := by omega
    have h4 : (2 * a) * m ≤ 800 * m := Nat.mul_le_mul_right m h3
    have h5 : 800 * m ≤ 64000000 * (shiftSet a).card := by
      have := Nat.mul_le_mul_left 800 ha_card; linarith only [this]
    omega
  obtain ⟨c, _, hI_card⟩ := hex_c
  set I := resClass c
  -- For each j ∈ I, define positive integer q(j) = (m / π) * |g(φ(j+a)) - g(φ(j))|
  have hI_props : ∀ j ∈ I, j ∈ J' ∧ j + a ∈ J' ∧ Nat.mod j (2 * a) = c := fun j hj => by
    obtain ⟨hs, hmod⟩ := Finset.mem_filter.mp hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hs
    exact ⟨h1, h2, hmod⟩
  have hgap_int : ∀ j ∈ I, ∃ q : ℕ, 0 < q ∧ |g (φ_of (j + a)) - g (φ_of j)| = Real.pi * (q : ℝ) / m := by
    intro j hj
    obtain ⟨hj1, hj2, _⟩ := hI_props j hj
    obtain ⟨hj1J, h1a, h1b⟩ := hJ'_mem j hj1
    obtain ⟨hj2J, h2a, h2b⟩ := hJ'_mem (j + a) hj2
    have hrat : ∀ j0 ∈ J', ∃ z0 : ℤ, g (φ_of j0) = Real.pi * (z0 : ℝ) / m + Real.pi / 2 := by
      intro j0 hj0
      obtain ⟨hj0J, h0a, h0b⟩ := hJ'_mem j0 hj0
      obtain ⟨hj0_lt, hdisj⟩ := Finset.mem_filter.mp hj0J
      rcases hdisj with ⟨k0, hk0_lt, hk0_ne, hcol0⟩ | ⟨k0, _, hcol0⟩
      · rw [hp_eq] at hcol0
        obtain ⟨n0, hn0⟩ := arctan_mod_pi_of_collinear hm_pos (Finset.mem_range.mp hj0_lt)
          (Finset.mem_range.mp hk0_lt) hk0_ne (hfx_ne _ ⟨h0a, h0b⟩) hcol0
        refine ⟨((j0 + k0 : ℕ) : ℤ) + n0 * (m : ℤ), ?_⟩
        change Real.arctan ((Real.sin (φ_of j0) - py) / (Real.cos (φ_of j0) - px)) = _
        rw [hn0]; push_cast; field_simp [ne_of_gt hmR]; ring
      · rw [hp_eq] at hcol0
        obtain ⟨n0, hn0⟩ := arctan_mod_pi_of_collinear_lineZ0 hm_pos (hfx_ne _ ⟨h0a, h0b⟩) hcol0
        refine ⟨-(k0 : ℤ) + n0 * (m : ℤ), ?_⟩
        change Real.arctan ((Real.sin (φ_of j0) - py) / (Real.cos (φ_of j0) - px)) = _
        rw [hn0]; push_cast; field_simp [ne_of_gt hmR]; ring
    obtain ⟨z1, hz1⟩ := hrat j hj1
    obtain ⟨z2, hz2⟩ := hrat (j + a) hj2
    set diffZ : ℤ := z2 - z1
    have hdiff_eq : g (φ_of (j + a)) - g (φ_of j) = Real.pi * (diffZ : ℝ) / m := by
      rw [hz1, hz2]; dsimp only [diffZ]; push_cast; field_simp [ne_of_gt hmR]; ring
    have hφ_lt : φ_of j < φ_of (j + a) := by
      dsimp only [φ_of]
      have hja : (j : ℝ) < ((j + a : ℕ) : ℝ) := by exact_mod_cast (by omega : j < j + a)
      have := Real.pi_pos
      exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hja hmR) (by positivity)
    have hne0 : g (φ_of (j + a)) ≠ g (φ_of j) := by
      rcases hg_mono with hmono | hanti
      · exact ne_of_gt (hmono ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ hφ_lt)
      · exact ne_of_lt (hanti ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ hφ_lt)
    refine ⟨diffZ.natAbs, ?_, ?_⟩
    · apply Int.natAbs_pos.mpr
      intro h0; apply hne0; rw [← sub_eq_zero, hdiff_eq, h0, Int.cast_zero, mul_zero, zero_div]
    · rw [hdiff_eq, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hmR, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  -- Choose qf : ℕ → ℕ
  let qf : ℕ → ℕ := fun j => if h : j ∈ I then (hgap_int j h).choose else 0
  have hqf_pos : ∀ j ∈ I, 0 < qf j := fun j hj => by dsimp only [qf]; rw [dif_pos hj]; exact (hgap_int j hj).choose_spec.1
  have hqf_eq : ∀ j ∈ I, |g (φ_of (j + a)) - g (φ_of j)| = Real.pi * (qf j : ℝ) / m := fun j hj => by
    dsimp only [qf]; rw [dif_pos hj]; exact (hgap_int j hj).choose_spec.2
  -- Sum of qf j over I is ≤ m (telescoping of disjoint intervals in (a_end, b_end) of range < π)
  have hsum_qf : ∑ j ∈ I, qf j ≤ m := by
    let IL := I.sort (· ≤ ·)
    have hIL_sorted : IL.Pairwise (· < ·) := ((I.pairwise_sort (· ≤ ·)).and (List.nodup_iff_pairwise_ne.mp (I.sort_nodup (· ≤ ·)))).imp fun h => lt_of_le_of_ne h.1 h.2
    have hIL_sum : ∑ j ∈ I, |g (φ_of (j + a)) - g (φ_of j)| ≤ Real.pi := by
      have hgen : ∀ (L' : List ℕ), L'.Pairwise (· < ·) → (∀ j ∈ L', j ∈ I) →
          (L'.map (fun j => |g (φ_of (j + a)) - g (φ_of j)|)).sum ≤
            if h : L' = [] then 0 else
              |g (φ_of (L'.getLast h + a)) - g (φ_of (L'.head h))| := by
        intro L' hpair hsub
        induction L' with
        | nil => simp
        | cons x xs ih =>
          cases xs with
          | nil => simp
          | cons y ys =>
            have hxy : x < y := (List.pairwise_cons.mp hpair).1 y (List.mem_cons_self)
            have hxI : x ∈ I := hsub x (List.mem_cons_self)
            have hyI : y ∈ I := hsub y (List.mem_cons_of_mem _ (List.mem_cons_self))
            have hxa_lt_y : x + a < y := by
              have mx : Nat.mod x (2 * a) = c := (hI_props x hxI).2.2
              have my : Nat.mod y (2 * a) = c := (hI_props y hyI).2.2
              have hx_eq : 2 * a * (x / (2 * a)) + Nat.mod x (2 * a) = x := Nat.div_add_mod x (2 * a)
              have hy_eq : 2 * a * (y / (2 * a)) + Nat.mod y (2 * a) = y := Nat.div_add_mod y (2 * a)
              rw [mx] at hx_eq; rw [my] at hy_eq
              have hdiv_lt : x / (2 * a) < y / (2 * a) := by
                by_contra hge; push Not at hge
                have : (2 * a) * (y / (2 * a)) ≤ (2 * a) * (x / (2 * a)) := Nat.mul_le_mul_left _ hge
                omega
              have : (2 * a) * (x / (2 * a) + 1) ≤ (2 * a) * (y / (2 * a)) := Nat.mul_le_mul_left _ hdiv_lt
              linarith only [hx_eq, hy_eq, this, ha_pos]
            have hih := ih (List.pairwise_cons.mp hpair).2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
            simp only [List.map_cons, List.sum_cons, List.cons_ne_nil, ↓reduceDIte, List.head_cons,
              List.getLast_cons (List.cons_ne_nil y ys)] at hih ⊢
            set last := (y :: ys).getLast (List.cons_ne_nil y ys)
            have hlastI : last ∈ I := hsub last (List.mem_cons_of_mem _ (List.getLast_mem _))
            have hy_le_last : y ≤ last := by
              have hmem : last ∈ y :: ys := List.getLast_mem _
              rcases List.mem_cons.mp hmem with h_eq | hys
              · rw [h_eq]
              · exact le_of_lt ((List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 last hys)
            have hφ1 : φ_of x < φ_of (x + a) := by
              dsimp only [φ_of]; exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by exact_mod_cast (by omega : x < x + a)) hmR) (by positivity)
            have hφ2 : φ_of (x + a) < φ_of y := by
              dsimp only [φ_of]; exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by exact_mod_cast hxa_lt_y) hmR) (by positivity)
            have hφ3 : φ_of y < φ_of (last + a) := by
              dsimp only [φ_of]; exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by exact_mod_cast (by omega : y < last + a)) hmR) (by positivity)
            have hx_oo : φ_of x ∈ Set.Ioo a_end b_end := ⟨(hJ'_mem x (hI_props x hxI).1).2.1, (hJ'_mem x (hI_props x hxI).1).2.2⟩
            have hxa_oo : φ_of (x + a) ∈ Set.Ioo a_end b_end := ⟨(hJ'_mem _ (hI_props x hxI).2.1).2.1, (hJ'_mem _ (hI_props x hxI).2.1).2.2⟩
            have hy_oo : φ_of y ∈ Set.Ioo a_end b_end := ⟨(hJ'_mem y (hI_props y hyI).1).2.1, (hJ'_mem y (hI_props y hyI).1).2.2⟩
            have hlasta_oo : φ_of (last + a) ∈ Set.Ioo a_end b_end := ⟨(hJ'_mem _ (hI_props last hlastI).2.1).2.1, (hJ'_mem _ (hI_props last hlastI).2.1).2.2⟩
            rcases hg_mono with hmono | hanti
            · have g1 : g (φ_of x) < g (φ_of (x + a)) := hmono hx_oo hxa_oo hφ1
              have g2 : g (φ_of (x + a)) < g (φ_of y) := hmono hxa_oo hy_oo hφ2
              have g3 : g (φ_of y) < g (φ_of (last + a)) := hmono hy_oo hlasta_oo hφ3
              rw [abs_of_pos (sub_pos.mpr g1), abs_of_pos (sub_pos.mpr (lt_trans (lt_trans g1 g2) g3))]
              rw [abs_of_pos (sub_pos.mpr g3)] at hih
              linarith only [hih, g2]
            · have g1 : g (φ_of (x + a)) < g (φ_of x) := hanti hx_oo hxa_oo hφ1
              have g2 : g (φ_of y) < g (φ_of (x + a)) := hanti hxa_oo hy_oo hφ2
              have g3 : g (φ_of (last + a)) < g (φ_of y) := hanti hy_oo hlasta_oo hφ3
              rw [abs_of_neg (sub_neg.mpr g1), abs_of_neg (sub_neg.mpr (lt_trans g3 (lt_trans g2 g1)))]
              rw [abs_of_neg (sub_neg.mpr g3)] at hih
              linarith only [hih, g2]
      have h1 := hgen IL hIL_sorted (fun j hj => (I.mem_sort (· ≤ ·)).mp hj)
      have h2 : ∑ j ∈ I, |g (φ_of (j + a)) - g (φ_of j)| = (IL.map (fun j => |g (φ_of (j + a)) - g (φ_of j)|)).sum := by
        have hperm := Finset.sort_perm_toList I (· ≤ ·)
        have hmap := (hperm.map (fun j => |g (φ_of (j + a)) - g (φ_of j)|)).sum_eq
        rw [hmap]
        simp only [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
      rw [h2]
      refine h1.trans ?_
      split_ifs with hnil
      · exact le_of_lt Real.pi_pos
      · have hbd1 := Real.neg_pi_div_two_lt_arctan ((Real.sin (φ_of (IL.getLast hnil + a)) - py) / (Real.cos (φ_of (IL.getLast hnil + a)) - px))
        have hbd2 := Real.arctan_lt_pi_div_two ((Real.sin (φ_of (IL.getLast hnil + a)) - py) / (Real.cos (φ_of (IL.getLast hnil + a)) - px))
        have hbd3 := Real.neg_pi_div_two_lt_arctan ((Real.sin (φ_of (IL.head hnil)) - py) / (Real.cos (φ_of (IL.head hnil)) - px))
        have hbd4 := Real.arctan_lt_pi_div_two ((Real.sin (φ_of (IL.head hnil)) - py) / (Real.cos (φ_of (IL.head hnil)) - px))
        rw [abs_le]; constructor <;> linarith only [hbd1, hbd2, hbd3, hbd4]
    have hsumR : ∑ j ∈ I, (Real.pi * (qf j : ℝ) / m) ≤ Real.pi := by
      rw [← Finset.sum_congr rfl fun j hj => hqf_eq j hj]; exact hIL_sum
    have hpull : ∑ j ∈ I, (Real.pi * (qf j : ℝ) / m) = Real.pi * ((∑ j ∈ I, qf j : ℕ) : ℝ) / m := by
      rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    rw [hpull] at hsumR
    have hleR : ((∑ j ∈ I, qf j : ℕ) : ℝ) ≤ m := by
      have h1 : Real.pi * ((∑ j ∈ I, qf j : ℕ) : ℝ) ≤ Real.pi * m := by
        rwa [div_le_iff₀ hmR] at hsumR
      exact le_of_mul_le_mul_left h1 Real.pi_pos
    exact_mod_cast hleR
  -- Each integer q occurs at most twice in I (by chord_angle_diff_card_le_two!)
  have hJ'_lt : ∀ j ∈ J', j < m := fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp (hJ'_mem j hj).1).1
  have hfiber_le : ∀ q : ℕ, (I.filter (fun j => qf j = q)).card ≤ 2 := by
    intro q
    set S := I.filter (fun j => qf j = q)
    have hsign_eq : ∃ ψ : ℝ, ∀ j ∈ S, g (φ_of (j + a)) - g (φ_of j) = ψ := by
      rcases hg_mono with hmono | hanti
      · refine ⟨Real.pi * (q : ℝ) / m, fun j hj => ?_⟩
        obtain ⟨hjI, hqeq⟩ := Finset.mem_filter.mp hj
        have h1 := hqf_eq j hjI; rw [hqeq] at h1
        have hφ_lt : φ_of j < φ_of (j + a) := by
          dsimp only [φ_of]; exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by exact_mod_cast (by omega : j < j + a)) hmR) (by positivity)
        have hg_lt := hmono ⟨(hJ'_mem j (hI_props j hjI).1).2.1, (hJ'_mem j (hI_props j hjI).1).2.2⟩
          ⟨(hJ'_mem _ (hI_props j hjI).2.1).2.1, (hJ'_mem _ (hI_props j hjI).2.1).2.2⟩ hφ_lt
        rwa [abs_of_pos (sub_pos.mpr hg_lt)] at h1
      · refine ⟨-(Real.pi * (q : ℝ) / m), fun j hj => ?_⟩
        obtain ⟨hjI, hqeq⟩ := Finset.mem_filter.mp hj
        have h1 := hqf_eq j hjI; rw [hqeq] at h1
        have hφ_lt : φ_of j < φ_of (j + a) := by
          dsimp only [φ_of]; exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by exact_mod_cast (by omega : j < j + a)) hmR) (by positivity)
        have hg_lt := hanti ⟨(hJ'_mem j (hI_props j hjI).1).2.1, (hJ'_mem j (hI_props j hjI).1).2.2⟩
          ⟨(hJ'_mem _ (hI_props j hjI).2.1).2.1, (hJ'_mem _ (hI_props j hjI).2.1).2.2⟩ hφ_lt
        rw [abs_of_neg (sub_neg.mpr hg_lt)] at h1; linarith
    obtain ⟨ψ, hψ⟩ := hsign_eq
    let α : ℝ := 2 * Real.pi * ((a : ℝ) / m)
    have hw1 : Complex.exp (α * Complex.I) ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have h2 : (α : ℂ) = (k : ℂ) * (2 * Real.pi) := mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hk)
      have hR : α = (k : ℝ) * (2 * Real.pi) := by exact_mod_cast h2
      have hkR : (k : ℝ) = (a : ℝ) / m := by
        dsimp only [α] at hR
        have hpi2 : (2 * Real.pi : ℝ) ≠ 0 := by linarith only [Real.pi_pos]
        exact mul_left_cancel₀ hpi2 (by linarith only [hR])
      have hpos : (0 : ℝ) < (k : ℝ) := by rw [hkR]; positivity
      have hlt : (k : ℝ) < 1 := by rw [hkR, div_lt_one hmR]; exact_mod_cast (by omega : a < m)
      have : 0 < k := by exact_mod_cast hpos
      have : k < 1 := by exact_mod_cast hlt
      omega
    let toC : ℕ → ℂ := fun j => Complex.exp ((φ_of j) * Complex.I)
    have htoC_inj : Set.InjOn toC (S : Set ℕ) := by
      intro j1 hj1 j2 hj2 heq
      have h1I : j1 ∈ I := (Finset.mem_filter.mp hj1).1
      have h2I : j2 ∈ I := (Finset.mem_filter.mp hj2).1
      have hj1_lt : j1 < m := hJ'_lt j1 (hI_props j1 h1I).1
      have hj2_lt : j2 < m := hJ'_lt j2 (hI_props j2 h2I).1
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
      have h2 : (φ_of j1 : ℂ) = (φ_of j2 : ℂ) + (k : ℂ) * (2 * Real.pi) :=
        mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hk)
      have hR : φ_of j1 = φ_of j2 + (k : ℝ) * (2 * Real.pi) := by exact_mod_cast h2
      have hdiff : (j1 : ℝ) - (j2 : ℝ) = (k : ℝ) * m := by
        dsimp only [φ_of] at hR
        have hdiv : ((j1 : ℝ) - (j2 : ℝ)) / m = (k : ℝ) := by
          have hpi2 : (2 * Real.pi : ℝ) ≠ 0 := by linarith [Real.pi_pos]
          apply mul_left_cancel₀ hpi2
          field_simp [ne_of_gt hmR] at hR ⊢; linarith only [hR]
        field_simp [ne_of_gt hmR] at hdiv; linarith
      have hk0 : k = 0 := by
        have hlt1 : (j1 : ℝ) < m := Nat.cast_lt.mpr hj1_lt
        have hlt2 : (j2 : ℝ) < m := Nat.cast_lt.mpr hj2_lt
        have hnn1 : (0 : ℝ) ≤ j1 := Nat.cast_nonneg j1
        have hnn2 : (0 : ℝ) ≤ j2 := Nat.cast_nonneg j2
        have hlt : (k : ℝ) < 1 := by nlinarith only [hdiff, hlt1, hnn2, hmR]
        have hgt : (-1 : ℝ) < (k : ℝ) := by nlinarith only [hdiff, hlt2, hnn1, hmR]
        have hklt : k < 1 := by exact_mod_cast hlt
        have hkgt : -1 < k := by exact_mod_cast hgt
        omega
      rw [hk0, Int.cast_zero, zero_mul] at hdiff
      exact_mod_cast (by linarith only [hdiff] : (j1 : ℝ) = (j2 : ℝ))
    rw [← Finset.card_image_of_injOn htoC_inj]
    apply chord_angle_diff_card_le_two px py α ψ hp0 hp1 hw1 (S.image toC)
    · intro z hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      dsimp only [toC]
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      have : (φ_of j : ℂ) * Complex.I + (φ_of j : ℂ) * -Complex.I = 0 := by ring
      rw [this, Complex.exp_zero]
    · intro z hz
      obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hz
      have hjI := (Finset.mem_filter.mp hjS).1
      have hcos1 := hfx_ne _ ⟨(hJ'_mem j (hI_props j hjI).1).2.1, (hJ'_mem j (hI_props j hjI).1).2.2⟩
      have hcos2 := hfx_ne _ ⟨(hJ'_mem _ (hI_props j hjI).2.1).2.1, (hJ'_mem _ (hI_props j hjI).2.1).2.2⟩
      have hψj := hψ j hjS
      set θ1 := g (φ_of j)
      set θ2 := g (φ_of (j + a))
      have htan1 : Real.sin θ1 / Real.cos θ1 = (Real.sin (φ_of j) - py) / (Real.cos (φ_of j) - px) := by
        rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
      have htan2 : Real.sin θ2 / Real.cos θ2 = (Real.sin (φ_of (j + a)) - py) / (Real.cos (φ_of (j + a)) - px) := by
        rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
      have hc1 : Real.cos θ1 ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩)
      have hc2 : Real.cos θ2 ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩)
      have hcos1' : Real.cos (φ_of j) - px ≠ 0 := hcos1
      have hcos2' : Real.cos (φ_of (j + a)) - px ≠ 0 := hcos2
      have hr1 : Real.sin θ1 = Real.cos θ1 * ((Real.sin (φ_of j) - py) / (Real.cos (φ_of j) - px)) := by
        rw [← htan1]; field_simp [hc1]
      have hr2 : Real.sin θ2 = Real.cos θ2 * ((Real.sin (φ_of (j + a)) - py) / (Real.cos (φ_of (j + a)) - px)) := by
        rw [← htan2]; field_simp [hc2]
      have him0 : Real.cos ψ * ((Real.sin (φ_of (j + a)) - py) * (Real.cos (φ_of j) - px) -
          (Real.cos (φ_of (j + a)) - px) * (Real.sin (φ_of j) - py)) -
          Real.sin ψ * ((Real.cos (φ_of (j + a)) - px) * (Real.cos (φ_of j) - px) +
          (Real.sin (φ_of (j + a)) - py) * (Real.sin (φ_of j) - py)) = 0 := by
        rw [← hψj, Real.cos_sub, Real.sin_sub, hr1, hr2]
        field_simp [hcos1', hcos2']
        ring
      -- Now translate him0 into the complex conjugate equation multiplied by z = toC j
      have hwa : Complex.exp (α * Complex.I) * toC j = Complex.exp ((φ_of (j + a)) * Complex.I) := by
        dsimp only [toC, α, φ_of]; rw [← Complex.exp_add]
        congr 1; push_cast; ring
      have hconj_z : starRingEnd ℂ (toC j) * toC j = 1 := by
        dsimp only [toC]
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
        have : (φ_of j : ℂ) * -Complex.I + (φ_of j : ℂ) * Complex.I = 0 := by ring
        rw [this, Complex.exp_zero]
      have hw_re : Complex.exp ((φ_of (j + a)) * Complex.I) = ⟨Real.cos (φ_of (j + a)), Real.sin (φ_of (j + a))⟩ :=
        Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
      have hz_re : toC j = ⟨Real.cos (φ_of j), Real.sin (φ_of j)⟩ :=
        Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
      have hun_re : Complex.exp (-(ψ * Complex.I)) = ⟨Real.cos ψ, -Real.sin ψ⟩ := by
        rw [show -(ψ * Complex.I) = ((-ψ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.ext (by rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]) (by rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg])
      have hLHS_eq : Complex.exp (-(ψ * Complex.I)) * (Complex.exp (α * Complex.I) * toC j - ⟨px, py⟩) *
          (starRingEnd ℂ (toC j) - starRingEnd ℂ (⟨px, py⟩ : ℂ)) =
          starRingEnd ℂ (Complex.exp (-(ψ * Complex.I)) * (Complex.exp (α * Complex.I) * toC j - ⟨px, py⟩) *
          (starRingEnd ℂ (toC j) - starRingEnd ℂ (⟨px, py⟩ : ℂ))) := by
        rw [eq_comm, Complex.conj_eq_iff_im]
        rw [hwa, hw_re, hz_re, hun_re]
        simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
          Complex.conj_re, Complex.conj_im]
        linarith only [him0]
      have hmul_z := congrArg (· * toC j) hLHS_eq
      simp only [map_mul, map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply] at hmul_z
      have hconj_exp : starRingEnd ℂ (Complex.exp (-(ψ * Complex.I))) = Complex.exp (ψ * Complex.I) := by
        rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring_nf
      rw [hconj_exp] at hmul_z
      have h1 : (starRingEnd ℂ (toC j) - starRingEnd ℂ (⟨px, py⟩ : ℂ)) * toC j =
          1 - starRingEnd ℂ (⟨px, py⟩ : ℂ) * toC j := by
        rw [sub_mul, hconj_z]
      have h2 : (starRingEnd ℂ (Complex.exp (α * Complex.I)) * starRingEnd ℂ (toC j) -
          starRingEnd ℂ (⟨px, py⟩ : ℂ)) * toC j =
          starRingEnd ℂ (Complex.exp (α * Complex.I)) - starRingEnd ℂ (⟨px, py⟩ : ℂ) * toC j := by
        rw [sub_mul, mul_assoc, hconj_z, mul_one]
      calc Complex.exp (-(ψ * Complex.I)) * (Complex.exp (α * Complex.I) * toC j - ⟨px, py⟩) *
            (1 - starRingEnd ℂ (⟨px, py⟩ : ℂ) * toC j)
        _ = Complex.exp (-(ψ * Complex.I)) * (Complex.exp (α * Complex.I) * toC j - ⟨px, py⟩) *
            (starRingEnd ℂ (toC j) - starRingEnd ℂ (⟨px, py⟩ : ℂ)) * toC j := by rw [← h1]; ring
        _ = Complex.exp (ψ * Complex.I) *
            (starRingEnd ℂ (Complex.exp (α * Complex.I)) * starRingEnd ℂ (toC j) -
             starRingEnd ℂ (⟨px, py⟩ : ℂ)) * (toC j - ⟨px, py⟩) * toC j := hmul_z
        _ = Complex.exp (ψ * Complex.I) *
            (starRingEnd ℂ (Complex.exp (α * Complex.I)) - starRingEnd ℂ (⟨px, py⟩ : ℂ) * toC j) *
            (toC j - ⟨px, py⟩) := by rw [← h2]; ring
  -- T = I.card / 4 trick: I.card ^ 2 ≤ 16 * m, contradicting I.card ≥ m / 64000000 and m ≥ 2^56!
  let T := I.card / 4
  let I_lo := I.filter (fun j => qf j ≤ T)
  let I_hi := I.filter (fun j => T < qf j)
  have hI_lo_le : I_lo.card ≤ 2 * T := by
    have hmaps : ∀ j ∈ I_lo, qf j ∈ Finset.Icc 1 T := fun j hj => by
      obtain ⟨hjI, hle⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_Icc.mpr ⟨hqf_pos j hjI, hle⟩
    rw [← Finset.filter_true_of_mem hmaps, ← Finset.sum_card_fiberwise_eq_card_filter I_lo (Finset.Icc 1 T) qf]
    calc ∑ q ∈ Finset.Icc 1 T, (I_lo.filter (fun j => qf j = q)).card
      _ ≤ ∑ q ∈ Finset.Icc 1 T, (I.filter (fun j => qf j = q)).card :=
          Finset.sum_le_sum fun q _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      _ ≤ ∑ _q ∈ Finset.Icc 1 T, 2 := Finset.sum_le_sum fun q _ => hfiber_le q
      _ = 2 * T := by simp [mul_comm]
  have hI_split : I_lo.card + I_hi.card = I.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := I) (p := fun j => qf j ≤ T)
    have h2 : I.filter (fun j => ¬ qf j ≤ T) = I_hi := by
      ext j; simp only [I_hi, Finset.mem_filter, not_le]
    rw [h2] at h1; exact h1
  have hsum_hi : I_hi.card * (T + 1) ≤ m := by
    calc I_hi.card * (T + 1)
      _ = ∑ _j ∈ I_hi, (T + 1) := by simp
      _ ≤ ∑ j ∈ I_hi, qf j := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j ∈ I, qf j := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ m := hsum_qf
  have hI_sq : I.card * I.card ≤ 16 * m := by
    have hhi_ge : I.card - 2 * T ≤ I_hi.card := by omega
    have hT : 4 * T ≤ I.card ∧ I.card < 4 * (T + 1) := by dsimp only [T]; omega
    have h1 : (I.card / 2) * (T + 1) ≤ I_hi.card * (T + 1) := Nat.mul_le_mul_right _ (by omega)
    have hI_ge2 : 2 ≤ I.card := by omega
    have h2 : I.card * I.card ≤ 16 * ((I.card / 2) * (T + 1)) := by nlinarith only [hT.1, hT.2, hI_ge2, show 2 * (I.card / 2) + 1 ≥ I.card by omega]
    omega
  -- Now m ≤ 64000000 * I.card and I.card ^ 2 ≤ 16 * m gives m ≤ 16 * 64000000^2 < 2^56!
  have hcontra : m * m ≤ 64000000 * 64000000 * (16 * m) := by
    calc m * m ≤ (64000000 * I.card) * (64000000 * I.card) := Nat.mul_le_mul hI_card hI_card
      _ = 64000000 * 64000000 * (I.card * I.card) := by ring
      _ ≤ 64000000 * 64000000 * (16 * m) := Nat.mul_le_mul_left _ hI_sq
  have hle_m : m ≤ 64000000 * 64000000 * 16 := by
    have : m * m ≤ (64000000 * 64000000 * 16) * m := by linarith only [hcontra]
    exact Nat.le_of_mul_le_mul_right this hm_pos
  have hpow_gt : 64000000 * 64000000 * 16 < 2 ^ 56 := by norm_num
  omega

end Conjectures.Goldbach.GreenTao2013
