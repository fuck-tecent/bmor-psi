import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M03

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.ES.PZ.EllipticFix
section
noncomputable section
namespace RamanujanPetersson
open UpperHalfPlane
theorem IsElliptic.neg {N : Mat2} (h : IsElliptic N) : IsElliptic (-N) := by
  unfold IsElliptic at *
  simpa [Matrix.trace_neg, Matrix.det_neg] using h
theorem ellFixedPt_coe {N : Mat2} (h : IsElliptic N) :
    (ellFixedPt N : ℂ) = (((N 0 0 - N 1 1 : ℤ) : ℂ) + Complex.I * (SignType.sign (N 1 0) : ℝ) *
        Real.sqrt ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ)) / (2 * (N 1 0 : ℂ)) := by
  simp [ellFixedPt, h]
theorem quad_algebra (a b c d σ r z : ℂ) (hc : c ≠ 0) (hσ : σ ^ 2 = 1)
    (hr : r ^ 2 = 4 * (a * d - b * c) - (a + d) ^ 2)
    (hw : z * (2 * c) = (a - d) + Complex.I * σ * r) : c * z ^ 2 + (d - a) * z - b = 0 := by
  apply mul_left_cancel₀ (show (4 : ℂ) * c ≠ 0 from mul_ne_zero (by norm_num) hc)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (z * (2 * c) - (a - d) + Complex.I * σ * r) * hw
    + (Complex.I ^ 2 * r ^ 2) * hσ + (r ^ 2) * hI - hr
theorem disc_int (N : Mat2) :
    (4 * N.det - N.trace ^ 2 : ℤ) = 4 * (N 0 0 * N 1 1 - N 0 1 * N 1 0) - (N 0 0 + N 1 1) ^ 2 := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
theorem disc_nonneg {N : Mat2} (h : IsElliptic N) :
    (0 : ℝ) ≤ ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ) := by
  have : 0 ≤ 4 * N.det - N.trace ^ 2 := by unfold IsElliptic at h; linarith
  exact_mod_cast this
theorem sign_sq {c : ℤ} (hc : c ≠ 0) : ((SignType.sign c : ℝ)) ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hc with h' | h'
  · simp [sign_neg h']
  · simp [sign_pos h']
theorem ellFixedPt_quad {N : Mat2} (h : IsElliptic N) :
    ((N 1 0 : ℤ) : ℂ) * (ellFixedPt N : ℂ) ^ 2 + (((N 1 1 - N 0 0 : ℤ)) : ℂ) * (ellFixedPt N : ℂ)
      - ((N 0 1 : ℤ) : ℂ) = 0 := by
  have hc : ((N 1 0 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h.c_ne_zero
  have hs : ((SignType.sign (N 1 0) : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, sign_sq h.c_ne_zero]; simp
  have hr : ((Real.sqrt ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) ^ 2 =
      4 * (((N 0 0 : ℤ) : ℂ) * (N 1 1 : ℤ) - (N 0 1 : ℤ) * (N 1 0 : ℤ)) -
        (((N 0 0 : ℤ) : ℂ) + (N 1 1 : ℤ)) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (disc_nonneg h), disc_int]
    push_cast; ring
  have hw : (ellFixedPt N : ℂ) * (2 * ((N 1 0 : ℤ) : ℂ)) = (((N 0 0 - N 1 1 : ℤ) : ℂ) +
      Complex.I * (SignType.sign (N 1 0) : ℝ) *
        Real.sqrt ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ)) := by
    rw [ellFixedPt_coe h, div_mul_cancel₀]
    exact mul_ne_zero two_ne_zero hc
  have := quad_algebra ((N 0 0 : ℤ) : ℂ) ((N 0 1 : ℤ) : ℂ) ((N 1 0 : ℤ) : ℂ) ((N 1 1 : ℤ) : ℂ)
    _ _ _ hc hs hr (by rw [hw]; push_cast; ring)
  push_cast at this ⊢
  linear_combination this
theorem ellFixedPt_re {N : Mat2} (h : IsElliptic N) :
    (ellFixedPt N).re = ((N 0 0 - N 1 1 : ℤ) : ℝ) / (2 * (N 1 0 : ℝ)) := by
  have h2 : (2 * ((N 1 0 : ℤ) : ℂ)) = ((2 * ((N 1 0 : ℤ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [← UpperHalfPlane.coe_re, ellFixedPt_coe h, h2, Complex.div_ofReal_re]
  simp
theorem ellFixedPt_im_sq {N : Mat2} (h : IsElliptic N) :
    (ellFixedPt N).im ^ 2 = ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ) / (4 * (N 1 0 : ℝ) ^ 2) := by
  have h2 : (2 * ((N 1 0 : ℤ) : ℂ)) = ((2 * ((N 1 0 : ℤ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [← UpperHalfPlane.coe_im, ellFixedPt_coe h, h2, Complex.div_ofReal_im]
  have e : (((N 0 0 - N 1 1 : ℤ) : ℂ) + Complex.I * (SignType.sign (N 1 0) : ℝ) *
        Real.sqrt ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ)).im =
      (SignType.sign (N 1 0) : ℝ) * Real.sqrt ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ) := by
    simp
  rw [e, div_pow, mul_pow, sign_sq h.c_ne_zero, Real.sq_sqrt (disc_nonneg h)]
  ring
theorem IsElliptic.conj {N : Mat2} (h : IsElliptic N) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsElliptic ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * N * γ.1) := by
  unfold IsElliptic at *
  rw [trace_conj, det_conj]; exact h
theorem conj_entries (N : Mat2) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    let p := γ.1 0 0; let q := γ.1 0 1; let r := γ.1 1 0; let s := γ.1 1 1
    let a := N 0 0; let b := N 0 1; let c := N 1 0; let d := N 1 1
    let N' := (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * N * γ.1
    N' 0 0 = s * (a * p + b * r) - q * (c * p + d * r) ∧
    N' 0 1 = s * (a * q + b * s) - q * (c * q + d * s) ∧
    N' 1 0 = -r * (a * p + b * r) + p * (c * p + d * r) ∧
    N' 1 1 = -r * (a * q + b * s) + p * (c * q + d * s) := by
  intro p q r s a b c d N'
  simp only [N', p, q, r, s, a, b, c, d, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  refine ⟨by ring, by ring, by ring, by ring⟩
theorem ellFixedPt_conj' {N : Mat2} (h : IsElliptic N) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ellFixedPt ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * N * γ.1) = γ⁻¹ • ellFixedPt N := by
  have hN' := h.conj γ
  obtain ⟨e00, e01, e10, e11⟩ := conj_entries N γ
  set N' := (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * N * γ.1 with hN'def
  have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  refine quad_root_unique (N' 1 0) (N' 1 1 - N' 0 0) (-N' 0 1) hN'.c_ne_zero _ _ ?_ ?_
  · have := ellFixedPt_quad hN'
    push_cast at this ⊢
    linear_combination this
  · set z := ellFixedPt N with hz
    have hQ := ellFixedPt_quad h
    have hD := sl_denom_ne (γ⁻¹) z
    have hw : ((γ⁻¹ • z : UpperHalfPlane) : ℂ) =
        (((γ.1 1 1 : ℤ) : ℂ) * z - (γ.1 0 1 : ℤ)) / (-((γ.1 1 0 : ℤ) : ℂ) * z + (γ.1 0 0 : ℤ)) := by
      rw [coe_sl_smul]
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      ring_nf
    have hY : (-((γ.1 1 0 : ℤ) : ℂ) * z + (γ.1 0 0 : ℤ)) ≠ 0 := by
      have := hD
      simp only [Fin.isValue, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
        Matrix.cons_val_one, Int.cast_neg, neg_mul, ne_eq] at this
      intro h0; apply this; linear_combination h0
    have hdetC : ((γ.1 0 0 : ℤ) : ℂ) * (γ.1 1 1 : ℤ) - (γ.1 0 1 : ℤ) * (γ.1 1 0 : ℤ) = 1 := by
      exact_mod_cast hdet
    have key := conj_quad_identity ((γ.1 0 0 : ℤ) : ℂ) ((γ.1 0 1 : ℤ) : ℂ) ((γ.1 1 0 : ℤ) : ℂ)
      ((γ.1 1 1 : ℤ) : ℂ) ((N 0 0 : ℤ) : ℂ) ((N 0 1 : ℤ) : ℂ) ((N 1 0 : ℤ) : ℂ) ((N 1 1 : ℤ) : ℂ) z
    rw [hdetC, one_pow, one_mul] at key
    have hQ' : ((N 1 0 : ℤ) : ℂ) * z ^ 2 + ((N 1 1 : ℤ) - (N 0 0 : ℤ)) * z - (N 0 1 : ℤ) = 0 := by
      push_cast at hQ; linear_combination hQ
    rw [hQ'] at key
    rw [hw]
    refine frac_quad _ _ _ _ _ hY ?_
    push_cast
    rw [e00, e01, e10, e11]
    push_cast
    linear_combination key
theorem ellFixedPt_neg {N : Mat2} (h : IsElliptic N) : ellFixedPt (-N) = ellFixedPt N := by
  have h1 := ellFixedPt_quad h
  have h2 := ellFixedPt_quad h.neg
  refine quad_root_unique (N 1 0) (N 1 1 - N 0 0) (-N 0 1) h.c_ne_zero _ _ ?_ ?_
  · push_cast at h2 ⊢
    simp only [Matrix.neg_apply, Int.cast_neg] at h2
    linear_combination (-1 : ℂ) * h2
  · push_cast at h1 ⊢
    linear_combination h1
theorem ell_b_neg {N : Mat2} (h : IsElliptic N) (hc : 0 < N 1 0) : N 0 1 < 0 := by
  unfold IsElliptic at h
  rw [Matrix.det_fin_two, Matrix.trace_fin_two] at h
  by_contra hb
  push Not at hb
  nlinarith [sq_nonneg (N 0 0 - N 1 1), mul_nonneg hb hc.le]
theorem pzE_eq_chiF_of_pos {N : Mat2} (h : IsElliptic N) (hc : 0 < N 1 0) :
    pzE N = chiF (ellFixedPt N) := by
  have hb := ell_b_neg h hc
  have hcR : (0 : ℝ) < (N 1 0 : ℝ) := by exact_mod_cast hc
  have hre := ellFixedPt_re h
  have him := ellFixedPt_im_sq h
  have hΔ : ((4 * N.det - N.trace ^ 2 : ℤ) : ℝ) =
      -((N 0 0 - N 1 1 : ℤ) : ℝ) ^ 2 - 4 * (N 0 1 : ℝ) * (N 1 0 : ℝ) := by
    rw [disc_int]; push_cast; ring
  have hu : ((ellFixedPt N).re - 1) ^ 2 + (ellFixedPt N).im ^ 2 =
      1 + (-((N 0 0 - N 1 1 : ℤ) : ℝ) - (N 0 1 : ℝ)) / (N 1 0 : ℝ) := by
    rw [hre, him, hΔ]
    field_simp
    ring
  have i1 : 0 ≤ ((N 0 0 - N 1 1 : ℤ) : ℝ) / (2 * (N 1 0 : ℝ)) ↔ 0 ≤ N 0 0 - N 1 1 := by
    rw [div_nonneg_iff]; constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact_mod_cast h1
      · linarith
    · intro h1; left; exact ⟨by exact_mod_cast h1, by linarith⟩
  have i2 : ((N 0 0 - N 1 1 : ℤ) : ℝ) / (2 * (N 1 0 : ℝ)) ≤ 1 / 2 ↔ N 0 0 - N 1 1 ≤ N 1 0 := by
    rw [div_le_iff₀ (by linarith)]; constructor
    · intro h1; exact_mod_cast (by linarith : ((N 0 0 - N 1 1 : ℤ) : ℝ) ≤ (N 1 0 : ℝ))
    · intro h1
      have : ((N 0 0 - N 1 1 : ℤ) : ℝ) ≤ (N 1 0 : ℝ) := by exact_mod_cast h1
      linarith
  have i3 : 1 ≤ 1 + (-((N 0 0 - N 1 1 : ℤ) : ℝ) - (N 0 1 : ℝ)) / (N 1 0 : ℝ) ↔
      N 0 0 - N 1 1 ≤ -N 0 1 := by
    rw [le_add_iff_nonneg_right, div_nonneg_iff]; constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · have : ((N 0 0 - N 1 1 : ℤ) : ℝ) ≤ ((-N 0 1 : ℤ) : ℝ) := by push_cast at h1 ⊢; linarith
        exact_mod_cast this
      · linarith
    · intro h1
      left
      have : ((N 0 0 - N 1 1 : ℤ) : ℝ) ≤ ((-N 0 1 : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at this ⊢
      exact ⟨by linarith, by linarith⟩
  have i4 : 1 + (-((N 0 0 - N 1 1 : ℤ) : ℝ) - (N 0 1 : ℝ)) / (N 1 0 : ℝ) = 1 ↔
      N 0 0 - N 1 1 = -N 0 1 := by
    rw [add_eq_left, div_eq_zero_iff]; constructor
    · rintro (h1 | h1)
      · have : ((N 0 0 - N 1 1 : ℤ) : ℝ) = ((-N 0 1 : ℤ) : ℝ) := by push_cast at h1 ⊢; linarith
        exact_mod_cast this
      · exact absurd h1 hcR.ne'
    · intro h1; left
      have : ((N 0 0 - N 1 1 : ℤ) : ℝ) = ((-N 0 1 : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at this ⊢; linarith
  have i5 : ((N 0 0 - N 1 1 : ℤ) : ℝ) / (2 * (N 1 0 : ℝ)) = 0 ↔ 0 = N 0 0 - N 1 1 := by
    rw [div_eq_zero_iff]; constructor
    · rintro (h1 | h1)
      · exact_mod_cast h1.symm
      · linarith
    · intro h1; left; exact_mod_cast h1.symm
  have i6 : ((N 0 0 - N 1 1 : ℤ) : ℝ) / (2 * (N 1 0 : ℝ)) = 1 / 2 ↔ N 0 0 - N 1 1 = N 1 0 := by
    rw [div_eq_iff (by linarith)]; constructor
    · intro h1; exact_mod_cast (by linarith : ((N 0 0 - N 1 1 : ℤ) : ℝ) = (N 1 0 : ℝ))
    · intro h1
      have : ((N 0 0 - N 1 1 : ℤ) : ℝ) = (N 1 0 : ℝ) := by exact_mod_cast h1
      linarith
  unfold pzE chiF
  rw [hu]
  simp only [hre, i1, i2, i3, i4, i5, i6]
  split_ifs <;> first | rfl | (exfalso; omega)
theorem pzE_eq_zero_of_neg {N : Mat2} (hc : N 1 0 < 0) : pzE N = 0 := by
  unfold pzE
  rw [ite_eq_right]
  intro h'
  exact absurd h'.2.1 (by simpa using hc.le)
theorem pzHat_pzE_eq_chiF' {N : Mat2} (h : IsElliptic N) : pzHat pzE N = chiF (ellFixedPt N) := by
  unfold pzHat
  rcases lt_or_gt_of_ne h.c_ne_zero with hc | hc
  · rw [pzE_eq_zero_of_neg hc, zero_add]
    have hc' : 0 < (-N) 1 0 := by simpa using hc
    rw [pzE_eq_chiF_of_pos h.neg hc', ellFixedPt_neg h]
  · have hc' : (-N) 1 0 < 0 := by simpa using hc
    rw [pzE_eq_zero_of_neg hc', add_zero, pzE_eq_chiF_of_pos h hc]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.EllipticOrb
section
noncomputable section
namespace RamanujanPetersson
open UpperHalfPlane
open scoped MatrixGroups
theorem conj_eq_self_of_commute {M : Mat2} {γ : SL(2, ℤ)} (h : γ.1 * M = M * γ.1) :
    (γ⁻¹ : SL(2, ℤ)).1 * M * γ.1 = M := by
  rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, sl_inv_mul, Matrix.one_mul]
theorem centralizer_finite_aux {M : Mat2} (h : IsElliptic M) :
    {γ : SL(2, ℤ) | γ.1 * M = M * γ.1}.Finite := by
  refine (stab_finite (ellFixedPt M)).subset ?_
  intro γ hγ
  simp only [Set.mem_ofPred_eq] at hγ ⊢
  have h1 := ellFixedPt_conj' h γ
  rw [conj_eq_self_of_commute hγ] at h1
  have h2 : γ • ellFixedPt M = γ • γ⁻¹ • ellFixedPt M := congrArg _ h1
  rwa [smul_inv_smul] at h2
def centralizerSub (M : Mat2) : Subgroup SL(2, ℤ) where
  carrier := {γ | γ.1 * M = M * γ.1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul] at *
    rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    have h1 : (a⁻¹ : SL(2, ℤ)).1 * (a.1 * M) * (a⁻¹ : SL(2, ℤ)).1 =
        (a⁻¹ : SL(2, ℤ)).1 * (M * a.1) * (a⁻¹ : SL(2, ℤ)).1 := by rw [ha]
    simp only [← Matrix.mul_assoc, sl_inv_mul, Matrix.one_mul] at h1
    simp only [Matrix.mul_assoc, sl_mul_inv, Matrix.mul_one] at h1
    simpa [Matrix.mul_assoc] using h1.symm
theorem two_dvd_card_centralizer (M : Mat2) :
    2 ∣ Nat.card {γ : SL(2, ℤ) // γ.1 * M = M * γ.1} := by
  have hle : Subgroup.zpowers (-1 : SL(2, ℤ)) ≤ centralizerSub M := by
    rw [Subgroup.zpowers_le]
    change (-1 : SL(2, ℤ)).1 * M = M * (-1 : SL(2, ℤ)).1
    simp
  have h2 : Nat.card (Subgroup.zpowers (-1 : SL(2, ℤ))) = 2 := by
    rw [Nat.card_zpowers]
    apply orderOf_eq_prime
    · simp
    · intro h
      have := congrArg (fun g : SL(2, ℤ) => g.1 0 0) h
      simp at this
  have := Subgroup.card_dvd_of_le hle
  rw [h2] at this
  exact this
theorem card_centralizer_eq (M : Mat2) :
    Nat.card {γ : SL(2, ℤ) // γ.1 * M = M * γ.1} = 2 * centralizerCard M := by
  unfold centralizerCard
  exact (Nat.mul_div_cancel' (two_dvd_card_centralizer M)).symm
theorem centralizerCard_pos_aux {M : Mat2} (h : IsElliptic M) : 0 < centralizerCard M := by
  have hfin : Finite {γ : SL(2, ℤ) // γ.1 * M = M * γ.1} := (centralizer_finite_aux h).to_subtype
  have hnt : Nontrivial {γ : SL(2, ℤ) // γ.1 * M = M * γ.1} := by
    refine ⟨⟨⟨1, by simp⟩, ⟨-1, by simp⟩, ?_⟩⟩
    intro h'
    have := congrArg (fun g : {γ : SL(2, ℤ) // γ.1 * M = M * γ.1} => g.1.1 0 0) h'
    simp at this
  have h1 := Finite.one_lt_card (α := {γ : SL(2, ℤ) // γ.1 * M = M * γ.1})
  have h2 := card_centralizer_eq M
  omega
def conjOf (M : Mat2) (γ : SL(2, ℤ)) : Mat2 := (γ⁻¹ : SL(2, ℤ)).1 * M * γ.1
theorem commute_of_conj_eq {M : Mat2} {κ : SL(2, ℤ)} (h : (κ⁻¹ : SL(2, ℤ)).1 * M * κ.1 = M) :
    κ.1 * M = M * κ.1 := by
  calc κ.1 * M = κ.1 * ((κ⁻¹ : SL(2, ℤ)).1 * M * κ.1) := by rw [h]
    _ = (κ.1 * (κ⁻¹ : SL(2, ℤ)).1) * M * κ.1 := by simp only [Matrix.mul_assoc]
    _ = M * κ.1 := by rw [sl_mul_inv, Matrix.one_mul]
theorem conj_div (M : Mat2) (γ δ : SL(2, ℤ)) :
    ((γ * δ⁻¹)⁻¹ : SL(2, ℤ)).1 * M * (γ * δ⁻¹).1 =
      δ.1 * ((γ⁻¹ : SL(2, ℤ)).1 * M * γ.1) * (δ⁻¹ : SL(2, ℤ)).1 := by
  simp only [mul_inv_rev, inv_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
theorem conjOf_eq_iff (M : Mat2) (γ δ : SL(2, ℤ)) :
    conjOf M γ = conjOf M δ ↔ (γ * δ⁻¹).1 * M = M * (γ * δ⁻¹).1 := by
  unfold conjOf
  constructor
  · intro h
    apply commute_of_conj_eq
    rw [conj_div, h, sl_conj_inv]
  · intro h
    have h1 := conj_eq_self_of_commute h
    rw [conj_div] at h1
    calc (γ⁻¹ : SL(2, ℤ)).1 * M * γ.1
        = (δ⁻¹ : SL(2, ℤ)).1 * (δ.1 * ((γ⁻¹ : SL(2, ℤ)).1 * M * γ.1) *
            (δ⁻¹ : SL(2, ℤ)).1) * δ.1 := by
          calc _ = ((δ⁻¹ : SL(2, ℤ)).1 * δ.1) * ((γ⁻¹ : SL(2, ℤ)).1 * M * γ.1) *
                ((δ⁻¹ : SL(2, ℤ)).1 * δ.1) := by rw [sl_inv_mul]; simp
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]
def fiberEquiv (M : Mat2) (γ₀ : SL(2, ℤ)) :
    {γ : SL(2, ℤ) // conjOf M γ = conjOf M γ₀} ≃ {κ : SL(2, ℤ) // κ.1 * M = M * κ.1} where
  toFun γ := ⟨γ.1 * γ₀⁻¹, (conjOf_eq_iff M γ.1 γ₀).1 γ.2⟩
  invFun κ := ⟨κ.1 * γ₀, by
    rw [conjOf_eq_iff]; simpa using κ.2⟩
  left_inv γ := by ext1; simp
  right_inv κ := by ext1; simp
theorem card_fiber (M : Mat2) (γ₀ : SL(2, ℤ)) :
    Nat.card {γ : SL(2, ℤ) // conjOf M γ = conjOf M γ₀} = 2 * centralizerCard M := by
  rw [Nat.card_congr (fiberEquiv M γ₀), card_centralizer_eq]
theorem conj_c_mul_pos {M : Mat2} (h : IsElliptic M) (γ : SL(2, ℤ)) :
    0 < M 1 0 * (conjOf M γ) 1 0 := by
  obtain ⟨_, _, e10, _⟩ := conj_entries M γ
  have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  have hΔ : 0 < 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) - (M 0 0 + M 1 1) ^ 2 := by
    have := h; unfold IsElliptic at this
    rw [Matrix.det_fin_two, Matrix.trace_fin_two] at this; linarith
  have hc := h.c_ne_zero
  change 0 < M 1 0 * ((γ⁻¹ : SL(2, ℤ)).1 * M * γ.1) 1 0
  rw [e10]
  set p := γ.1 0 0
  set r := γ.1 1 0
  have key : 4 * (M 1 0 * (-r * (M 0 0 * p + M 0 1 * r) + p * (M 1 0 * p + M 1 1 * r))) =
      (2 * M 1 0 * p + (M 1 1 - M 0 0) * r) ^ 2 +
        (4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) - (M 0 0 + M 1 1) ^ 2) * r ^ 2 := by ring
  rcases eq_or_ne r 0 with hr | hr
  · have hp : p ≠ 0 := by
      intro hp; rw [hp, hr] at hdet; simp at hdet
    have : 0 < (2 * M 1 0 * p) ^ 2 := by positivity
    simp only [hr, neg_zero, zero_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at key ⊢
    nlinarith
  · have : 0 < (4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) - (M 0 0 + M 1 1) ^ 2) * r ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * M 1 0 * p + (M 1 1 - M 0 0) * r)]
theorem det_conjOf (M : Mat2) (γ : SL(2, ℤ)) : (conjOf M γ).det = M.det := det_conj γ M
theorem isElliptic_conjOf {M : Mat2} (h : IsElliptic M) (γ : SL(2, ℤ)) :
    IsElliptic (conjOf M γ) := h.conj γ
theorem pzHat_neg_aux (f : Mat2 → ℚ) (N : Mat2) : pzHat f (-N) = pzHat f N := by
  unfold pzHat; rw [neg_neg, add_comm]
theorem classSumHat_eq_sum_sl2_aux (M₀ : Mat2) (hell : IsElliptic M₀) (f : Mat2 → ℚ)
    (hfin : {N : Mat2 | N.det = M₀.det ∧ IsElliptic N ∧ pzHat f N ≠ 0}.Finite) :
    classSumHat f M₀ = (1 / (centralizerCard M₀ : ℚ)) *
      ∑ᶠ γ : SL(2, ℤ), pzHat f ((γ⁻¹ : SL(2, ℤ)).1 * M₀ * γ.1) := by
  classical
  set g := pzHat f with hg
  set O : Set Mat2 := Set.range (conjOf M₀) with hO
  have hcc : (0 : ℚ) < (centralizerCard M₀ : ℚ) := by exact_mod_cast centralizerCard_pos_aux hell
  have hK : {N : Mat2 | PMConj M₀ N} = O ∪ Neg.neg '' O := by
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, hO, Set.mem_range, PMConj]
    constructor
    · rintro ⟨γ, h | h⟩
      · exact Or.inl ⟨γ, h.symm⟩
      · exact Or.inr ⟨conjOf M₀ γ, ⟨γ, rfl⟩, by rw [h]; rfl⟩
    · rintro (⟨γ, h⟩ | ⟨X, ⟨γ, rfl⟩, h⟩)
      · exact ⟨γ, Or.inl h.symm⟩
      · exact ⟨γ, Or.inr h.symm⟩
  have hsupp : ∀ N ∈ O, g N ≠ 0 → N ∈ {N : Mat2 | N.det = M₀.det ∧ IsElliptic N ∧ g N ≠ 0} := by
    rintro N ⟨γ, rfl⟩ hN
    exact ⟨det_conjOf M₀ γ, isElliptic_conjOf hell γ, hN⟩
  have hOfin : (O ∩ Function.support g).Finite :=
    hfin.subset fun N hN => hsupp N hN.1 hN.2
  have hOfin' : (Neg.neg '' O ∩ Function.support g).Finite := by
    refine (hfin.image Neg.neg).subset ?_
    rintro N ⟨⟨X, hX, rfl⟩, hN⟩
    refine ⟨X, hsupp X hX ?_, rfl⟩
    simpa [hg, pzHat_neg_aux] using hN
  have hdisj : Disjoint O (Neg.neg '' O) := by
    rw [Set.disjoint_left]
    rintro N ⟨γ, rfl⟩ ⟨X, ⟨δ, rfl⟩, h⟩
    have h1 := conj_c_mul_pos hell γ
    have h2 := conj_c_mul_pos hell δ
    have h3 : (conjOf M₀ γ) 1 0 = -(conjOf M₀ δ) 1 0 := by
      have := congrArg (fun X : Mat2 => X 1 0) h.symm
      simpa using this
    rw [h3] at h1
    nlinarith
  have hinj : Set.InjOn (Neg.neg : Mat2 → Mat2) O := neg_injective.injOn
  have hclass : classSumHat f M₀ = 2 * ∑ᶠ N ∈ O, g N := by
    unfold classSumHat
    rw [← hg, hK, finsum_mem_union' hdisj hOfin hOfin',
      finsum_mem_image hinj]
    simp only [hg, pzHat_neg_aux]
    ring
  have hfin' : Finite {κ : SL(2, ℤ) // κ.1 * M₀ = M₀ * κ.1} :=
    (centralizer_finite_aux hell).to_subtype
  have hsum : ∑ᶠ γ : SL(2, ℤ), g (conjOf M₀ γ) = (2 * centralizerCard M₀ : ℕ) * ∑ᶠ N ∈ O, g N := by
    refine finsum_fiber_aux (conjOf M₀) g (2 * centralizerCard M₀) (fun a => card_fiber M₀ a)
      (fun a => ?_) (hOfin.subset fun N hN => ⟨hN.1, hN.2⟩)
    exact Finite.of_equiv _ (fiberEquiv M₀ a).symm
  change classSumHat f M₀ = (1 / (centralizerCard M₀ : ℚ)) * ∑ᶠ γ : SL(2, ℤ), g (conjOf M₀ γ)
  rw [hclass, hsum]
  push_cast
  field_simp
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.Elliptic
section
noncomputable section
namespace RamanujanPetersson
open UpperHalfPlane
open scoped MatrixGroups
theorem centralizer_finite {M : Mat2} (h : IsElliptic M) :
    {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ | γ.1 * M = M * γ.1}.Finite :=
  centralizer_finite_aux h
theorem centralizerCard_pos {M : Mat2} (h : IsElliptic M) : 0 < centralizerCard M :=
  centralizerCard_pos_aux h
theorem finite_box (K : ℤ) : {N : Mat2 | ∀ i j, |N i j| ≤ K}.Finite := by
  refine (Set.Finite.pi fun i : Fin 2 =>
    Set.Finite.pi fun j : Fin 2 => Set.finite_Icc (-K) K).subset ?_
  intro N hN i _ j _
  exact abs_le.mp (hN i j)
theorem classSumHat_eq_sum_sl2 (n : ℕ) (M₀ : Mat2) (hM₀ : M₀.det = n) (hell : IsElliptic M₀)
    (f : Mat2 → ℚ) (hf : ∀ M : Mat2, M.det = n → f M ≠ 0 → ∀ i j, |M i j| ≤ n) :
    classSumHat f M₀ = (1 / (centralizerCard M₀ : ℚ)) *
      ∑ᶠ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        pzHat f ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M₀ * γ.1) := by
  refine classSumHat_eq_sum_sl2_aux M₀ hell f ?_
  refine (finite_box n).subset ?_
  rintro N ⟨hdet, _, hne⟩
  rw [hM₀] at hdet
  unfold pzHat at hne
  by_cases h1 : f N = 0
  · have h2 : f (-N) ≠ 0 := by intro h2; apply hne; rw [h1, h2]; simp
    have := hf (-N) (by rw [Matrix.det_neg]; simpa using hdet) h2
    intro i j
    simpa using this i j
  · exact hf N hdet h1
theorem pzHat_pzE_eq_chiF {N : Mat2} (h : IsElliptic N) : pzHat pzE N = chiF (ellFixedPt N) :=
  pzHat_pzE_eq_chiF' h
theorem ellFixedPt_conj {N : Mat2} (h : IsElliptic N) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ellFixedPt ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * N * γ.1) = γ⁻¹ • ellFixedPt N :=
  ellFixedPt_conj' h γ
theorem pzE_bound_two {X : Mat2} (hX : IsElliptic X) (hne : pzE X ≠ 0) :
    ∀ i j, |X i j| ≤ 2 * X.det := by
  have hdet := hX.det_pos
  have hX' := hX
  unfold IsElliptic at hX'
  rw [Matrix.det_fin_two, Matrix.trace_fin_two] at hX'
  rw [Matrix.det_fin_two] at hdet ⊢
  have hc : X 0 1 < 0 ∧ 0 < X 1 0 ∧ 0 ≤ X 0 0 - X 1 1 ∧ X 0 0 - X 1 1 ≤ -X 0 1 ∧
      X 0 0 - X 1 1 ≤ X 1 0 := by
    by_contra hcon
    apply hne
    unfold pzE
    simp only
    rw [ite_eq_right hcon]
  obtain ⟨hb, hc0, hA0, hAb, hAc⟩ := hc
  have hA2 : (X 0 0 - X 1 1) ^ 2 ≤ (-X 0 1) * X 1 0 := by
    nlinarith [mul_le_mul hAb hAc hA0 (by linarith : (0 : ℤ) ≤ -X 0 1)]
  have h3 : 3 * ((-X 0 1) * X 1 0) ≤ 4 * (X 0 0 * X 1 1 - X 0 1 * X 1 0) := by
    nlinarith [sq_nonneg (X 0 0 + X 1 1)]
  set n := X 0 0 * X 1 1 - X 0 1 * X 1 0 with hn
  have hPc : -X 0 1 ≤ (-X 0 1) * X 1 0 := by nlinarith
  have hcP : X 1 0 ≤ (-X 0 1) * X 1 0 := by nlinarith
  have hb2 : -X 0 1 ≤ 2 * n := by nlinarith
  have hc2 : X 1 0 ≤ 2 * n := by nlinarith
  have ht1 : X 0 0 + X 1 1 ≤ 2 * n := by
    by_contra h'
    push Not at h'
    nlinarith
  have ht2 : -(2 * n) ≤ X 0 0 + X 1 1 := by
    by_contra h'
    push Not at h'
    nlinarith
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, abs_le] <;>
    constructor <;> linarith
theorem classSumHat_E_elliptic (M₀ : Mat2) (hell : IsElliptic M₀) :
    classSumHat pzE M₀ = 2 / (centralizerCard M₀ : ℚ) := by
  have hfin : {N : Mat2 | N.det = M₀.det ∧ IsElliptic N ∧ pzHat pzE N ≠ 0}.Finite := by
    refine (finite_box (2 * M₀.det)).subset ?_
    rintro N ⟨hdet, hN, hne⟩
    rw [← hdet]
    unfold pzHat at hne
    by_cases h1 : pzE N = 0
    · have h2 : pzE (-N) ≠ 0 := by intro h2; apply hne; rw [h1, h2]; simp
      have := pzE_bound_two hN.neg h2
      intro i j
      simpa [Matrix.det_neg] using this i j
    · exact pzE_bound_two hN h1
  rw [classSumHat_eq_sum_sl2_aux M₀ hell pzE hfin]
  have e : ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      pzHat pzE ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M₀ * γ.1) =
        chiF (γ⁻¹ • ellFixedPt M₀) := fun γ => by
    rw [pzHat_pzE_eq_chiF' (hell.conj γ), ellFixedPt_conj' hell γ]
  simp_rw [e]
  have := finsum_comp_equiv (Equiv.inv (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (f := fun γ => chiF (γ • ellFixedPt M₀))
  simp only [Equiv.inv_apply] at this
  rw [this, chiF_sum]
  ring
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.HypAux
section
section
namespace RamanujanPetersson
open Finset
def hypRep (l m b : ℤ) : Mat2 := !![l, b; 0, m]
lemma PMConj_of_mul_eq {M N : Mat2} (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h : M * γ.1 = γ.1 * N) : PMConj N M := by
  refine ⟨γ⁻¹, Or.inl ?_⟩
  simp only [inv_inv]
  rw [← h, Matrix.mul_assoc, sl_mul_inv, Matrix.mul_one]
lemma mul_eq_of_conj {M N : Mat2} (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h : N = (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1) :
    γ.1 * N = M * γ.1 := by
  rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sl_mul_inv, Matrix.one_mul]
lemma trace_conj' (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (M : Mat2) :
    ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, sl_mul_inv, Matrix.one_mul]
lemma exists_sl_col (p r : ℤ) (h : IsCoprime p r) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, γ.1 0 0 = p ∧ γ.1 1 0 = r := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨⟨!![p, -b; r, a], ?_⟩, by simp, by simp⟩
  rw [Matrix.det_fin_two_of]; linarith
lemma exists_prim_vec {A : Mat2} (hA : A ≠ 0) (hdet : A.det = 0) :
    ∃ p r : ℤ, IsCoprime p r ∧ A 0 0 * p + A 0 1 * r = 0 ∧ A 1 0 * p + A 1 1 * r = 0 := by
  rw [Matrix.det_fin_two] at hdet
  have key : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → A 0 0 * x + A 0 1 * y = 0 → A 1 0 * x + A 1 1 * y = 0 →
      ∃ p r : ℤ, IsCoprime p r ∧ A 0 0 * p + A 0 1 * r = 0 ∧ A 1 0 * p + A 1 1 * r = 0 := by
    intro x y hxy h1 h2
    have hg : 0 < Int.gcd x y := by
      rw [Int.gcd_pos_iff]; exact hxy
    obtain ⟨g, p, r, hg0, hpr, hx, hy⟩ := Int.exists_gcd_one' hg
    refine ⟨p, r, Int.isCoprime_iff_gcd_eq_one.2 hpr, ?_, ?_⟩
    · subst hx hy
      have : (A 0 0 * p + A 0 1 * r) * g = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by exact_mod_cast hg0.ne')
    · subst hx hy
      have : (A 1 0 * p + A 1 1 * r) * g = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by exact_mod_cast hg0.ne')
  by_cases h1 : A 0 1 ≠ 0 ∨ A 0 0 ≠ 0
  · exact key (A 0 1) (-A 0 0) (by rcases h1 with h | h <;> simp [h]) (by ring)
      (by linarith)
  · push Not at h1
    by_cases h2 : A 1 1 ≠ 0 ∨ A 1 0 ≠ 0
    · exact key (A 1 1) (-A 1 0) (by rcases h2 with h | h <;> simp [h])
        (by rw [h1.1, h1.2] at hdet ⊢; nlinarith [hdet]) (by ring)
    · push Not at h2
      exact absurd (by ext i j; fin_cases i <;> fin_cases j <;> simp [h1.1, h1.2, h2.1, h2.2]) hA
lemma exists_conj_upper (l m : ℤ) (hlm : m < l) (M : Mat2) (hdet : M.det = l * m)
    (htr : M.trace = l + m) :
    ∃ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (b : ℤ), M * γ.1 = γ.1 * hypRep l m b := by
  have htr0 := htr
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  set A : Mat2 := !![M 0 0 - l, M 0 1; M 1 0, M 1 1 - l] with hA
  have hAdet : A.det = 0 := by
    rw [hA, Matrix.det_fin_two_of]; linear_combination hdet - l * htr
  have hA0 : A ≠ 0 := by
    intro h
    have h1 : A 0 0 = 0 := by rw [h]; rfl
    have h2 : A 1 1 = 0 := by rw [h]; rfl
    simp [hA] at h1 h2
    omega
  obtain ⟨p, r, hpr, e1, e2⟩ := exists_prim_vec hA0 hAdet
  simp only [hA, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at e1 e2
  obtain ⟨γ, hp, hr⟩ := exists_sl_col p r hpr
  have hdetγ : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  set N : Mat2 := (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1 with hN
  have hNγ : γ.1 * N = M * γ.1 := mul_eq_of_conj γ hN
  have hN10 : N 1 0 = 0 := by
    rw [hN, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      hp, hr]
    linear_combination (-r) * e1 + p * e2
  have hN00 : N 0 0 = l := by
    rw [hN, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      hp, hr]
    rw [hp, hr] at hdetγ
    linear_combination (γ.1 1 1) * e1 - (γ.1 0 1) * e2 + l * hdetγ
  have hNtr : N.trace = l + m := by rw [hN, trace_conj']; exact htr0
  rw [Matrix.trace_fin_two] at hNtr
  refine ⟨γ, N 0 1, ?_⟩
  have : N = hypRep l m (N 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hypRep, hN10, hN00]
    omega
  rw [← this, hNγ]
def unipT (k : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, k; 0, 1], by simp [Matrix.det_fin_two_of]⟩
lemma exists_conj_rep (l m : ℤ) (hlm : m < l) (M : Mat2) (hdet : M.det = l * m)
    (htr : M.trace = l + m) :
    ∃ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (b : ℤ), 0 ≤ b ∧ b < l - m ∧
      M * γ.1 = γ.1 * hypRep l m b := by
  obtain ⟨γ, b, h⟩ := exists_conj_upper l m hlm M hdet htr
  have hu : 0 < l - m := by omega
  refine ⟨γ * unipT (-(b / (l - m))), b % (l - m), Int.emod_nonneg _ hu.ne',
    Int.emod_lt_of_pos _ hu, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hypRep, unipT, Matrix.mul_apply, Fin.sum_univ_two,
    Int.emod_def]
  ring
lemma hypRep_inj (l m b b' : ℤ) (hlm : m < l) (hb : 0 ≤ b) (hb2 : b < l - m) (hb' : 0 ≤ b')
    (hb2' : b' < l - m) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h : hypRep l m b * γ.1 = γ.1 * hypRep l m b') : b = b' := by
  have e00 := congrFun (congrFun h 0) 0
  have e10 := congrFun (congrFun h 1) 0
  have e01 := congrFun (congrFun h 0) 1
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  simp only [hypRep, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two, Matrix.cons_val_one, mul_zero, add_zero, zero_mul, zero_add] at e00 e10 e01
  have hr : γ.1 1 0 = 0 := by
    have : (l - m) * γ.1 1 0 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by omega)
  rw [hr] at hdet
  have hps : γ.1 0 0 * γ.1 1 1 = 1 := by linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hps with hp | hp
  · rw [hp] at hps e01
    have hs : γ.1 1 1 = 1 := by linarith
    rw [hs] at e01
    rcases lt_trichotomy (γ.1 0 1) 0 with h1 | h1 | h1
    · nlinarith
    · rw [h1] at e01; linarith
    · nlinarith
  · rw [hp] at hps e01
    have hs : γ.1 1 1 = -1 := by linarith
    rw [hs] at e01
    rcases lt_trichotomy (γ.1 0 1) 0 with h1 | h1 | h1
    · nlinarith
    · rw [h1] at e01; linarith
    · nlinarith
lemma PMConj.neg_right {M N : Mat2} (h : PMConj M N) : PMConj M (-N) := by
  obtain ⟨γ, h | h⟩ := h
  · exact ⟨γ, Or.inr (by rw [h])⟩
  · exact ⟨γ, Or.inl (by rw [h, neg_neg])⟩
lemma pzWeight_hypRep (l m b : ℤ) (hlm : m < l) : pzWeight (hypRep l m b) = 1 := by
  have h1 : ¬ (hypRep l m b 0 1 = 0 ∧ hypRep l m b 1 0 = 0 ∧
      hypRep l m b 0 0 = hypRep l m b 1 1) := by
    simp [hypRep]; omega
  have hD : (hypRep l m b).trace ^ 2 - 4 * (hypRep l m b).det = (l - m) ^ 2 := by
    simp [hypRep, Matrix.trace_fin_two, Matrix.det_fin_two]; ring
  have h2 : ¬ ((hypRep l m b).trace ^ 2 - 4 * (hypRep l m b).det < 0) := by
    rw [hD]; exact not_lt.2 (by positivity)
  have h3 : 0 < (hypRep l m b).trace ^ 2 - 4 * (hypRep l m b).det ∧
      IsSquare ((hypRep l m b).trace ^ 2 - 4 * (hypRep l m b).det) := by
    rw [hD]; exact ⟨by nlinarith, ⟨l - m, by ring⟩⟩
  simp only [pzWeight]
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.FormRed
section
section
namespace RamanujanPetersson
open Finset
abbrev QF := ℤ × ℤ × ℤ
def fval (f : QF) (x y : ℤ) : ℤ := f.1 * x ^ 2 + f.2.1 * x * y + f.2.2 * y ^ 2
def fAct (f : QF) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : QF :=
  (fval f (γ.1 0 0) (γ.1 1 0),
   2 * f.1 * γ.1 0 0 * γ.1 0 1 + f.2.1 * (γ.1 0 0 * γ.1 1 1 + γ.1 0 1 * γ.1 1 0) +
     2 * f.2.2 * γ.1 1 0 * γ.1 1 1,
   fval f (γ.1 0 1) (γ.1 1 1))
lemma fval_fAct (f : QF) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x y : ℤ) :
    fval (fAct f γ) x y =
      fval f (γ.1 0 0 * x + γ.1 0 1 * y) (γ.1 1 0 * x + γ.1 1 1 * y) := by
  simp only [fval, fAct]; ring
lemma fAct_mul (f : QF) (γ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    fAct f (γ * δ) = fAct (fAct f γ) δ := by
  simp only [fAct, fval, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩
lemma fAct_one (f : QF) : fAct f 1 = f := by
  simp [fAct, fval]
lemma disc_fAct (f : QF) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (fAct f γ).2.1 ^ 2 - 4 * (fAct f γ).1 * (fAct f γ).2.2 = f.2.1 ^ 2 - 4 * f.1 * f.2.2 := by
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  simp only [fAct, fval]
  have : (γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0) ^ 2 = 1 := by rw [hdet]; norm_num
  linear_combination (f.2.1 ^ 2 - 4 * f.1 * f.2.2) * this
def slS : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩
lemma fAct_unipT (f : QF) (k : ℤ) :
    fAct f (unipT k) = (f.1, f.2.1 + 2 * f.1 * k, f.1 * k ^ 2 + f.2.1 * k + f.2.2) := by
  simp [fAct, fval, unipT]; ring
lemma fAct_slS (f : QF) : fAct f slS = (f.2.2, -f.2.1, f.1) := by
  simp [fAct, fval, slS]
lemma isReducedForm_iff (a b c : ℤ) :
    IsReducedForm a b c ↔ 0 < a ∧ -a ≤ b ∧ b ≤ a ∧ a ≤ c ∧ ((b = a ∨ b = -a ∨ a = c) → 0 ≤ b) := by
  unfold IsReducedForm
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    rw [abs_le] at h1
    refine ⟨h0, h1.1, h1.2, h2, fun h => h3 ?_⟩
    rcases h with h | h | h
    · left; rw [h, abs_of_nonneg h0.le]
    · left; rw [h, abs_neg, abs_of_nonneg h0.le]
    · right; exact h
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨h0, abs_le.2 ⟨h1, h2⟩, h3, fun h => h4 ?_⟩
    rcases h with h | h
    · rcases (abs_eq h0.le).1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
lemma exists_shift (A B : ℤ) (hA : 0 < A) : ∃ k : ℤ, -A < B + 2 * A * k ∧ B + 2 * A * k ≤ A := by
  refine ⟨-((B + A - 1) / (2 * A)), ?_, ?_⟩
  · have h1 := Int.emod_add_mul_ediv (B + A - 1) (2 * A)
    have h2 := Int.emod_nonneg (B + A - 1) (by omega : 2 * A ≠ 0)
    have h3 := Int.emod_lt_of_pos (B + A - 1) (by omega : 0 < 2 * A)
    nlinarith
  · have h1 := Int.emod_add_mul_ediv (B + A - 1) (2 * A)
    have h2 := Int.emod_nonneg (B + A - 1) (by omega : 2 * A ≠ 0)
    have h3 := Int.emod_lt_of_pos (B + A - 1) (by omega : 0 < 2 * A)
    nlinarith
theorem exists_reduced : ∀ (m : ℕ) (f : QF), f.1.toNat = m → 0 < f.1 →
    f.2.1 ^ 2 - 4 * f.1 * f.2.2 < 0 →
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      IsReducedForm (fAct f γ).1 (fAct f γ).2.1 (fAct f γ).2.2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro f hm hA hD
    obtain ⟨k, hk1, hk2⟩ := exists_shift f.1 f.2.1 hA
    obtain ⟨A, B, C⟩ := f
    simp only at hA hD hk1 hk2 hm
    set f1 := fAct (A, B, C) (unipT k) with hf1
    have hf1' : f1 = (A, B + 2 * A * k, A * k ^ 2 + B * k + C) := by
      rw [hf1, fAct_unipT]
    have hD1 : (B + 2 * A * k) ^ 2 - 4 * A * (A * k ^ 2 + B * k + C) < 0 := by nlinarith
    by_cases hC : A * k ^ 2 + B * k + C < A
    · have hC0 : 0 < A * k ^ 2 + B * k + C := by nlinarith [sq_nonneg (B + 2 * A * k)]
      have hf2 : fAct f1 slS = (A * k ^ 2 + B * k + C, -(B + 2 * A * k), A) := by
        rw [fAct_slS, hf1']
      obtain ⟨γ, hγ⟩ := ih (A * k ^ 2 + B * k + C).toNat (by omega) (fAct f1 slS)
        (by rw [hf2]) (by rw [hf2]; exact hC0) (by rw [hf2]; simp only; nlinarith)
      refine ⟨unipT k * slS * γ, ?_⟩
      rw [fAct_mul, fAct_mul, ← hf1]
      exact hγ
    · push Not at hC
      by_cases hB : 0 ≤ B + 2 * A * k ∨ A ≠ A * k ^ 2 + B * k + C
      · refine ⟨unipT k, ?_⟩
        rw [← hf1, hf1']
        simp only
        rw [isReducedForm_iff]
        refine ⟨hA, hk1.le, hk2, hC, ?_⟩
        intro h
        omega
      · push Not at hB
        refine ⟨unipT k * slS, ?_⟩
        rw [fAct_mul, ← hf1, fAct_slS, hf1']
        simp only
        rw [isReducedForm_iff]
        omega
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.FormUniq
section
section
namespace RamanujanPetersson
open Finset
lemma red_lower (A B C x y : ℤ) (h : IsReducedForm A B C) :
    A * (x ^ 2 - |x * y| + y ^ 2) ≤ A * x ^ 2 + B * x * y + C * y ^ 2 := by
  rw [isReducedForm_iff] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  rcases le_total 0 (x * y) with hxy | hxy
  · rw [abs_of_nonneg hxy]
    nlinarith [sq_nonneg y]
  · rw [abs_of_nonpos hxy]
    nlinarith [sq_nonneg y]
lemma sq_sub_abs_ge_one (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) : 1 ≤ x ^ 2 - |x * y| + y ^ 2 := by
  rcases le_total 0 (x * y) with hxy | hxy
  · rw [abs_of_nonneg hxy]
    rcases h with h | h
    · by_cases hy : y = 0
      · subst hy; have : 1 ≤ x ^ 2 := by nlinarith [sq_pos_of_ne_zero h]
        simpa using this
      · have : 1 ≤ x * y := by
          rcases lt_or_gt_of_ne (mul_ne_zero h hy) with h' | h'
          · omega
          · omega
        nlinarith [sq_nonneg (x - y)]
    · by_cases hx : x = 0
      · subst hx; have : 1 ≤ y ^ 2 := by nlinarith [sq_pos_of_ne_zero h]
        simpa using this
      · have : 1 ≤ x * y := by
          rcases lt_or_gt_of_ne (mul_ne_zero hx h) with h' | h'
          · omega
          · omega
        nlinarith [sq_nonneg (x - y)]
  · rw [abs_of_nonpos hxy]
    rcases h with h | h
    · by_cases hy : y = 0
      · subst hy; have : 1 ≤ x ^ 2 := by nlinarith [sq_pos_of_ne_zero h]
        simpa using this
      · have : x * y ≤ -1 := by
          rcases lt_or_gt_of_ne (mul_ne_zero h hy) with h' | h'
          · omega
          · omega
        nlinarith [sq_nonneg (x + y)]
    · by_cases hx : x = 0
      · subst hx; have : 1 ≤ y ^ 2 := by nlinarith [sq_pos_of_ne_zero h]
        simpa using this
      · have : x * y ≤ -1 := by
          rcases lt_or_gt_of_ne (mul_ne_zero hx h) with h' | h'
          · omega
          · omega
        nlinarith [sq_nonneg (x + y)]
lemma shift_eq_zero (A q : ℤ) (hA : 0 < A) (h1 : -(2 * A) < 2 * A * q) (h2 : 2 * A * q < 2 * A) :
    q = 0 := by
  rcases lt_trichotomy q 0 with h | h | h
  · nlinarith
  · exact h
  · nlinarith
lemma key_first (A B C p q r s : ℤ) (hdet : p * s - q * r = 1) (hf : IsReducedForm A B C)
    (hf' : IsReducedForm (A * p ^ 2 + B * p * r + C * r ^ 2)
      (2 * A * p * q + B * (p * s + q * r) + 2 * C * r * s) (A * q ^ 2 + B * q * s + C * s ^ 2)) :
    A * p ^ 2 + B * p * r + C * r ^ 2 = A ∧ -1 ≤ p ∧ p ≤ 1 ∧ -1 ≤ r ∧ r ≤ 1 := by
  have hA : 0 < A := ((isReducedForm_iff _ _ _).1 hf).1
  have hA' : 0 < A * p ^ 2 + B * p * r + C * r ^ 2 := ((isReducedForm_iff _ _ _).1 hf').1
  have hne : p ≠ 0 ∨ r ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hdet; simp at hdet
  have h1 := red_lower A B C p r hf
  have h2 := sq_sub_abs_ge_one p r hne
  have hge : A ≤ A * p ^ 2 + B * p * r + C * r ^ 2 := by nlinarith
  have hid : (A * p ^ 2 + B * p * r + C * r ^ 2) * s ^ 2 +
      (2 * A * p * q + B * (p * s + q * r) + 2 * C * r * s) * s * (-r) +
      (A * q ^ 2 + B * q * s + C * s ^ 2) * r ^ 2 = A * (p * s - q * r) ^ 2 := by ring
  rw [hdet] at hid
  have h3 := red_lower _ _ _ s (-r) hf'
  have hne' : s ≠ 0 ∨ -r ≠ 0 := by
    by_contra h
    push Not at h
    have hs : s = 0 := h.1
    have hr : r = 0 := by simpa using h.2
    rw [hs, hr] at hdet; simp at hdet
  have h4 := sq_sub_abs_ge_one s (-r) hne'
  have hle : A * p ^ 2 + B * p * r + C * r ^ 2 ≤ A := by nlinarith
  have heq : A * p ^ 2 + B * p * r + C * r ^ 2 = A := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  have h5 : p ^ 2 - |p * r| + r ^ 2 ≤ 1 := by nlinarith
  have h6 : 2 * |p * r| ≤ p ^ 2 + r ^ 2 := by
    rcases abs_cases (p * r) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      nlinarith [sq_nonneg (p - r), sq_nonneg (p + r)]
  have h7 : p ^ 2 + r ^ 2 ≤ 2 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
lemma key_int (A B C p q r s : ℤ) (hdet : p * s - q * r = 1) (hf : IsReducedForm A B C)
    (hf' : IsReducedForm (A * p ^ 2 + B * p * r + C * r ^ 2)
      (2 * A * p * q + B * (p * s + q * r) + 2 * C * r * s) (A * q ^ 2 + B * q * s + C * s ^ 2)) :
    (A * p ^ 2 + B * p * r + C * r ^ 2 = A ∧
      2 * A * p * q + B * (p * s + q * r) + 2 * C * r * s = B ∧
      A * q ^ 2 + B * q * s + C * s ^ 2 = C) ∧
    ((p = 1 ∧ q = 0 ∧ r = 0 ∧ s = 1) ∨ (p = -1 ∧ q = 0 ∧ r = 0 ∧ s = -1) ∨
      (A = C ∧ B = 0 ∧ ((p = 0 ∧ q = -1 ∧ r = 1 ∧ s = 0) ∨ (p = 0 ∧ q = 1 ∧ r = -1 ∧ s = 0))) ∨
      (A = B ∧ B = C ∧ ((p = 0 ∧ q = -1 ∧ r = 1 ∧ s = 1) ∨ (p = -1 ∧ q = -1 ∧ r = 1 ∧ s = 0) ∨
        (p = 0 ∧ q = 1 ∧ r = -1 ∧ s = -1) ∨ (p = 1 ∧ q = 1 ∧ r = -1 ∧ s = 0)))) := by
  obtain ⟨heq, hp1, hp2, hr1, hr2⟩ := key_first A B C p q r s hdet hf hf'
  have hf0 := (isReducedForm_iff _ _ _).1 hf
  have hf0' := (isReducedForm_iff _ _ _).1 hf'
  obtain ⟨hA, hBl, hBu, hAC, hbd⟩ := hf0
  obtain ⟨hA', hBl', hBu', hAC', hbd'⟩ := hf0'
  have hB1 : -A < B := by
    by_contra h
    have h1 : B = -A := by omega
    have := hbd (Or.inr (Or.inl h1))
    omega
  have hB1' : -A < 2 * A * p * q + B * (p * s + q * r) + 2 * C * r * s := by
    by_contra h
    have h1 : 2 * A * p * q + B * (p * s + q * r) + 2 * C * r * s =
        -(A * p ^ 2 + B * p * r + C * r ^ 2) := by
      rw [heq]; omega
    have := hbd' (Or.inr (Or.inl h1))
    omega
  have hp : p = -1 ∨ p = 0 ∨ p = 1 := by omega
  have hr : r = -1 ∨ r = 0 ∨ r = 1 := by omega
  rcases hp with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl
  · exfalso
    have e1 : B + C = 0 := by linarith
    have := hbd (Or.inr (Or.inl (by omega)))
    omega
  · have hs : s = -1 := by linarith
    subst hs
    have hq : q = 0 := by
      apply shift_eq_zero A q hA <;> nlinarith
    subst hq
    refine ⟨⟨by ring, by ring, by ring⟩, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · have hs : s = -1 - q := by linarith
    subst hs
    have e1 : C = B := by linarith
    have e2 : A = B := by omega
    subst e1
    have hq : q = -1 := by
      rcases lt_trichotomy q (-1) with h | h | h
      · exfalso; nlinarith
      · exact h
      · exfalso; nlinarith
    subst hq
    refine ⟨⟨by ring, by nlinarith, by nlinarith⟩,
      Or.inr (Or.inr (Or.inr ⟨by omega, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, by norm_num⟩)⟩))⟩
  · have hq : q = 1 := by linarith
    subst hq
    have e1 : C = A := by linarith
    subst e1
    have hB0 : 0 ≤ B := hbd (Or.inr (Or.inr rfl))
    have hs : s = 0 ∨ s = -1 := by
      have : s ≤ -2 ∨ s = -1 ∨ s = 0 ∨ 1 ≤ s := by omega
      rcases this with h | h | h | h
      · exfalso; nlinarith
      · exact Or.inr h
      · exact Or.inl h
      · exfalso; nlinarith
    rcases hs with rfl | rfl
    · have := hbd' (Or.inr (Or.inr (by ring_nf)))
      have hB : B = 0 := by nlinarith
      subst hB
      refine ⟨⟨by ring, by ring, by ring⟩,
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩))⟩
    · have hB : B = C := by nlinarith
      subst hB
      refine ⟨⟨by ring, by nlinarith, by nlinarith⟩,
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩))⟩
  · exfalso; simp at hdet
  · have hq : q = -1 := by linarith
    subst hq
    have e1 : C = A := by linarith
    subst e1
    have hB0 : 0 ≤ B := hbd (Or.inr (Or.inr rfl))
    have hs : s = 0 ∨ s = 1 := by
      have : s ≤ -1 ∨ s = 0 ∨ s = 1 ∨ 2 ≤ s := by omega
      rcases this with h | h | h | h
      · exfalso; nlinarith
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; nlinarith
    rcases hs with rfl | rfl
    · have := hbd' (Or.inr (Or.inr (by ring_nf)))
      have hB : B = 0 := by nlinarith
      subst hB
      refine ⟨⟨by ring, by ring, by ring⟩,
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩))⟩
    · have hB : B = C := by nlinarith
      subst hB
      refine ⟨⟨by ring, by nlinarith, by nlinarith⟩,
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩))⟩
  · have hs : s = 1 - q := by linarith
    subst hs
    have e1 : C = B := by linarith
    have e2 : A = B := by omega
    subst e1
    have hq : q = 1 := by
      rcases lt_trichotomy q 1 with h | h | h
      · exfalso; nlinarith
      · exact h
      · exfalso; nlinarith
    subst hq
    refine ⟨⟨by ring, by nlinarith, by nlinarith⟩, Or.inr (Or.inr (Or.inr ⟨by omega, rfl,
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, by norm_num⟩))⟩))⟩
  · have hs : s = 1 := by linarith
    subst hs
    have hq : q = 0 := by
      apply shift_eq_zero A q hA <;> nlinarith
    subst hq
    refine ⟨⟨by ring, by ring, by ring⟩, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · exfalso
    have e1 : B + C = 0 := by linarith
    have := hbd (Or.inr (Or.inl (by omega)))
    omega
lemma mat2_eq_of_entries {M N : Mat2} (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j; fin_cases i <;> fin_cases j <;> simpa
lemma key_fAct (f : QF) (hf : IsReducedForm f.1 f.2.1 f.2.2)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hf' : IsReducedForm (fAct f γ).1 (fAct f γ).2.1 (fAct f γ).2.2) :
    fAct f γ = f ∧
    (γ.1 = !![1, 0; 0, 1] ∨ γ.1 = !![-1, 0; 0, -1] ∨
      (f.1 = f.2.2 ∧ f.2.1 = 0 ∧ (γ.1 = !![0, -1; 1, 0] ∨ γ.1 = !![0, 1; -1, 0])) ∨
      (f.1 = f.2.1 ∧ f.2.1 = f.2.2 ∧
        (γ.1 = !![0, -1; 1, 1] ∨ γ.1 = !![-1, -1; 1, 0] ∨ γ.1 = !![0, 1; -1, -1] ∨
          γ.1 = !![1, 1; -1, 0]))) := by
  obtain ⟨A, B, C⟩ := f
  have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  have hk := key_int A B C (γ.1 0 0) (γ.1 0 1) (γ.1 1 0) (γ.1 1 1) hdet hf hf'
  obtain ⟨⟨e1, e2, e3⟩, hcase⟩ := hk
  refine ⟨?_, ?_⟩
  · simp only [fAct, fval] at *
    ext <;> simp [e1, e2, e3]
  · rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨hAC, hB, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩ |
      ⟨hAB, hBC, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩
    · exact Or.inl (mat2_eq_of_entries (by simpa using h1) (by simpa using h2) (by simpa using h3)
        (by simpa using h4))
    · exact Or.inr (Or.inl (mat2_eq_of_entries (by simpa using h1) (by simpa using h2)
        (by simpa using h3) (by simpa using h4)))
    · exact Or.inr (Or.inr (Or.inl ⟨hAC, hB, Or.inl (mat2_eq_of_entries (by simpa using h1)
        (by simpa using h2) (by simpa using h3) (by simpa using h4))⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hAC, hB, Or.inr (mat2_eq_of_entries (by simpa using h1)
        (by simpa using h2) (by simpa using h3) (by simpa using h4))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hAB, hBC, Or.inl (mat2_eq_of_entries (by simpa using h1)
        (by simpa using h2) (by simpa using h3) (by simpa using h4))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hAB, hBC, Or.inr (Or.inl (mat2_eq_of_entries
        (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hAB, hBC, Or.inr (Or.inr (Or.inl (mat2_eq_of_entries
        (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4))))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hAB, hBC, Or.inr (Or.inr (Or.inr (mat2_eq_of_entries
        (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4))))⟩))
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.FormStab
section
section
namespace RamanujanPetersson
open Finset
abbrev SL2Z := Matrix.SpecialLinearGroup (Fin 2) ℤ
def slOfEntries (a b c d : ℤ) (h : a * d - b * c = 1) : SL2Z :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩
def eP : SL2Z := slOfEntries 1 0 0 1 (by norm_num)
def eN : SL2Z := slOfEntries (-1) 0 0 (-1) (by norm_num)
def eS : SL2Z := slOfEntries 0 (-1) 1 0 (by norm_num)
def eS' : SL2Z := slOfEntries 0 1 (-1) 0 (by norm_num)
def g1 : SL2Z := slOfEntries 0 (-1) 1 1 (by norm_num)
def g2 : SL2Z := slOfEntries (-1) (-1) 1 0 (by norm_num)
def g3 : SL2Z := slOfEntries 0 1 (-1) (-1) (by norm_num)
def g4 : SL2Z := slOfEntries 1 1 (-1) 0 (by norm_num)
lemma sl_eq_of_val {γ : SL2Z} {a b c d : ℤ} {h : a * d - b * c = 1}
    (hγ : γ.1 = !![a, b; c, d]) : γ = slOfEntries a b c d h :=
  Subtype.ext hγ
lemma stab_iff (f : QF) (hf : IsReducedForm f.1 f.2.1 f.2.2) (γ : SL2Z) :
    fAct f γ = f ↔
      (γ = eP ∨ γ = eN ∨
      (f.1 = f.2.2 ∧ f.2.1 = 0 ∧ (γ = eS ∨ γ = eS')) ∨
      (f.1 = f.2.1 ∧ f.2.1 = f.2.2 ∧ (γ = g1 ∨ γ = g2 ∨ γ = g3 ∨ γ = g4))) := by
  constructor
  · intro h
    have := key_fAct f hf γ (by rw [h]; exact hf)
    rcases this.2 with h1 | h1 | ⟨hAC, hB, h1 | h1⟩ | ⟨hAB, hBC, h1 | h1 | h1 | h1⟩
    · exact Or.inl (sl_eq_of_val h1)
    · exact Or.inr (Or.inl (sl_eq_of_val h1))
    · exact Or.inr (Or.inr (Or.inl ⟨hAC, hB, Or.inl (sl_eq_of_val h1)⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hAC, hB, Or.inr (sl_eq_of_val h1)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hAB, hBC, Or.inl (sl_eq_of_val h1)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hAB, hBC, Or.inr (Or.inl (sl_eq_of_val h1))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hAB, hBC, Or.inr (Or.inr (Or.inl (sl_eq_of_val h1)))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hAB, hBC, Or.inr (Or.inr (Or.inr (sl_eq_of_val h1)))⟩))
  · obtain ⟨A, B, C⟩ := f
    rintro (rfl | rfl | ⟨hAC, hB, rfl | rfl⟩ | ⟨hAB, hBC, rfl | rfl | rfl | rfl⟩)
    · simp [fAct, fval, eP, slOfEntries]
    · simp [fAct, fval, eN, slOfEntries]
    · simp only at hAC hB
      subst hAC hB
      simp [fAct, fval, eS, slOfEntries]
    · simp only at hAC hB
      subst hAC hB
      simp [fAct, fval, eS', slOfEntries]
    · simp only at hAB hBC
      subst hAB hBC
      simp [fAct, fval, g1, slOfEntries]; ring_nf
    · simp only at hAB hBC
      subst hAB hBC
      simp [fAct, fval, g2, slOfEntries]; ring_nf
    · simp only at hAB hBC
      subst hAB hBC
      simp [fAct, fval, g3, slOfEntries]; ring_nf
    · simp only at hAB hBC
      subst hAB hBC
      simp [fAct, fval, g4, slOfEntries]; ring_nf
lemma nat_card_subtype_finset {α : Type*} (S : Finset α) :
    Nat.card {x // x ∈ S} = S.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
lemma card_six : ({eP, eN, g1, g2, g3, g4} : Finset SL2Z).card = 6 := by decide +kernel
lemma card_four : ({eP, eN, eS, eS'} : Finset SL2Z).card = 4 := by decide +kernel
lemma card_two : ({eP, eN} : Finset SL2Z).card = 2 := by decide +kernel
lemma stab_card (f : QF) (hf : IsReducedForm f.1 f.2.1 f.2.2) :
    Nat.card {γ : SL2Z // fAct f γ = f} =
      if f.1 = f.2.1 ∧ f.2.1 = f.2.2 then 6 else if f.2.1 = 0 ∧ f.1 = f.2.2 then 4 else 2 := by
  have hA := ((isReducedForm_iff _ _ _).1 hf).1
  split_ifs with h1 h2
  · have : ∀ γ : SL2Z, fAct f γ = f ↔ γ ∈ ({eP, eN, g1, g2, g3, g4} : Finset SL2Z) := by
      intro γ
      rw [stab_iff f hf]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | ⟨_, h, _⟩ | ⟨_, _, h | h | h | h⟩)
        · simp [h]
        · simp [h]
        · omega
        all_goals simp [h]
      · rintro (h | h | h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        all_goals exact Or.inr (Or.inr (Or.inr ⟨h1.1, h1.2, by simp [h]⟩))
    rw [Nat.card_congr (Equiv.subtypeEquivRight this), nat_card_subtype_finset, card_six]
  · have : ∀ γ : SL2Z, fAct f γ = f ↔ γ ∈ ({eP, eN, eS, eS'} : Finset SL2Z) := by
      intro γ
      rw [stab_iff f hf]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | ⟨_, _, h | h⟩ | ⟨h3, h4, _⟩)
        · simp [h]
        · simp [h]
        · simp [h]
        · simp [h]
        · exfalso; exact h1 ⟨h3, h4⟩
      · rintro (h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨h2.2, h2.1, by simp [h]⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h2.2, h2.1, by simp [h]⟩))
    rw [Nat.card_congr (Equiv.subtypeEquivRight this), nat_card_subtype_finset, card_four]
  · have : ∀ γ : SL2Z, fAct f γ = f ↔ γ ∈ ({eP, eN} : Finset SL2Z) := by
      intro γ
      rw [stab_iff f hf]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | ⟨h3, h4, _⟩ | ⟨h3, h4, _⟩)
        · simp [h]
        · simp [h]
        · exact absurd ⟨h4, h3⟩ h2
        · exact absurd ⟨h3, h4⟩ h1
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    rw [Nat.card_congr (Equiv.subtypeEquivRight this), nat_card_subtype_finset, card_two]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.PropCBase
section
noncomputable section
namespace RamanujanPetersson
def cj (γ : SL2Z) (M : Mat2) : Mat2 := (γ⁻¹ : SL2Z).1 * M * γ.1
theorem cj_det (γ : SL2Z) (M : Mat2) : (cj γ M).det = M.det := by
  rw [cj, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
    Matrix.SpecialLinearGroup.det_coe]; simp
theorem cj_trace (γ : SL2Z) (M : Mat2) : (cj γ M).trace = M.trace := by
  unfold cj
  rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
  simp
theorem cj_neg (γ : SL2Z) (M : Mat2) : cj γ (-M) = -cj γ M := by
  simp [cj]
theorem cj_neg_arg (γ : SL2Z) (M : Mat2) : cj γ (-M) = -cj γ M := cj_neg γ M
theorem cj_mul (γ δ : SL2Z) (M : Mat2) : cj δ (cj γ M) = cj (γ * δ) M := by
  simp [cj, mul_assoc]
theorem cj_one (M : Mat2) : cj 1 M = M := by simp [cj]
theorem pmConj_iff {M N : Mat2} : PMConj M N ↔ ∃ γ : SL2Z, N = cj γ M ∨ N = -cj γ M := Iff.rfl
theorem pmConj_refl (M : Mat2) : PMConj M M := ⟨1, Or.inl (cj_one M).symm⟩
theorem cj_cj_inv (γ : SL2Z) (M : Mat2) : cj γ⁻¹ (cj γ M) = M := by
  rw [cj_mul]; simp [cj_one]
theorem cj_inv_cj (γ : SL2Z) (M : Mat2) : cj γ (cj γ⁻¹ M) = M := by
  rw [cj_mul]; simp [cj_one]
theorem pmConj_det {M N : Mat2} (h : PMConj M N) : N.det = M.det := by
  obtain ⟨γ, rfl | rfl⟩ := pmConj_iff.mp h
  · exact cj_det γ M
  · rw [Matrix.det_neg]; simpa using cj_det γ M
theorem pmConj_trace_sq {M N : Mat2} (h : PMConj M N) : N.trace ^ 2 = M.trace ^ 2 := by
  obtain ⟨γ, rfl | rfl⟩ := pmConj_iff.mp h
  · rw [cj_trace]
  · rw [Matrix.trace_neg, neg_sq, cj_trace]
theorem pmConj_neg {M N : Mat2} : PMConj M (-N) ↔ PMConj M N := by
  simp only [pmConj_iff]
  constructor
  · rintro ⟨γ, h | h⟩
    · exact ⟨γ, Or.inr (neg_eq_iff_eq_neg.mp h)⟩
    · exact ⟨γ, Or.inl (neg_inj.mp h)⟩
  · rintro ⟨γ, h | h⟩
    · exact ⟨γ, Or.inr (by rw [h])⟩
    · exact ⟨γ, Or.inl (by rw [h, neg_neg])⟩
theorem pmConj_symm {M N : Mat2} (h : PMConj M N) : PMConj N M := by
  obtain ⟨γ, rfl | rfl⟩ := pmConj_iff.mp h
  · exact pmConj_iff.mpr ⟨γ⁻¹, Or.inl (by rw [cj_cj_inv])⟩
  · refine pmConj_iff.mpr ⟨γ⁻¹, Or.inr ?_⟩
    rw [cj_neg, cj_cj_inv]; simp
theorem pmConj_trans {M N P : Mat2} (h : PMConj M N) (h' : PMConj N P) : PMConj M P := by
  obtain ⟨γ, rfl | rfl⟩ := pmConj_iff.mp h <;> obtain ⟨δ, rfl | rfl⟩ := pmConj_iff.mp h' <;>
    refine pmConj_iff.mpr ⟨γ * δ, ?_⟩
  · exact Or.inl (by rw [cj_mul])
  · exact Or.inr (by rw [cj_mul])
  · exact Or.inr (by rw [cj_neg, cj_mul])
  · exact Or.inl (by rw [cj_neg, cj_mul]; simp)
theorem pmConj_neg_left {M N : Mat2} : PMConj (-M) N ↔ PMConj M N := by
  simp only [pmConj_iff, cj_neg_arg]
  constructor <;> rintro ⟨γ, h⟩ <;> exact ⟨γ, by rcases h with h | h <;> simp [h]⟩
theorem cj_scalar {M : Mat2} (hM : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1) (γ : SL2Z) :
    cj γ M = M := by
  obtain ⟨h1, h2, h3⟩ := hM
  have : M = M 0 0 • (1 : Mat2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]
  rw [this]
  simp only [cj, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; simp
theorem pmConj_scalar {M N : Mat2} (hM : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1) (h : PMConj M N) :
    N = M ∨ N = -M := by
  obtain ⟨γ, rfl | rfl⟩ := pmConj_iff.mp h
  · exact Or.inl (cj_scalar hM γ)
  · exact Or.inr (by rw [cj_scalar hM γ])
theorem pmConj_conj {M N : Mat2} (h : PMConj M N) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    PMConj M ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * N * γ.1) := by
  obtain ⟨δ, rfl | rfl⟩ := pmConj_iff.mp h
  · exact pmConj_iff.mpr ⟨δ * γ, Or.inl (by rw [← cj_mul]; rfl)⟩
  · exact pmConj_iff.mpr ⟨δ * γ, Or.inr (by rw [← cj_mul]; exact cj_neg γ (cj δ M))⟩
theorem finite_bdd (n : ℕ) : {N : Mat2 | ∀ i j, |N i j| ≤ n}.Finite := by
  have : {N : Mat2 | ∀ i j, |N i j| ≤ n} =
      Set.pi Set.univ
        (fun _ : Fin 2 => Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-(n : ℤ)) n)) := by
    ext N
    simp only [Set.mem_ofPred_eq, abs_le]
    exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ _) j (Set.mem_univ _)⟩
  rw [this]
  exact Set.Finite.pi (fun i => Set.Finite.pi (fun j => Set.finite_Icc _ _))
theorem supp_fin (g : Mat2 → ℚ) (n : ℕ)
    (hg : ∀ M : Mat2, M.det = n → g M ≠ 0 → ∀ i j, |M i j| ≤ n)
    (s : Set Mat2) (hs : ∀ N ∈ s, N.det = n) : (s ∩ Function.support g).Finite :=
  (finite_bdd n).subset (fun N ⟨h1, h2⟩ => hg N (hs N h1) h2)
theorem supp_fin_neg (g : Mat2 → ℚ) (n : ℕ)
    (hg : ∀ M : Mat2, M.det = n → g M ≠ 0 → ∀ i j, |M i j| ≤ n)
    (s : Set Mat2) (hs : ∀ N ∈ s, N.det = n) :
    (s ∩ Function.support (fun N => g (-N))).Finite :=
  (finite_bdd n).subset (fun N ⟨h1, h2⟩ i j => by
    have := hg (-N) (by simp [Matrix.det_neg, hs N h1]) h2 i j
    simpa using this)
theorem supp_fin_hat (g : Mat2 → ℚ) (n : ℕ)
    (hg : ∀ M : Mat2, M.det = n → g M ≠ 0 → ∀ i j, |M i j| ≤ n)
    (s : Set Mat2) (hs : ∀ N ∈ s, N.det = n) : (s ∩ Function.support (pzHat g)).Finite := by
  refine ((supp_fin g n hg s hs).union (supp_fin_neg g n hg s hs)).subset ?_
  rintro N ⟨h1, h2⟩
  by_cases h : g N = 0
  · right; refine ⟨h1, ?_⟩
    intro h'; apply h2; simp [pzHat, h, h']
  · exact Or.inl ⟨h1, h⟩
theorem pzHat_neg (g : Mat2 → ℚ) (N : Mat2) : pzHat g (-N) = pzHat g N := by
  simp [pzHat, add_comm]
theorem finsum_class_neg (M₀ : Mat2) (g : Mat2 → ℚ) :
    ∑ᶠ N ∈ {N : Mat2 | PMConj M₀ N}, g (-N) = ∑ᶠ N ∈ {N : Mat2 | PMConj M₀ N}, g N := by
  refine finsum_mem_eq_of_bijOn (fun N => -N) ⟨?_, ?_, ?_⟩ (fun _ _ => rfl)
  · intro N hN; exact pmConj_neg.mpr hN
  · intro a _ b _ h; exact neg_injective h
  · intro N hN; exact ⟨-N, pmConj_neg.mpr hN, neg_neg N⟩
theorem class_det {M₀ : Mat2} {n : ℕ} (hM₀ : M₀.det = n) :
    ∀ N ∈ {N : Mat2 | PMConj M₀ N}, N.det = n := fun _ h => (pmConj_det h).trans hM₀
theorem fm_add {α : Type*} {s : Set α} {f g : α → ℚ} (hf : (s ∩ Function.support f).Finite)
    (hg : (s ∩ Function.support g).Finite) :
    ∑ᶠ i ∈ s, (f i + g i) = ∑ᶠ i ∈ s, f i + ∑ᶠ i ∈ s, g i := by
  simp only [finsum_mem_def]
  have h1 : (Function.support (s.indicator f)).Finite := by
    rw [Set.support_indicator]; exact hf
  have h2 : (Function.support (s.indicator g)).Finite := by
    rw [Set.support_indicator]; exact hg
  rw [← finsum_add_distrib h1 h2]
  congr 1; ext i
  by_cases hi : i ∈ s <;> simp [hi]
theorem fm_sub {α : Type*} {s : Set α} {f g : α → ℚ} (hf : (s ∩ Function.support f).Finite)
    (hg : (s ∩ Function.support g).Finite) :
    ∑ᶠ i ∈ s, (f i - g i) = ∑ᶠ i ∈ s, f i - ∑ᶠ i ∈ s, g i := by
  have : ∑ᶠ i ∈ s, (f i - g i) = ∑ᶠ i ∈ s, (f i + (-g i)) :=
    finsum_mem_congr rfl (fun i _ => sub_eq_add_neg _ _)
  rw [this, fm_add hf (by simpa [Function.support_neg] using hg)]
  have : ∑ᶠ i ∈ s, -g i = - ∑ᶠ i ∈ s, g i := by
    simp only [finsum_mem_def]
    rw [← finsum_neg_distrib]; congr 1; ext i
    by_cases hi : i ∈ s <;> simp [hi]
  rw [this, sub_eq_add_neg]
theorem fm_congr_supp {α : Type*} {s t : Set α} {f : α → ℚ}
    (h : s ∩ Function.support f = t ∩ Function.support f) :
    ∑ᶠ i ∈ s, f i = ∑ᶠ i ∈ t, f i := by
  simp only [finsum_mem_def]
  congr 1; ext i
  by_cases hf : f i = 0
  · simp [Set.indicator, hf]
  · have : i ∈ s ↔ i ∈ t := by
      have := Set.ext_iff.mp h i
      simpa [hf] using this
    by_cases hi : i ∈ s
    · simp [hi, this.mp hi]
    · simp [hi, show i ∉ t from fun h' => hi (this.mpr h')]
theorem FS_add {α : Type*} {s : Set α} {f g : α → ℚ} (hf : (s ∩ Function.support f).Finite)
    (hg : (s ∩ Function.support g).Finite) :
    (s ∩ Function.support (fun i => f i + g i)).Finite :=
  (hf.union hg).subset (fun i ⟨hs, h⟩ => by
    by_cases h' : f i = 0
    · right; exact ⟨hs, fun h'' => h (by simp [h', h''])⟩
    · exact Or.inl ⟨hs, h'⟩)
theorem FS_sub {α : Type*} {s : Set α} {f g : α → ℚ} (hf : (s ∩ Function.support f).Finite)
    (hg : (s ∩ Function.support g).Finite) :
    (s ∩ Function.support (fun i => f i - g i)).Finite :=
  (hf.union hg).subset (fun i ⟨hs, h⟩ => by
    by_cases h' : f i = 0
    · right; exact ⟨hs, fun h'' => h (by simp [h', h''])⟩
    · exact Or.inl ⟨hs, h'⟩)
theorem fm_neg {α : Type*} {s : Set α} (f : α → ℚ) :
    ∑ᶠ i ∈ s, -f i = -∑ᶠ i ∈ s, f i := by
  simp only [finsum_mem_def]
  rw [← finsum_neg_distrib]; congr 1; ext i
  by_cases hi : i ∈ s <;> simp [hi]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.PropCSplit
section
section
namespace RamanujanPetersson
lemma cj_eq_of_mul {M N : Mat2} (γ : SL2Z) (h : M * γ.1 = γ.1 * N) : cj γ M = N := by
  change (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1 = N
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, sl_inv_mul, Matrix.one_mul]
lemma mul_of_cj_eq {M N : Mat2} (γ : SL2Z) (h : cj γ M = N) : M * γ.1 = γ.1 * N :=
  (mul_eq_of_conj γ h.symm).symm
lemma exists_conj_upper' (l m : ℤ) (hlm : l < m) (M : Mat2) (hdet : M.det = l * m)
    (htr : M.trace = l + m) :
    ∃ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (b : ℤ), M * γ.1 = γ.1 * hypRep l m b := by
  have htr0 := htr
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  set A : Mat2 := !![M 0 0 - l, M 0 1; M 1 0, M 1 1 - l] with hA
  have hAdet : A.det = 0 := by
    rw [hA, Matrix.det_fin_two_of]; linear_combination hdet - l * htr
  have hA0 : A ≠ 0 := by
    intro h
    have h1 : A 0 0 = 0 := by rw [h]; rfl
    have h2 : A 1 1 = 0 := by rw [h]; rfl
    simp [hA] at h1 h2
    omega
  obtain ⟨p, r, hpr, e1, e2⟩ := exists_prim_vec hA0 hAdet
  simp only [hA, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at e1 e2
  obtain ⟨γ, hp, hr⟩ := exists_sl_col p r hpr
  have hdetγ : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  set N : Mat2 := (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1 with hN
  have hNγ : γ.1 * N = M * γ.1 := mul_eq_of_conj γ hN
  have hN10 : N 1 0 = 0 := by
    rw [hN, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      hp, hr]
    linear_combination (-r) * e1 + p * e2
  have hN00 : N 0 0 = l := by
    rw [hN, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      hp, hr]
    rw [hp, hr] at hdetγ
    linear_combination (γ.1 1 1) * e1 - (γ.1 0 1) * e2 + l * hdetγ
  have hNtr : N.trace = l + m := by rw [hN, trace_conj']; exact htr0
  rw [Matrix.trace_fin_two] at hNtr
  refine ⟨γ, N 0 1, ?_⟩
  have : N = hypRep l m (N 0 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hypRep, hN10, hN00]
    omega
  rw [← this, hNγ]
lemma hypRep_dvd (l m b b' : ℤ) (hlm : l < m) (γ : SL2Z)
    (h : hypRep l m b * γ.1 = γ.1 * hypRep l m b') : (m - l) ∣ (b - b') := by
  have e10 := congrFun (congrFun h 1) 0
  have e01 := congrFun (congrFun h 0) 1
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  simp only [hypRep, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_one, Fin.sum_univ_two, Matrix.cons_val_zero, zero_mul,
    zero_add, mul_zero, add_zero] at e10 e01
  have hr : γ.1 1 0 = 0 := by
    have : (m - l) * γ.1 1 0 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by omega)
  rw [hr] at hdet
  have hps : γ.1 0 0 * γ.1 1 1 = 1 := by linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hps with hp | hp
  · have hs : γ.1 1 1 = 1 := by rw [hp] at hps; linarith
    rw [hp, hs] at e01
    exact ⟨γ.1 0 1, by linarith⟩
  · have hs : γ.1 1 1 = -1 := by rw [hp] at hps; linarith
    rw [hp, hs] at e01
    exact ⟨-γ.1 0 1, by linarith⟩
lemma hypRep_of_dvd (l m b b' : ℤ) (hd : (m - l) ∣ (b - b')) :
    ∃ γ : SL2Z, hypRep l m b * γ.1 = γ.1 * hypRep l m b' := by
  obtain ⟨k, hk⟩ := hd
  refine ⟨unipT k, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hypRep, unipT, Matrix.mul_apply, Fin.sum_univ_two]
  linarith
lemma pzH_hypRep (l m b : ℤ) (hl : 0 < l) (hlm : l < m) :
    pzH (hypRep l m b) =
      if 0 ≤ b ∧ b ≤ m - l then (if b = 0 ∨ b = m - l then 1 / 2 else 1) else 0 := by
  unfold pzH wt2
  simp only [hypRep, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  split_ifs <;> simp only [true_and] at * <;> (exfalso; omega)
lemma shape_of_pzH {N : Mat2} {l m : ℤ} (hlm : l < m) (hdet : N.det = l * m)
    (htr : N.trace = l + m) (h : pzH N ≠ 0) : N = hypRep l m (N 0 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := pzH_ne_zero h
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  rw [h1] at hdet
  have ha : N 0 0 = l := by
    have : (N 0 0 - l) * (N 0 0 - m) = 0 := by
      have hd : N 1 1 = l + m - N 0 0 := by linarith
      rw [hd] at hdet; linear_combination (-1 : ℤ) * hdet
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exfalso; omega
  ext i j; fin_cases i <;> fin_cases j <;> simp [hypRep, h1, ha]
  omega
theorem hyp_core (l m : ℤ) (hl : 0 < l) (hlm : l < m) (M₁ : Mat2) (hdet : M₁.det = l * m)
    (htr : M₁.trace = l + m) : ∑ᶠ N ∈ {N : Mat2 | PMConj M₁ N}, pzH N = 1 := by
  obtain ⟨γ₀, b₀, h₀⟩ := exists_conj_upper' l m hlm M₁ hdet htr
  have hc₀ : cj γ₀ M₁ = hypRep l m b₀ := cj_eq_of_mul γ₀ h₀
  have key : ∀ b, PMConj M₁ (hypRep l m b) ↔ (m - l) ∣ (b - b₀) := by
    intro b
    constructor
    · intro hN
      obtain ⟨γ, h | h⟩ := pmConj_iff.mp hN
      · have h2 : cj (γ₀⁻¹ * γ) (hypRep l m b₀) = hypRep l m b := by
          rw [← hc₀, ← cj_mul, cj_cj_inv, h]
        have := hypRep_dvd l m b₀ b hlm (γ₀⁻¹ * γ) (mul_of_cj_eq _ h2)
        rw [← dvd_neg]; simpa using this
      · exfalso
        have := congrArg Matrix.trace h
        rw [Matrix.trace_neg, cj_trace, htr] at this
        simp [hypRep, Matrix.trace_fin_two] at this
        omega
    · intro hd
      obtain ⟨δ, hδ⟩ := hypRep_of_dvd l m b₀ b (by rw [← dvd_neg]; simpa using hd)
      exact pmConj_iff.mpr ⟨γ₀ * δ, Or.inl (by rw [← cj_mul, hc₀, cj_eq_of_mul δ hδ])⟩
  have hd : 0 < m - l := by omega
  have hinj : Function.Injective (fun b : ℤ => hypRep l m b) := fun b b' h => by
    simpa [hypRep] using congrFun (congrFun h 0) 1
  have step1 : ∑ᶠ N ∈ {N : Mat2 | PMConj M₁ N}, pzH N =
      ∑ᶠ N ∈ (fun b : ℤ => hypRep l m b) '' {b : ℤ | (m - l) ∣ (b - b₀)}, pzH N := by
    apply fm_congr_supp
    ext N
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Function.mem_support]
    constructor
    · rintro ⟨hN, hne⟩
      obtain ⟨γ, h | h⟩ := pmConj_iff.mp hN
      · have hd' : N.det = l * m := by rw [h, cj_det, hdet]
        have ht : N.trace = l + m := by rw [h, cj_trace, htr]
        have hsh := shape_of_pzH hlm hd' ht hne
        refine ⟨⟨N 0 1, ?_, hsh.symm⟩, hne⟩
        rw [← key]; rw [hsh] at hN; exact hN
      · exfalso
        obtain ⟨h1, h2, h3, h4⟩ := pzH_ne_zero hne
        have := congrArg Matrix.trace h
        rw [Matrix.trace_neg, cj_trace, htr, Matrix.trace_fin_two] at this
        omega
    · rintro ⟨⟨b, hb, rfl⟩, hne⟩; exact ⟨(key b).mpr hb, hne⟩
  rw [step1, finsum_mem_image hinj.injOn]
  set t : Finset ℤ := (Finset.Icc 0 (m - l)).filter (fun b => (m - l) ∣ (b - b₀)) with ht
  have hw : ∀ b, pzH (hypRep l m b) = if 0 ≤ b ∧ b ≤ m - l then
      (if b = 0 ∨ b = m - l then 1 / 2 else 1) else 0 := fun b => pzH_hypRep l m b hl hlm
  rw [finsum_mem_eq_sum_of_inter_support_eq (fun b => pzH (hypRep l m b)) (t := t)]
  · by_cases h0 : (m - l) ∣ b₀
    · have : t = {0, m - l} := by
        ext b
        simp only [ht, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hb0, hb1⟩, hdv⟩
          have hdb : (m - l) ∣ b := by simpa using dvd_add hdv h0
          obtain ⟨k, hk⟩ := hdb
          have hk0 : 0 ≤ k := by by_contra hk'; push Not at hk'; nlinarith
          have hk1 : k ≤ 1 := by by_contra hk'; push Not at hk'; nlinarith
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl
          · left; simpa using hk
          · right; simpa using hk
        · rintro (rfl | rfl)
          · exact ⟨⟨le_refl _, hd.le⟩, by simpa using h0⟩
          · exact ⟨⟨hd.le, le_refl _⟩, dvd_sub dvd_rfl h0⟩
      rw [this, Finset.sum_pair (by omega), hw, hw]
      simp only [le_refl, hd.le, and_self, true_or, or_true, ite_true]
      norm_num
    · set r := b₀ % (m - l) with hr
      have hr0 : 0 < r := by
        rcases (Int.emod_nonneg b₀ hd.ne').lt_or_eq with h | h
        · exact h
        · exact absurd (Int.dvd_of_emod_eq_zero h.symm) h0
      have hr1 : r < m - l := Int.emod_lt_of_pos _ hd
      have : t = {r} := by
        ext b
        simp only [ht, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hb0, hb1⟩, hdv⟩
          have hmod : b₀ % (m - l) = b % (m - l) := (Int.modEq_iff_dvd.2 hdv)
          rcases hb1.lt_or_eq with h | h
          · rw [Int.emod_eq_of_lt hb0 h] at hmod; exact hmod.symm
          · rw [h, Int.emod_self] at hmod; omega
        · rintro rfl
          refine ⟨⟨hr0.le, hr1.le⟩, ?_⟩
          exact Int.modEq_iff_dvd.1 (by
            change b₀ % (m - l) = r % (m - l)
            rw [← hr, Int.emod_eq_of_lt hr0.le hr1])
      rw [this, Finset.sum_singleton, hw]
      have e1 : ¬ (r = 0 ∨ r = m - l) := by omega
      simp [hr0.le, hr1.le, e1]
  · ext b
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, ht, Finset.coe_filter,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hb, hne⟩
      refine ⟨⟨?_, hb⟩, hne⟩
      rw [hw] at hne
      constructor <;> by_contra hc <;> simp [hc] at hne
    · rintro ⟨⟨_, hb⟩, hne⟩; exact ⟨hb, hne⟩
end RamanujanPetersson
end
end
