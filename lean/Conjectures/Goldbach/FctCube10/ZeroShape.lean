import Conjectures.Goldbach.FctCube10.Zero

open Polynomial
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Shape

theorem norm_linear {T : Type*} [Field T] [Algebra ℚ T] (P : PowerBasis ℚ T) (x : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ T x - P.gen) = (minpoly ℚ P.gen).eval x := by
  rw [Algebra.norm_eq_matrix_det P.basis, map_sub, AlgHom.commutes,
    ← charpoly_leftMulMatrix P, Matrix.eval_charpoly]
  rfl

theorem norm_D :
    IsSquare (Algebra.norm ℚ (300 - γ)) := by
  have h := norm_linear pb 300
  rw [pb_gen, minpoly_g, map_ofNat, ← Local.pointP] at h
  exact ⟨810000, h.trans (sq _)⟩

theorem aeval_small_ne {R : ℚ[X]} (hr : R ≠ 0) (hd : R.natDegree < 5) :
    aeval γ R ≠ 0 := by
  intro h
  have hh := minpoly.dvd ℚ γ h
  rw [minpoly_g] at hh
  exact not_dvd_of_natDegree_lt hr (by rw [degree_g]; exact hd) hh

theorem gamma_ne (x : ℚ) : γ ≠ algebraMap ℚ L x := by
  have h := aeval_small_ne (monic_X_sub_C x).ne_zero (by rw [natDegree_X_sub_C]; decide)
  rw [map_sub, aeval_X, aeval_C] at h
  exact sub_ne_zero.mp h

theorem D_ne : (300 - γ) ≠ 0 :=
  sub_ne_zero.mpr (by simpa only [map_ofNat] using (gamma_ne 300).symm)

set_option maxHeartbeats 1600000 in
theorem square_R : IsSquare (100 - γ) := by
  have hu : γ - 300 ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [map_ofNat] using gamma_ne 300)
  have hv : γ - 100 ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [map_ofNat] using gamma_ne 100)
  have h := congrArg (aeval γ) (shape (R := ℚ))
  simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat, root_g] at h
  refine ⟨aeval γ (parab ℚ) / ((γ - 300) * (γ - 100)), ?_⟩
  rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 (mul_ne_zero hu hv))]
  linear_combination h

private theorem quadratic_eval {R : ℚ[X]} (hm : R.Monic) (hd : R.natDegree = 2) :
    aeval γ R = γ ^ 2 + algebraMap ℚ L (R.coeff 1) * γ + algebraMap ℚ L (R.coeff 0) := by
  have h : R = X ^ 2 + C (R.coeff 1) * X + C (R.coeff 0) := by
    have h2 : R.coeff 2 = 1 := by rw [← hd, hm.coeff_natDegree]
    ext n
    by_cases hn : 2 < n
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < n)]
      exact (coeff_eq_zero_of_natDegree_lt (p := X ^ 2 + C (R.coeff 1) * X + C (R.coeff 0))
        (lt_of_le_of_lt (by compute_degree!) hn)).symm
    · interval_cases n <;> simp [h2]
  exact (congrArg (aeval γ) h).trans (by rw [map_add,map_add,map_mul,map_pow,aeval_X,aeval_C,aeval_C])

set_option maxHeartbeats 1400000 in
private theorem interpolate {A B : ℚ[X]} (hm : A.Monic) (hd : A.natDegree = 2)
    (hb : B.natDegree ≤ 1) (hv : A ∣ B ^ 2 - g ℚ) (hn : A.eval 300 ≠ 0) :
    ∃ H R : ℚ[X], H.eval 300 = 810000 ∧ H.natDegree ≤ 2 ∧ R.Monic ∧ R.natDegree = 2 ∧
      g ℚ - H ^ 2 = (X - C 300) * A * R := by
  let k : ℚ := (810000 - B.eval 300) / A.eval 300
  let H := B + C k * A
  have hpt : H.eval 300 = 810000 := by
    unfold H
    rw [eval_add,eval_mul,eval_C]
    unfold k
    rw [div_mul_cancel₀ _ hn]
    ring
  have hh : H.natDegree ≤ 2 := natDegree_add_le_of_degree_le
    (by omega : B.natDegree ≤ 2) ((natDegree_C_mul_le k A).trans hd.le)
  have hA : A ∣ g ℚ - H^2 := by
    obtain ⟨q,hq⟩ := hv
    refine ⟨-(q + 2 * C k * B + C k ^ 2 * A), ?_⟩
    unfold H
    linear_combination -hq
  have hX : X - C (300:ℚ) ∣ g ℚ - H^2 := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, hpt, ← Local.pointP, sub_self]
  have hc : IsCoprime (X - C (300:ℚ)) A := by
    apply (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    rw [dvd_iff_isRoot, IsRoot.def]
    exact hn
  obtain ⟨R,hR⟩ := hc.mul_dvd hX hA
  have hlt : (H^2).natDegree < (g ℚ).natDegree := by
    rw [natDegree_pow,degree_g]; omega
  have hmR := ((monic_X_sub_C 300).mul hm).of_mul_monic_left
    (hR ▸ monic_g.sub_of_left (degree_lt_degree hlt) : ((X - C 300) * A * R).Monic)
  have hdR := natDegree_sub_eq_left_of_natDegree_lt hlt
  rw [hR, ((monic_X_sub_C 300).mul hm).natDegree_mul hmR, (monic_X_sub_C 300).natDegree_mul hm,
    natDegree_X_sub_C, hd, degree_g] at hdR
  exact ⟨H,R,hpt,hh,hmR,by omega,hR⟩

set_option maxHeartbeats 1800000 in
theorem product_shape {A B : ℚ[X]} (hm : A.Monic) (hd : A.natDegree = 2)
    (hb : B.natDegree ≤ 1) (hv : A ∣ B ^ 2 - g ℚ) :
    ∃ a b c : ℚ, IsSquare a ∧ ∃ y : L, y ≠ 0 ∧
      algebraMap ℚ L a * γ ^ 2 + algebraMap ℚ L b * γ + algebraMap ℚ L c =
        aeval γ A * (300 - γ) * y ^ 2 := by
  by_cases hn : A.eval 300 = 0
  · obtain ⟨R,hR⟩ := (dvd_iff_isRoot.mpr hn : X - C (300:ℚ) ∣ A)
    have hmR := (monic_X_sub_C (300:ℚ)).of_mul_monic_left (hR ▸ hm)
    have hdR : R.natDegree = 1 := by
      rw [hR, (monic_X_sub_C 300).natDegree_mul hmR, natDegree_X_sub_C] at hd
      omega
    refine ⟨0, -1, -R.coeff 0, ⟨0, by ring⟩, (300 - γ)⁻¹, inv_ne_zero D_ne, ?_⟩
    rw [map_zero,map_neg,map_one,map_neg,hR, map_mul,map_sub,aeval_X,aeval_C,map_ofNat (algebraMap ℚ L) 300,
      show aeval γ R = γ + algebraMap ℚ L (R.coeff 0) from
        (congrArg (aeval γ) (hmR.eq_X_add_C hdR)).trans (by rw [map_add,aeval_X,aeval_C])]
    field_simp [D_ne]
    ring
  · obtain ⟨H,R,hpt,hh,hmR,hdR,hR⟩ := interpolate hm hd hb hv hn
    have hH : H ≠ 0 := by intro h; rw [h,eval_zero] at hpt; norm_num at hpt
    have hHe := aeval_small_ne hH (by omega)
    have hAe := aeval_small_ne hm.ne_zero (by omega)
    have hden := mul_ne_zero hAe D_ne
    refine ⟨1, R.coeff 1, R.coeff 0, ⟨1,by ring⟩,
      aeval γ H / (aeval γ A * (300 - γ)), div_ne_zero hHe hden, ?_⟩
    rw [map_one,one_mul,← quadratic_eval hmR hdR]
    have he := congrArg (aeval γ) hR
    simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat, root_g] at he
    rw [div_pow, ← mul_div_assoc, sq (aeval γ A * (300 - γ)),
      mul_div_mul_left _ _ hden, eq_div_iff hden]
    linear_combination he

end FctCube10.PureCubic.Five.ZeroSeed.Model.Shape

