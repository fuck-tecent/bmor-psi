import Mathlib
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.Eisenstein

/-!
# Algebraic independence of `q, P(q), Q(q), R(q)` over `ℂ`

Proves:
1. `eval_E₄_E₆_injective`: `E₄, E₆` are algebraically independent as functions `ℍ → ℂ`.
2. `eval_E2_E₄_E₆_injective`: `E2, E₄, E₆` are algebraically independent as functions `ℍ → ℂ`.
3. `evalSer3_injective`: `Pser, Qser, Rser` are algebraically independent in `PowerSeries ℂ`.
4. `evalSer4_injective`: `q, Pser, Qser, Rser` are algebraically independent in `PowerSeries ℂ`.
-/

namespace Nesterenko1996

noncomputable section

open Complex Real Filter Topology BigOperators
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries

/-- The lower-triangular unimodular matrix `γ_m = [[1, 0], [m, 1]] ∈ SL₂(ℤ)`. -/
def gammaMat (m : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; m, 1], by simp [Matrix.det_fin_two]⟩

lemma denom_gammaMat (m : ℤ) (z : ℍ) :
    UpperHalfPlane.denom (gammaMat m) z = (m : ℂ) * (z : ℂ) + 1 := by
  unfold UpperHalfPlane.denom
  simp [gammaMat, Matrix.SpecialLinearGroup.map]

lemma E₄_gammaMat (m : ℤ) (z : ℍ) :
    E₄ (gammaMat m • z) = ((m : ℂ) * (z : ℂ) + 1) ^ 4 * E₄ z := by
  have hslash := E₄.slash_action_eq' (gammaMat m) ⟨gammaMat m, rfl⟩
  have hval := congrFun hslash z
  change (⇑E₄ ∣[(4 : ℤ)] gammaMat m) z = E₄ z at hval
  rw [ModularForm.SL_slash_apply, denom_gammaMat] at hval
  have hne : ((m : ℂ) * (z : ℂ) + 1) ≠ 0 := by
    rw [← denom_gammaMat]; exact UpperHalfPlane.denom_ne_zero _ z
  have hpow : ((m : ℂ) * (z : ℂ) + 1) ^ (-4 : ℤ) = (((m : ℂ) * (z : ℂ) + 1) ^ 4)⁻¹ := by
    rw [zpow_neg]; rfl
  rw [hpow] at hval
  have h4 : ((m : ℂ) * (z : ℂ) + 1) ^ 4 ≠ 0 := pow_ne_zero 4 hne
  have := congrArg (· * ((m : ℂ) * (z : ℂ) + 1) ^ 4) hval
  simp only [mul_assoc, inv_mul_cancel₀ h4, mul_one] at this
  rw [this, mul_comm]

lemma E₆_gammaMat (m : ℤ) (z : ℍ) :
    E₆ (gammaMat m • z) = ((m : ℂ) * (z : ℂ) + 1) ^ 6 * E₆ z := by
  have hslash := E₆.slash_action_eq' (gammaMat m) ⟨gammaMat m, rfl⟩
  have hval := congrFun hslash z
  change (⇑E₆ ∣[(6 : ℤ)] gammaMat m) z = E₆ z at hval
  rw [ModularForm.SL_slash_apply, denom_gammaMat] at hval
  have hne : ((m : ℂ) * (z : ℂ) + 1) ≠ 0 := by
    rw [← denom_gammaMat]; exact UpperHalfPlane.denom_ne_zero _ z
  have hpow : ((m : ℂ) * (z : ℂ) + 1) ^ (-6 : ℤ) = (((m : ℂ) * (z : ℂ) + 1) ^ 6)⁻¹ := by
    rw [zpow_neg]; rfl
  rw [hpow] at hval
  have h6 : ((m : ℂ) * (z : ℂ) + 1) ^ 6 ≠ 0 := pow_ne_zero 6 hne
  have := congrArg (· * ((m : ℂ) * (z : ℂ) + 1) ^ 6) hval
  simp only [mul_assoc, inv_mul_cancel₀ h6, mul_one] at this
  rw [this, mul_comm]

/-- Transformation of `E2` under `γ_m = [[1, 0], [m, 1]]`:
`E2 (γ_m • z) = w^2 * (E2 z + α z) - w * α z` where `w = m*z + 1`, `α z = -6*I / (π*z)`. -/
def alphaDefect (z : ℍ) : ℂ := -(6 * Complex.I / ((Real.pi : ℂ) * (z : ℂ)))

lemma E2_gammaMat (m : ℤ) (z : ℍ) :
    E2 (gammaMat m • z) =
      ((m : ℂ) * (z : ℂ) + 1) ^ 2 * (E2 z + alphaDefect z) -
      ((m : ℂ) * (z : ℂ) + 1) * alphaDefect z := by
  have hslash := congrFun (EisensteinSeries.E2_slash_action (gammaMat m)) z
  simp only [ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    EisensteinSeries.D2, denom_gammaMat, riemannZeta_two] at hslash
  have hg10 : ((gammaMat m : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) = (m : ℂ) := by
    simp [gammaMat]
  change E2 (gammaMat m • z) * ((m : ℂ) * (z : ℂ) + 1) ^ (-2 : ℤ) =
    E2 z - 1 / (2 * ((Real.pi : ℂ) ^ 2 / 6)) *
      (2 * (Real.pi : ℂ) * Complex.I * ((gammaMat m : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) /
        ((m : ℂ) * (z : ℂ) + 1)) at hslash
  rw [hg10] at hslash
  have hw : ((m : ℂ) * (z : ℂ) + 1) ≠ 0 := by
    rw [← denom_gammaMat]; exact UpperHalfPlane.denom_ne_zero _ z
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
  have hpow : ((m : ℂ) * (z : ℂ) + 1) ^ (-2 : ℤ) = (((m : ℂ) * (z : ℂ) + 1) ^ 2)⁻¹ := by
    rw [zpow_neg]; rfl
  rw [hpow] at hslash
  have h2 : ((m : ℂ) * (z : ℂ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hmul := congrArg (· * ((m : ℂ) * (z : ℂ) + 1) ^ 2) hslash
  simp only [mul_assoc, inv_mul_cancel₀ h2, mul_one] at hmul
  rw [hmul, alphaDefect]
  field_simp [hw, hpi, hz]
  ring

/-- Helper: a polynomial in `ℂ[X]` vanishing on `{m * z + 1 | m : ℤ}` (for `z : ℍ`) is `0`. -/
private lemma poly_eq_zero_of_eval_int_mul_add_one (z : ℍ) (U : Polynomial ℂ)
    (hU : ∀ m : ℤ, U.eval ((m : ℂ) * (z : ℂ) + 1) = 0) : U = 0 := by
  by_contra hne
  have hfin : (U.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  have hinj : Function.Injective (fun m : ℤ => (m : ℂ) * (z : ℂ) + 1) := by
    intro a b hab
    have h1 : (a : ℂ) * (z : ℂ) = (b : ℂ) * (z : ℂ) := add_right_cancel hab
    have h2 : (a : ℂ) = (b : ℂ) := mul_right_cancel₀ (UpperHalfPlane.ne_zero z) h1
    exact Int.cast_injective h2
  have hsub : Set.range (fun m : ℤ => (m : ℂ) * (z : ℂ) + 1) ⊆ (U.roots.toFinset : Set ℂ) := by
    rintro _ ⟨m, rfl⟩
    simp [Polynomial.mem_roots hne, hU m]
  exact Set.infinite_range_of_injective hinj (hfin.subset hsub)

/-- Helper: for a `![4, 6]`-weighted homogeneous polynomial `q` of weight `k`,
`(ModularForm.evalE₄E₆ q k) z = MvPolynomial.eval ![E₄ z, E₆ z] q`. -/
private lemma evalE₄E₆_apply_eq_eval {k : ℕ} {q : MvPolynomial (Fin 2) ℂ}
    (hq : q.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℕ) k) (z : ℍ) :
    (ModularForm.evalE₄E₆ q (k : ℤ)) z = MvPolynomial.eval ![E₄ z, E₆ z] q := by
  conv_lhs => rw [q.as_sum]
  conv_rhs => rw [q.as_sum]
  rw [map_sum, DirectSum.sum_apply, map_sum]
  change (∑ d ∈ q.support, ModularForm.evalE₄E₆ (MvPolynomial.monomial d (q.coeff d)) (k : ℤ)) z =
    ∑ d ∈ q.support, MvPolynomial.eval ![E₄ z, E₆ z] (MvPolynomial.monomial d (q.coeff d))
  have hsum_apply : ∀ (s : Finset (Fin 2 →₀ ℕ))
      (f : (Fin 2 →₀ ℕ) → ModularForm (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range (k : ℤ)),
      (∑ d ∈ s, f d) z = ∑ d ∈ s, (f d) z := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  rw [hsum_apply]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : d 0 * 4 + d 1 * 6 = k := by
    have := hq (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_eq_sum] using this
  have hmon : MvPolynomial.monomial d (q.coeff d) =
      MvPolynomial.C (q.coeff d) * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, mul_assoc]
  simp only [hmon, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    ModularForm.evalE₄E₆, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_eq_smul_one]
  rw [smul_mul_assoc, one_mul, ModularForm.directSum_of_pow, ModularForm.directSum_of_pow,
    smul_mul_assoc, DirectSum.of_mul_of, DirectSum.smul_apply]
  have hk_eq : (k : ℤ) = (d 0 : ℤ) * 4 + (d 1 : ℤ) * 6 := by omega
  rw [hk_eq, DirectSum.of_eq_same]
  change q.coeff d * ((E₄.pow (d 0) z) * (E₆.pow (d 1) z)) = q.coeff d * E₄ z ^ d 0 * E₆ z ^ d 1
  simp only [ModularForm.coe_pow, Pi.pow_apply]
  ring

/-- `E₄` and `E₆` are algebraically independent as functions `ℍ → ℂ`. -/
theorem eval_E₄_E₆_injective (p : MvPolynomial (Fin 2) ℂ)
    (hp : ∀ z : ℍ, MvPolynomial.eval ![E₄ z, E₆ z] p = 0) : p = 0 := by
  rw [← MvPolynomial.sum_weightedHomogeneousComponent (![4, 6] : Fin 2 → ℕ) p]
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  set pk := MvPolynomial.weightedHomogeneousComponent (![4, 6] : Fin 2 → ℕ) k p
  have hpk_hom : pk.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℕ) k :=
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have hpk_zero : ∀ z : ℍ, MvPolynomial.eval ![E₄ z, E₆ z] pk = 0 := by
    intro z
    let U : Polynomial ℂ :=
      ∑ d ∈ p.support,
        Polynomial.C (p.coeff d * E₄ z ^ d 0 * E₆ z ^ d 1) * Polynomial.X ^ (d 0 * 4 + d 1 * 6)
    have hU_eval : ∀ m : ℤ, U.eval ((m : ℂ) * (z : ℂ) + 1) = 0 := by
      intro m
      have hpm := hp (gammaMat m • z)
      rw [p.as_sum, map_sum] at hpm
      rw [← hpm]
      change Polynomial.evalRingHom ((m : ℂ) * (z : ℂ) + 1) U = _
      simp only [U, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        E₄_gammaMat, E₆_gammaMat, mul_pow, ← pow_mul, pow_add]
      ring
    have hU0 : U = 0 := poly_eq_zero_of_eval_int_mul_add_one z U hU_eval
    have hc : U.coeff k = 0 := by rw [hU0, Polynomial.coeff_zero]
    rw [← hc]
    change MvPolynomial.eval ![E₄ z, E₆ z] pk = Polynomial.lcoeff ℂ k U
    simp only [U, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    conv_lhs => rw [pk.as_sum, map_sum]
    have hsub : pk.support ⊆ p.support := by
      intro d hd
      rw [MvPolynomial.mem_support_iff] at hd ⊢
      rw [MvPolynomial.coeff_weightedHomogeneousComponent] at hd
      split_ifs at hd with h
      · exact hd
      · exact False.elim (hd rfl)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, MvPolynomial.coeff_weightedHomogeneousComponent]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Finsupp.weight_eq_sum, Fin.sum_univ_two, nsmul_eq_mul, Nat.cast_id]
      by_cases hw : d 0 * 4 + d 1 * 6 = k
      · rw [if_pos hw, if_pos hw.symm]; ring
      · rw [if_neg hw, if_neg (Ne.symm hw)]; ring
    · intro d _ hd
      rw [MvPolynomial.mem_support_iff, not_not, MvPolynomial.coeff_weightedHomogeneousComponent] at hd
      simp only [Finsupp.weight_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, nsmul_eq_mul, Nat.cast_id] at hd
      by_cases hw : k = d 0 * 4 + d 1 * 6
      · rw [if_pos hw.symm] at hd
        rw [if_pos hw, hd]; ring
      · rw [if_neg hw]; ring
  -- Now `ModularForm.evalE₄E₆ pk = 0`, so `pk = 0` by `ModularForm.evalE₄E₆_injective`.
  have hev : ModularForm.evalE₄E₆ pk = 0 := by
    ext j : 1
    rw [DirectSum.zero_apply]
    by_cases hj : j = (k : ℤ)
    · subst hj
      ext z
      rw [evalE₄E₆_apply_eq_eval hpk_hom z, hpk_zero z]
      rfl
    · rw [pk.as_sum, map_sum, DirectSum.sum_apply]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hw : d 0 * 4 + d 1 * 6 = k := by
        have := hpk_hom (MvPolynomial.mem_support_iff.mp hd)
        simpa [Finsupp.weight_eq_sum] using this
      have hmon : MvPolynomial.monomial d (pk.coeff d) =
          MvPolynomial.C (pk.coeff d) * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, mul_assoc]
      rw [hmon, map_mul, map_mul, map_pow, map_pow, ModularForm.evalE₄E₆_X_zero,
        ModularForm.evalE₄E₆_X_one, ModularForm.evalE₄E₆, MvPolynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, DirectSum.ofPow,
        DirectSum.ofPow, smul_mul_assoc, DirectSum.of_mul_of, DirectSum.smul_apply]
      have hne : (d 0 • (4 : ℤ) + d 1 • (6 : ℤ)) ≠ j := by
        simp only [nsmul_eq_mul]; omega
      rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne), smul_zero]
  exact ModularForm.evalE₄E₆_injective (by rwa [map_zero])

/-- `E₄` and `E₆` are `1`-periodic on `ℍ`: `E₄(z + n) = E₄(z)` and `E₆(z + n) = E₆(z)`. -/
private def addNatH (z : ℍ) (n : ℕ) : ℍ :=
  ⟨(z : ℂ) + (n : ℂ), by simp [z.im_pos]⟩

private lemma E2_addNatH (z : ℍ) (n : ℕ) : E2 (addNatH z n) = E2 z := by
  induction n with
  | zero =>
    congr 1; apply UpperHalfPlane.ext; simp [addNatH]
  | succ n ih =>
    have hstep : addNatH z (n + 1) = ModularGroup.T • addNatH z n := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.modular_T_smul]
      simp [addNatH]; ring
    rw [hstep, EisensteinSeries.E2_T_smul, ih]

private lemma E₄_addNatH (z : ℍ) (n : ℕ) : E₄ (addNatH z n) = E₄ z := by
  induction n with
  | zero =>
    congr 1; apply UpperHalfPlane.ext; simp [addNatH]
  | succ n ih =>
    have hstep : addNatH z (n + 1) = ModularGroup.T • addNatH z n := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.modular_T_smul]
      simp [addNatH]; ring
    have hT := congrFun (E₄.slash_action_eq' ModularGroup.T ⟨ModularGroup.T, rfl⟩) (addNatH z n)
    change (⇑E₄ ∣[(4 : ℤ)] ModularGroup.T) (addNatH z n) = E₄ (addNatH z n) at hT
    rw [ModularForm.SL_slash_apply] at hT
    have hden : UpperHalfPlane.denom ModularGroup.T (addNatH z n) = 1 := by
      simp [UpperHalfPlane.denom, ModularGroup.T]
    rw [hden, one_zpow, mul_one] at hT
    rw [hstep, hT, ih]

private lemma E₆_addNatH (z : ℍ) (n : ℕ) : E₆ (addNatH z n) = E₆ z := by
  induction n with
  | zero =>
    congr 1; apply UpperHalfPlane.ext; simp [addNatH]
  | succ n ih =>
    have hstep : addNatH z (n + 1) = ModularGroup.T • addNatH z n := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.modular_T_smul]
      simp [addNatH]; ring
    have hT := congrFun (E₆.slash_action_eq' ModularGroup.T ⟨ModularGroup.T, rfl⟩) (addNatH z n)
    change (⇑E₆ ∣[(6 : ℤ)] ModularGroup.T) (addNatH z n) = E₆ (addNatH z n) at hT
    rw [ModularForm.SL_slash_apply] at hT
    have hden : UpperHalfPlane.denom ModularGroup.T (addNatH z n) = 1 := by
      simp [UpperHalfPlane.denom, ModularGroup.T]
    rw [hden, one_zpow, mul_one] at hT
    rw [hstep, hT, ih]

/-- `E2`, `E₄`, `E₆` are algebraically independent as functions `ℍ → ℂ`. -/
theorem eval_E2_E₄_E₆_injective (F : MvPolynomial (Fin 3) ℂ)
    (hF : ∀ z : ℍ, MvPolynomial.eval ![E2 z, E₄ z, E₆ z] F = 0) : F = 0 := by
  by_contra hF0
  let w : Fin 3 → ℕ := ![2, 4, 6]
  have hsupp_ne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF0
  let K : ℕ := F.support.sup (Finsupp.weight w)
  let FK : MvPolynomial (Fin 3) ℂ := MvPolynomial.weightedHomogeneousComponent w K F
  have hFK_ne : FK ≠ 0 := by
    obtain ⟨d0, hd0, hmax⟩ := Finset.exists_mem_eq_sup F.support hsupp_ne (Finsupp.weight w)
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 3) ℂ => p.coeff d0) h0
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos hmax.symm,
      AddMonoidAlgebra.coeff_zero] at hc
    exact (MvPolynomial.mem_support_iff.mp hd0) hc
  -- Step 1: For every `z : ℍ`, `FK (E2 z + alphaDefect z, E₄ z, E₆ z) = 0`.
  have hFK_shift : ∀ z : ℍ, MvPolynomial.eval ![E2 z + alphaDefect z, E₄ z, E₆ z] FK = 0 := by
    intro z
    let phi : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval ![
        Polynomial.C (E2 z + alphaDefect z) * Polynomial.X ^ 2 - Polynomial.C (alphaDefect z) * Polynomial.X,
        Polynomial.C (E₄ z) * Polynomial.X ^ 4,
        Polynomial.C (E₆ z) * Polynomial.X ^ 6]
    let U : Polynomial ℂ := phi F
    have hU_eval : ∀ m : ℤ, U.eval ((m : ℂ) * (z : ℂ) + 1) = 0 := by
      intro m
      have hev : Polynomial.aeval ((m : ℂ) * (z : ℂ) + 1) (phi F) =
          MvPolynomial.eval ![E2 (gammaMat m • z), E₄ (gammaMat m • z), E₆ (gammaMat m • z)] F := by
        rw [← AlgHom.comp_apply]
        change (Polynomial.aeval _ |>.comp phi) F = MvPolynomial.aeval _ F
        congr 1
        ext i
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
        match i with
        | 0 =>
          simp only [phi, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_sub, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
          rw [E2_gammaMat]; ring
        | 1 =>
          simp only [phi, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
            Matrix.head_cons, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
          rw [E₄_gammaMat]; ring
        | 2 =>
          simp only [phi, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
          rw [E₆_gammaMat]; ring
      simpa [U, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hev.trans (hF (gammaMat m • z))
    have hU0 : U = 0 := poly_eq_zero_of_eval_int_mul_add_one z U hU_eval
    have hUc : U.coeff K = 0 := by rw [hU0, Polynomial.coeff_zero]
    rw [← hUc]
    -- Compute `U.coeff K`: each monomial `d` contributes only if `weight w d = K`.
    have hbase_deg : (Polynomial.C (E2 z + alphaDefect z) * Polynomial.X ^ 2 -
        Polynomial.C (alphaDefect z) * Polynomial.X).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_C_mul_X_pow_le _ 2
      · rw [← pow_one Polynomial.X]
        exact (Polynomial.natDegree_C_mul_X_pow_le _ 1).trans (by omega)
    have hpow_deg : ∀ n : ℕ, ((Polynomial.C (E2 z + alphaDefect z) * Polynomial.X ^ 2 -
        Polynomial.C (alphaDefect z) * Polynomial.X) ^ n).natDegree ≤ 2 * n := fun n => by
      refine (Polynomial.natDegree_pow_le).trans ?_
      calc n * _ ≤ n * 2 := Nat.mul_le_mul_left _ hbase_deg
        _ = 2 * n := by ring
    have hpow_top : ∀ n : ℕ, ((Polynomial.C (E2 z + alphaDefect z) * Polynomial.X ^ 2 -
        Polynomial.C (alphaDefect z) * Polynomial.X) ^ n).coeff (2 * n) =
        (E2 z + alphaDefect z) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ, mul_sub, Polynomial.coeff_sub]
        have hterm1 : (((Polynomial.C (E2 z + alphaDefect z) * Polynomial.X ^ 2 -
            Polynomial.C (alphaDefect z) * Polynomial.X) ^ n) *
            (Polynomial.C (E2 z + alphaDefect z) * Polynomial.X ^ 2)).coeff (2 * (n + 1)) =
            (E2 z + alphaDefect z) ^ (n + 1) := by
          rw [← mul_assoc, show 2 * (n + 1) = 2 * n + 2 by omega, Polynomial.coeff_mul_X_pow,
            Polynomial.coeff_mul_C, ihn, pow_succ]
        have hterm2 : (((Polynomial.C (E2 z + alphaDefect z) * Polynomial.X ^ 2 -
            Polynomial.C (alphaDefect z) * Polynomial.X) ^ n) *
            (Polynomial.C (alphaDefect z) * Polynomial.X)).coeff (2 * (n + 1)) = 0 := by
          rw [← mul_assoc, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Polynomial.coeff_mul_X,
            Polynomial.coeff_mul_C,
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hpow_deg n) (by omega)), zero_mul]
        rw [hterm1, hterm2, sub_zero]
    have hphi_mon : ∀ d : Fin 3 →₀ ℕ,
        (phi (MvPolynomial.monomial d (F.coeff d))).coeff K =
          if Finsupp.weight w d = K then
            F.coeff d * (E2 z + alphaDefect z) ^ d 0 * E₄ z ^ d 1 * E₆ z ^ d 2
          else 0 := by
      intro d
      by_cases hd : d ∈ F.support
      · have hdK : Finsupp.weight w d ≤ K := Finset.le_sup (f := Finsupp.weight w) hd
        have hw_eq : Finsupp.weight w d = 2 * d 0 + 4 * d 1 + 6 * d 2 := by
          simp [Finsupp.weight_eq_sum, Fin.sum_univ_three, w]; ring
        have hmon : MvPolynomial.monomial d (F.coeff d) =
            MvPolynomial.C (F.coeff d) * MvPolynomial.X 0 ^ d 0 *
            MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2 := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_three]
          ring
        rw [hmon, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
        simp only [phi, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Algebra.algebraMap_eq_smul_one]
        set p0 : Polynomial ℂ :=
          (Polynomial.C (E2 z + alphaDefect z) * Polynomial.X ^ 2 -
            Polynomial.C (alphaDefect z) * Polynomial.X) ^ d 0
        have hp0_deg : p0.natDegree ≤ 2 * d 0 := hpow_deg (d 0)
        have hp0_top : p0.coeff (2 * d 0) = (E2 z + alphaDefect z) ^ d 0 := hpow_top (d 0)
        have hrearr : (F.coeff d • (1 : Polynomial ℂ)) * p0 *
            (Polynomial.C (E₄ z) * Polynomial.X ^ 4) ^ d 1 *
            (Polynomial.C (E₆ z) * Polynomial.X ^ 6) ^ d 2 =
            Polynomial.C (F.coeff d * E₄ z ^ d 1 * E₆ z ^ d 2) *
              (p0 * Polynomial.X ^ (4 * d 1 + 6 * d 2)) := by
          rw [mul_pow, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← pow_mul, ← pow_mul,
            pow_add, Polynomial.smul_eq_C_mul, mul_one, map_mul, map_mul]
          ring
        rw [hrearr, Polynomial.coeff_C_mul]
        split_ifs with hEq
        · have hK : K = 2 * d 0 + (4 * d 1 + 6 * d 2) := by omega
          rw [hK, Polynomial.coeff_mul_X_pow, hp0_top]
          ring
        · have hlt : 2 * d 0 + (4 * d 1 + 6 * d 2) < K := by omega
          have hdeg : (p0 * Polynomial.X ^ (4 * d 1 + 6 * d 2)).natDegree < K := by
            refine lt_of_le_of_lt (Polynomial.natDegree_mul_le) ?_
            rw [Polynomial.natDegree_X_pow]
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
      · rw [MvPolynomial.mem_support_iff, not_not] at hd
        simp [hd]
    calc MvPolynomial.eval ![E2 z + alphaDefect z, E₄ z, E₆ z] FK
        = ∑ d ∈ FK.support, FK.coeff d * (E2 z + alphaDefect z) ^ d 0 * E₄ z ^ d 1 * E₆ z ^ d 2 := by
          conv_lhs => rw [FK.as_sum, map_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          ring
      _ = ∑ d ∈ F.support,
            (if Finsupp.weight w d = K then
              F.coeff d * (E2 z + alphaDefect z) ^ d 0 * E₄ z ^ d 1 * E₆ z ^ d 2 else 0) := by
          have hsub : FK.support ⊆ F.support := by
            intro d hd
            rw [MvPolynomial.mem_support_iff] at hd ⊢
            rw [MvPolynomial.coeff_weightedHomogeneousComponent] at hd
            split_ifs at hd with h
            · exact hd
            · exact False.elim (hd rfl)
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun d _ => ?_
            rw [MvPolynomial.coeff_weightedHomogeneousComponent]
            split_ifs with h <;> simp
          · intro d _ hd
            rw [MvPolynomial.mem_support_iff, not_not, MvPolynomial.coeff_weightedHomogeneousComponent] at hd
            split_ifs with h
            · rw [if_pos h] at hd; simp [hd]
            · rfl
      _ = (phi F).coeff K := by
          change _ = Polynomial.lcoeff ℂ K (phi F)
          conv_rhs => rw [F.as_sum, map_sum, map_sum]
          exact Finset.sum_congr rfl fun d _ => (hphi_mon d).symm
  -- Step 2: By 1-periodicity of `E2, E₄, E₆` and injectivity of `n ↦ alphaDefect (z + n)`,
  -- `FK(T, E₄ z, E₆ z) = 0` identically as a polynomial in `T` for every `z : ℍ`.
  have hFK_poly : ∀ z : ℍ,
      MvPolynomial.aeval ![Polynomial.X, Polynomial.C (E₄ z), Polynomial.C (E₆ z)] FK = (0 : Polynomial ℂ) := by
    intro z
    set V : Polynomial ℂ :=
      MvPolynomial.aeval ![Polynomial.X, Polynomial.C (E₄ z), Polynomial.C (E₆ z)] FK
    have hV_roots : ∀ n : ℕ, V.eval (E2 z + alphaDefect (addNatH z n)) = 0 := by
      intro n
      have h1 : V.eval (E2 z + alphaDefect (addNatH z n)) =
          MvPolynomial.eval ![E2 (addNatH z n) + alphaDefect (addNatH z n),
            E₄ (addNatH z n), E₆ (addNatH z n)] FK := by
        rw [E2_addNatH, E₄_addNatH, E₆_addNatH]
        change Polynomial.aeval _ (MvPolynomial.aeval _ FK) = MvPolynomial.aeval _ FK
        rw [← AlgHom.comp_apply]
        congr 1; ext i; fin_cases i <;> simp
      rw [h1]
      exact hFK_shift (addNatH z n)
    by_contra hV0
    have hfin : (V.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    have hinj : Function.Injective (fun n : ℕ => E2 z + alphaDefect (addNatH z n)) := by
      intro a b hab
      have h1 := add_left_cancel hab
      unfold alphaDefect at h1
      have h2 := neg_inj.mp h1
      have h6I : (6 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have ha : ((addNatH z a : ℂ)) ≠ 0 := UpperHalfPlane.ne_zero _
      have hb : ((addNatH z b : ℂ)) ≠ 0 := UpperHalfPlane.ne_zero _
      have h3 : (Real.pi : ℂ) * (addNatH z a : ℂ) = (Real.pi : ℂ) * (addNatH z b : ℂ) := by
        have := div_eq_div_iff (mul_ne_zero hpi ha) (mul_ne_zero hpi hb) |>.mp h2
        exact (mul_left_cancel₀ h6I this).symm
      have h4 : (addNatH z a : ℂ) = (addNatH z b : ℂ) := mul_left_cancel₀ hpi h3
      simp only [addNatH, UpperHalfPlane.coe_mk] at h4
      exact Nat.cast_injective (add_left_cancel h4)
    have hsub : Set.range (fun n : ℕ => E2 z + alphaDefect (addNatH z n)) ⊆ (V.roots.toFinset : Set ℂ) := by
      rintro _ ⟨n, rfl⟩
      simp [Polynomial.mem_roots hV0, hV_roots n]
    exact Set.infinite_range_of_injective hinj (hfin.subset hsub)
  -- Step 3: Every `X 0 ^ j`-coefficient of `FK` vanishes on `(E₄ z, E₆ z)` for all `z : ℍ`,
  -- hence is `0` by `eval_E₄_E₆_injective`, giving `FK = 0`, contradiction!
  apply hFK_ne
  ext d
  rw [MvPolynomial.coeff_zero]
  let j : ℕ := d 0
  let Gj : MvPolynomial (Fin 2) ℂ :=
    ∑ e ∈ FK.support.filter (fun e => e 0 = j),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![e 1, e 2]) (FK.coeff e)
  have hGj_zero : ∀ z : ℍ, MvPolynomial.eval ![E₄ z, E₆ z] Gj = 0 := by
    intro z
    have hcoeff := congrArg (fun P : Polynomial ℂ => P.coeff j) (hFK_poly z)
    rw [Polynomial.coeff_zero] at hcoeff
    rw [← hcoeff]
    change MvPolynomial.eval ![E₄ z, E₆ z] Gj = Polynomial.lcoeff ℂ j _
    conv_rhs => rw [FK.as_sum, map_sum, map_sum]
    have hmon_eval : ∀ e : Fin 3 →₀ ℕ,
        Polynomial.lcoeff ℂ j (MvPolynomial.aeval ![Polynomial.X, Polynomial.C (E₄ z), Polynomial.C (E₆ z)]
          (MvPolynomial.monomial e (FK.coeff e))) =
        if e 0 = j then FK.coeff e * E₄ z ^ e 1 * E₆ z ^ e 2 else 0 := by
      intro e
      rw [Polynomial.lcoeff_apply, MvPolynomial.aeval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Algebra.algebraMap_eq_smul_one,
        Polynomial.smul_eq_C_mul, mul_one, ← Polynomial.C_pow, ← map_mul]
      have hre : Polynomial.C (FK.coeff e) * (Polynomial.X ^ e 0 * Polynomial.C (E₄ z ^ e 1) * Polynomial.C (E₆ z ^ e 2)) =
          Polynomial.C (FK.coeff e * E₄ z ^ e 1 * E₆ z ^ e 2) * Polynomial.X ^ e 0 := by
        rw [map_mul, map_mul]; ring
      rw [hre, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : e 0 = j
      · rw [if_pos h.symm, if_pos h]; ring
      · rw [if_neg (Ne.symm h), if_neg h]; ring
    simp_rw [hmon_eval]
    rw [← Finset.sum_filter, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp [mul_assoc]
  have hGj0 : Gj = 0 := eval_E₄_E₆_injective Gj hGj_zero
  by_cases hd : d ∈ FK.support
  · let d2 : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![d 1, d 2]
    change FK.coeff d = 0
    have hc : Gj.coeff d2 = 0 := by rw [hGj0]; simp
    rw [← hc]
    simp only [Gj, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single d]
    · simp [d2]
    · intro e he hne
      rw [Finset.mem_filter] at he
      rw [if_neg]
      intro heq
      apply hne
      ext i
      fin_cases i
      · exact he.2
      · simpa [d2] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
      · simpa [d2] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨hd, rfl⟩))
  · exact MvPolynomial.notMem_support_iff.mp hd

/-- Lift of `Pser, Qser, Rser` to `PowerSeries ℂ`. -/
def PserC : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) Pser
def QserC : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) Qser
def RserC : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) Rser

/-- Evaluation of a 3-variable polynomial at `(PserC, QserC, RserC)`. -/
def evalSer3 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] PowerSeries ℂ :=
  MvPolynomial.aeval ![PserC, QserC, RserC]

/-- Evaluation of a 4-variable polynomial at `(X, PserC, QserC, RserC)`. -/
def evalSer4 : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] PowerSeries ℂ :=
  MvPolynomial.aeval ![PowerSeries.X, PserC, QserC, RserC]

/-- Helper: `evalSer3 G` matches the Taylor series of `q ↦ eval ![Pfun q, Qfun q, Rfun q] G` on `‖q‖ < 1`. -/
lemma hasFPowerSeriesOnBall_evalSer3 (G : MvPolynomial (Fin 3) ℂ) :
    HasFPowerSeriesOnBall (fun q => MvPolynomial.eval ![Pfun q, Qfun q, Rfun q] G)
      (FormalMultilinearSeries.ofScalars ℂ fun n => PowerSeries.coeff n (evalSer3 G)) 0 1 := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    have hconst : HasFPowerSeriesOnBall (fun _ : ℂ => a)
        (FormalMultilinearSeries.ofScalars ℂ fun n => if n = 0 then a else 0) 0 1 := by
      refine ⟨?_, zero_lt_one, fun {y} _ => ?_⟩
      · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
        obtain ⟨r', _, rfl⟩ : ∃ r' : NNReal, (r' : ℝ) < 1 ∧ (r' : ENNReal) = r :=
          ⟨r.toNNReal, by exact_mod_cast ENNReal.toNNReal_lt_of_lt_coe hr,
            ENNReal.coe_toNNReal (ne_top_of_lt hr)⟩
        refine FormalMultilinearSeries.le_radius_of_bound _ ‖a‖ fun n => ?_
        have hn : ‖FormalMultilinearSeries.ofScalars ℂ (fun m => if m = 0 then a else 0) n‖ =
            ‖if n = 0 then a else 0‖ := by
          rw [FormalMultilinearSeries.ofScalars, norm_smul]
          have h1 : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ‖ = 1 := by
            apply le_antisymm
            · refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => by
                simp [List.prod_ofFn]
            · have h := ContinuousMultilinearMap.le_opNorm
                (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ) (fun _ => (1 : ℂ))
              simpa using h
          rw [h1, mul_one]
        rw [hn]
        rcases n with _ | n <;> simp
      · have h0 : HasSum (fun n : ℕ => if n = 0 then a else 0) a := hasSum_ite_eq 0 a
        refine h0.congr_fun fun n => ?_
        rcases n with _ | n <;> simp [FormalMultilinearSeries.ofScalars_apply_eq]
    convert hconst using 1
    · funext q; simp
    · ext n
      simp only [evalSer3, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        FormalMultilinearSeries.ofScalars]
      congr 1
      rcases n with _ | n <;> simp [PowerSeries.coeff_C]
  | add p q hp hq =>
    have hadd := hp.add hq
    convert hadd using 1
    · funext w; simp
    · ext n
      simp [map_add]
  | mul_X p i hp =>
    have hXi : HasFPowerSeriesOnBall (fun q => (![Pfun q, Qfun q, Rfun q] i))
        (FormalMultilinearSeries.ofScalars ℂ fun n => PowerSeries.coeff n (evalSer3 (MvPolynomial.X i))) 0 1 := by
      fin_cases i
      · simpa [evalSer3, PserC] using hasFPowerSeriesOnBall_Pfun
      · simpa [evalSer3, QserC] using hasFPowerSeriesOnBall_Qfun
      · simpa [evalSer3, RserC] using hasFPowerSeriesOnBall_Rfun
    have hmul := hasFPowerSeriesOnBall_mul_scalars hp hXi
    convert hmul using 1
    · funext w; simp
    · ext n
      simp [map_mul, PowerSeries.coeff_mul]

/-- `PserC, QserC, RserC` are algebraically independent over `ℂ` in `PowerSeries ℂ`. -/
theorem evalSer3_injective : Function.Injective evalSer3 := by
  rw [injective_iff_map_eq_zero]
  intro G hG
  apply eval_E2_E₄_E₆_injective
  intro z
  rw [← Pfun_eq_E2 z, ← Qfun_eq_E₄ z, ← Rfun_eq_E₆ z]
  have hps := hasFPowerSeriesOnBall_evalSer3 G
  have hq : Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact_mod_cast norm_cexp_two_pi_I_lt_one z
  have hsum := hps.hasSum hq
  rw [zero_add] at hsum
  have hzero : (fun n : ℕ =>
      (FormalMultilinearSeries.ofScalars ℂ (fun m => PowerSeries.coeff m (evalSer3 G)) n)
        (fun _ => Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)))) = 0 := by
    funext n
    simp [hG]
  rw [hzero] at hsum
  exact hsum.unique hasSum_zero

/-- The Ramanujan derivation `DRam` on `MvPolynomial (Fin 3) ℂ`:
`DRam X0 = (X0^2 - X1) / 12`, `DRam X1 = (X0*X1 - X2) / 3`, `DRam X2 = (X0*X2 - X1^2) / 2`. -/
def DRam : Derivation ℂ (MvPolynomial (Fin 3) ℂ) (MvPolynomial (Fin 3) ℂ) :=
  MvPolynomial.mkDerivation ℂ
    ![(MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) * MvPolynomial.C ((12 : ℂ)⁻¹),
      (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2) * MvPolynomial.C ((3 : ℂ)⁻¹),
      (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2) * MvPolynomial.C ((2 : ℂ)⁻¹)]

lemma DRam_X0 :
    DRam (MvPolynomial.X 0) = (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) * MvPolynomial.C ((12 : ℂ)⁻¹) := by
  simp [DRam]

lemma DRam_X1 :
    DRam (MvPolynomial.X 1) = (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2) * MvPolynomial.C ((3 : ℂ)⁻¹) := by
  simp [DRam]

lemma DRam_X2 :
    DRam (MvPolynomial.X 2) = (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2) * MvPolynomial.C ((2 : ℂ)⁻¹) := by
  simp [DRam]

/-- `thetaOp` is a `ℂ`-derivation on `PowerSeries ℂ`. -/
lemma thetaOp_add {R : Type*} [CommRing R] (f g : PowerSeries R) :
    thetaOp (f + g) = thetaOp f + thetaOp g := by
  ext n; simp [thetaOp, mul_add]

lemma thetaOp_smul {R : Type*} [CommRing R] (c : R) (f : PowerSeries R) :
    thetaOp (c • f) = c • thetaOp f := by
  ext n; simp [thetaOp, mul_left_comm]

lemma thetaOp_C {R : Type*} [CommRing R] (c : R) : thetaOp (PowerSeries.C c) = 0 := by
  ext n; rcases n with _ | n <;> simp [thetaOp, PowerSeries.coeff_C]

lemma thetaOp_X {R : Type*} [CommRing R] : thetaOp (PowerSeries.X : PowerSeries R) = PowerSeries.X := by
  ext n; rcases n with _ | n
  · simp [thetaOp]
  · rcases n with _ | n <;> simp [thetaOp, PowerSeries.coeff_X]

lemma thetaOp_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    thetaOp (f * g) = thetaOp f * g + f * thetaOp g := by
  ext n
  simp only [thetaOp, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]
  push_cast
  ring

lemma thetaOp_PserC : thetaOp PserC = (PserC ^ 2 - QserC) * PowerSeries.C ((12 : ℂ)⁻¹) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℂ)) ramanujan_ode_Pser
  have h12 : (12 : PowerSeries ℂ) * thetaOp PserC = PserC ^ 2 - QserC := by
    have hmap : PowerSeries.map (Int.castRingHom ℂ) (thetaOp Pser) = thetaOp PserC := by
      ext n; simp [thetaOp, PserC]
    simpa [PserC, QserC, hmap, map_ofNat] using h
  rw [← h12]
  have h12C : (12 : PowerSeries ℂ) = PowerSeries.C (12 : ℂ) := (map_ofNat PowerSeries.C 12).symm
  rw [h12C, mul_comm (PowerSeries.C 12), mul_assoc, ← map_mul]
  norm_num

lemma thetaOp_QserC : thetaOp QserC = (PserC * QserC - RserC) * PowerSeries.C ((3 : ℂ)⁻¹) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℂ)) ramanujan_ode_Qser
  have h3 : (3 : PowerSeries ℂ) * thetaOp QserC = PserC * QserC - RserC := by
    have hmap : PowerSeries.map (Int.castRingHom ℂ) (thetaOp Qser) = thetaOp QserC := by
      ext n; simp [thetaOp, QserC]
    simpa [PserC, QserC, RserC, hmap, map_ofNat] using h
  rw [← h3]
  have h3C : (3 : PowerSeries ℂ) = PowerSeries.C (3 : ℂ) := (map_ofNat PowerSeries.C 3).symm
  rw [h3C, mul_comm (PowerSeries.C 3), mul_assoc, ← map_mul]
  norm_num

lemma thetaOp_RserC : thetaOp RserC = (PserC * RserC - QserC ^ 2) * PowerSeries.C ((2 : ℂ)⁻¹) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℂ)) ramanujan_ode_Rser
  have h2 : (2 : PowerSeries ℂ) * thetaOp RserC = PserC * RserC - QserC ^ 2 := by
    have hmap : PowerSeries.map (Int.castRingHom ℂ) (thetaOp Rser) = thetaOp RserC := by
      ext n; simp [thetaOp, RserC]
    simpa [PserC, QserC, RserC, hmap, map_ofNat] using h
  rw [← h2]
  have h2C : (2 : PowerSeries ℂ) = PowerSeries.C (2 : ℂ) := (map_ofNat PowerSeries.C 2).symm
  rw [h2C, mul_comm (PowerSeries.C 2), mul_assoc, ← map_mul]
  norm_num

lemma evalSer3_DRam (f : MvPolynomial (Fin 3) ℂ) :
    evalSer3 (DRam f) = thetaOp (evalSer3 f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [evalSer3, thetaOp_C]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, thetaOp_add, hp, hq]
  | mul_X p i hp =>
    have hXi : evalSer3 (DRam (MvPolynomial.X i)) = thetaOp (evalSer3 (MvPolynomial.X i)) := by
      have h0 : evalSer3 (MvPolynomial.X 0) = PserC := MvPolynomial.aeval_X _ 0
      have h1 : evalSer3 (MvPolynomial.X 1) = QserC := MvPolynomial.aeval_X _ 1
      have h2 : evalSer3 (MvPolynomial.X 2) = RserC := MvPolynomial.aeval_X _ 2
      have hC : ∀ a : ℂ, evalSer3 (MvPolynomial.C a) = PowerSeries.C a := fun a => by
        rw [evalSer3, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          PowerSeries.smul_eq_C_mul, mul_one]
      match i with
      | 0 => rw [DRam_X0, map_mul, map_sub, map_pow, h0, h1, hC, thetaOp_PserC]
      | 1 => rw [DRam_X1, map_mul, map_sub, map_mul, h0, h1, h2, hC, thetaOp_QserC]
      | 2 => rw [DRam_X2, map_mul, map_sub, map_mul, map_pow, h0, h1, h2, hC, thetaOp_RserC]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      thetaOp_mul, hp, hXi]
    ring

/-- `DRam` strictly raises `![2, 4, 6]`-weight by `+2` on weighted homogeneous polynomials. -/
lemma DRam_isWeightedHomogeneous {f : MvPolynomial (Fin 3) ℂ} {k : ℕ}
    (hf : f.IsWeightedHomogeneous (![2, 4, 6] : Fin 3 → ℕ) k) :
    (DRam f).IsWeightedHomogeneous (![2, 4, 6] : Fin 3 → ℕ) (k + 2) := by
  have hX : ∀ i : Fin 3, (DRam (MvPolynomial.X i)).IsWeightedHomogeneous (![2, 4, 6] : Fin 3 → ℕ)
      ((![2, 4, 6] : Fin 3 → ℕ) i + 2) := by
    intro i
    fin_cases i
    · change (DRam (MvPolynomial.X 0)).IsWeightedHomogeneous (![2, 4, 6] : Fin 3 → ℕ) (2 + 2)
      rw [DRam_X0]
      refine ((MvPolynomial.isWeightedHomogeneous_X ℂ _ 0).pow 2 |>.sub
        (MvPolynomial.isWeightedHomogeneous_X ℂ _ 1)).mul (MvPolynomial.isWeightedHomogeneous_C _ _)
    · change (DRam (MvPolynomial.X 1)).IsWeightedHomogeneous (![2, 4, 6] : Fin 3 → ℕ) (4 + 2)
      rw [DRam_X1]
      refine (((MvPolynomial.isWeightedHomogeneous_X ℂ _ 0).mul
        (MvPolynomial.isWeightedHomogeneous_X ℂ _ 1)).sub
        (MvPolynomial.isWeightedHomogeneous_X ℂ _ 2)).mul (MvPolynomial.isWeightedHomogeneous_C _ _)
    · change (DRam (MvPolynomial.X 2)).IsWeightedHomogeneous (![2, 4, 6] : Fin 3 → ℕ) (6 + 2)
      rw [DRam_X2]
      refine (((MvPolynomial.isWeightedHomogeneous_X ℂ _ 0).mul
        (MvPolynomial.isWeightedHomogeneous_X ℂ _ 2)).sub
        ((MvPolynomial.isWeightedHomogeneous_X ℂ _ 1).pow 2)).mul (MvPolynomial.isWeightedHomogeneous_C _ _)
  rw [f.as_sum, map_sum]
  refine (MvPolynomial.weightedHomogeneousSubmodule ℂ (![2, 4, 6] : Fin 3 → ℕ) (k + 2)).sum_mem
    fun d hd => ?_
  have hdw : Finsupp.weight (![2, 4, 6] : Fin 3 → ℕ) d = k := hf (MvPolynomial.mem_support_iff.mp hd)
  have hmon : MvPolynomial.monomial d (f.coeff d) =
      f.coeff d • (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three, MvPolynomial.C_mul', mul_assoc]
  rw [hmon, DRam.map_smul]
  refine (MvPolynomial.weightedHomogeneousSubmodule ℂ (![2, 4, 6] : Fin 3 → ℕ) (k + 2)).smul_mem _ ?_
  have hpow_hom : ∀ (i : Fin 3) (m : ℕ),
      (DRam (MvPolynomial.X i ^ m)).IsWeightedHomogeneous (![2, 4, 6] : Fin 3 → ℕ)
        (m * (![2, 4, 6] : Fin 3 → ℕ) i + 2) := by
    intro i m
    induction m with
    | zero =>
      simp only [pow_zero, Derivation.map_one_eq_zero, zero_mul, zero_add]
      exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
    | succ m ihm =>
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have h1 : (MvPolynomial.X i ^ m * DRam (MvPolynomial.X i)).IsWeightedHomogeneous
          (![2, 4, 6] : Fin 3 → ℕ) ((m + 1) * (![2, 4, 6] : Fin 3 → ℕ) i + 2) := by
        have := ((MvPolynomial.isWeightedHomogeneous_X ℂ (![2, 4, 6] : Fin 3 → ℕ) i).pow m).mul (hX i)
        simpa [add_mul, add_assoc] using this
      have h2 : (MvPolynomial.X i * DRam (MvPolynomial.X i ^ m)).IsWeightedHomogeneous
          (![2, 4, 6] : Fin 3 → ℕ) ((m + 1) * (![2, 4, 6] : Fin 3 → ℕ) i + 2) := by
        have := (MvPolynomial.isWeightedHomogeneous_X ℂ (![2, 4, 6] : Fin 3 → ℕ) i).mul ihm
        simpa [add_mul, add_assoc, add_left_comm, add_comm] using this
      exact h1.add h2
  have hw01 : Finsupp.weight (![2, 4, 6] : Fin 3 → ℕ) d = d 0 * 2 + d 1 * 4 + d 2 * 6 := by
    simp [Finsupp.weight_eq_sum, Fin.sum_univ_three]
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_add]
  have hA : (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * DRam (MvPolynomial.X 2 ^ d 2)).IsWeightedHomogeneous
      (![2, 4, 6] : Fin 3 → ℕ) (k + 2) := by
    have := (((MvPolynomial.isWeightedHomogeneous_X ℂ (![2, 4, 6] : Fin 3 → ℕ) 0).pow (d 0)).mul
      ((MvPolynomial.isWeightedHomogeneous_X ℂ (![2, 4, 6] : Fin 3 → ℕ) 1).pow (d 1))).mul (hpow_hom 2 (d 2))
    convert this using 1
    simp only [nsmul_eq_mul, Nat.cast_id, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    omega
  have hB : (MvPolynomial.X 2 ^ d 2 * (MvPolynomial.X 0 ^ d 0 * DRam (MvPolynomial.X 1 ^ d 1))).IsWeightedHomogeneous
      (![2, 4, 6] : Fin 3 → ℕ) (k + 2) := by
    have := ((MvPolynomial.isWeightedHomogeneous_X ℂ (![2, 4, 6] : Fin 3 → ℕ) 2).pow (d 2)).mul
      (((MvPolynomial.isWeightedHomogeneous_X ℂ (![2, 4, 6] : Fin 3 → ℕ) 0).pow (d 0)).mul (hpow_hom 1 (d 1)))
    convert this using 1
    simp only [nsmul_eq_mul, Nat.cast_id, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    omega
  have hC : (MvPolynomial.X 2 ^ d 2 * (MvPolynomial.X 1 ^ d 1 * DRam (MvPolynomial.X 0 ^ d 0))).IsWeightedHomogeneous
      (![2, 4, 6] : Fin 3 → ℕ) (k + 2) := by
    have := ((MvPolynomial.isWeightedHomogeneous_X ℂ (![2, 4, 6] : Fin 3 → ℕ) 2).pow (d 2)).mul
      (((MvPolynomial.isWeightedHomogeneous_X ℂ (![2, 4, 6] : Fin 3 → ℕ) 1).pow (d 1)).mul (hpow_hom 0 (d 0)))
    convert this using 1
    simp only [nsmul_eq_mul, Nat.cast_id, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    omega
  exact hA.add (hB.add hC)

/-- Purely algebraic lemma: for nonzero `f, g ∈ ℂ[x₁, x₂, x₃]` and `d ≥ 1`,
`d • (f * g) ≠ g * DRam f - f * DRam g`. -/
lemma nat_smul_mul_ne_sub_DRam {f g : MvPolynomial (Fin 3) ℂ} (hf : f ≠ 0) (hg : g ≠ 0)
    {d : ℕ} (hd : 0 < d) :
    (d : ℂ) • (f * g) ≠ g * DRam f - f * DRam g := by
  intro heq
  let w : Fin 3 → ℕ := ![2, 4, 6]
  obtain ⟨e1, he1, hmin1⟩ := Finset.exists_min_image f.support (Finsupp.weight w)
    (MvPolynomial.support_nonempty.mpr hf)
  obtain ⟨e2, he2, hmin2⟩ := Finset.exists_min_image g.support (Finsupp.weight w)
    (MvPolynomial.support_nonempty.mpr hg)
  let w1 := Finsupp.weight w e1
  let w2 := Finsupp.weight w e2
  have hcomp := congrArg (MvPolynomial.weightedHomogeneousComponent w (w1 + w2)) heq
  have hfg_comp : MvPolynomial.weightedHomogeneousComponent w (w1 + w2) (f * g) =
      MvPolynomial.weightedHomogeneousComponent w w1 f *
      MvPolynomial.weightedHomogeneousComponent w w2 g := by
    ext e
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with hew
    · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [MvPolynomial.coeff_weightedHomogeneousComponent,
        MvPolynomial.coeff_weightedHomogeneousComponent]
      have hsumw : Finsupp.weight w p.1 + Finsupp.weight w p.2 = w1 + w2 := by
        rw [← map_add, hp, hew]
      by_cases hp1 : p.1 ∈ f.support
      · by_cases hp2 : p.2 ∈ g.support
        · have h1 := hmin1 p.1 hp1
          have h2 := hmin2 p.2 hp2
          have heq1 : Finsupp.weight w p.1 = w1 := by omega
          have heq2 : Finsupp.weight w p.2 = w2 := by omega
          simp [heq1, heq2]
        · rw [MvPolynomial.mem_support_iff, not_not] at hp2
          simp [hp2]
      · rw [MvPolynomial.mem_support_iff, not_not] at hp1
        simp [hp1]
    · symm
      have hhom := (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := w) w1 f).mul
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := w) w2 g)
      by_contra hne
      exact hew (hhom hne)
  -- RHS has ALL monomials of weight ≥ w1 + w2 + 2, so its weight-(w1 + w2) component is 0!
  have hDRam_min : ∀ (p : MvPolynomial (Fin 3) ℂ) (m : ℕ),
      (∀ e ∈ p.support, m ≤ Finsupp.weight w e) →
      ∀ e ∈ (DRam p).support, m + 2 ≤ Finsupp.weight w e := by
    intro p m hp e he
    let M : ℕ := p.support.sup (Finsupp.weight w) + 1
    have hp_sum : p = ∑ k ∈ Finset.range M, MvPolynomial.weightedHomogeneousComponent w k p := by
      ext u
      rw [MvPolynomial.coeff_sum]
      by_cases hu : u ∈ p.support
      · have hlt : Finsupp.weight w u < M := Nat.lt_succ_of_le (Finset.le_sup (f := Finsupp.weight w) hu)
        rw [Finset.sum_eq_single (Finsupp.weight w u)]
        · rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos rfl]
        · intro k _ hk; rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_neg hk.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hlt))
      · rw [MvPolynomial.mem_support_iff, not_not] at hu
        rw [hu]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [MvPolynomial.coeff_weightedHomogeneousComponent]; split_ifs <;> simp [hu]
    rw [hp_sum, map_sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hk_ge : m ≤ k := by
      by_contra hlt
      have h0 : MvPolynomial.weightedHomogeneousComponent w k p = 0 := by
        ext u
        rw [MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
        split_ifs with hu
        · by_contra hne
          have := hp u (MvPolynomial.mem_support_iff.mpr hne)
          omega
        · rfl
      rw [h0, map_zero, AddMonoidAlgebra.coeff_zero] at hk
      exact hk rfl
    have hhom := DRam_isWeightedHomogeneous (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k p)
    have hwe : Finsupp.weight w e = k + 2 := hhom hk
    omega
  have hmul_zero : ∀ (p q : MvPolynomial (Fin 3) ℂ) (a b : ℕ),
      (∀ e ∈ p.support, a ≤ Finsupp.weight w e) →
      (∀ e ∈ q.support, b ≤ Finsupp.weight w e) →
      w1 + w2 < a + b →
      MvPolynomial.weightedHomogeneousComponent w (w1 + w2) (p * q) = 0 := by
    intro p q a b hp hq hab
    ext e
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hew
    · rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
      by_cases h1 : uv.1 ∈ p.support
      · by_cases h2 : uv.2 ∈ q.support
        · have ha := hp uv.1 h1
          have hb := hq uv.2 h2
          have hsum : Finsupp.weight w uv.1 + Finsupp.weight w uv.2 = w1 + w2 := by
            rw [← map_add, huv, hew]
          omega
        · rw [MvPolynomial.mem_support_iff, not_not] at h2; simp [h2]
      · rw [MvPolynomial.mem_support_iff, not_not] at h1; simp [h1]
    · rfl
  have hRHS1 := hmul_zero g (DRam f) w2 (w1 + 2) hmin2 (hDRam_min f w1 hmin1) (by omega)
  have hRHS2 := hmul_zero f (DRam g) w1 (w2 + 2) hmin1 (hDRam_min g w2 hmin2) (by omega)
  rw [map_smul, map_sub, hfg_comp, hRHS1, hRHS2, sub_zero] at hcomp
  have hf1_ne : MvPolynomial.weightedHomogeneousComponent w w1 f ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 3) ℂ => p.coeff e1) h0
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos rfl,
      AddMonoidAlgebra.coeff_zero] at hc
    exact (MvPolynomial.mem_support_iff.mp he1) hc
  have hg2_ne : MvPolynomial.weightedHomogeneousComponent w w2 g ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 3) ℂ => p.coeff e2) h0
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos rfl,
      AddMonoidAlgebra.coeff_zero] at hc
    exact (MvPolynomial.mem_support_iff.mp he2) hc
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rcases smul_eq_zero.mp hcomp with h1 | h2
  · exact hd_ne h1
  · exact mul_ne_zero hf1_ne hg2_ne h2

/-- Split `MvPolynomial (Fin 4) ℂ` as univariate polynomials in `X 0` over `MvPolynomial (Fin 3) ℂ`. -/
def splitVar0 : MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin 3) ℂ) :=
  (MvPolynomial.renameEquiv ℂ (finSuccEquiv 3)).trans (MvPolynomial.optionEquivLeft ℂ (Fin 3))

lemma evalSer4_eq_eval₂_splitVar0 (F : MvPolynomial (Fin 4) ℂ) :
    evalSer4 F = (splitVar0 F).eval₂ evalSer3.toRingHom PowerSeries.X := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp [evalSer4, splitVar0]
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    fin_cases i
    · simp [evalSer4, splitVar0]
    · have h1 : finSuccEquiv 3 1 = some 0 := rfl
      simp [evalSer4, evalSer3, splitVar0, h1, Polynomial.eval₂_C]
    · have h2 : finSuccEquiv 3 2 = some 1 := rfl
      simp [evalSer4, evalSer3, splitVar0, h2, Polynomial.eval₂_C]
    · have h3 : finSuccEquiv 3 3 = some 2 := rfl
      simp [evalSer4, evalSer3, splitVar0, h3, Polynomial.eval₂_C]

/-- The `z`-derivation `D_z(∑ f_j z^j) = ∑ (DRam f_j + j • f_j) z^j` on `(ℂ[x₁, x₂, x₃])[z]`. -/
def DPoly (P : Polynomial (MvPolynomial (Fin 3) ℂ)) : Polynomial (MvPolynomial (Fin 3) ℂ) :=
  ∑ j ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (DRam (P.coeff j) + (j : ℂ) • P.coeff j) * Polynomial.X ^ j

lemma DPoly_coeff (P : Polynomial (MvPolynomial (Fin 3) ℂ)) (j : ℕ) :
    (DPoly P).coeff j = DRam (P.coeff j) + (j : ℂ) • P.coeff j := by
  change Polynomial.lcoeff (MvPolynomial (Fin 3) ℂ) j (DPoly P) = _
  unfold DPoly
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hj : j ≤ P.natDegree
  · rw [Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
    · intro k _ hk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hk.symm, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  · have hj' : P.natDegree < j := Nat.lt_of_not_ge hj
    have h0 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hj'
    rw [h0, map_zero, smul_zero, add_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hne : j ≠ k := by omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]

lemma eval₂_DPoly (P : Polynomial (MvPolynomial (Fin 3) ℂ)) :
    (DPoly P).eval₂ evalSer3.toRingHom PowerSeries.X =
      thetaOp (P.eval₂ evalSer3.toRingHom PowerSeries.X) := by
  have hP : P = ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow P
  conv_rhs => rw [hP]
  unfold DPoly
  change Polynomial.eval₂RingHom evalSer3.toRingHom PowerSeries.X _ =
    thetaOp (Polynomial.eval₂RingHom evalSer3.toRingHom PowerSeries.X _)
  rw [map_sum, map_sum]
  have hsum : ∀ (s : Finset ℕ) (g : ℕ → PowerSeries ℂ),
      thetaOp (∑ j ∈ s, g j) = ∑ j ∈ s, thetaOp (g j) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      ext n; simp [thetaOp]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, thetaOp_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    thetaOp_mul]
  change evalSer3 (DRam (P.coeff j) + (j : ℂ) • P.coeff j) * PowerSeries.X ^ j =
    thetaOp (evalSer3 (P.coeff j)) * PowerSeries.X ^ j +
      evalSer3 (P.coeff j) * thetaOp (PowerSeries.X ^ j)
  rw [map_add, map_smul, evalSer3_DRam, add_mul]
  congr 1
  have hXpow : ∀ m : ℕ, thetaOp ((PowerSeries.X : PowerSeries ℂ) ^ m) =
      (m : ℂ) • (PowerSeries.X : PowerSeries ℂ) ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_smul]
      ext n; rcases n with _ | n <;> simp [thetaOp]
    | succ m ihm =>
      rw [pow_succ, thetaOp_mul, ihm, thetaOp_X, smul_mul_assoc]
      push_cast
      rw [add_smul, one_smul]
  rw [hXpow j, mul_smul_comm, smul_mul_assoc]

/-- Main functional independence theorem: `q, P(q), Q(q), R(q)` are algebraically independent over `ℂ`. -/
theorem evalSer4_injective : Function.Injective evalSer4 := by
  classical
  rw [injective_iff_map_eq_zero]
  intro F hF
  suffices hP : ∀ P : Polynomial (MvPolynomial (Fin 3) ℂ),
      P.eval₂ evalSer3.toRingHom PowerSeries.X = 0 → P = 0 by
    have h0 := hP (splitVar0 F) (by rw [← evalSer4_eq_eval₂_splitVar0, hF])
    exact splitVar0.injective (by rwa [map_zero])
  intro P hP
  by_contra hP0
  let S : Set ℕ := {d | ∃ Q : Polynomial (MvPolynomial (Fin 3) ℂ),
    Q ≠ 0 ∧ Q.eval₂ evalSer3.toRingHom PowerSeries.X = 0 ∧ Q.natDegree = d}
  have hSne : S.Nonempty := ⟨P.natDegree, P, hP0, hP, rfl⟩
  set d := Nat.find hSne
  obtain ⟨Q, hQ0, hQeval, hQdeg⟩ := Nat.find_spec hSne
  have hQdeg' : Q.natDegree = d := hQdeg
  have hmin : ∀ R : Polynomial (MvPolynomial (Fin 3) ℂ),
      R.eval₂ evalSer3.toRingHom PowerSeries.X = 0 → R.natDegree < d → R = 0 := by
    intro R hReval hRdeg
    by_contra hR0
    exact Nat.find_min hSne hRdeg ⟨R, hR0, hReval, rfl⟩
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    rw [hd_eq] at hQdeg'
    have hQc : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQdeg'
    rw [hQc, Polynomial.eval₂_C] at hQeval
    have hc0 : Q.coeff 0 = 0 := evalSer3_injective (by simpa using hQeval)
    exact hQ0 (by rw [hQc, hc0, map_zero])
  have hf0_ne : Q.coeff 0 ≠ 0 := by
    intro hc0
    obtain ⟨Q', hQ'⟩ : ∃ Q', Q = Polynomial.X * Q' := by
      refine ⟨Polynomial.divX Q, ?_⟩
      simpa [hc0] using (Polynomial.X_mul_divX_add Q).symm
    have hQ'0 : Q' ≠ 0 := by
      intro h; subst h; simp at hQ'; exact hQ0 hQ'
    have hQ'eval : Q'.eval₂ evalSer3.toRingHom PowerSeries.X = 0 := by
      rw [hQ', Polynomial.eval₂_mul, Polynomial.eval₂_X] at hQeval
      rcases mul_eq_zero.mp hQeval with hX | hQ'e
      · exact False.elim (PowerSeries.X_ne_zero hX)
      · exact hQ'e
    have hQ'deg : Q'.natDegree < d := by
      rw [← hQdeg', hQ', Polynomial.natDegree_X_mul hQ'0]
      omega
    exact hQ'0 (hmin Q' hQ'eval hQ'deg)
  have hfd_ne : Q.coeff d ≠ 0 := by
    rw [← hQdeg']
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ0
  let fd := Q.coeff d
  let H : Polynomial (MvPolynomial (Fin 3) ℂ) :=
    Polynomial.C fd * DPoly Q - Polynomial.C (DRam fd + (d : ℂ) • fd) * Q
  have hHeval : H.eval₂ evalSer3.toRingHom PowerSeries.X = 0 := by
    simp only [H, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      eval₂_DPoly, hQeval]
    have hth0 : thetaOp (0 : PowerSeries ℂ) = 0 := by ext n; simp [thetaOp]
    rw [hth0, mul_zero, mul_zero, sub_self]
  have hHdeg_le : H.natDegree < d := by
    have hcoeff_ge : ∀ k ≥ d, H.coeff k = 0 := by
      intro k hk
      simp only [H, Polynomial.coeff_sub, Polynomial.coeff_C_mul, DPoly_coeff]
      rcases eq_or_lt_of_le hk with rfl | hgt
      · ring
      · have h0 : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0, map_zero, smul_zero, add_zero, mul_zero, mul_zero, sub_self]
    by_cases hH0 : H = 0
    · rw [hH0, Polynomial.natDegree_zero]; exact hd_pos
    · by_contra hge
      push_neg at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hH0 (hcoeff_ge H.natDegree hge)
  have hH0 : H = 0 := hmin H hHeval hHdeg_le
  -- Constant coefficient of `H = 0` contradicts `nat_smul_mul_ne_sub_DRam`!
  have hHc0 := congrArg (fun R => R.coeff 0) hH0
  simp only [H, Polynomial.coeff_sub, Polynomial.coeff_C_mul, DPoly_coeff, Nat.cast_zero,
    zero_smul, add_zero, Polynomial.coeff_zero] at hHc0
  have heq : (d : ℂ) • (Q.coeff 0 * fd) = fd * DRam (Q.coeff 0) - Q.coeff 0 * DRam fd := by
    rw [add_mul, smul_mul_assoc, mul_comm fd (Q.coeff 0)] at hHc0
    linear_combination -hHc0
  exact nat_smul_mul_ne_sub_DRam hf0_ne hfd_ne hd_pos heq

end
end Nesterenko1996
