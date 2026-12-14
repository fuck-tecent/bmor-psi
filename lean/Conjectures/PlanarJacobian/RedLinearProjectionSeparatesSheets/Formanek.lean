import Mathlib
import Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheets.Luroth
import Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheets.FieldBase

namespace Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheetsAux
noncomputable section
open MvPolynomial

private lemma algMap_C_rat (c : ℂ) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) = algebraMap ℂ (RatFunc ℂ) c := by
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ)]

private lemma algMap_polyC_inj : Function.Injective (algebraMap (Polynomial ℂ) (RatFunc ℂ)) :=
  IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)

private lemma algMap_polyC_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) p ≠ 0 := fun hz =>
  hp (algMap_polyC_inj (by simpa using hz))

private lemma exists_rat_rep (u : RatFunc ℂ) :
    ∃ p q : Polynomial ℂ, q ≠ 0 ∧
      u = algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q := by
  obtain ⟨⟨p, ⟨q, hq⟩⟩, hu⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial ℂ)) u
  have hq_ne : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
  refine ⟨p, q, hq_ne, ?_⟩
  have hspec : algebraMap (Polynomial ℂ) (RatFunc ℂ) q * u =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p := by
    rw [← hu]; exact IsLocalization.mk'_spec' (RatFunc ℂ) p ⟨q, hq⟩
  apply eq_div_of_mul_eq (algMap_polyC_ne_zero hq_ne)
  linear_combination hspec

private def numOf (u : RatFunc ℂ) : Polynomial ℂ := (exists_rat_rep u).choose
private def denOf (u : RatFunc ℂ) : Polynomial ℂ := (exists_rat_rep u).choose_spec.choose

private lemma denOf_ne_zero (u : RatFunc ℂ) : denOf u ≠ 0 :=
  (exists_rat_rep u).choose_spec.choose_spec.1

private lemma eq_num_div_den (u : RatFunc ℂ) :
    u = algebraMap (Polynomial ℂ) (RatFunc ℂ) (numOf u) /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (denOf u) :=
  (exists_rat_rep u).choose_spec.choose_spec.2

private def derK (u : RatFunc ℂ) : RatFunc ℂ :=
  algebraMap (Polynomial ℂ) (RatFunc ℂ)
    (Polynomial.derivative (numOf u) * denOf u - numOf u * Polynomial.derivative (denOf u)) /
    (algebraMap (Polynomial ℂ) (RatFunc ℂ) (denOf u)) ^ 2

private lemma derK_div (p q : Polynomial ℂ) (hq : q ≠ 0) :
    derK (algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ)
        (Polynomial.derivative p * q - p * Polynomial.derivative q) /
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) q) ^ 2 := by
  set u := algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q
  have hu := eq_num_div_den u
  have hden := denOf_ne_zero u
  have hq' := algMap_polyC_ne_zero hq
  have hb' := algMap_polyC_ne_zero hden
  have hcross : numOf u * q = p * denOf u := by
    apply algMap_polyC_inj
    rw [map_mul, map_mul]
    have h1 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (numOf u) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (denOf u) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q := hu.symm
    field_simp [hb', hq'] at h1
    linear_combination h1
  have hderiv := congrArg Polynomial.derivative hcross
  simp only [Polynomial.derivative_mul] at hderiv
  have hpoly : (Polynomial.derivative (numOf u) * denOf u - numOf u * Polynomial.derivative (denOf u)) *
      q ^ 2 = (Polynomial.derivative p * q - p * Polynomial.derivative q) * (denOf u) ^ 2 := by
    linear_combination (denOf u * q) * hderiv -
      (Polynomial.derivative (denOf u) * q + denOf u * Polynomial.derivative q) * hcross
  dsimp only [derK]
  have hpoly' := congrArg (algebraMap (Polynomial ℂ) (RatFunc ℂ)) hpoly
  simp only [map_mul, map_pow] at hpoly'
  have hq2 : (algebraMap (Polynomial ℂ) (RatFunc ℂ) q) ^ 2 ≠ 0 := pow_ne_zero 2 hq'
  have hb2 : (algebraMap (Polynomial ℂ) (RatFunc ℂ) (denOf u)) ^ 2 ≠ 0 := pow_ne_zero 2 hb'
  field_simp [hq2, hb2]
  linear_combination hpoly'

private lemma derK_poly (p : Polynomial ℂ) :
    derK (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.derivative p) := by
  have h := derK_div p 1 one_ne_zero
  simp only [map_one, div_one, Polynomial.derivative_one, mul_zero, sub_zero, mul_one, one_pow] at h
  exact h

private lemma derK_zero : derK 0 = 0 := by
  have h := derK_poly 0
  simpa using h

private lemma derK_C (c : ℂ) : derK (algebraMap ℂ (RatFunc ℂ) c) = 0 := by
  rw [← algMap_C_rat, derK_poly, Polynomial.derivative_C, map_zero]

private lemma derK_X : derK (RatFunc.X : RatFunc ℂ) = 1 := by
  have h := derK_poly Polynomial.X
  simpa [Polynomial.derivative_X] using h

private lemma derK_add (u v : RatFunc ℂ) : derK (u + v) = derK u + derK v := by
  let a1 := numOf u; let b1 := denOf u
  let a2 := numOf v; let b2 := denOf v
  have hu : u = algebraMap (Polynomial ℂ) (RatFunc ℂ) a1 / algebraMap (Polynomial ℂ) (RatFunc ℂ) b1 :=
    eq_num_div_den u
  have hv : v = algebraMap (Polynomial ℂ) (RatFunc ℂ) a2 / algebraMap (Polynomial ℂ) (RatFunc ℂ) b2 :=
    eq_num_div_den v
  have hbu : b1 ≠ 0 := denOf_ne_zero u
  have hbv : b2 ≠ 0 := denOf_ne_zero v
  have hbu' := algMap_polyC_ne_zero hbu
  have hbv' := algMap_polyC_ne_zero hbv
  have huv : u + v = algebraMap (Polynomial ℂ) (RatFunc ℂ) (a1 * b2 + a2 * b1) /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (b1 * b2) := by
    rw [hu, hv, map_add, map_mul, map_mul, map_mul]
    field_simp [hbu', hbv']
  rw [huv, derK_div _ _ (mul_ne_zero hbu hbv), hu, hv, derK_div _ _ hbu, derK_div _ _ hbv]
  simp only [Polynomial.derivative_mul, map_sub, map_add, map_mul]
  field_simp [hbu', hbv']
  ring

private lemma derK_mul (u v : RatFunc ℂ) : derK (u * v) = derK u * v + u * derK v := by
  let a1 := numOf u; let b1 := denOf u
  let a2 := numOf v; let b2 := denOf v
  have hu : u = algebraMap (Polynomial ℂ) (RatFunc ℂ) a1 / algebraMap (Polynomial ℂ) (RatFunc ℂ) b1 :=
    eq_num_div_den u
  have hv : v = algebraMap (Polynomial ℂ) (RatFunc ℂ) a2 / algebraMap (Polynomial ℂ) (RatFunc ℂ) b2 :=
    eq_num_div_den v
  have hbu : b1 ≠ 0 := denOf_ne_zero u
  have hbv : b2 ≠ 0 := denOf_ne_zero v
  have hbu' := algMap_polyC_ne_zero hbu
  have hbv' := algMap_polyC_ne_zero hbv
  have huv : u * v = algebraMap (Polynomial ℂ) (RatFunc ℂ) (a1 * a2) /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (b1 * b2) := by
    rw [hu, hv, map_mul, map_mul]
    field_simp [hbu', hbv']
  rw [huv, derK_div _ _ (mul_ne_zero hbu hbv), hu, hv, derK_div _ _ hbu, derK_div _ _ hbv]
  simp only [Polynomial.derivative_mul, map_sub, map_add, map_mul]
  field_simp [hbu', hbv']
  ring

private def dxPoly (f : Polynomial (RatFunc ℂ)) : Polynomial (RatFunc ℂ) :=
  ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.monomial i (derK (f.coeff i))

private lemma coeff_dxPoly (f : Polynomial (RatFunc ℂ)) (n : ℕ) :
    (dxPoly f).coeff n = derK (f.coeff n) := by
  dsimp only [dxPoly]
  rw [← Polynomial.lcoeff_apply (R := RatFunc ℂ), map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hn : n ≤ f.natDegree
  · rw [Finset.sum_eq_single n]
    · simp [Polynomial.coeff_monomial]
    · intro i _ hni; simp [Polynomial.coeff_monomial, hni]
    · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).elim
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), derK_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hni : i ≠ n := by have := Finset.mem_range.mp hi; omega
    simp [Polynomial.coeff_monomial, hni]

private lemma dxPoly_add (f g : Polynomial (RatFunc ℂ)) :
    dxPoly (f + g) = dxPoly f + dxPoly g := by
  ext n; simp [coeff_dxPoly, derK_add]

private lemma dxPoly_monomial (n : ℕ) (a : RatFunc ℂ) :
    dxPoly (Polynomial.monomial n a) = Polynomial.monomial n (derK a) := by
  ext k
  by_cases hkn : n = k
  · subst hkn; simp [coeff_dxPoly, Polynomial.coeff_monomial]
  · simp [coeff_dxPoly, Polynomial.coeff_monomial, hkn, derK_zero]

private lemma dxPoly_C (a : RatFunc ℂ) : dxPoly (Polynomial.C a) = Polynomial.C (derK a) := by
  ext k
  rw [coeff_dxPoly, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs
  · rfl
  · exact derK_zero

private lemma dxPoly_X : dxPoly (Polynomial.X : Polynomial (RatFunc ℂ)) = 0 := by
  ext k
  rw [coeff_dxPoly, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs
  · have h1 : (1 : RatFunc ℂ) = algebraMap ℂ (RatFunc ℂ) 1 := (map_one _).symm
    rw [h1, derK_C]
  · exact derK_zero

private lemma dxPoly_mul (f g : Polynomial (RatFunc ℂ)) :
    dxPoly (f * g) = dxPoly f * g + f * dxPoly g := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, dxPoly_add, hp, hq, dxPoly_add]; ring
  | monomial n a =>
    induction g using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [mul_add, dxPoly_add, hp, hq, dxPoly_add]; ring
    | monomial m b =>
      rw [Polynomial.monomial_mul_monomial, dxPoly_monomial, dxPoly_monomial, dxPoly_monomial,
        Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, derK_mul, map_add]

private lemma dxPoly_pow (v : Polynomial (RatFunc ℂ)) (n : ℕ) :
    dxPoly (v ^ n) = (n : Polynomial (RatFunc ℂ)) * v ^ (n - 1) * dxPoly v := by
  induction n with
  | zero =>
    rw [pow_zero]
    have h1 : (1 : Polynomial (RatFunc ℂ)) = Polynomial.C (algebraMap ℂ (RatFunc ℂ) 1) := by simp
    rw [h1, dxPoly_C, derK_C]
    simp
  | succ n ih =>
    rw [pow_succ, dxPoly_mul, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_succ]
      rw [pow_succ v n]
      ring

private lemma dxPoly_comp (A v : Polynomial (RatFunc ℂ)) :
    dxPoly (A.comp v) = (dxPoly A).comp v + A.derivative.comp v * dxPoly v := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.add_comp, dxPoly_add, Polynomial.derivative_add, hp, hq]
    ring
  | monomial n a =>
    rw [Polynomial.C_mul_X_pow_eq_monomial.symm, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, dxPoly_mul, dxPoly_C, dxPoly_pow]
    have hdx_m : dxPoly (Polynomial.C a * Polynomial.X ^ n) =
        Polynomial.C (derK a) * Polynomial.X ^ n := by
      rw [Polynomial.C_mul_X_pow_eq_monomial, dxPoly_monomial, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hdx_m, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    have hder : Polynomial.derivative (Polynomial.C a * Polynomial.X ^ n) =
        Polynomial.C a * ((n : Polynomial (RatFunc ℂ)) * Polynomial.X ^ (n - 1)) := by
      rw [Polynomial.derivative_C_mul_X_pow]
      rcases n with _ | n
      · simp
      · rw [map_mul, Polynomial.C_eq_natCast]
        simp only [Nat.add_sub_cancel]
        ring
    rw [hder, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.mul_comp,
      Polynomial.natCast_comp, Polynomial.pow_comp, Polynomial.X_comp]
    ring

private def toPolyPoly : Plane ℂ →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  MvPolynomial.aeval (fun i : Fin 2 => match i with
    | 0 => Polynomial.C Polynomial.X
    | 1 => Polynomial.X)

private lemma toPolyPoly_C (c : ℂ) : toPolyPoly (C c) = Polynomial.C (Polynomial.C c) := by
  dsimp [toPolyPoly]; rw [MvPolynomial.aeval_C]; rfl

private lemma toPolyPoly_X0 : toPolyPoly (X 0) = Polynomial.C Polynomial.X := by
  dsimp [toPolyPoly]; rw [MvPolynomial.aeval_X]

private lemma toPolyPoly_X1 : toPolyPoly (X 1) = Polynomial.X := by
  dsimp [toPolyPoly]; rw [MvPolynomial.aeval_X]

private def toPolyY : Plane ℂ →ₐ[ℂ] Polynomial (RatFunc ℂ) :=
  MvPolynomial.aeval (fun i : Fin 2 => match i with
    | 0 => Polynomial.C (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X)
    | 1 => Polynomial.X)

private lemma toPolyY_C (c : ℂ) : toPolyY (C c) = Polynomial.C (algebraMap ℂ (RatFunc ℂ) c) := by
  dsimp [toPolyY]; rw [MvPolynomial.aeval_C]; rfl

private lemma toPolyY_X0 :
    toPolyY (X 0) = Polynomial.C (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) := by
  dsimp [toPolyY]; rw [MvPolynomial.aeval_X]

private lemma toPolyY_X1 : toPolyY (X 1) = Polynomial.X := by
  dsimp [toPolyY]; rw [MvPolynomial.aeval_X]

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma toPolyY_eq_map (P : Plane ℂ) :
    toPolyY P = (toPolyPoly P).map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [toPolyY_C, toPolyPoly_C, Polynomial.map_C, algMap_C_rat]
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, hp]
    apply congrArg ((toPolyPoly p).map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) * ·)
    rcases fin2_cases i with rfl | rfl
    · rw [toPolyY_X0, toPolyPoly_X0, Polynomial.map_C]
    · rw [toPolyY_X1, toPolyPoly_X1, Polynomial.map_X]

private lemma dxPoly_toPolyY (P : Plane ℂ) : dxPoly (toPolyY P) = toPolyY (pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [toPolyY_C, pderiv_C, map_zero, dxPoly_C, derK_C, map_zero]
  | add p q hp hq =>
    simp only [map_add, dxPoly_add, hp, hq]
  | mul_X p i ih =>
    rw [map_mul, dxPoly_mul, ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
      map_mul, map_mul, pderiv_X]
    rcases fin2_cases i with rfl | rfl
    · rw [toPolyY_X0, dxPoly_C, derK_poly, Polynomial.derivative_X, map_one, Pi.single_eq_same,
        map_one, map_one]
      ring
    · rw [toPolyY_X1, dxPoly_X, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero]
      ring

private lemma deriv_toPolyY (P : Plane ℂ) :
    (toPolyY P).derivative = toPolyY (pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [toPolyY_C, pderiv_C, map_zero, Polynomial.derivative_C]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i ih =>
    rw [map_mul, Polynomial.derivative_mul, ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, pderiv_X]
    rcases fin2_cases i with rfl | rfl
    · rw [toPolyY_X0, Polynomial.derivative_C, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        map_zero]
      ring
    · rw [toPolyY_X1, Polynomial.derivative_X, Pi.single_eq_same, map_one]
      ring

private def polyX0 : Polynomial ℂ →ₐ[ℂ] Plane ℂ := Polynomial.aeval (X 0)

private lemma polyX0_C (c : ℂ) : polyX0 (Polynomial.C c) = C c := by
  dsimp [polyX0]; rw [Polynomial.aeval_C]; rfl

private lemma polyX0_X : polyX0 Polynomial.X = X 0 := by
  dsimp [polyX0]; rw [Polynomial.aeval_X]

private lemma polyX0_injective : Function.Injective polyX0 := by
  intro p q hpq
  ext n
  have h := congrArg (fun f : Plane ℂ => f.coeff (Finsupp.single 0 n)) hpq
  have hcoeff : ∀ r : Polynomial ℂ, (polyX0 r).coeff (Finsupp.single 0 n) = r.coeff n := by
    intro r
    induction r using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial k c =>
      rw [Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul, map_pow, polyX0_C, polyX0_X,
        MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
        Polynomial.coeff_C_mul_X_pow]
      by_cases hkn : n = k
      · subst hkn; simp
      · have hne : Finsupp.single (0 : Fin 2) k ≠ Finsupp.single 0 n := by
          intro hsingle
          have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) hsingle
          simp at h0
          exact hkn h0.symm
        simp [hkn, hne]
  rw [hcoeff p, hcoeff q] at h
  exact h

private lemma exists_back_hom :
    let L := FractionRing (Plane ℂ)
    ∃ back : RatFunc (RatFunc ℂ) →+* L,
      (∀ p : Plane ℂ,
        back (algebraMap (Polynomial (RatFunc ℂ)) (RatFunc (RatFunc ℂ)) (toPolyY p)) =
          algebraMap (Plane ℂ) L p) ∧
      (∀ r : Polynomial ℂ,
        back (algebraMap (RatFunc ℂ) (RatFunc (RatFunc ℂ))
          (algebraMap (Polynomial ℂ) (RatFunc ℂ) r)) =
          algebraMap (Plane ℂ) L (polyX0 r)) ∧
      back (RatFunc.X : RatFunc (RatFunc ℂ)) = algebraMap (Plane ℂ) L (X 1) := by
  intro L
  have hpolyX0_L_inj : Function.Injective ((algebraMap (Plane ℂ) L).comp polyX0.toRingHom) :=
    (IsFractionRing.injective (Plane ℂ) L).comp polyX0_injective
  let backK : RatFunc ℂ →+* L := IsFractionRing.lift hpolyX0_L_inj
  have hbackK_poly : ∀ p : Polynomial ℂ,
      backK (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) = algebraMap (Plane ℂ) L (polyX0 p) := fun p =>
    IsFractionRing.lift_algebraMap hpolyX0_L_inj p
  have hbackK_C : ∀ c : ℂ, backK (algebraMap ℂ (RatFunc ℂ) c) = algebraMap ℂ L c := fun c => by
    rw [← algMap_C_rat, hbackK_poly]
    simp [polyX0, IsScalarTower.algebraMap_apply ℂ (Plane ℂ) L]
  let backPoly : Polynomial (RatFunc ℂ) →+* L :=
    Polynomial.eval₂RingHom backK (algebraMap (Plane ℂ) L (X 1))
  have hbackPoly_C : ∀ u : RatFunc ℂ, backPoly (Polynomial.C u) = backK u := fun u =>
    Polynomial.eval₂_C backK (algebraMap (Plane ℂ) L (X 1))
  have hbackPoly_X : backPoly Polynomial.X = algebraMap (Plane ℂ) L (X 1) :=
    Polynomial.eval₂_X backK (algebraMap (Plane ℂ) L (X 1))
  have hbackPoly_toPolyY : ∀ p : Plane ℂ, backPoly (toPolyY p) = algebraMap (Plane ℂ) L p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [toPolyY_C, hbackPoly_C, hbackK_C, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply ℂ (Plane ℂ) L]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, ha, map_mul]
      apply congrArg (algebraMap (Plane ℂ) L a * ·)
      rcases fin2_cases i with rfl | rfl
      · rw [toPolyY_X0, hbackPoly_C]
        have hX := hbackK_poly Polynomial.X
        rw [polyX0_X] at hX
        exact hX
      · rw [toPolyY_X1, hbackPoly_X]
  have hbackPoly_inj : Function.Injective backPoly := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hrep : ∀ i, ∃ a b : Polynomial ℂ, b ≠ 0 ∧
        f.coeff i = algebraMap (Polynomial ℂ) (RatFunc ℂ) a /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) b := fun i => exists_rat_rep (f.coeff i)
    choose a b hb hab using hrep
    let h : Polynomial ℂ := ∏ i ∈ Finset.range (f.natDegree + 1), b i
    have hh_ne : h ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hb i
    let gPoly : Polynomial (Polynomial ℂ) :=
      ∑ i ∈ Finset.range (f.natDegree + 1),
        Polynomial.monomial i (a i * ∏ k ∈ (Finset.range (f.natDegree + 1)).erase i, b k)
    have hg_map : gPoly.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
        Polynomial.C (algebraMap (Polynomial ℂ) (RatFunc ℂ) h) * f := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      by_cases hi : i ≤ f.natDegree
      · have himem : i ∈ Finset.range (f.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
        have hgi : gPoly.coeff i = a i * ∏ k ∈ (Finset.range (f.natDegree + 1)).erase i, b k := by
          dsimp only [gPoly]
          rw [← Polynomial.lcoeff_apply (R := Polynomial ℂ), map_sum]
          simp only [Polynomial.lcoeff_apply]
          rw [Finset.sum_eq_single i]
          · simp [Polynomial.coeff_monomial]
          · intro x _ hxi; simp [Polynomial.coeff_monomial, hxi]
          · intro hni; exact (hni himem).elim
        rw [hgi, map_mul, map_prod, hab i]
        have hprod : algebraMap (Polynomial ℂ) (RatFunc ℂ) h =
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (b i) *
              ∏ k ∈ (Finset.range (f.natDegree + 1)).erase i,
                algebraMap (Polynomial ℂ) (RatFunc ℂ) (b k) := by
          dsimp [h]; rw [← Finset.mul_prod_erase _ _ himem, map_mul, map_prod]
        have hbi' := algMap_polyC_ne_zero (hb i)
        rw [hprod]; field_simp [hbi']
      · have hgi : gPoly.coeff i = 0 := by
          dsimp only [gPoly]
          rw [← Polynomial.lcoeff_apply (R := Polynomial ℂ), map_sum]
          simp only [Polynomial.lcoeff_apply]
          apply Finset.sum_eq_zero
          intro x hx
          have hxi : x ≠ i := by have := Finset.mem_range.mp hx; omega
          simp [Polynomial.coeff_monomial, hxi]
        rw [hgi, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    let gPlane : Plane ℂ :=
      ∑ j ∈ Finset.range (gPoly.natDegree + 1), polyX0 (gPoly.coeff j) * (X 1) ^ j
    have hgPlane : toPolyPoly gPlane = gPoly := by
      have hpolyX0_tpp : ∀ r : Polynomial ℂ, toPolyPoly (polyX0 r) = Polynomial.C r := by
        intro r
        induction r using Polynomial.induction_on' with
        | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]
        | monomial k c =>
          rw [Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul, map_pow, polyX0_C, polyX0_X,
            map_mul, map_pow, toPolyPoly_C, toPolyPoly_X0, ← Polynomial.C_pow, ← Polynomial.C_mul]
      dsimp only [gPlane]
      simp only [map_sum, map_mul, map_pow, hpolyX0_tpp, toPolyPoly_X1,
        Polynomial.C_mul_X_pow_eq_monomial]
      exact (Polynomial.as_sum_range gPoly).symm
    have hgPlane_Y : toPolyY gPlane = Polynomial.C (algebraMap (Polynomial ℂ) (RatFunc ℂ) h) * f := by
      rw [toPolyY_eq_map, hgPlane, hg_map]
    have hgPlane_zero : algebraMap (Plane ℂ) L gPlane = 0 := by
      rw [← hbackPoly_toPolyY, hgPlane_Y, map_mul, hf, mul_zero]
    have hgPlane_eq0 : gPlane = 0 := IsFractionRing.injective (Plane ℂ) L (by simpa using hgPlane_zero)
    rw [hgPlane_eq0, map_zero] at hgPlane_Y
    have hCh_ne : Polynomial.C (algebraMap (Polynomial ℂ) (RatFunc ℂ) h) ≠ 0 := by
      simp [algMap_polyC_ne_zero hh_ne]
    exact (mul_eq_zero.mp hgPlane_Y.symm).resolve_left hCh_ne
  let back : RatFunc (RatFunc ℂ) →+* L := IsFractionRing.lift hbackPoly_inj
  refine ⟨back, ?_, ?_, ?_⟩
  · intro p
    rw [IsFractionRing.lift_algebraMap, hbackPoly_toPolyY]
  · intro r
    have hC : algebraMap (RatFunc ℂ) (RatFunc (RatFunc ℂ))
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) r) =
        algebraMap (Polynomial (RatFunc ℂ)) (RatFunc (RatFunc ℂ))
          (Polynomial.C (algebraMap (Polynomial ℂ) (RatFunc ℂ) r)) := by
      rw [← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply (RatFunc ℂ) (Polynomial (RatFunc ℂ)) (RatFunc (RatFunc ℂ))]
    rw [hC, IsFractionRing.lift_algebraMap, hbackPoly_C, hbackK_poly]
  · change back (algebraMap (Polynomial (RatFunc ℂ)) (RatFunc (RatFunc ℂ)) Polynomial.X) = _
    rw [IsFractionRing.lift_algebraMap, hbackPoly_X]

private lemma formanek_X0 (F : Fin 2 → Plane ℂ)
    (hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1))) :
    let L := FractionRing (Plane ℂ)
    IntermediateField.adjoin ℂ
      ({algebraMap (Plane ℂ) L (F 0), algebraMap (Plane ℂ) L (F 1),
        algebraMap (Plane ℂ) L (X 0)} : Set L) = ⊤ := by
  intro L
  let P : Polynomial (RatFunc ℂ) := toPolyY (F 0)
  let Q : Polynomial (RatFunc ℂ) := toPolyY (F 1)
  let M : IntermediateField (RatFunc ℂ) (RatFunc (RatFunc ℂ)) :=
    IntermediateField.adjoin (RatFunc ℂ)
      ({algebraMap (Polynomial (RatFunc ℂ)) (RatFunc (RatFunc ℂ)) P,
        algebraMap (Polynomial (RatFunc ℂ)) (RatFunc (RatFunc ℂ)) Q} : Set (RatFunc (RatFunc ℂ)))
  have hM_top : M = ⊤ := by
    by_contra hnt
    obtain ⟨v, A, B, hv2, hPA, hQB⟩ := poly_luroth_gen P Q hnt
    obtain ⟨c, hc_unit, hc_eq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hJ
    have hc_ne : c ≠ 0 := hc_unit.ne_zero
    have hJ_poly : Polynomial.C (algebraMap ℂ (RatFunc ℂ) c) =
        dxPoly P * Q.derivative - P.derivative * dxPoly Q := by
      have h1 := congrArg toPolyY hc_eq
      simp only [map_sub, map_mul] at h1
      have hC : toPolyY (C c) = Polynomial.C (algebraMap ℂ (RatFunc ℂ) c) := by
        simp only [toPolyY, MvPolynomial.aeval_C]; rfl
      rw [hC] at h1
      rw [← h1, dxPoly_toPolyY, dxPoly_toPolyY, deriv_toPolyY, deriv_toPolyY]
    have hfac : dxPoly P * Q.derivative - P.derivative * dxPoly Q =
        ((dxPoly A).comp v * B.derivative.comp v - A.derivative.comp v * (dxPoly B).comp v) *
          v.derivative := by
      rw [hPA, hQB, dxPoly_comp, dxPoly_comp, Polynomial.derivative_comp, Polynomial.derivative_comp]
      ring
    have hdvd : v.derivative ∣ Polynomial.C (algebraMap ℂ (RatFunc ℂ) c) :=
      ⟨(dxPoly A).comp v * B.derivative.comp v - A.derivative.comp v * (dxPoly B).comp v,
        by rw [hJ_poly, hfac, mul_comm]⟩
    have hCc_ne : Polynomial.C (algebraMap ℂ (RatFunc ℂ) c) ≠ 0 := by simp [hc_ne]
    have hv'_deg0 : v.derivative.natDegree = 0 := by
      have h := Polynomial.natDegree_le_of_dvd hdvd hCc_ne
      rw [Polynomial.natDegree_C] at h
      omega
    have hv_ne : v ≠ 0 := by intro hz; rw [hz, Polynomial.natDegree_zero] at hv2; omega
    have hcoeff_ne : v.derivative.coeff (v.natDegree - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega)]
      have hlead : v.coeff v.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hv_ne
      have hnat : ((v.natDegree : ℕ) : RatFunc ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : ((v.natDegree - 1 : ℕ) : RatFunc ℂ) + 1 = (v.natDegree : RatFunc ℂ) := by
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      rw [hcast]
      exact mul_ne_zero hlead hnat
    have hv'_ge1 : 1 ≤ v.derivative.natDegree :=
      (by omega : 1 ≤ v.natDegree - 1).trans (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
    omega
  obtain ⟨back, hback_Y, hback_poly, hback_X⟩ := exists_back_hom
  let E : IntermediateField ℂ L := IntermediateField.adjoin ℂ
    ({algebraMap (Plane ℂ) L (F 0), algebraMap (Plane ℂ) L (F 1),
      algebraMap (Plane ℂ) L (X 0)} : Set L)
  have hX0_E : algebraMap (Plane ℂ) L (X 0) ∈ E := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hF0_E : algebraMap (Plane ℂ) L (F 0) ∈ E := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hF1_E : algebraMap (Plane ℂ) L (F 1) ∈ E := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hpoly_E : ∀ r : Polynomial ℂ, algebraMap (Plane ℂ) L (polyX0 r) ∈ E := by
    intro r
    induction r using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | monomial n c =>
      rw [Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul, map_pow, polyX0_C, polyX0_X,
        map_mul, map_pow]
      refine mul_mem ?_ (pow_mem hX0_E n)
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ (Plane ℂ) L]
      exact IntermediateField.algebraMap_mem E c
  have hcomap : ∀ z ∈ M, back z ∈ E := by
    let S_sub : Subfield (RatFunc (RatFunc ℂ)) := E.toSubfield.comap back
    let S_if : IntermediateField (RatFunc ℂ) (RatFunc (RatFunc ℂ)) := {
      S_sub with
      algebraMap_mem' := fun u => by
        change back (algebraMap (RatFunc ℂ) (RatFunc (RatFunc ℂ)) u) ∈ E
        obtain ⟨p, q, _, hu⟩ := exists_rat_rep u
        rw [hu, map_div₀, map_div₀, hback_poly p, hback_poly q]
        exact div_mem (hpoly_E p) (hpoly_E q)
    }
    have hle : M ≤ S_if := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (rfl | rfl)
      · change back (algebraMap (Polynomial (RatFunc ℂ)) (RatFunc (RatFunc ℂ)) P) ∈ E
        rw [hback_Y (F 0)]; exact hF0_E
      · change back (algebraMap (Polynomial (RatFunc ℂ)) (RatFunc (RatFunc ℂ)) Q) ∈ E
        rw [hback_Y (F 1)]; exact hF1_E
    intro z hz
    exact hle hz
  have hX1_E : algebraMap (Plane ℂ) L (X 1) ∈ E := by
    have hmem : (RatFunc.X : RatFunc (RatFunc ℂ)) ∈ M := by rw [hM_top]; trivial
    rw [← hback_X]
    exact hcomap _ hmem
  rw [eq_top_iff]
  intro z _
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Plane ℂ)) z
  have hspec : algebraMap (Plane ℂ) L b * z = algebraMap (Plane ℂ) L a := by
    rw [← hz]; exact IsLocalization.mk'_spec' L a ⟨b, hb⟩
  have hb_ne : algebraMap (Plane ℂ) L b ≠ 0 := fun h0 =>
    (mem_nonZeroDivisors_iff_ne_zero.mp hb) (IsFractionRing.injective (Plane ℂ) L (by simpa using h0))
  have hz_div : z = algebraMap (Plane ℂ) L a / algebraMap (Plane ℂ) L b :=
    eq_div_of_mul_eq hb_ne (by linear_combination hspec)
  have hplane_E : ∀ p : Plane ℂ, algebraMap (Plane ℂ) L p ∈ E := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ (Plane ℂ) L]
      exact IntermediateField.algebraMap_mem E c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp ?_
      fin_cases i
      · exact hX0_E
      · exact hX1_E
  rw [hz_div]
  exact div_mem (hplane_E a) (hplane_E b)

theorem formanek_linear (F : Fin 2 → Plane ℂ)
    (hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)))
    (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    let L := FractionRing (Plane ℂ)
    let fieldOf := IntermediateField.adjoin ℂ
      (Set.range (fun i : Fin 2 => algebraMap (Plane ℂ) L (F i)))
    let ell : Plane ℂ := C a * X 0 + C b * X 1
    IntermediateField.adjoin fieldOf ({algebraMap (Plane ℂ) L ell} : Set L) = ⊤ := by
  intro L fieldOf ell
  obtain ⟨c, d, hdet⟩ : ∃ c d : ℂ, a * d - b * c = 1 := by
    rcases hab with ha | hb
    · exact ⟨0, a⁻¹, by field_simp [ha]; ring⟩
    · exact ⟨-b⁻¹, 0, by field_simp [hb]; ring⟩
  let Lin : Fin 2 → Plane ℂ := ![C a * X 0 + C b * X 1, C c * X 0 + C d * X 1]
  let LinInv : Fin 2 → Plane ℂ := ![C d * X 0 - C b * X 1, -(C c * X 0) + C a * X 1]
  have hLin_inv_left : ∀ i : Fin 2, bind₁ Lin (LinInv i) = X i := by
    intro i
    have hdetC := congrArg (C (σ := Fin 2)) hdet
    simp only [map_sub, map_mul, map_one] at hdetC
    fin_cases i
    · change bind₁ Lin (C d * X 0 - C b * X 1) = X 0
      simp only [map_sub, map_mul, bind₁_C_right, bind₁_X_right, Lin, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination X 0 * hdetC
    · change bind₁ Lin (-(C c * X 0) + C a * X 1) = X 1
      simp only [map_add, map_neg, map_mul, bind₁_C_right, bind₁_X_right, Lin, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination X 1 * hdetC
  have hLin_inv_right : ∀ i : Fin 2, bind₁ LinInv (Lin i) = X i := by
    intro i
    have hdetC := congrArg (C (σ := Fin 2)) hdet
    simp only [map_sub, map_mul, map_one] at hdetC
    fin_cases i
    · change bind₁ LinInv (C a * X 0 + C b * X 1) = X 0
      simp only [map_add, map_mul, bind₁_C_right, bind₁_X_right, LinInv, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination X 0 * hdetC
    · change bind₁ LinInv (C c * X 0 + C d * X 1) = X 1
      simp only [map_add, map_mul, bind₁_C_right, bind₁_X_right, LinInv, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination X 1 * hdetC
  let φ : Plane ℂ ≃ₐ[ℂ] Plane ℂ := AlgEquiv.ofAlgHom (bind₁ Lin) (bind₁ LinInv)
    (MvPolynomial.algHom_ext fun i => by simp [AlgHom.comp_apply, hLin_inv_left])
    (MvPolynomial.algHom_ext fun i => by simp [AlgHom.comp_apply, hLin_inv_right])
  let Ft : Fin 2 → Plane ℂ := fun i => bind₁ LinInv (F i)
  have hJ_Ft : IsUnit (pderiv 0 (Ft 0) * pderiv 1 (Ft 1) - pderiv 1 (Ft 0) * pderiv 0 (Ft 1)) := by
    have hchain : pderiv 0 (Ft 0) * pderiv 1 (Ft 1) - pderiv 1 (Ft 0) * pderiv 0 (Ft 1) =
        bind₁ LinInv (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)) *
          (pderiv 0 (LinInv 0) * pderiv 1 (LinInv 1) - pderiv 1 (LinInv 0) * pderiv 0 (LinInv 1)) := by
      dsimp only [Ft]
      rw [gi_chain LinInv (F 0) 0, gi_chain LinInv (F 0) 1,
        gi_chain LinInv (F 1) 0, gi_chain LinInv (F 1) 1]
      simp only [map_sub, map_mul]
      ring
    have hJ_LinInv : pderiv 0 (LinInv 0) * pderiv 1 (LinInv 1) -
        pderiv 1 (LinInv 0) * pderiv 0 (LinInv 1) = 1 := by
      have hdetC := congrArg (C (σ := Fin 2)) hdet
      simp only [map_sub, map_mul, map_one] at hdetC
      simp only [LinInv, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_add, map_neg,
        pderiv_C_mul, pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero]
      linear_combination hdetC
    rw [hchain, hJ_LinInv, mul_one]
    exact hJ.map (bind₁ LinInv).toRingHom
  have hFt_top := formanek_X0 Ft hJ_Ft
  have hφ_inj : Function.Injective ((algebraMap (Plane ℂ) L).comp φ.toRingHom) :=
    (IsFractionRing.injective (Plane ℂ) L).comp φ.injective
  have hφinv_inj : Function.Injective ((algebraMap (Plane ℂ) L).comp φ.symm.toRingHom) :=
    (IsFractionRing.injective (Plane ℂ) L).comp φ.symm.injective
  let Φ : L →+* L := IsFractionRing.lift hφ_inj
  let Φinv : L →+* L := IsFractionRing.lift hφinv_inj
  have hΦ_alg : ∀ p : Plane ℂ, Φ (algebraMap (Plane ℂ) L p) = algebraMap (Plane ℂ) L (φ p) := fun p =>
    IsFractionRing.lift_algebraMap hφ_inj p
  have hΦinv_alg : ∀ p : Plane ℂ, Φinv (algebraMap (Plane ℂ) L p) = algebraMap (Plane ℂ) L (φ.symm p) :=
    fun p => IsFractionRing.lift_algebraMap hφinv_inj p
  have hΦ_inv : ∀ z : L, Φ (Φinv z) = z := by
    intro z
    obtain ⟨⟨p, ⟨q, hq⟩⟩, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Plane ℂ)) z
    have hspec : algebraMap (Plane ℂ) L q * z = algebraMap (Plane ℂ) L p := by
      rw [← hz]; exact IsLocalization.mk'_spec' L p ⟨q, hq⟩
    have hq_ne : algebraMap (Plane ℂ) L q ≠ 0 := fun h0 =>
      (mem_nonZeroDivisors_iff_ne_zero.mp hq) (IsFractionRing.injective (Plane ℂ) L (by simpa using h0))
    have h1 := congrArg (fun x => Φ (Φinv x)) hspec
    simp only [map_mul, hΦinv_alg, hΦ_alg, AlgEquiv.apply_symm_apply] at h1
    exact mul_left_cancel₀ hq_ne (h1.trans hspec.symm)
  let E_target : IntermediateField fieldOf L :=
    IntermediateField.adjoin fieldOf ({algebraMap (Plane ℂ) L ell} : Set L)
  have hΦ_mem : ∀ z : L, Φ z ∈ E_target := by
    let S : Subfield L := E_target.toSubfield.comap Φ
    let S_if : IntermediateField ℂ L := {
      S with
      algebraMap_mem' := fun r => by
        change Φ (algebraMap ℂ L r) ∈ E_target
        rw [IsScalarTower.algebraMap_apply ℂ (Plane ℂ) L, hΦ_alg]
        have hφC : φ (algebraMap ℂ (Plane ℂ) r) = algebraMap ℂ (Plane ℂ) r := φ.commutes r
        rw [hφC, ← IsScalarTower.algebraMap_apply ℂ (Plane ℂ) L]
        exact IntermediateField.algebraMap_mem E_target (algebraMap ℂ fieldOf r)
    }
    have hle : IntermediateField.adjoin ℂ
        ({algebraMap (Plane ℂ) L (Ft 0), algebraMap (Plane ℂ) L (Ft 1),
          algebraMap (Plane ℂ) L (X 0)} : Set L) ≤ S_if := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | rfl | rfl)
      · change Φ (algebraMap (Plane ℂ) L (Ft 0)) ∈ E_target
        rw [hΦ_alg]
        have hEq : φ (Ft 0) = F 0 := φ.apply_symm_apply (F 0)
        rw [hEq]
        exact IntermediateField.algebraMap_mem E_target
          ⟨algebraMap (Plane ℂ) L (F 0), IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩⟩
      · change Φ (algebraMap (Plane ℂ) L (Ft 1)) ∈ E_target
        rw [hΦ_alg]
        have hEq : φ (Ft 1) = F 1 := φ.apply_symm_apply (F 1)
        rw [hEq]
        exact IntermediateField.algebraMap_mem E_target
          ⟨algebraMap (Plane ℂ) L (F 1), IntermediateField.subset_adjoin ℂ _ ⟨1, rfl⟩⟩
      · change Φ (algebraMap (Plane ℂ) L (X 0)) ∈ E_target
        rw [hΦ_alg]
        have hEq : φ (X 0) = ell := by simp [φ, Lin, ell]
        rw [hEq]
        exact IntermediateField.subset_adjoin fieldOf _ (Set.mem_singleton _)
    intro z
    have hz : z ∈ IntermediateField.adjoin ℂ
        ({algebraMap (Plane ℂ) L (Ft 0), algebraMap (Plane ℂ) L (Ft 1),
          algebraMap (Plane ℂ) L (X 0)} : Set L) := by rw [hFt_top]; trivial
    exact hle hz
  rw [eq_top_iff]
  intro z _
  rw [← hΦ_inv z]
  exact hΦ_mem (Φinv z)

end
end Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheetsAux
