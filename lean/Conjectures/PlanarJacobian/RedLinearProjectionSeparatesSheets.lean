import Mathlib
import Conjectures.PlanarJacobian.GaloisCase
import Conjectures.PlanarJacobian.GenericDegreeAtLeastThree
import Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheets.Formanek

namespace Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheetsAux
noncomputable section
open MvPolynomial

private abbrev imageField (F : Fin 2 → Plane ℂ) : IntermediateField ℂ (FractionRing (Plane ℂ)) :=
  IntermediateField.adjoin ℂ
    (Set.range (fun i : Fin 2 => algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (F i)))

private def phiF (F : Fin 2 → Plane ℂ) : Plane ℂ →+* imageField F where
  toFun := fun p => ⟨algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (bind₁ F p),
    bind₁_mem_imageField F p⟩
  map_one' := Subtype.ext (by simp)
  map_mul' := fun x y => Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' := fun x y => Subtype.ext (by simp)

private lemma phiF_injective (F : Fin 2 → Plane ℂ) (hinj : Function.Injective (bind₁ F)) :
    Function.Injective (phiF F) := fun _ _ hpq =>
  hinj (IsFractionRing.injective (Plane ℂ) (FractionRing (Plane ℂ)) (congrArg Subtype.val hpq))

private lemma fin2_or (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fin3_or (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma mem_imageField_iff (F : Fin 2 → Plane ℂ) (hinj : Function.Injective (bind₁ F))
    (x : FractionRing (Plane ℂ)) :
    x ∈ imageField F ↔
      ∃ p q : Plane ℂ, q ≠ 0 ∧
        x = algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (bind₁ F p) /
          algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (bind₁ F q) := by
  let L := FractionRing (Plane ℂ)
  have hne : ∀ q : Plane ℂ, q ≠ 0 → algebraMap (Plane ℂ) L (bind₁ F q) ≠ 0 := fun q hq hz =>
    hq (hinj (IsFractionRing.injective (Plane ℂ) L (by simpa using hz)))
  constructor
  · intro hx
    let S : Subfield L := {
      carrier := {z | ∃ p q : Plane ℂ, q ≠ 0 ∧
        z = algebraMap (Plane ℂ) L (bind₁ F p) / algebraMap (Plane ℂ) L (bind₁ F q)}
      mul_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        exact ⟨p1 * p2, q1 * q2, mul_ne_zero hq1 hq2, by simp [div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩, add_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        refine ⟨p1 * q2 + p2 * q1, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
        have h1 := hne q1 hq1
        have h2 := hne q2 hq2
        simp only [map_add, map_mul]
        field_simp [h1, h2]
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro _ ⟨p1, q1, hq1, rfl⟩
        exact ⟨-p1, q1, hq1, by simp; ring⟩
      inv_mem' := by
        rintro _ ⟨p1, q1, hq1, rfl⟩
        by_cases hp1 : p1 = 0
        · refine ⟨0, 1, one_ne_zero, ?_⟩
          rw [hp1, map_zero, map_zero, zero_div, inv_zero, zero_div]
        · exact ⟨q1, p1, hp1, by simp [inv_div]⟩
    }
    let Ksub : IntermediateField ℂ L := {
      S with
      algebraMap_mem' := fun c => ⟨C c, 1, one_ne_zero, by
        simp only [bind₁_C_right, map_one, div_one]
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ (Plane ℂ) L]⟩
    }
    have hle : imageField F ≤ Ksub := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨X i, 1, one_ne_zero, by simp; rfl⟩
    exact hle hx
  · rintro ⟨p, q, _, rfl⟩
    exact div_mem (bind₁_mem_imageField F p) (bind₁_mem_imageField F q)

private def embed23 : Plane ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X (Fin.castSucc i))

private lemma embed23_X0 : embed23 (X 0) = MvPolynomial.X 0 := by
  simp [embed23]

private lemma embed23_X1 : embed23 (X 1) = MvPolynomial.X 1 := by
  simp [embed23]

private def polyTo3 : Polynomial (Plane ℂ) →+* MvPolynomial (Fin 3) ℂ :=
  Polynomial.eval₂RingHom embed23.toRingHom (MvPolynomial.X 2)

private lemma polyTo3_C (p : Plane ℂ) : polyTo3 (Polynomial.C p) = embed23 p :=
  Polynomial.eval₂_C embed23.toRingHom (MvPolynomial.X 2)

private lemma polyTo3_X : polyTo3 Polynomial.X = MvPolynomial.X 2 :=
  Polynomial.eval₂_X embed23.toRingHom (MvPolynomial.X 2)

private lemma degreeOf_two_embed23 (p : Plane ℂ) : MvPolynomial.degreeOf 2 (embed23 p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [embed23, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, degreeOf_C]
  | add p q hp hq =>
    have h := degreeOf_add_le (2 : Fin 3) (embed23 p) (embed23 q)
    rw [map_add]; omega
  | mul_X p i hp =>
    rw [map_mul]
    have h := degreeOf_mul_le (2 : Fin 3) (embed23 p) (embed23 (X i))
    have hXi : MvPolynomial.degreeOf 2 (embed23 (X i)) = 0 := by
      rcases fin2_or i with rfl | rfl
      · rw [embed23_X0, degreeOf_X]; simp
      · rw [embed23_X1, degreeOf_X]; simp
    omega

private lemma degreeOf_two_polyTo3 (P : Polynomial (Plane ℂ)) :
    MvPolynomial.degreeOf 2 (polyTo3 P) ≤ P.natDegree := by
  conv_lhs => rw [Polynomial.as_sum_range P, map_sum]
  refine (degreeOf_sum_le (2 : Fin 3) _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro k hk
  have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul, map_pow, polyTo3_C, polyTo3_X]
  have h1 := degreeOf_mul_le (2 : Fin 3) (embed23 (P.coeff k)) ((MvPolynomial.X 2) ^ k)
  have h2 := degreeOf_pow_le (2 : Fin 3) (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) k
  have hX2 : MvPolynomial.degreeOf 2 (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) = 1 := by
    rw [degreeOf_X]; simp
  rw [degreeOf_two_embed23, zero_add] at h1
  rw [hX2, mul_one] at h2
  omega

private lemma bind₁_embed23 (F : Fin 2 → Plane ℂ) (ell : Plane ℂ) (p : Plane ℂ) :
    MvPolynomial.bind₁ (![F 0, F 1, ell] : Fin 3 → Plane ℂ) (embed23 p) = bind₁ F p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [embed23]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    apply congrArg (bind₁ F p * ·)
    rcases fin2_or i with rfl | rfl
    · rw [embed23_X0, bind₁_X_right, bind₁_X_right]; rfl
    · rw [embed23_X1, bind₁_X_right, bind₁_X_right]; rfl

private lemma bind₁_polyTo3 (F : Fin 2 → Plane ℂ) (ell : Plane ℂ) (P : Polynomial (Plane ℂ)) :
    MvPolynomial.bind₁ (![F 0, F 1, ell] : Fin 3 → Plane ℂ) (polyTo3 P) =
      P.eval₂ (bind₁ F).toRingHom ell := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Polynomial.eval₂_add, hp, hq]
  | monomial n p =>
    rw [Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul, map_pow, polyTo3_C, polyTo3_X,
      map_mul, map_pow, bind₁_embed23, bind₁_X_right, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, Polynomial.eval₂_X]
    rfl

private lemma eval_embed23 (w : Fin 2 → ℂ) (t : ℂ) (p : Plane ℂ) :
    MvPolynomial.eval ![w 0, w 1, t] (embed23 p) = MvPolynomial.eval w p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [embed23]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    apply congrArg (eval w p * ·)
    rcases fin2_or i with rfl | rfl
    · rw [embed23_X0, eval_X, eval_X]; rfl
    · rw [embed23_X1, eval_X, eval_X]; rfl

private lemma eval_polyTo3 (w : Fin 2 → ℂ) (t : ℂ) (P : Polynomial (Plane ℂ)) :
    MvPolynomial.eval ![w 0, w 1, t] (polyTo3 P) = (P.map (MvPolynomial.eval w)).eval t := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | monomial n p =>
    rw [Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul, map_pow, polyTo3_C, polyTo3_X,
      map_mul, map_pow, eval_embed23, eval_X, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rfl

private lemma eval_bind₁_3 (F : Fin 2 → Plane ℂ) (ell : Plane ℂ) (z : Fin 2 → ℂ)
    (U : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval z (MvPolynomial.bind₁ (![F 0, F 1, ell] : Fin 3 → Plane ℂ) U) =
      MvPolynomial.eval ![MvPolynomial.eval z (F 0), MvPolynomial.eval z (F 1), MvPolynomial.eval z ell] U := by
  induction U using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    apply congrArg (eval ![eval z (F 0), eval z (F 1), eval z ell] p * ·)
    rcases fin3_or i with rfl | rfl | rfl <;> simp

private lemma eval_bind₁_2 (F : Fin 2 → Plane ℂ) (z : Fin 2 → ℂ) (p : Plane ℂ) :
    MvPolynomial.eval z (bind₁ F p) =
      MvPolynomial.eval (fun i : Fin 2 => MvPolynomial.eval z (F i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

private def homogPlane (D : ℕ) (P : Plane ℂ) (u0 u1 : Polynomial (Plane ℂ)) (g0 : Plane ℂ) :
    Polynomial (Plane ℂ) :=
  ∑ e ∈ P.support,
    Polynomial.C (C (P.coeff e) * g0 ^ (D - (e 0 + e 1))) * u0 ^ (e 0) * u1 ^ (e 1)

private lemma eval₂_homogPlane (F : Fin 2 → Plane ℂ) (ell : Plane ℂ)
    (P : Plane ℂ) (D : ℕ) (hD : P.totalDegree ≤ D)
    (u0 u1 : Polynomial (Plane ℂ)) (g0 : Plane ℂ)
    (hu0 : u0.eval₂ (bind₁ F).toRingHom ell = bind₁ F g0 * X 0)
    (hu1 : u1.eval₂ (bind₁ F).toRingHom ell = bind₁ F g0 * X 1) :
    (homogPlane D P u0 u1 g0).eval₂ (bind₁ F).toRingHom ell = (bind₁ F g0) ^ D * P := by
  dsimp only [homogPlane]
  change Polynomial.eval₂RingHom (bind₁ F).toRingHom ell _ = _
  rw [map_sum]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have heD : e 0 + e 1 ≤ D := by
    have h1 : e.degree ≤ P.totalDegree := le_totalDegree he
    have h2 : e.degree = e 0 + e 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    omega
  change (Polynomial.C (C (P.coeff e) * g0 ^ (D - (e 0 + e 1))) * u0 ^ e 0 * u1 ^ e 1).eval₂
      (bind₁ F).toRingHom ell = (bind₁ F g0) ^ D * monomial e (P.coeff e)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
    Polynomial.eval₂_pow, hu0, hu1]
  change (bind₁ F (C (P.coeff e) * g0 ^ (D - (e 0 + e 1)))) * (bind₁ F g0 * X 0) ^ (e 0) *
      (bind₁ F g0 * X 1) ^ (e 1) = (bind₁ F g0) ^ D * monomial e (P.coeff e)
  rw [map_mul, bind₁_C_right, map_pow, mul_pow, mul_pow, monomial_eq]
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  have hpow : (bind₁ F g0) ^ (D - (e 0 + e 1)) * (bind₁ F g0) ^ (e 0) * (bind₁ F g0) ^ (e 1) =
      (bind₁ F g0) ^ D := by
    rw [← pow_add, ← pow_add, add_assoc, Nat.sub_add_cancel heD]
  calc
    C (P.coeff e) * (bind₁ F g0) ^ (D - (e 0 + e 1)) * ((bind₁ F g0) ^ e 0 * X 0 ^ e 0) *
        ((bind₁ F g0) ^ e 1 * X 1 ^ e 1)
        = ((bind₁ F g0) ^ (D - (e 0 + e 1)) * (bind₁ F g0) ^ e 0 * (bind₁ F g0) ^ e 1) *
            (C (P.coeff e) * (X 0 ^ e 0 * X 1 ^ e 1)) := by ring
    _ = (bind₁ F g0) ^ D * (C (P.coeff e) * (X 0 ^ e 0 * X 1 ^ e 1)) := by rw [hpow]

private lemma eval_map_homogPlane (w : Fin 2 → ℂ) (t : ℂ)
    (P : Plane ℂ) (D : ℕ) (hD : P.totalDegree ≤ D)
    (u0 u1 : Polynomial (Plane ℂ)) (g0 : Plane ℂ) (hg0 : MvPolynomial.eval w g0 ≠ 0) :
    let z : Fin 2 → ℂ := ![((u0.map (MvPolynomial.eval w)).eval t) / MvPolynomial.eval w g0,
      ((u1.map (MvPolynomial.eval w)).eval t) / MvPolynomial.eval w g0]
    ((homogPlane D P u0 u1 g0).map (MvPolynomial.eval w)).eval t =
      (MvPolynomial.eval w g0) ^ D * MvPolynomial.eval z P := by
  intro z
  dsimp only [homogPlane]
  rw [Polynomial.map_sum]
  change Polynomial.evalRingHom t _ = _
  rw [map_sum]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have heD : e 0 + e 1 ≤ D := by
    have h1 : e.degree ≤ P.totalDegree := le_totalDegree he
    have h2 : e.degree = e 0 + e 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    omega
  change ((Polynomial.C (C (P.coeff e) * g0 ^ (D - (e 0 + e 1))) * u0 ^ e 0 * u1 ^ e 1).map
      (eval w)).eval t = (eval w g0) ^ D * eval z (monomial e (P.coeff e))
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_pow, map_mul, eval_C, map_pow, eval_monomial,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  have hz0 : (u0.map (eval w)).eval t = eval w g0 * z 0 := by
    simp only [z, Matrix.cons_val_zero]; exact (mul_div_cancel₀ _ hg0).symm
  have hz1 : (u1.map (eval w)).eval t = eval w g0 * z 1 := by
    simp only [z, Matrix.cons_val_one]; exact (mul_div_cancel₀ _ hg0).symm
  rw [hz0, hz1, mul_pow, mul_pow]
  have hpow : (eval w g0) ^ (D - (e 0 + e 1)) * (eval w g0) ^ (e 0) * (eval w g0) ^ (e 1) =
      (eval w g0) ^ D := by
    rw [← pow_add, ← pow_add, add_assoc, Nat.sub_add_cancel heD]
  calc
    P.coeff e * (eval w g0) ^ (D - (e 0 + e 1)) * ((eval w g0) ^ e 0 * z 0 ^ e 0) *
        ((eval w g0) ^ e 1 * z 1 ^ e 1)
        = ((eval w g0) ^ (D - (e 0 + e 1)) * (eval w g0) ^ e 0 * (eval w g0) ^ e 1) *
            (P.coeff e * (z 0 ^ e 0 * z 1 ^ e 1)) := by ring
    _ = (eval w g0) ^ D * (P.coeff e * (z 0 ^ e 0 * z 1 ^ e 1)) := by rw [hpow]

private lemma clear_denom_over_imageField (F : Fin 2 → Plane ℂ)
    (hinj : Function.Injective (bind₁ F)) (P : Polynomial (imageField F)) :
    ∃ (h : Plane ℂ) (Q : Polynomial (Plane ℂ)),
      h ≠ 0 ∧ Q.natDegree ≤ P.natDegree ∧ Q.map (phiF F) = Polynomial.C (phiF F h) * P := by
  have hrep : ∀ i, ∃ p q : Plane ℂ, q ≠ 0 ∧
      (P.coeff i).val = algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (bind₁ F p) /
        algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (bind₁ F q) := fun i =>
    (mem_imageField_iff F hinj (P.coeff i).val).mp (P.coeff i).property
  choose p q hq hpq using hrep
  let h : Plane ℂ := ∏ i ∈ Finset.range (P.natDegree + 1), q i
  have hh_ne : h ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hq i
  let Q : Polynomial (Plane ℂ) :=
    ∑ i ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial i (p i * ∏ k ∈ (Finset.range (P.natDegree + 1)).erase i, q k)
  have hQ_deg : Q.natDegree ≤ P.natDegree := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    dsimp only [Q]
    rw [← Polynomial.lcoeff_apply (R := Plane ℂ), map_sum]
    simp only [Polynomial.lcoeff_apply]
    apply Finset.sum_eq_zero
    intro x hx
    have hxi : x ≠ i := by have := Finset.mem_range.mp hx; omega
    simp [Polynomial.coeff_monomial, hxi]
  refine ⟨h, Q, hh_ne, hQ_deg, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  by_cases hi : i ≤ P.natDegree
  · have himem : i ∈ Finset.range (P.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    have hQi : Q.coeff i = p i * ∏ k ∈ (Finset.range (P.natDegree + 1)).erase i, q k := by
      dsimp only [Q]
      rw [← Polynomial.lcoeff_apply (R := Plane ℂ), map_sum]
      simp only [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single i]
      · simp [Polynomial.coeff_monomial]
      · intro x _ hxi; simp [Polynomial.coeff_monomial, hxi]
      · intro hni; exact (hni himem).elim
    change algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (bind₁ F (Q.coeff i)) =
      algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (bind₁ F h) * (P.coeff i).val
    rw [hQi, map_mul, map_mul, map_prod, map_prod, hpq i]
    have hprod : algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (bind₁ F h) =
        algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (bind₁ F (q i)) *
          ∏ k ∈ (Finset.range (P.natDegree + 1)).erase i,
            algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (bind₁ F (q k)) := by
      dsimp [h]
      rw [← Finset.mul_prod_erase _ _ himem, map_mul, map_mul, map_prod, map_prod]
    have hqi' : algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (bind₁ F (q i)) ≠ 0 := fun hz =>
      hq i (hinj (IsFractionRing.injective (Plane ℂ) (FractionRing (Plane ℂ)) (by simpa using hz)))
    rw [hprod]
    field_simp [hqi']
  · have hQi : Q.coeff i = 0 := by
      dsimp only [Q]
      rw [← Polynomial.lcoeff_apply (R := Plane ℂ), map_sum]
      simp only [Polynomial.lcoeff_apply]
      apply Finset.sum_eq_zero
      intro x hx
      have hxi : x ≠ i := by have := Finset.mem_range.mp hx; omega
      simp [Polynomial.coeff_monomial, hxi]
    rw [hQi, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private lemma card_roots_toFinset_eq_natDegree {f : Polynomial ℂ} (hsep : f.Separable) :
    f.roots.toFinset.card = f.natDegree := by
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hnodup : f.roots.Nodup := Polynomial.nodup_roots hsep
  rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplits.natDegree_eq_card_roots]

private lemma map_phiF_aeval (F : Fin 2 → Plane ℂ) (ell : Plane ℂ) (Q : Polynomial (Plane ℂ)) :
    Polynomial.aeval (algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) ell) (Q.map (phiF F)) =
      algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (Q.eval₂ (bind₁ F).toRingHom ell) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | monomial n p =>
    rw [Polynomial.C_mul_X_pow_eq_monomial.symm, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, map_mul, map_pow]
    rfl

private lemma div_clear_over_imageField (F : Fin 2 → Plane ℂ) (hinjF : Function.Injective (bind₁ F))
    (ell hm : Plane ℂ) (m R : Polynomial (Plane ℂ))
    (_hα_int : IsIntegral (imageField F) (algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) ell))
    (hm_map : m.map (phiF F) = Polynomial.C (phiF F hm) *
      minpoly (imageField F) (algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) ell))
    (hvan : Polynomial.aeval (algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) ell) (R.map (phiF F)) = 0) :
    ∃ (h : Plane ℂ) (Q : Polynomial (Plane ℂ)),
      h ≠ 0 ∧ Polynomial.C (h * hm) * R = Q * m := by
  have hφF_inj : Function.Injective (phiF F) := phiF_injective F hinjF
  obtain ⟨QK, hQK⟩ := minpoly.dvd (imageField F) _ hvan
  obtain ⟨h, Q, hh_ne, _, hQ_map⟩ := clear_denom_over_imageField F hinjF QK
  refine ⟨h, Q, hh_ne, ?_⟩
  apply Polynomial.map_injective (phiF F) hφF_inj
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hQ_map, hm_map, hQK]
  have hC_mul : Polynomial.C (phiF F (h * hm)) =
      Polynomial.C (phiF F h) * Polynomial.C (phiF F hm) := by
    rw [map_mul, Polynomial.C_mul]
  rw [hC_mul]
  ring

private structure SheetData (F : Fin 2 → Plane ℂ) (d : ℕ) (a b : ℂ) where
  hm : Plane ℂ
  m : Polynomial (Plane ℂ)
  g0 : Plane ℂ
  uPoly : Fin 2 → Polynomial (Plane ℂ)
  dsep : Plane ℂ
  A3 : Polynomial (Plane ℂ)
  B3 : Polynomial (Plane ℂ)
  hF : Fin 2 → Plane ℂ
  QF : Fin 2 → Polynomial (Plane ℂ)
  hell : Plane ℂ
  Qell : Polynomial (Plane ℂ)
  hhm_ne : hm ≠ 0
  hm_deg : m.natDegree = d
  hm_lead : m.coeff d = hm
  hm_vanish : bind₁ (![F 0, F 1, C a * X 0 + C b * X 1] : Fin 3 → Plane ℂ) (polyTo3 m) = 0
  hg0_ne : g0 ≠ 0
  hu_deg : ∀ i, (uPoly i).natDegree < d
  hu_eval : ∀ i, (uPoly i).eval₂ (bind₁ F).toRingHom (C a * X 0 + C b * X 1) = bind₁ F g0 * X i
  hdsep_ne : dsep ≠ 0
  hbez : A3 * m + B3 * m.derivative = Polynomial.C dsep
  hhF_ne : ∀ i, hF i ≠ 0
  hQF_eq : ∀ i, Polynomial.C (hF i * hm) *
      (homogPlane (F i).totalDegree (F i) (uPoly 0) (uPoly 1) g0 -
        Polynomial.C (g0 ^ (F i).totalDegree * X i)) = QF i * m
  hhell_ne : hell ≠ 0
  hQell_eq : Polynomial.C (hell * hm) *
      (Polynomial.C (C a) * uPoly 0 + Polynomial.C (C b) * uPoly 1 -
        Polynomial.C g0 * Polynomial.X) = Qell * m

private lemma power_basis_clear (F : Fin 2 → Plane ℂ)
    (hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)))
    (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    let d := Module.finrank (imageField F) (FractionRing (Plane ℂ))
    let ell : Plane ℂ := C a * X 0 + C b * X 1
    ∃ (g0 : Plane ℂ) (uPoly : Fin 2 → Polynomial (Plane ℂ)),
      g0 ≠ 0 ∧ (∀ i, (uPoly i).natDegree < d) ∧
      (∀ i, (uPoly i).eval₂ (bind₁ F).toRingHom ell = bind₁ F g0 * X i) := by
  classical
  intro d ell
  let L := FractionRing (Plane ℂ)
  let K := imageField F
  have hinjF : Function.Injective (bind₁ F) := gi_injective F hJ
  have : FiniteDimensional K L := finiteDimensional_imageField F hinjF
  let α : L := algebraMap (Plane ℂ) L ell
  have hα_int : IsIntegral K α := IsIntegral.of_finite K α
  have hα_top : IntermediateField.adjoin K ({α} : Set L) = ⊤ := formanek_linear F hJ a b hab
  have hPmin_deg : (minpoly K α).natDegree = d := by
    have h1 := IntermediateField.adjoin.finrank hα_int
    rw [hα_top] at h1
    have h2 : Module.finrank K (⊤ : IntermediateField K L) = Module.finrank K L :=
      LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    exact h1.symm.trans h2
  have hpower : ∀ i : Fin 2, ∃ c : Fin d → K,
      algebraMap (Plane ℂ) L (X i) = ∑ j : Fin d, (c j).val * α ^ j.val := by
    intro i
    let pb := IntermediateField.adjoin.powerBasis hα_int
    have hdim : pb.dim = d := by
      have h1 : Module.finrank K (IntermediateField.adjoin K ({α} : Set L)) = pb.dim := pb.finrank
      have h2 : Module.finrank K (IntermediateField.adjoin K ({α} : Set L)) = (minpoly K α).natDegree :=
        IntermediateField.adjoin.finrank hα_int
      exact h1.symm.trans (h2.trans hPmin_deg)
    have hmem : algebraMap (Plane ℂ) L (X i) ∈ IntermediateField.adjoin K ({α} : Set L) := by
      rw [hα_top]; trivial
    let x_sub : IntermediateField.adjoin K ({α} : Set L) := ⟨algebraMap (Plane ℂ) L (X i), hmem⟩
    have hrepr := pb.basis.sum_repr x_sub
    have hval := congrArg Subtype.val hrepr
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at hval
    let eFin : Fin d ≃ Fin pb.dim := finCongr hdim.symm
    refine ⟨fun j => pb.basis.repr x_sub (eFin j), ?_⟩
    change x_sub.val = _
    rw [← hval]
    refine (Fintype.sum_equiv eFin _ _ fun j => ?_).symm
    have hgen : (pb.basis (eFin j)).val = α ^ j.val := by
      rw [PowerBasis.basis_eq_pow]
      change ((pb.gen : L)) ^ (eFin j).val = α ^ j.val
      simp [pb, eFin, IntermediateField.adjoin.powerBasis_gen]
    rw [Algebra.smul_def, hgen]
    rfl
  choose cX hcX using hpower
  let cPoly : Fin 2 → Polynomial K := fun i =>
    ∑ j : Fin d, Polynomial.monomial j.val (cX i j)
  have hd_pos : 0 < d := by dsimp only [d]; exact Module.finrank_pos
  have hcPoly_deg : ∀ i, (cPoly i).natDegree < d := by
    intro i
    have hle : (cPoly i).natDegree ≤ d - 1 := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      dsimp only [cPoly]
      rw [← Polynomial.lcoeff_apply (R := K), map_sum]
      simp only [Polynomial.lcoeff_apply]
      apply Finset.sum_eq_zero
      intro j _
      have hne : j.val ≠ n := by omega
      simp [Polynomial.coeff_monomial, hne]
    omega
  have hcPoly_aeval : ∀ i, Polynomial.aeval α (cPoly i) = algebraMap (Plane ℂ) L (X i) := by
    intro i
    rw [hcX i]
    dsimp only [cPoly]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X]
    rfl
  obtain ⟨g0_0, u0_raw, hg0_0, hu0_raw_deg, hu0_raw_map⟩ := clear_denom_over_imageField F hinjF (cPoly 0)
  obtain ⟨g0_1, u1_raw, hg0_1, hu1_raw_deg, hu1_raw_map⟩ := clear_denom_over_imageField F hinjF (cPoly 1)
  let g0 : Plane ℂ := g0_0 * g0_1
  have hg0_ne : g0 ≠ 0 := mul_ne_zero hg0_0 hg0_1
  let uPoly : Fin 2 → Polynomial (Plane ℂ) :=
    ![Polynomial.C g0_1 * u0_raw, Polynomial.C g0_0 * u1_raw]
  refine ⟨g0, uPoly, hg0_ne, ?_, ?_⟩
  · intro i
    rcases fin2_or i with rfl | rfl
    · exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (hu0_raw_deg.trans_lt (hcPoly_deg 0))
    · exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (hu1_raw_deg.trans_lt (hcPoly_deg 1))
  · intro i
    apply IsFractionRing.injective (Plane ℂ) L
    rw [← map_phiF_aeval F ell (uPoly i)]
    rcases fin2_or i with rfl | rfl
    · change Polynomial.aeval α ((Polynomial.C g0_1 * u0_raw).map (phiF F)) =
        algebraMap (Plane ℂ) L (bind₁ F (g0_0 * g0_1) * X 0)
      rw [Polynomial.map_mul, Polynomial.map_C, hu0_raw_map, map_mul, map_mul,
        Polynomial.aeval_C, Polynomial.aeval_C, hcPoly_aeval 0, map_mul, map_mul, map_mul]
      change (algebraMap (Plane ℂ) L (bind₁ F g0_1)) *
        ((algebraMap (Plane ℂ) L (bind₁ F g0_0)) * algebraMap (Plane ℂ) L (X 0)) = _
      ring
    · change Polynomial.aeval α ((Polynomial.C g0_0 * u1_raw).map (phiF F)) =
        algebraMap (Plane ℂ) L (bind₁ F (g0_0 * g0_1) * X 1)
      rw [Polynomial.map_mul, Polynomial.map_C, hu1_raw_map, map_mul, map_mul,
        Polynomial.aeval_C, Polynomial.aeval_C, hcPoly_aeval 1, map_mul, map_mul, map_mul]
      change (algebraMap (Plane ℂ) L (bind₁ F g0_0)) *
        ((algebraMap (Plane ℂ) L (bind₁ F g0_1)) * algebraMap (Plane ℂ) L (X 1)) = _
      ring

private lemma algebraic_sheet_data (F : Fin 2 → Plane ℂ)
    (hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)))
    (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    Nonempty (SheetData F (Module.finrank (imageField F) (FractionRing (Plane ℂ))) a b) := by
  classical
  let d := Module.finrank (imageField F) (FractionRing (Plane ℂ))
  let ell : Plane ℂ := C a * X 0 + C b * X 1
  let sub : Fin 3 → Plane ℂ := ![F 0, F 1, ell]
  let L := FractionRing (Plane ℂ)
  let K := imageField F
  have hinjF : Function.Injective (bind₁ F) := gi_injective F hJ
  have : FiniteDimensional K L := finiteDimensional_imageField F hinjF
  have hφF_inj : Function.Injective (phiF F) := phiF_injective F hinjF
  let α : L := algebraMap (Plane ℂ) L ell
  have hα_int : IsIntegral K α := IsIntegral.of_finite K α
  have hα_top : IntermediateField.adjoin K ({α} : Set L) = ⊤ := formanek_linear F hJ a b hab
  let Pmin : Polynomial K := minpoly K α
  have hPmin_mon : Pmin.Monic := minpoly.monic hα_int
  have hPmin_deg : Pmin.natDegree = d := by
    have h1 := IntermediateField.adjoin.finrank hα_int
    rw [hα_top] at h1
    have h2 : Module.finrank K (⊤ : IntermediateField K L) = Module.finrank K L :=
      LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    exact h1.symm.trans h2
  have hPmin_sep : Pmin.Separable := (minpoly.irreducible hα_int).separable
  obtain ⟨hm, m, hhm_ne, _, hm_map⟩ := clear_denom_over_imageField F hinjF Pmin
  have hm_deg : m.natDegree = d := by
    rw [← Polynomial.natDegree_map_eq_of_injective hφF_inj, hm_map]
    have hne : phiF F hm ≠ 0 := fun hz => hhm_ne (hφF_inj (by simpa using hz))
    rw [Polynomial.natDegree_C_mul hne, hPmin_deg]
  have hm_lead : m.coeff d = hm := by
    apply hφF_inj
    have h := congrArg (fun p : Polynomial K => p.coeff d) hm_map
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul] at h
    have hld : Pmin.coeff d = 1 := by rw [← hPmin_deg]; exact hPmin_mon.coeff_natDegree
    rw [hld, mul_one] at h
    exact h
  have hm_vanish : bind₁ sub (polyTo3 m) = 0 := by
    rw [bind₁_polyTo3]
    apply IsFractionRing.injective (Plane ℂ) L
    rw [map_zero, ← map_phiF_aeval F ell m, hm_map, map_mul, Polynomial.aeval_C,
      minpoly.aeval K α, mul_zero]
  obtain ⟨g0, uPoly, hg0_ne, huPoly_deg, huPoly_eval⟩ := power_basis_clear F hJ a b hab
  rcases hPmin_sep with ⟨AK, BK, hABK⟩
  obtain ⟨hA, A3_raw, hhA_ne, _, hA_map⟩ := clear_denom_over_imageField F hinjF AK
  obtain ⟨hB, B3_raw, hhB_ne, _, hB_map⟩ := clear_denom_over_imageField F hinjF BK
  let dsep : Plane ℂ := hA * hB * hm
  have hdsep_ne : dsep ≠ 0 := mul_ne_zero (mul_ne_zero hhA_ne hhB_ne) hhm_ne
  let A3 : Polynomial (Plane ℂ) := Polynomial.C hB * A3_raw
  let B3 : Polynomial (Plane ℂ) := Polynomial.C hA * B3_raw
  have hbez : A3 * m + B3 * m.derivative = Polynomial.C dsep := by
    apply Polynomial.map_injective (phiF F) hφF_inj
    dsimp only [A3, B3]
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
      ← Polynomial.derivative_map, hA_map, hB_map, hm_map, Polynomial.derivative_C_mul]
    have hC_dsep : Polynomial.C (phiF F dsep) =
        Polynomial.C (phiF F hA) * Polynomial.C (phiF F hB) * Polynomial.C (phiF F hm) := by
      dsimp only [dsep]
      rw [map_mul (phiF F), map_mul (phiF F), Polynomial.C_mul, Polynomial.C_mul]
    rw [hC_dsep]
    calc
      Polynomial.C (phiF F hB) * (Polynomial.C (phiF F hA) * AK) * (Polynomial.C (phiF F hm) * Pmin) +
          Polynomial.C (phiF F hA) * (Polynomial.C (phiF F hB) * BK) *
            (Polynomial.C (phiF F hm) * Pmin.derivative)
          = Polynomial.C (phiF F hA) * Polynomial.C (phiF F hB) * Polynomial.C (phiF F hm) *
              (AK * Pmin + BK * Pmin.derivative) := by ring
      _ = Polynomial.C (phiF F hA) * Polynomial.C (phiF F hB) * Polynomial.C (phiF F hm) * 1 := by
          rw [hABK]
      _ = Polynomial.C (phiF F hA) * Polynomial.C (phiF F hB) * Polynomial.C (phiF F hm) := mul_one _
  let R_F : Fin 2 → Polynomial (Plane ℂ) := fun i =>
    homogPlane (F i).totalDegree (F i) (uPoly 0) (uPoly 1) g0 -
      Polynomial.C (g0 ^ (F i).totalDegree * X i)
  have hRF_div : ∀ i : Fin 2, ∃ (hi : Plane ℂ) (Qi : Polynomial (Plane ℂ)),
      hi ≠ 0 ∧ Polynomial.C (hi * hm) * R_F i = Qi * m := by
    intro i
    have hvan : Polynomial.aeval α ((R_F i).map (phiF F)) = 0 := by
      rw [map_phiF_aeval F ell (R_F i)]
      dsimp only [R_F]
      rw [Polynomial.eval₂_sub, eval₂_homogPlane F ell (F i) (F i).totalDegree le_rfl
        (uPoly 0) (uPoly 1) g0 (huPoly_eval 0) (huPoly_eval 1), Polynomial.eval₂_C]
      have hbind_eq : bind₁ F (g0 ^ (F i).totalDegree * X i) = (bind₁ F g0) ^ (F i).totalDegree * F i := by
        rw [map_mul, map_pow, bind₁_X_right]
      change algebraMap (Plane ℂ) L ((bind₁ F g0) ^ (F i).totalDegree * F i -
        bind₁ F (g0 ^ (F i).totalDegree * X i)) = 0
      rw [hbind_eq, sub_self, map_zero]
    exact div_clear_over_imageField F hinjF ell hm m (R_F i) hα_int hm_map hvan
  choose hF QF hhF_ne hQF_eq using hRF_div
  let R_ell : Polynomial (Plane ℂ) :=
    Polynomial.C (C a) * uPoly 0 + Polynomial.C (C b) * uPoly 1 - Polynomial.C g0 * Polynomial.X
  have hRell_div : ∃ (hell : Plane ℂ) (Qell : Polynomial (Plane ℂ)),
      hell ≠ 0 ∧ Polynomial.C (hell * hm) * R_ell = Qell * m := by
    have hvan : Polynomial.aeval α (R_ell.map (phiF F)) = 0 := by
      rw [map_phiF_aeval F ell R_ell]
      dsimp only [R_ell]
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_C,
        Polynomial.eval₂_X, huPoly_eval 0, huPoly_eval 1]
      change algebraMap (Plane ℂ) L
        (bind₁ F (C a) * (bind₁ F g0 * X 0) + bind₁ F (C b) * (bind₁ F g0 * X 1) -
          bind₁ F g0 * ell) = 0
      rw [bind₁_C_right, bind₁_C_right]
      have hzero : C a * (bind₁ F g0 * X 0) + C b * (bind₁ F g0 * X 1) - bind₁ F g0 * ell = 0 := by
        dsimp [ell]; ring
      rw [hzero, map_zero]
    exact div_clear_over_imageField F hinjF ell hm m R_ell hα_int hm_map hvan
  obtain ⟨hell, Qell, hhell_ne, hQell_eq⟩ := hRell_div
  exact ⟨⟨hm, m, g0, uPoly, dsep, A3, B3, hF, QF, hell, Qell,
    hhm_ne, hm_deg, hm_lead, hm_vanish, hg0_ne, huPoly_deg, huPoly_eval,
    hdsep_ne, hbez, hhF_ne, hQF_eq, hhell_ne, hQell_eq⟩⟩

private lemma separate_sheets_from_data (F : Fin 2 → Plane ℂ) (d : ℕ) (hd3 : 3 ≤ d)
    (a b : ℂ) (sd : SheetData F d a b) :
    let ell : Plane ℂ := C a * X 0 + C b * X 1
    let proj : (Fin 2 → ℂ) → ℂ := fun z => a * z 0 + b * z 1
    let sub : Fin 3 → Plane ℂ := ![F 0, F 1, ell]
    ∃ (g : Plane ℂ) (U : Fin 2 → MvPolynomial (Fin 3) ℂ), g ≠ 0 ∧
      (∀ i, MvPolynomial.degreeOf 2 (U i) < d ∧
        MvPolynomial.bind₁ sub (U i) = MvPolynomial.bind₁ F g * X i) ∧
      ∀ w : Fin 2 → ℂ, MvPolynomial.eval w g ≠ 0 →
        ∃ S : Finset (Fin 2 → ℂ), S.card = d ∧
          (∀ z, z ∈ S ↔ (fun i => MvPolynomial.eval z (F i)) = w) ∧
          Set.InjOn proj (S : Set (Fin 2 → ℂ)) := by
  classical
  intro ell proj sub
  rcases sd with ⟨hm, m, g0, uPoly, dsep, A3, B3, hF, QF, hell, Qell,
    hhm_ne, hm_deg, hm_lead, hm_vanish, hg0_ne, hu_deg, hu_eval,
    hdsep_ne, hbez, hhF_ne, hQF_eq, hhell_ne, hQell_eq⟩
  let hextra : Plane ℂ := hm * dsep * hF 0 * hF 1 * hell
  have hhextra_ne : hextra ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hhm_ne hdsep_ne) (hhF_ne 0)) (hhF_ne 1))
      hhell_ne
  let g : Plane ℂ := hextra * g0
  have hg_ne : g ≠ 0 := mul_ne_zero hhextra_ne hg0_ne
  let U : Fin 2 → MvPolynomial (Fin 3) ℂ := fun i => embed23 hextra * polyTo3 (uPoly i)
  refine ⟨g, U, hg_ne, ?_, ?_⟩
  · intro i
    constructor
    · have h1 := degreeOf_mul_le (2 : Fin 3) (embed23 hextra) (polyTo3 (uPoly i))
      rw [degreeOf_two_embed23, zero_add] at h1
      exact h1.trans_lt ((degreeOf_two_polyTo3 _).trans_lt (hu_deg i))
    · dsimp only [U]
      rw [map_mul, bind₁_embed23, bind₁_polyTo3, hu_eval i, ← mul_assoc, ← map_mul]
  · intro w hwg
    have hw_parts : eval w hextra ≠ 0 ∧ eval w g0 ≠ 0 := by
      dsimp only [g] at hwg; rw [map_mul] at hwg
      exact ⟨left_ne_zero_of_mul hwg, right_ne_zero_of_mul hwg⟩
    have hwg0 : eval w g0 ≠ 0 := hw_parts.2
    have hwhm : eval w hm ≠ 0 := by
      have h := hw_parts.1; dsimp only [hextra] at h; simp only [map_mul] at h
      exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h)))
    have hwdsep : eval w dsep ≠ 0 := by
      have h := hw_parts.1; dsimp only [hextra] at h; simp only [map_mul] at h
      exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h)))
    have hwhF0 : eval w (hF 0) ≠ 0 := by
      have h := hw_parts.1; dsimp only [hextra] at h; simp only [map_mul] at h
      exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    have hwhF1 : eval w (hF 1) ≠ 0 := by
      have h := hw_parts.1; dsimp only [hextra] at h; simp only [map_mul] at h
      exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
    have hwhF : ∀ i : Fin 2, eval w (hF i) ≠ 0 := fun i => by
      rcases fin2_or i with rfl | rfl
      · exact hwhF0
      · exact hwhF1
    have hwhell : eval w hell ≠ 0 := by
      have h := hw_parts.1; dsimp only [hextra] at h; simp only [map_mul] at h
      exact right_ne_zero_of_mul h
    let mw : Polynomial ℂ := m.map (eval w)
    have hmw_deg : mw.natDegree = d := by
      apply le_antisymm (Polynomial.natDegree_map_le.trans hm_deg.le)
      apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_map, hm_lead]
      exact hwhm
    have hmw_ne : mw ≠ 0 := by
      intro hz; rw [hz, Polynomial.natDegree_zero] at hmw_deg; omega
    have hmw_sep : mw.Separable := by
      have hbez_w := congrArg (Polynomial.map (eval w)) hbez
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        ← Polynomial.derivative_map] at hbez_w
      refine ⟨Polynomial.C (eval w dsep)⁻¹ * A3.map (eval w),
        Polynomial.C (eval w dsep)⁻¹ * B3.map (eval w), ?_⟩
      calc
        Polynomial.C (eval w dsep)⁻¹ * A3.map (eval w) * mw +
            Polynomial.C (eval w dsep)⁻¹ * B3.map (eval w) * mw.derivative
            = Polynomial.C (eval w dsep)⁻¹ *
                (A3.map (eval w) * mw + B3.map (eval w) * mw.derivative) := by ring
        _ = Polynomial.C (eval w dsep)⁻¹ * Polynomial.C (eval w dsep) := by rw [hbez_w]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hwdsep, map_one]
    have hroots_card : mw.roots.toFinset.card = d := by
      rw [card_roots_toFinset_eq_natDegree hmw_sep, hmw_deg]
    let zOf : ℂ → Fin 2 → ℂ := fun t =>
      ![((uPoly 0).map (eval w)).eval t / eval w g0,
        ((uPoly 1).map (eval w)).eval t / eval w g0]
    have hzOf_proj : ∀ t, mw.eval t = 0 → proj (zOf t) = t := by
      intro t ht
      dsimp only [mw] at ht
      have h1 := congrArg (fun p : Polynomial (Plane ℂ) => (p.map (eval w)).eval t) hQell_eq
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
        map_mul] at h1
      rw [ht, mul_zero] at h1
      have hRell_0 : ((Polynomial.C (C a) * uPoly 0 + Polynomial.C (C b) * uPoly 1 -
          Polynomial.C g0 * Polynomial.X).map (eval w)).eval t = 0 :=
        (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hwhell hwhm)
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, eval_C] at hRell_0
      dsimp only [proj, zOf, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hmul : eval w g0 * (a * (((uPoly 0).map (eval w)).eval t / eval w g0) +
          b * (((uPoly 1).map (eval w)).eval t / eval w g0) - t) = 0 := by
        field_simp [hwg0]
        linear_combination hRell_0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hwg0)
    have hzOf_Ev : ∀ t, mw.eval t = 0 → (fun i => eval (zOf t) (F i)) = w := by
      intro t ht
      dsimp only [mw] at ht
      funext i
      have h1 := congrArg (fun p : Polynomial (Plane ℂ) => (p.map (eval w)).eval t) (hQF_eq i)
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.map_mul, Polynomial.eval_mul, map_mul, ht, mul_zero] at h1
      have hRF_0 : (((homogPlane (F i).totalDegree (F i) (uPoly 0) (uPoly 1) g0 -
          Polynomial.C (g0 ^ (F i).totalDegree * X i)).map (eval w)).eval t) = 0 :=
        (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (hwhF i) hwhm)
      rw [Polynomial.map_sub, Polynomial.eval_sub,
        eval_map_homogPlane w t (F i) (F i).totalDegree le_rfl (uPoly 0) (uPoly 1) g0 hwg0,
        Polynomial.map_C, Polynomial.eval_C, map_mul, map_pow, eval_X] at hRF_0
      have hsub : (eval w g0) ^ (F i).totalDegree * (eval (zOf t) (F i) - w i) = 0 := by
        dsimp only [zOf]; linear_combination hRF_0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (pow_ne_zero _ hwg0))
    let S : Finset (Fin 2 → ℂ) := mw.roots.toFinset.image zOf
    refine ⟨S, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn, hroots_card]
      intro t1 ht1 t2 ht2 hEq
      have ht1' : mw.eval t1 = 0 := (Polynomial.mem_roots hmw_ne).mp (Multiset.mem_toFinset.mp ht1)
      have ht2' : mw.eval t2 = 0 := (Polynomial.mem_roots hmw_ne).mp (Multiset.mem_toFinset.mp ht2)
      rw [← hzOf_proj t1 ht1', ← hzOf_proj t2 ht2', hEq]
    · intro z
      constructor
      · intro hz
        rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
        exact hzOf_Ev t ((Polynomial.mem_roots hmw_ne).mp (Multiset.mem_toFinset.mp ht))
      · intro hEvz
        have hmw_proj : mw.eval (proj z) = 0 := by
          have h1 := congrArg (eval z) hm_vanish
          rw [map_zero, eval_bind₁_3] at h1
          have hF0 : eval z (F 0) = w 0 := congrFun hEvz 0
          have hF1 : eval z (F 1) = w 1 := congrFun hEvz 1
          have hell_z : eval z ell = proj z := by simp [ell, proj]
          rw [hF0, hF1, hell_z, eval_polyTo3] at h1
          exact h1
        have hz_eq : z = zOf (proj z) := by
          funext i
          have h1 := congrArg (eval z) (hu_eval i)
          rw [← bind₁_polyTo3 F ell (uPoly i), eval_bind₁_3, map_mul, eval_bind₁_2, eval_X] at h1
          have hF0 : eval z (F 0) = w 0 := congrFun hEvz 0
          have hF1 : eval z (F 1) = w 1 := congrFun hEvz 1
          have hell_z : eval z ell = proj z := by simp [ell, proj]
          have hFw : (fun j : Fin 2 => eval z (F j)) = w := hEvz
          rw [hF0, hF1, hell_z, hFw, eval_polyTo3] at h1
          rcases fin2_or i with rfl | rfl
          · change z 0 = ((uPoly 0).map (eval w)).eval (proj z) / eval w g0
            apply eq_div_of_mul_eq hwg0
            linear_combination -h1
          · change z 1 = ((uPoly 1).map (eval w)).eval (proj z) / eval w g0
            apply eq_div_of_mul_eq hwg0
            linear_combination -h1
        rw [hz_eq]
        exact Finset.mem_image.mpr ⟨proj z,
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmw_ne).mpr hmw_proj), rfl⟩
    · intro z1 hz1 z2 hz2 hproj
      rcases Finset.mem_image.mp hz1 with ⟨t1, ht1, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨t2, ht2, rfl⟩
      have ht1' : mw.eval t1 = 0 := (Polynomial.mem_roots hmw_ne).mp (Multiset.mem_toFinset.mp ht1)
      have ht2' : mw.eval t2 = 0 := (Polynomial.mem_roots hmw_ne).mp (Multiset.mem_toFinset.mp ht2)
      rw [hzOf_proj t1 ht1', hzOf_proj t2 ht2'] at hproj
      rw [hproj]

private lemma separate_sheets_aux (F : Fin 2 → Plane ℂ)
    (hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)))
    (hd3 : 3 ≤ Module.finrank (imageField F) (FractionRing (Plane ℂ)))
    (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    let d := Module.finrank (imageField F) (FractionRing (Plane ℂ))
    let ell : Plane ℂ := C a * X 0 + C b * X 1
    let proj : (Fin 2 → ℂ) → ℂ := fun z => a * z 0 + b * z 1
    let sub : Fin 3 → Plane ℂ := ![F 0, F 1, ell]
    ∃ (g : Plane ℂ) (U : Fin 2 → MvPolynomial (Fin 3) ℂ), g ≠ 0 ∧
      (∀ i, MvPolynomial.degreeOf 2 (U i) < d ∧
        MvPolynomial.bind₁ sub (U i) = MvPolynomial.bind₁ F g * X i) ∧
      ∀ w : Fin 2 → ℂ, MvPolynomial.eval w g ≠ 0 →
        ∃ S : Finset (Fin 2 → ℂ), S.card = d ∧
          (∀ z, z ∈ S ↔ (fun i => MvPolynomial.eval z (F i)) = w) ∧
          Set.InjOn proj (S : Set (Fin 2 → ℂ)) := by
  obtain ⟨sd⟩ := algebraic_sheet_data F hJ a b hab
  exact separate_sheets_from_data F _ hd3 a b sd

end
end Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheetsAux

open MvPolynomial Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheetsAux in
theorem Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheets : (by
  classical
  exact
    let k := ℂ
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let Ev := fun (F : Fin 2 → A) (a : Fin 2 → k) (i : Fin 2) => MvPolynomial.eval a (F i)
    let L := FractionRing A
    let fieldOf := fun F : Fin 2 → A => IntermediateField.adjoin k
      (Set.range (fun i : Fin 2 => algebraMap A L (F i)))
    ∀ F : Fin 2 → A, IsUnit (J (F 0) (F 1)) → ¬ Inv F →
    let d := Module.finrank (fieldOf F) L
    3 ≤ d ∧ ∀ a b : k, (a ≠ 0 ∨ b ≠ 0) →
      let ell := MvPolynomial.C a * X 0 + MvPolynomial.C b * X 1
      let proj := fun z : Fin 2 → k => a*z 0 + b*z 1
      let sub : Fin 3 → A := ![F 0, F 1, ell]
      ∃ (g : A) (U : Fin 2 → MvPolynomial (Fin 3) k), g ≠ 0 ∧
        (∀ i, MvPolynomial.degreeOf 2 (U i) < d ∧
          MvPolynomial.bind₁ sub (U i) = MvPolynomial.bind₁ F g * X i) ∧
        ∀ w : Fin 2 → k, MvPolynomial.eval w g ≠ 0 →
          ∃ S : Finset (Fin 2 → k), S.card = d ∧
            (∀ z, z ∈ S ↔ Ev F z = w) ∧ Set.InjOn proj (S : Set (Fin 2 → k))) := by
  classical
  intro k A X J Inv Ev L fieldOf F hJ hnotInv d
  have : FiniteDimensional (fieldOf F) L := finiteDimensional_imageField F (gi_injective F hJ)
  have hd3 : 3 ≤ d :=
    (Conjectures.PlanarJacobian.GenericDegreeAtLeastThree
      Conjectures.PlanarJacobian.GaloisCase F hJ hnotInv).2
  exact ⟨hd3, fun a b hab => separate_sheets_aux F hJ hd3 a b hab⟩
