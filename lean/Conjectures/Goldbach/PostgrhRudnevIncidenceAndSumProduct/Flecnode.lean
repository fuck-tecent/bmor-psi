import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.PolyAlgebra

namespace Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.Flecnode

open MvPolynomial Polynomial Finset BigOperators
open Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.PolyAlgebra

noncomputable section

variable {K : Type*} [Field K]

/-- Partial derivatives of `f : Poly3 K` in coordinates `0, 1, 2` (`x, y, z`). -/
def fx (f : Poly3 K) : Poly3 K := MvPolynomial.pderiv (0 : Fin 3) f
def fy (f : Poly3 K) : Poly3 K := MvPolynomial.pderiv (1 : Fin 3) f
def fz (f : Poly3 K) : Poly3 K := MvPolynomial.pderiv (2 : Fin 3) f

/-- Polynomial implicit differential operators `fz * D_x` and `fz * D_y`. -/
def DxPoly (f P : Poly3 K) : Poly3 K := fz f * fx P - fx f * fz P
def DyPoly (f P : Poly3 K) : Poly3 K := fz f * fy P - fy f * fz P

/-- Numerators of the second fundamental form `r, s, t2` over `fz^3`. -/
def R0 (f : Poly3 K) : Poly3 K := -(fz f * DxPoly f (fx f) - fx f * DxPoly f (fz f))
def S0 (f : Poly3 K) : Poly3 K := -(fz f * DyPoly f (fx f) - fx f * DyPoly f (fz f))
def T0 (f : Poly3 K) : Poly3 K := -(fz f * DyPoly f (fy f) - fy f * DyPoly f (fz f))

/-- Numerators of the third-order implicit derivatives `α, β, γ, δ` over `fz^5`. -/
def A0 (f : Poly3 K) : Poly3 K := fz f * DxPoly f (R0 f) - 3 * R0 f * DxPoly f (fz f)
def B0 (f : Poly3 K) : Poly3 K := fz f * DyPoly f (R0 f) - 3 * R0 f * DyPoly f (fz f)
def C0 (f : Poly3 K) : Poly3 K := fz f * DyPoly f (S0 f) - 3 * S0 f * DyPoly f (fz f)
def D0 (f : Poly3 K) : Poly3 K := fz f * DyPoly f (T0 f) - 3 * T0 f * DyPoly f (fz f)

/-- Pseudo-division remainder `L1 * m + L0` of the cubic `Q3(m)` modulo the quadratic `Q2(m)`. -/
def L1Poly (f : Poly3 K) : Poly3 K :=
  3 * B0 f * T0 f ^ 2 - D0 f * R0 f * T0 f - 2 * S0 f * (3 * C0 f * T0 f - 2 * D0 f * S0 f)

def L0Poly (f : Poly3 K) : Poly3 K :=
  A0 f * T0 f ^ 2 - R0 f * (3 * C0 f * T0 f - 2 * D0 f * S0 f)

/-- Explicit flecnode resultant polynomial `Res_m(Q2, Q3)` (up to `T0` factor). -/
def FlecPoly (f : Poly3 K) : Poly3 K :=
  R0 f * L1Poly f ^ 2 - 2 * S0 f * L1Poly f * L0Poly f + T0 f * L0Poly f ^ 2

/-- Hessian discriminant `S0^2 - R0 * T0`. -/
def HessDisc (f : Poly3 K) : Poly3 K := S0 f ^ 2 - R0 f * T0 f

lemma totalDegree_pderiv_le (i : Fin 3) (P : Poly3 K) :
    (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  have hcs : (MvPolynomial.pderiv i P).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_pderiv] at hcs
  have hP : P.coeff (s + Finsupp.single i 1) ≠ 0 := fun h0 => by simp [h0] at hcs
  have hmem : s + Finsupp.single i 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hP
  have hle := MvPolynomial.le_totalDegree hmem
  have hsum : ((s + Finsupp.single i 1).sum fun _ e => e) = (s.sum fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

lemma totalDegree_fx_le (P : Poly3 K) : (fx P).totalDegree ≤ P.totalDegree :=
  (totalDegree_pderiv_le 0 P).trans (Nat.sub_le _ _)

lemma totalDegree_fy_le (P : Poly3 K) : (fy P).totalDegree ≤ P.totalDegree :=
  (totalDegree_pderiv_le 1 P).trans (Nat.sub_le _ _)

lemma totalDegree_fz_le (P : Poly3 K) : (fz P).totalDegree ≤ P.totalDegree :=
  (totalDegree_pderiv_le 2 P).trans (Nat.sub_le _ _)

private lemma totalDegree_sub_le (P Q : Poly3 K) :
    (P - Q).totalDegree ≤ max P.totalDegree Q.totalDegree := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (le_max_left _ _) ?_)
  rw [← neg_one_smul K]
  exact (MvPolynomial.totalDegree_smul_le (-1 : K) Q).trans (le_max_right _ _)

private lemma totalDegree_neg_le (P : Poly3 K) : (-P).totalDegree ≤ P.totalDegree := by
  rw [← neg_one_smul K]
  exact MvPolynomial.totalDegree_smul_le (-1 : K) P

private lemma totalDegree_two_mul_le (P : Poly3 K) : (2 * P).totalDegree ≤ P.totalDegree := by
  have h : (2 : Poly3 K) * P = (2 : K) • P := by
    rw [MvPolynomial.smul_eq_C_mul, map_ofNat]
  rw [h]; exact MvPolynomial.totalDegree_smul_le _ _

private lemma totalDegree_three_mul_le (P : Poly3 K) : (3 * P).totalDegree ≤ P.totalDegree := by
  have h : (3 : Poly3 K) * P = (3 : K) • P := by
    rw [MvPolynomial.smul_eq_C_mul, map_ofNat]
  rw [h]; exact MvPolynomial.totalDegree_smul_le _ _

private lemma eval3_pow (P : Poly3 K) (n : ℕ) (p : Pt3 K) :
    eval3 (P ^ n) p = (eval3 P p) ^ n := by
  unfold eval3; exact map_pow _ P n

private lemma eval3_two (p : Pt3 K) : eval3 (2 : Poly3 K) p = 2 := by
  unfold eval3; exact map_ofNat _ 2

private lemma eval3_three (p : Pt3 K) : eval3 (3 : Poly3 K) p = 3 := by
  unfold eval3; exact map_ofNat _ 3

private lemma restrict_sub (L : Line3 K) (P Q : Poly3 K) :
    L.restrict (P - Q) = L.restrict P - L.restrict Q := by
  unfold Line3.restrict; exact map_sub _ P Q

private lemma restrict_neg (L : Line3 K) (P : Poly3 K) :
    L.restrict (-P) = -L.restrict P := by
  unfold Line3.restrict; exact map_neg _ P

private lemma restrict_C (L : Line3 K) (c : K) :
    L.restrict (MvPolynomial.C c) = Polynomial.C c := by
  unfold Line3.restrict; simp [Polynomial.algebraMap_eq]

private lemma restrict_two (L : Line3 K) : L.restrict (2 : Poly3 K) = 2 := by
  unfold Line3.restrict; exact map_ofNat _ 2

private lemma restrict_three (L : Line3 K) : L.restrict (3 : Poly3 K) = 3 := by
  unfold Line3.restrict; exact map_ofNat _ 3

lemma totalDegree_DxPoly_le (f P : Poly3 K) :
    (DxPoly f P).totalDegree ≤ f.totalDegree + P.totalDegree := by
  unfold DxPoly
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_fz_le f) (totalDegree_fx_le P))
  · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_fx_le f) (totalDegree_fz_le P))

lemma totalDegree_DyPoly_le (f P : Poly3 K) :
    (DyPoly f P).totalDegree ≤ f.totalDegree + P.totalDegree := by
  unfold DyPoly
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_fz_le f) (totalDegree_fy_le P))
  · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_fy_le f) (totalDegree_fz_le P))

lemma totalDegree_R0_le (f : Poly3 K) : (R0 f).totalDegree ≤ 3 * f.totalDegree := by
  unfold R0
  refine (totalDegree_neg_le _).trans ((totalDegree_sub_le _ _).trans (max_le ?_ ?_))
  · have h1 := MvPolynomial.totalDegree_mul (fz f) (DxPoly f (fx f))
    have h2 := totalDegree_fz_le f
    have h3 := (totalDegree_DxPoly_le f (fx f)).trans (Nat.add_le_add_left (totalDegree_fx_le f) _)
    omega
  · have h1 := MvPolynomial.totalDegree_mul (fx f) (DxPoly f (fz f))
    have h2 := totalDegree_fx_le f
    have h3 := (totalDegree_DxPoly_le f (fz f)).trans (Nat.add_le_add_left (totalDegree_fz_le f) _)
    omega

lemma totalDegree_S0_le (f : Poly3 K) : (S0 f).totalDegree ≤ 3 * f.totalDegree := by
  unfold S0
  refine (totalDegree_neg_le _).trans ((totalDegree_sub_le _ _).trans (max_le ?_ ?_))
  · have h1 := MvPolynomial.totalDegree_mul (fz f) (DyPoly f (fx f))
    have h2 := totalDegree_fz_le f
    have h3 := (totalDegree_DyPoly_le f (fx f)).trans (Nat.add_le_add_left (totalDegree_fx_le f) _)
    omega
  · have h1 := MvPolynomial.totalDegree_mul (fx f) (DyPoly f (fz f))
    have h2 := totalDegree_fx_le f
    have h3 := (totalDegree_DyPoly_le f (fz f)).trans (Nat.add_le_add_left (totalDegree_fz_le f) _)
    omega

lemma totalDegree_T0_le (f : Poly3 K) : (T0 f).totalDegree ≤ 3 * f.totalDegree := by
  unfold T0
  refine (totalDegree_neg_le _).trans ((totalDegree_sub_le _ _).trans (max_le ?_ ?_))
  · have h1 := MvPolynomial.totalDegree_mul (fz f) (DyPoly f (fy f))
    have h2 := totalDegree_fz_le f
    have h3 := (totalDegree_DyPoly_le f (fy f)).trans (Nat.add_le_add_left (totalDegree_fy_le f) _)
    omega
  · have h1 := MvPolynomial.totalDegree_mul (fy f) (DyPoly f (fz f))
    have h2 := totalDegree_fy_le f
    have h3 := (totalDegree_DyPoly_le f (fz f)).trans (Nat.add_le_add_left (totalDegree_fz_le f) _)
    omega

lemma totalDegree_A0_le (f : Poly3 K) : (A0 f).totalDegree ≤ 5 * f.totalDegree := by
  unfold A0
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
  · have h1 := MvPolynomial.totalDegree_mul (fz f) (DxPoly f (R0 f))
    have h2 := totalDegree_fz_le f
    have h3 := (totalDegree_DxPoly_le f (R0 f)).trans (Nat.add_le_add_left (totalDegree_R0_le f) _)
    omega
  · have h1 := MvPolynomial.totalDegree_mul (3 * R0 f) (DxPoly f (fz f))
    have h2 := (totalDegree_three_mul_le (R0 f)).trans (totalDegree_R0_le f)
    have h3 := (totalDegree_DxPoly_le f (fz f)).trans (Nat.add_le_add_left (totalDegree_fz_le f) _)
    omega

lemma totalDegree_B0_le (f : Poly3 K) : (B0 f).totalDegree ≤ 5 * f.totalDegree := by
  unfold B0
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
  · have h1 := MvPolynomial.totalDegree_mul (fz f) (DyPoly f (R0 f))
    have h2 := totalDegree_fz_le f
    have h3 := (totalDegree_DyPoly_le f (R0 f)).trans (Nat.add_le_add_left (totalDegree_R0_le f) _)
    omega
  · have h1 := MvPolynomial.totalDegree_mul (3 * R0 f) (DyPoly f (fz f))
    have h2 := (totalDegree_three_mul_le (R0 f)).trans (totalDegree_R0_le f)
    have h3 := (totalDegree_DyPoly_le f (fz f)).trans (Nat.add_le_add_left (totalDegree_fz_le f) _)
    omega

lemma totalDegree_C0_le (f : Poly3 K) : (C0 f).totalDegree ≤ 5 * f.totalDegree := by
  unfold C0
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
  · have h1 := MvPolynomial.totalDegree_mul (fz f) (DyPoly f (S0 f))
    have h2 := totalDegree_fz_le f
    have h3 := (totalDegree_DyPoly_le f (S0 f)).trans (Nat.add_le_add_left (totalDegree_S0_le f) _)
    omega
  · have h1 := MvPolynomial.totalDegree_mul (3 * S0 f) (DyPoly f (fz f))
    have h2 := (totalDegree_three_mul_le (S0 f)).trans (totalDegree_S0_le f)
    have h3 := (totalDegree_DyPoly_le f (fz f)).trans (Nat.add_le_add_left (totalDegree_fz_le f) _)
    omega

lemma totalDegree_D0_le (f : Poly3 K) : (D0 f).totalDegree ≤ 5 * f.totalDegree := by
  unfold D0
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
  · have h1 := MvPolynomial.totalDegree_mul (fz f) (DyPoly f (T0 f))
    have h2 := totalDegree_fz_le f
    have h3 := (totalDegree_DyPoly_le f (T0 f)).trans (Nat.add_le_add_left (totalDegree_T0_le f) _)
    omega
  · have h1 := MvPolynomial.totalDegree_mul (3 * T0 f) (DyPoly f (fz f))
    have h2 := (totalDegree_three_mul_le (T0 f)).trans (totalDegree_T0_le f)
    have h3 := (totalDegree_DyPoly_le f (fz f)).trans (Nat.add_le_add_left (totalDegree_fz_le f) _)
    omega

lemma totalDegree_L1Poly_le (f : Poly3 K) : (L1Poly f).totalDegree ≤ 11 * f.totalDegree := by
  unfold L1Poly
  have hR := totalDegree_R0_le f; have hS := totalDegree_S0_le f; have hT := totalDegree_T0_le f
  have hB := totalDegree_B0_le f; have hC := totalDegree_C0_le f; have hD := totalDegree_D0_le f
  have hT2 : (T0 f ^ 2).totalDegree ≤ 6 * f.totalDegree :=
    (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have := MvPolynomial.totalDegree_mul (3 * B0 f) (T0 f ^ 2)
      have := totalDegree_three_mul_le (B0 f)
      omega
    · have := MvPolynomial.totalDegree_mul (D0 f * R0 f) (T0 f)
      have := MvPolynomial.totalDegree_mul (D0 f) (R0 f)
      omega
  · have h1 := MvPolynomial.totalDegree_mul (2 * S0 f) (3 * C0 f * T0 f - 2 * D0 f * S0 f)
    have h2 := totalDegree_two_mul_le (S0 f)
    have h3 : (3 * C0 f * T0 f - 2 * D0 f * S0 f).totalDegree ≤ 8 * f.totalDegree := by
      refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · have := MvPolynomial.totalDegree_mul (3 * C0 f) (T0 f)
        have := totalDegree_three_mul_le (C0 f); omega
      · have := MvPolynomial.totalDegree_mul (2 * D0 f) (S0 f)
        have := totalDegree_two_mul_le (D0 f); omega
    omega

lemma totalDegree_L0Poly_le (f : Poly3 K) : (L0Poly f).totalDegree ≤ 11 * f.totalDegree := by
  unfold L0Poly
  have hR := totalDegree_R0_le f; have hS := totalDegree_S0_le f; have hT := totalDegree_T0_le f
  have hA := totalDegree_A0_le f; have hC := totalDegree_C0_le f; have hD := totalDegree_D0_le f
  have hT2 : (T0 f ^ 2).totalDegree ≤ 6 * f.totalDegree :=
    (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
  · have := MvPolynomial.totalDegree_mul (A0 f) (T0 f ^ 2); omega
  · have h1 := MvPolynomial.totalDegree_mul (R0 f) (3 * C0 f * T0 f - 2 * D0 f * S0 f)
    have h3 : (3 * C0 f * T0 f - 2 * D0 f * S0 f).totalDegree ≤ 8 * f.totalDegree := by
      refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · have := MvPolynomial.totalDegree_mul (3 * C0 f) (T0 f)
        have := totalDegree_three_mul_le (C0 f); omega
      · have := MvPolynomial.totalDegree_mul (2 * D0 f) (S0 f)
        have := totalDegree_two_mul_le (D0 f); omega
    omega

lemma totalDegree_FlecPoly_le (f : Poly3 K) : (FlecPoly f).totalDegree ≤ 25 * f.totalDegree := by
  unfold FlecPoly
  have hR := totalDegree_R0_le f; have hS := totalDegree_S0_le f; have hT := totalDegree_T0_le f
  have hL1 := totalDegree_L1Poly_le f; have hL0 := totalDegree_L0Poly_le f
  have hL1sq : (L1Poly f ^ 2).totalDegree ≤ 22 * f.totalDegree :=
    (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
  have hL0sq : (L0Poly f ^ 2).totalDegree ≤ 22 * f.totalDegree :=
    (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have := MvPolynomial.totalDegree_mul (R0 f) (L1Poly f ^ 2); omega
    · have := MvPolynomial.totalDegree_mul (2 * S0 f * L1Poly f) (L0Poly f)
      have := MvPolynomial.totalDegree_mul (2 * S0 f) (L1Poly f)
      have := totalDegree_two_mul_le (S0 f); omega
  · have := MvPolynomial.totalDegree_mul (T0 f) (L0Poly f ^ 2); omega

/-- `DxPoly f` and `DyPoly f` satisfy the product rule and annihilate `f`. -/
lemma DxPoly_add (f P Q : Poly3 K) : DxPoly f (P + Q) = DxPoly f P + DxPoly f Q := by
  unfold DxPoly fx fz; simp [map_add]; ring

lemma DyPoly_add (f P Q : Poly3 K) : DyPoly f (P + Q) = DyPoly f P + DyPoly f Q := by
  unfold DyPoly fy fz; simp [map_add]; ring

lemma DxPoly_mul (f P Q : Poly3 K) : DxPoly f (P * Q) = P * DxPoly f Q + Q * DxPoly f P := by
  unfold DxPoly fx fz; simp; ring

lemma DyPoly_mul (f P Q : Poly3 K) : DyPoly f (P * Q) = P * DyPoly f Q + Q * DyPoly f P := by
  unfold DyPoly fy fz; simp; ring

lemma DxPoly_self (f : Poly3 K) : DxPoly f f = 0 := by
  unfold DxPoly; ring

lemma DyPoly_self (f : Poly3 K) : DyPoly f f = 0 := by
  unfold DyPoly; ring

/-- Symmetry of mixed implicit derivatives: `S0 f` equals `-(fz * DxPoly f (fy f) - fy * DxPoly f (fz f))`. -/
lemma S0_eq_Dx_fy (f : Poly3 K) :
    S0 f = -(fz f * DxPoly f (fy f) - fy f * DxPoly f (fz f)) := by
  unfold S0 DxPoly DyPoly fx fy fz
  have h01 : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) f) =
      MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (1 : Fin 3) f) :=
    MvPolynomial.pderiv_comm 1 0 f
  have h02 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) f) =
      MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) f) :=
    MvPolynomial.pderiv_comm 2 0 f
  have h12 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (1 : Fin 3) f) =
      MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) f) :=
    MvPolynomial.pderiv_comm 2 1 f
  rw [h01, h02, h12]
  ring

/-- Commutation of `Dx` and `Dy` at order 2: `fz * DxPoly (S0) - 3 S0 DxPoly (fz) = B0`. -/
lemma Dx_S0_eq_B0 (f : Poly3 K) :
    fz f * DxPoly f (S0 f) - 3 * S0 f * DxPoly f (fz f) = B0 f := by
  -- Both sides expand to exact polynomials in coordinate derivatives of f up to order 3!
  unfold B0 S0 R0 DxPoly DyPoly fx fy fz
  simp only [map_neg, map_sub, map_mul, MvPolynomial.pderiv_mul]
  -- Normalize all 2nd and 3rd coordinate derivatives to sorted index order (0 ≤ 1 ≤ 2)
  have h10 : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) f) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f) := MvPolynomial.pderiv_comm 1 0 f
  have h20 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) f) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 2 f) := MvPolynomial.pderiv_comm 2 0 f
  have h21 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (1 : Fin 3) f) =
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 f) := MvPolynomial.pderiv_comm 2 1 f
  have h100 : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) f)) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f)) := by
    rw [MvPolynomial.pderiv_comm 1 0, MvPolynomial.pderiv_comm 1 0]
  have h200 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) f)) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 2 f)) := by
    rw [MvPolynomial.pderiv_comm 2 0, MvPolynomial.pderiv_comm 2 0]
  have h201 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (1 : Fin 3) f)) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 f)) := by
    rw [MvPolynomial.pderiv_comm 2 0, MvPolynomial.pderiv_comm 2 1]
  have h102 : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) f)) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 f)) := by
    rw [MvPolynomial.pderiv_comm 1 0]
  have h202 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) f)) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 f)) := by
    rw [MvPolynomial.pderiv_comm 2 0]
  have h122 : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) f)) =
      MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 1 f)) := by
    rw [MvPolynomial.pderiv_comm 1 2, MvPolynomial.pderiv_comm 1 2]
  have h221 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (1 : Fin 3) f)) =
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 f)) := by
    rw [MvPolynomial.pderiv_comm 2 1, MvPolynomial.pderiv_comm 2 1]
  have h212 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) f)) =
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 f)) := by
    rw [MvPolynomial.pderiv_comm 2 1]
  simp only [h10, h20, h21, h100, h200, h201, h102, h202, h212]
  ring

/-- Commutation of `Dx` and `Dy` at order 2: `fz * DxPoly (T0) - 3 T0 DxPoly (fz) = C0`. -/
lemma Dx_T0_eq_C0 (f : Poly3 K) :
    fz f * DxPoly f (T0 f) - 3 * T0 f * DxPoly f (fz f) = C0 f := by
  unfold C0 T0 S0 DxPoly DyPoly fx fy fz
  simp only [map_neg, map_sub, map_mul, MvPolynomial.pderiv_mul]
  have h10 : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) f) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f) := MvPolynomial.pderiv_comm 1 0 f
  have h20 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) f) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 2 f) := MvPolynomial.pderiv_comm 2 0 f
  have h21 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (1 : Fin 3) f) =
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 f) := MvPolynomial.pderiv_comm 2 1 f
  have h101 : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (1 : Fin 3) f)) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 f)) := by
    rw [MvPolynomial.pderiv_comm 1 0]
  have h201 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (1 : Fin 3) f)) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 f)) := by
    rw [MvPolynomial.pderiv_comm 2 0, MvPolynomial.pderiv_comm 2 1]
  have h102 : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) f)) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 f)) := by
    rw [MvPolynomial.pderiv_comm 1 0]
  have h211 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.pderiv (1 : Fin 3) f)) =
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 f)) := by
    rw [MvPolynomial.pderiv_comm 2 1, MvPolynomial.pderiv_comm 2 1]
  have h212 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) f)) =
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 f)) := by
    rw [MvPolynomial.pderiv_comm 2 1]
  have h122 : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) f)) =
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 f)) := rfl
  have h022 : MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) f)) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 f)) := rfl
  have h202 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) f)) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 f)) := by
    rw [MvPolynomial.pderiv_comm 2 0]
  simp only [h10, h20, h21, h101, h201, h102, h211, h212, h202]
  ring

/-- Exact polynomial pseudo-division identity for `Q3(m)` modulo `Q2(m)`. -/
lemma pseudo_div_Q3_Q2 (f : Poly3 K) (m : K) (p : Pt3 K) :
    (eval3 (T0 f) p) ^ 2 *
      (eval3 (A0 f) p + 3 * eval3 (B0 f) p * m + 3 * eval3 (C0 f) p * m ^ 2 + eval3 (D0 f) p * m ^ 3) =
    (eval3 (D0 f) p * eval3 (T0 f) p * m +
      (3 * eval3 (C0 f) p * eval3 (T0 f) p - 2 * eval3 (D0 f) p * eval3 (S0 f) p)) *
      (eval3 (R0 f) p + 2 * eval3 (S0 f) p * m + eval3 (T0 f) p * m ^ 2) +
    (eval3 (L1Poly f) p * m + eval3 (L0Poly f) p) := by
  simp only [L1Poly, L0Poly, eval3_sub, eval3_mul, eval3_add, eval3_pow, eval3_two, eval3_three]
  ring

/-- Exact flecnode identity: `L1^2 * Q2(m) = Flec + (L1*m + L0) * (2*S0*L1 + T0*(L1*m - L0))`. -/
lemma flec_identity (f : Poly3 K) (m : K) (p : Pt3 K) :
    (eval3 (L1Poly f) p) ^ 2 *
      (eval3 (R0 f) p + 2 * eval3 (S0 f) p * m + eval3 (T0 f) p * m ^ 2) =
    eval3 (FlecPoly f) p +
    (eval3 (L1Poly f) p * m + eval3 (L0Poly f) p) *
      (2 * eval3 (S0 f) p * eval3 (L1Poly f) p +
        eval3 (T0 f) p * (eval3 (L1Poly f) p * m - eval3 (L0Poly f) p)) := by
  simp only [FlecPoly, eval3_add, eval3_sub, eval3_mul, eval3_pow, eval3_two]
  ring

/-- Chain rule for restricting a polynomial `P : Poly3 K` to a line `L`:
`(L.restrict P).derivative = v.1 * L.restrict (fx P) + v.2.1 * L.restrict (fy P) + v.2.2 * L.restrict (fz P)`. -/
lemma derivative_restrict (L : Line3 K) (P : Poly3 K) :
    Polynomial.derivative (L.restrict P) =
      Polynomial.C L.v.1 * L.restrict (fx P) +
      Polynomial.C L.v.2.1 * L.restrict (fy P) +
      Polynomial.C L.v.2.2 * L.restrict (fz P) := by
  have hX : ∀ i : Fin 3,
      Polynomial.derivative (L.restrict (MvPolynomial.X i)) =
        Polynomial.C (![L.v.1, L.v.2.1, L.v.2.2] i) := by
    intro i; fin_cases i <;> simp [Line3.restrict]
  have h1 : L.restrict (1 : Poly3 K) = 1 := by unfold Line3.restrict; simp
  have h0 : L.restrict (0 : Poly3 K) = 0 := by unfold Line3.restrict; simp
  have hp : ∀ (j i : Fin 3), MvPolynomial.pderiv j (MvPolynomial.X i : Poly3 K) =
      if i = j then 1 else 0 := by
    intro j i
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [Line3.restrict, fx, fy, fz]
  | add p q ihp ihq =>
    simp only [Line3.restrict_add, map_add, fx, fy, fz] at ihp ihq ⊢
    rw [ihp, ihq]
    ring
  | mul_X p i ih =>
    simp only [Line3.restrict_mul, Polynomial.derivative_mul, fx, fy, fz, MvPolynomial.pderiv_mul,
      Line3.restrict_add, hX, hp] at ih ⊢
    rw [ih]
    fin_cases i <;> simp [h1, h0] <;> ring

/-- Along a line `L` with direction `(1, m, n)` contained in `V(f)`, the quadratic `Q2`,
cubic `Q3`, remainder `L1*m + L0`, and `FlecPoly` all vanish at every point `L.point t`. -/
theorem line_vanishing_Q2_Q3_Flec (f : Poly3 K) (L : Line3 K) (m n : K)
    (hv : L.v = (1, m, n)) (hL : L.restrict f = 0) :
    ∀ t : K,
      let p := L.point t
      eval3 (fx f) p + m * eval3 (fy f) p + n * eval3 (fz f) p = 0 ∧
      eval3 (R0 f) p + 2 * eval3 (S0 f) p * m + eval3 (T0 f) p * m ^ 2 = 0 ∧
      eval3 (A0 f) p + 3 * eval3 (B0 f) p * m + 3 * eval3 (C0 f) p * m ^ 2 + eval3 (D0 f) p * m ^ 3 = 0 ∧
      eval3 (L1Poly f) p * m + eval3 (L0Poly f) p = 0 ∧
      eval3 (FlecPoly f) p = 0 := by
  -- Step 1: First derivative of L.restrict f = 0 gives G1 = fx + m*fy + n*fz vanishing on L
  have h1_poly : L.restrict (fx f + MvPolynomial.C m * fy f + MvPolynomial.C n * fz f) = 0 := by
    have hd := congrArg Polynomial.derivative hL
    rw [derivative_restrict, hv, Polynomial.derivative_zero] at hd
    simpa [Line3.restrict_add, Line3.restrict_mul, restrict_C] using hd
  have h1_eval : ∀ t : K,
      eval3 (fx f) (L.point t) + m * eval3 (fy f) (L.point t) + n * eval3 (fz f) (L.point t) = 0 := by
    intro t
    have h := congrArg (Polynomial.eval t) h1_poly
    rw [Line3.eval_restrict, Polynomial.eval_zero] at h
    simpa [eval3_add, eval3_mul, eval3_C] using h
  have hrel : L.restrict (fz f) * Polynomial.C n =
      -(L.restrict (fx f) + Polynomial.C m * L.restrict (fy f)) := by
    have h0 : L.restrict (fx f) + Polynomial.C m * L.restrict (fy f) +
        Polynomial.C n * L.restrict (fz f) = 0 := by
      simpa [Line3.restrict_add, Line3.restrict_mul, restrict_C] using h1_poly
    linear_combination h0
  -- Helper: for any P, L.restrict (fz f) * (L.restrict P).derivative = L.restrict (DxPoly f P + m * DyPoly f P)
  have hstep : ∀ P : Poly3 K,
      L.restrict (fz f) * Polynomial.derivative (L.restrict P) =
        L.restrict (DxPoly f P + MvPolynomial.C m * DyPoly f P) := by
    intro P
    rw [derivative_restrict, hv]
    have hrhs : L.restrict (DxPoly f P + MvPolynomial.C m * DyPoly f P) =
        L.restrict (fz f) * L.restrict (fx P) - L.restrict (fx f) * L.restrict (fz P) +
        Polynomial.C m * (L.restrict (fz f) * L.restrict (fy P) - L.restrict (fy f) * L.restrict (fz P)) := by
      simp only [DxPoly, DyPoly, Line3.restrict_add, Line3.restrict_mul, restrict_sub, restrict_C]
    rw [hrhs]
    have hC1 : (Polynomial.C (1 : K)) = 1 := map_one _
    rw [hC1, one_mul]
    linear_combination L.restrict (fz P) * hrel
  -- Step 2: Differentiate h1_poly once more and multiply by fz^2 to get Q2 = 0 on L!
  have hQ2_poly : L.restrict (R0 f + 2 * MvPolynomial.C m * S0 f + MvPolynomial.C (m ^ 2) * T0 f) = 0 := by
    have hd := congrArg Polynomial.derivative h1_poly
    rw [Polynomial.derivative_zero] at hd
    have hmul := congrArg (fun q => L.restrict (fz f) * (L.restrict (fz f) * q)) hd
    simp only [mul_zero] at hmul
    -- Expand derivative of (fx + C m * fy + C n * fz)
    have hexp : L.restrict (fz f) * Polynomial.derivative
        (L.restrict (fx f + MvPolynomial.C m * fy f + MvPolynomial.C n * fz f)) =
        L.restrict (DxPoly f (fx f) + MvPolynomial.C m * DyPoly f (fx f)) +
        Polynomial.C m * L.restrict (DxPoly f (fy f) + MvPolynomial.C m * DyPoly f (fy f)) +
        Polynomial.C n * L.restrict (DxPoly f (fz f) + MvPolynomial.C m * DyPoly f (fz f)) := by
      have hlin : L.restrict (fx f + MvPolynomial.C m * fy f + MvPolynomial.C n * fz f) =
          L.restrict (fx f) + Polynomial.C m * L.restrict (fy f) + Polynomial.C n * L.restrict (fz f) := by
        simp only [Line3.restrict_add, Line3.restrict_mul, restrict_C]
      rw [hlin, map_add, map_add, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
        mul_add, mul_add]
      have hm_comm : L.restrict (fz f) * (Polynomial.C m * Polynomial.derivative (L.restrict (fy f))) =
          Polynomial.C m * (L.restrict (fz f) * Polynomial.derivative (L.restrict (fy f))) := by ring
      have hn_comm : L.restrict (fz f) * (Polynomial.C n * Polynomial.derivative (L.restrict (fz f))) =
          Polynomial.C n * (L.restrict (fz f) * Polynomial.derivative (L.restrict (fz f))) := by ring
      rw [hm_comm, hn_comm, hstep (fx f), hstep (fy f), hstep (fz f)]
    rw [hexp] at hmul
    have hS0 := S0_eq_Dx_fy f
    have hgoal : L.restrict (R0 f + 2 * MvPolynomial.C m * S0 f + MvPolynomial.C (m ^ 2) * T0 f) =
        -(L.restrict (fz f) *
          (L.restrict (DxPoly f (fx f) + MvPolynomial.C m * DyPoly f (fx f)) +
           Polynomial.C m * L.restrict (DxPoly f (fy f) + MvPolynomial.C m * DyPoly f (fy f)) +
           Polynomial.C n * L.restrict (DxPoly f (fz f) + MvPolynomial.C m * DyPoly f (fz f)))) := by
      have hS1 : L.restrict (S0 f) = -(L.restrict (fz f) * L.restrict (DyPoly f (fx f)) -
          L.restrict (fx f) * L.restrict (DyPoly f (fz f))) := by
        simp only [S0, restrict_neg, restrict_sub, Line3.restrict_mul]
      have hS2 : L.restrict (S0 f) = -(L.restrict (fz f) * L.restrict (DxPoly f (fy f)) -
          L.restrict (fy f) * L.restrict (DxPoly f (fz f))) := by
        rw [hS0]; simp only [restrict_neg, restrict_sub, Line3.restrict_mul]
      have hR : L.restrict (R0 f) = -(L.restrict (fz f) * L.restrict (DxPoly f (fx f)) -
          L.restrict (fx f) * L.restrict (DxPoly f (fz f))) := by
        simp only [R0, restrict_neg, restrict_sub, Line3.restrict_mul]
      have hT : L.restrict (T0 f) = -(L.restrict (fz f) * L.restrict (DyPoly f (fy f)) -
          L.restrict (fy f) * L.restrict (DyPoly f (fz f))) := by
        simp only [T0, restrict_neg, restrict_sub, Line3.restrict_mul]
      simp only [Line3.restrict_add, Line3.restrict_mul, restrict_C, restrict_two]
      have hm2 : Polynomial.C (m ^ 2) = Polynomial.C m ^ 2 := map_pow _ m 2
      rw [hm2]
      linear_combination hR + Polynomial.C m * hS1 + Polynomial.C m * hS2 + Polynomial.C m ^ 2 * hT +
        (L.restrict (DxPoly f (fz f)) + Polynomial.C m * L.restrict (DyPoly f (fz f))) * hrel
    rw [hgoal, hmul, neg_zero]
  -- Step 3: Differentiate hQ2_poly once more and multiply by fz^2 to get Q3 = 0 on L!
  have hQ3_poly : L.restrict (A0 f + 3 * MvPolynomial.C m * B0 f +
      3 * MvPolynomial.C (m ^ 2) * C0 f + MvPolynomial.C (m ^ 3) * D0 f) = 0 := by
    have hd := congrArg Polynomial.derivative hQ2_poly
    rw [Polynomial.derivative_zero] at hd
    have hmul := congrArg (fun q => L.restrict (fz f) * (L.restrict (fz f) * q)) hd
    simp only [mul_zero] at hmul
    rw [hstep (R0 f + 2 * MvPolynomial.C m * S0 f + MvPolynomial.C (m ^ 2) * T0 f)] at hmul
    have hB := Dx_S0_eq_B0 f
    have hC := Dx_T0_eq_C0 f
    have hcomb : L.restrict (A0 f + 3 * MvPolynomial.C m * B0 f +
        3 * MvPolynomial.C (m ^ 2) * C0 f + MvPolynomial.C (m ^ 3) * D0 f) =
        L.restrict (fz f) * L.restrict (DxPoly f (R0 f + 2 * MvPolynomial.C m * S0 f + MvPolynomial.C (m ^ 2) * T0 f) +
          MvPolynomial.C m * DyPoly f (R0 f + 2 * MvPolynomial.C m * S0 f + MvPolynomial.C (m ^ 2) * T0 f)) -
        3 * L.restrict (DxPoly f (fz f) + MvPolynomial.C m * DyPoly f (fz f)) *
          L.restrict (R0 f + 2 * MvPolynomial.C m * S0 f + MvPolynomial.C (m ^ 2) * T0 f) := by
      have hDx_lin : DxPoly f (R0 f + 2 * MvPolynomial.C m * S0 f + MvPolynomial.C (m ^ 2) * T0 f) =
          DxPoly f (R0 f) + 2 * MvPolynomial.C m * DxPoly f (S0 f) + MvPolynomial.C (m ^ 2) * DxPoly f (T0 f) := by
        have hC0 : ∀ c : K, DxPoly f (MvPolynomial.C c) = 0 := fun c => by
          unfold DxPoly fx fz; simp
        rw [DxPoly_add, DxPoly_add, DxPoly_mul, DxPoly_mul, DxPoly_mul, hC0, hC0]
        have h2 : DxPoly f (2 : Poly3 K) = 0 := by
          have : (2 : Poly3 K) = MvPolynomial.C (2 : K) := (map_ofNat MvPolynomial.C 2).symm
          rw [this]; exact hC0 2
        rw [h2]; ring
      have hDy_lin : DyPoly f (R0 f + 2 * MvPolynomial.C m * S0 f + MvPolynomial.C (m ^ 2) * T0 f) =
          DyPoly f (R0 f) + 2 * MvPolynomial.C m * DyPoly f (S0 f) + MvPolynomial.C (m ^ 2) * DyPoly f (T0 f) := by
        have hC0 : ∀ c : K, DyPoly f (MvPolynomial.C c) = 0 := fun c => by
          unfold DyPoly fy fz; simp
        rw [DyPoly_add, DyPoly_add, DyPoly_mul, DyPoly_mul, DyPoly_mul, hC0, hC0]
        have h2 : DyPoly f (2 : Poly3 K) = 0 := by
          have : (2 : Poly3 K) = MvPolynomial.C (2 : K) := (map_ofNat MvPolynomial.C 2).symm
          rw [this]; exact hC0 2
        rw [h2]; ring
      rw [hDx_lin, hDy_lin]
      have hpoly_eq : A0 f + 3 * MvPolynomial.C m * B0 f +
          3 * MvPolynomial.C (m ^ 2) * C0 f + MvPolynomial.C (m ^ 3) * D0 f =
          fz f * ((DxPoly f (R0 f) + 2 * MvPolynomial.C m * DxPoly f (S0 f) + MvPolynomial.C (m ^ 2) * DxPoly f (T0 f)) +
            MvPolynomial.C m * (DyPoly f (R0 f) + 2 * MvPolynomial.C m * DyPoly f (S0 f) + MvPolynomial.C (m ^ 2) * DyPoly f (T0 f))) -
          3 * (DxPoly f (fz f) + MvPolynomial.C m * DyPoly f (fz f)) *
            (R0 f + 2 * MvPolynomial.C m * S0 f + MvPolynomial.C (m ^ 2) * T0 f) := by
        have hm2 : MvPolynomial.C (m ^ 2) = (MvPolynomial.C m : Poly3 K) ^ 2 := map_pow _ m 2
        have hm3 : MvPolynomial.C (m ^ 3) = (MvPolynomial.C m : Poly3 K) ^ 3 := map_pow _ m 3
        rw [hm2, hm3]
        linear_combination 2 * MvPolynomial.C m * hB.symm + MvPolynomial.C m ^ 2 * hC.symm +
          (by unfold A0 B0 C0 D0; ring :
            A0 f + MvPolynomial.C m * B0 f + 2 * MvPolynomial.C m * (fz f * DxPoly f (S0 f) - 3 * S0 f * DxPoly f (fz f)) +
            2 * MvPolynomial.C m ^ 2 * C0 f + MvPolynomial.C m ^ 2 * (fz f * DxPoly f (T0 f) - 3 * T0 f * DxPoly f (fz f)) +
            MvPolynomial.C m ^ 3 * D0 f =
            fz f * (DxPoly f (R0 f) + 2 * MvPolynomial.C m * DxPoly f (S0 f) + MvPolynomial.C m ^ 2 * DxPoly f (T0 f) +
              MvPolynomial.C m * (DyPoly f (R0 f) + 2 * MvPolynomial.C m * DyPoly f (S0 f) + MvPolynomial.C m ^ 2 * DyPoly f (T0 f))) -
            3 * (DxPoly f (fz f) + MvPolynomial.C m * DyPoly f (fz f)) *
              (R0 f + 2 * MvPolynomial.C m * S0 f + MvPolynomial.C m ^ 2 * T0 f))
      rw [hpoly_eq]
      simp only [restrict_sub, Line3.restrict_mul, restrict_three]
    rw [hcomb, hmul, hQ2_poly]
    ring
  intro t
  have hQ2_t : eval3 (R0 f) (L.point t) + 2 * eval3 (S0 f) (L.point t) * m +
      eval3 (T0 f) (L.point t) * m ^ 2 = 0 := by
    have h := congrArg (Polynomial.eval t) hQ2_poly
    rw [Line3.eval_restrict, Polynomial.eval_zero] at h
    simp only [eval3_add, eval3_mul, eval3_C, eval3_two] at h
    linear_combination h
  have hQ3_t : eval3 (A0 f) (L.point t) + 3 * eval3 (B0 f) (L.point t) * m +
      3 * eval3 (C0 f) (L.point t) * m ^ 2 + eval3 (D0 f) (L.point t) * m ^ 3 = 0 := by
    have h := congrArg (Polynomial.eval t) hQ3_poly
    rw [Line3.eval_restrict, Polynomial.eval_zero] at h
    simp only [eval3_add, eval3_mul, eval3_C, eval3_three] at h
    linear_combination h
  have hL1L0 : eval3 (L1Poly f) (L.point t) * m + eval3 (L0Poly f) (L.point t) = 0 := by
    have hp := pseudo_div_Q3_Q2 f m (L.point t)
    rw [hQ2_t, hQ3_t, mul_zero, mul_zero, zero_add] at hp
    exact hp.symm
  have hFlec : eval3 (FlecPoly f) (L.point t) = 0 := by
    have hf := flec_identity f m (L.point t)
    rw [hQ2_t, hL1L0, mul_zero, zero_mul, add_zero] at hf
    exact hf.symm
  exact ⟨h1_eval t, hQ2_t, hQ3_t, hL1L0, hFlec⟩

/-- At any intersection point `p` of two lines `L1, L2 ⊂ V(f)` with distinct slopes `m1 ≠ m2`:
(1) `L1Poly f` vanishes at `p`;
(2) if `HessDisc f` vanishes at `p`, then `T0 f` vanishes at `p`. -/
theorem two_lines_at_point_vanish (f : Poly3 K) (L1 L2 : Line3 K) (m1 n1 m2 n2 t1 t2 : K)
    (hv1 : L1.v = (1, m1, n1)) (hv2 : L2.v = (1, m2, n2))
    (hL1 : L1.restrict f = 0) (hL2 : L2.restrict f = 0)
    (hm : m1 ≠ m2) (hmeet : L1.point t1 = L2.point t2) :
    let p := L1.point t1
    eval3 (L1Poly f) p = 0 ∧ (eval3 (HessDisc f) p = 0 → eval3 (T0 f) p = 0) := by
  have h1 := line_vanishing_Q2_Q3_Flec f L1 m1 n1 hv1 hL1 t1
  have h2 := line_vanishing_Q2_Q3_Flec f L2 m2 n2 hv2 hL2 t2
  rw [← hmeet] at h2
  have hdiff : m1 - m2 ≠ 0 := sub_ne_zero.mpr hm
  refine ⟨?_, ?_⟩
  · have hmul : eval3 (L1Poly f) (L1.point t1) * (m1 - m2) = 0 := by
      linear_combination h1.2.2.2.1 - h2.2.2.2.1
    exact (mul_eq_zero.mp hmul).resolve_right hdiff
  · intro hhess
    simp only [HessDisc, eval3_sub, eval3_pow, eval3_mul] at hhess
    -- T0 * Q2(m) = (T0 * m + S0)^2 - (S0^2 - R0 * T0) = (T0 * m + S0)^2 = 0
    have hsq1 : (eval3 (T0 f) (L1.point t1) * m1 + eval3 (S0 f) (L1.point t1)) ^ 2 = 0 := by
      linear_combination eval3 (T0 f) (L1.point t1) * h1.2.1 + hhess
    have hsq2 : (eval3 (T0 f) (L1.point t1) * m2 + eval3 (S0 f) (L1.point t1)) ^ 2 = 0 := by
      linear_combination eval3 (T0 f) (L1.point t1) * h2.2.1 + hhess
    have hr1 : eval3 (T0 f) (L1.point t1) * m1 + eval3 (S0 f) (L1.point t1) = 0 :=
      sq_eq_zero_iff.mp hsq1
    have hr2 : eval3 (T0 f) (L1.point t1) * m2 + eval3 (S0 f) (L1.point t1) = 0 :=
      sq_eq_zero_iff.mp hsq2
    have hmul : eval3 (T0 f) (L1.point t1) * (m1 - m2) = 0 := by linear_combination hr1 - hr2
    exact (mul_eq_zero.mp hmul).resolve_right hdiff

end

end Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.Flecnode
