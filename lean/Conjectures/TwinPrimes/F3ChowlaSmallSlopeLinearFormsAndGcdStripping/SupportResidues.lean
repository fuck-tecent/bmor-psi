import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportProgress
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/- ResBasic -/
namespace Chowla02
open Polynomial

/-- The coefficient of X⁻¹ in f/Q for monic Q. A unit modulus has
identically zero remainder, so the definition also covers Q = 1. -/
noncomputable def res3 (Q f : R3) : ZMod 3 :=
  (f %ₘ Q).coeff (Q.natDegree - 1)

theorem res3_add (Q f g : R3) : res3 Q (f + g) = res3 Q f + res3 Q g := by
  rw [res3, add_modByMonic, coeff_add]
  rfl

theorem res3_sub (Q f g : R3) : res3 Q (f - g) = res3 Q f - res3 Q g := by
  rw [res3, sub_modByMonic, coeff_sub]
  rfl

theorem res3_zero (Q : R3) : res3 Q 0 = 0 := by
  rw [res3, zero_modByMonic, coeff_zero]

theorem res3_congr {Q f g : R3} (hq : Q.Monic) (h : Q ∣ f - g) :
    res3 Q f = res3 Q g := by
  unfold res3
  rw [modByMonic_eq_of_dvd_sub hq h]

/-- Multiplying numerator and denominator by a common monic factor
preserves the residue. No coprimality or positive-degree condition is needed. -/
theorem res3_scale {Q R : R3} (hq : Q.Monic) (hr : R.Monic) (f : R3) :
    res3 (Q*R) (R*f) = res3 Q f := by
  let u := f %ₘ Q
  have he : (R*f) %ₘ (Q*R) = (R*u) %ₘ (Q*R) := by
    symm
    apply modByMonic_eq_of_dvd_sub (hq.mul hr)
    rw [← mul_sub, mul_comm Q R]
    exact mul_dvd_mul_left R (dvd_modByMonic_sub f Q)
  unfold res3
  rw [he]
  change ((R*u) %ₘ (Q*R)).coeff _ = u.coeff _
  by_cases hu : u = 0
  · rw [hu, mul_zero, zero_modByMonic, coeff_zero, coeff_zero]
  have hd : u.natDegree < Q.natDegree := by
    apply (natDegree_lt_iff_degree_lt hu).mpr
    rw [← degree_eq_natDegree hq.ne_zero]
    exact degree_modByMonic_lt f hq
  have hlt : (R*u).degree < (Q*R).degree := by
    rw [degree_eq_natDegree (hq.mul hr).ne_zero]
    apply (natDegree_lt_iff_degree_lt (mul_ne_zero hr.ne_zero hu)).mp
    rw [natDegree_mul hr.ne_zero hu, natDegree_mul hq.ne_zero hr.ne_zero]
    omega
  rw [(modByMonic_eq_self_iff (hq.mul hr)).mpr hlt, natDegree_mul hq.ne_zero hr.ne_zero,
    show Q.natDegree + R.natDegree - 1 = R.natDegree + (Q.natDegree - 1) by omega,
    coeff_mul_add_eq_of_natDegree_le le_rfl (by omega : u.natDegree ≤ Q.natDegree - 1),
    hr.coeff_natDegree, one_mul]

theorem res3_split {Q R : R3} (hq : Q.Monic) (hr : R.Monic) (f g : R3) :
    res3 (Q*R) (R*f + Q*g) = res3 Q f + res3 R g := by
  rw [res3_add, res3_scale hq hr, mul_comm Q R, res3_scale hr hq]

end Chowla02

/- ResPair -/
namespace Chowla02

open Polynomial Finset
open scoped Classical

variable {Q Z Y : R3}

/-- Testing with a single monomial detects the leading term. -/
theorem res3_short (hQ : Q.Monic) {B : R3} (hb : B.degree < Q.degree) {j : ℕ}
    (h : ∀ t : R3, t.degree < ↑j → res3 Q (B*t) = 0) :
    B = 0 ∨ B.natDegree + j < Q.natDegree := by
  by_cases hz : B = 0
  · exact Or.inl hz
  right
  have hd : B.natDegree < Q.natDegree := by
    rwa [degree_eq_natDegree hz, degree_eq_natDegree hQ.ne_zero, Nat.cast_lt] at hb
  by_contra! hs
  let k := Q.natDegree - 1 - B.natDegree
  have hk : B.natDegree + k = Q.natDegree - 1 := by unfold k; omega
  have ht := h (X^k) (by rw [degree_X_pow, Nat.cast_lt]; unfold k; omega)
  have he : (B * X^k).degree < Q.degree := by
    rw [degree_eq_natDegree (mul_ne_zero hz (pow_ne_zero _ X_ne_zero)),
      degree_eq_natDegree hQ.ne_zero, Nat.cast_lt, natDegree_mul hz (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
    omega
  rw [res3, (modByMonic_eq_self_iff hQ).mpr he, ← hk, coeff_mul_X_pow] at ht
  exact (leadingCoeff_ne_zero.mpr hz) ht

theorem res3_ext (hQ : Q.Monic) (A B : V3 Q.natDegree)
    (he : ∀ t : V3 Q.natDegree, res3 Q (A.val*t.val) = res3 Q (B.val*t.val)) :
    A = B := by
  have hd := mem_degreeLT.mp ((degreeLT (ZMod 3) Q.natDegree).sub_mem A.property B.property)
  have hd' : (A.val - B.val).degree < Q.degree := by rwa [degree_eq_natDegree hQ.ne_zero]
  have h (t : R3) (ht : t.degree < ↑Q.natDegree) : res3 Q ((A.val - B.val)*t) = 0 := by
    rw [sub_mul, res3_sub, sub_eq_zero]
    exact he ⟨t, mem_degreeLT.mpr ht⟩
  exact Subtype.ext (sub_eq_zero.mp ((res3_short hQ hd' h).resolve_right (by omega)))

abbrev RP (Z Y : R3) := V3 Z.natDegree × V3 Y.natDegree

noncomputable def resChar (Z Y : R3) (a : RP Z Y) : AddChar (RP Z Y) ℂ :=
  { toFun := fun x => ZMod.stdAddChar
      (res3 Z (a.1.val*x.1.val) + res3 Y (a.2.val*x.2.val))
    map_zero_eq_one' := by simp [res3_zero]
    map_add_eq_mul' := by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, mul_add, res3_add,
        ← AddChar.map_add_eq_mul]
      congr 1
      abel }

theorem resChar_apply (hZ : Z.Monic) (hY : Y.Monic) (a : RP Z Y) (f g : R3) :
    resChar Z Y a (residue3 hZ f, residue3 hY g) =
      ZMod.stdAddChar (res3 Z (a.1.val*f) + res3 Y (a.2.val*g)) := by
  have hc {Q : R3} (hQ : Q.Monic) (u v : R3) :
      res3 Q (u * (residue3 hQ v).val) = res3 Q (u*v) := by
    apply res3_congr hQ
    rw [← mul_sub]
    exact (dvd_modByMonic_sub v Q).mul_left u
  exact congrArg ZMod.stdAddChar (congrArg₂ (·+·) (hc hZ _ _) (hc hY _ _))

theorem resChar_inj (hZ : Z.Monic) (hY : Y.Monic) :
    Function.Injective (resChar Z Y) := by
  intro a b he
  apply Prod.ext
  · apply res3_ext hZ
    intro t
    apply ZMod.injective_stdAddChar
    simpa [resChar, res3_zero] using DFunLike.congr_fun he (t,0)
  · apply res3_ext hY
    intro t
    apply ZMod.injective_stdAddChar
    simpa [resChar, res3_zero] using DFunLike.congr_fun he (0,t)

theorem resChar_bijective (hZ : Z.Monic) (hY : Y.Monic) :
    Function.Bijective (resChar Z Y) := by
  let _ := boxFintype Z.natDegree
  let _ := boxFintype Y.natDegree
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨resChar_inj hZ hY,
    (AddChar.card_eq (α := RP Z Y)).symm⟩

theorem resChar_zero (Z Y : R3) : resChar Z Y 0 = 0 := by
  ext x
  simp [resChar, res3_zero]

end Chowla02

/- ResAdjoint -/
namespace Chowla02
open Polynomial

/-- The derivative of F/Q has zero residue. First remove the polynomial
part of F/Q, then bound the numerator degree for the proper fraction. -/
theorem res3_W_zero {Q : R3} (hQ : Q.Monic) (F : R3) :
    res3 (Q^2) (W Q F) = 0 := by
  let u := F %ₘ Q
  have hcong : res3 (Q^2) (W Q u) = res3 (Q^2) (W Q F) := by
    apply res3_congr (hQ.pow 2)
    obtain ⟨t, ht⟩ : Q ∣ u - F := dvd_modByMonic_sub F Q
    refine ⟨derivative t, ?_⟩
    rw [← Wlinear_apply, ← Wlinear_apply, ← map_sub, ht, Wlinear_apply]
    simp only [W, hasseDeriv_one, derivative_mul]
    ring
  rw [← hcong]
  by_cases hu : u = 0
  · simp only [hu, W, map_zero, mul_zero, sub_zero, res3_zero]
  have hd : u.natDegree < Q.natDegree := by
    apply (natDegree_lt_iff_degree_lt hu).mpr
    rw [← degree_eq_natDegree hQ.ne_zero]
    exact degree_modByMonic_lt F hQ
  apply coeff_eq_zero_of_natDegree_lt
  apply natDegree_modByMonic_le_left.trans_lt
  rw [natDegree_pow]
  have hw := W_natDegree_le Q u
  omega

/-- In characteristic three the two contributions of p' combine to +p'. -/
theorem res3_adjoint {Q : R3} (hQ : Q.Monic) (p A x : R3) :
    res3 Q (A * W p x) + res3 (Q^2) (W (Q*p) A * x) = 0 := by
  have h3 : (3 : R3) = 0 := by
    simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero R3 3
  have he : Q * (A * W p x) + W (Q*p) A * x = W Q (A*p*x) := by
    calc
      _ = W Q (A*p*x) - 3 * (Q*A*derivative p*x) := by
        simp only [W, hasseDeriv_one, derivative_mul]
        ring
      _ = _ := by rw [h3, zero_mul, sub_zero]
  rw [← res3_scale hQ hQ, ← sq, ← res3_add, he, res3_W_zero hQ]

theorem res3_adjoint_reduce {Q : R3} (hQ : Q.Monic) (p A q v : R3) :
    res3 Q (A * W p (q^3*v)) +
      res3 (Q^2) (((q^3 * W (Q*p) A) %ₘ (Q^2))*v) = 0 := by
  have he : res3 (Q^2) (((q^3 * W (Q*p) A) %ₘ (Q^2))*v) =
      res3 (Q^2) (W (Q*p) A * (q^3*v)) := by
    apply res3_congr (hQ.pow 2)
    rw [← mul_assoc (W (Q*p) A), mul_comm (W (Q*p) A) (q^3), ← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_modByMonic_sub _ _) _
  rw [he, res3_adjoint hQ]

end Chowla02

/- ResKernel -/
namespace Chowla02

open Polynomial

/-- In characteristic three, a cube factors out of the second Hasse derivative. -/
theorem res_hasse_cube (q F : R3) :
    hasseDeriv 2 (q ^ 3 * F) = q ^ 3 * hasseDeriv 2 F := by
  have htwo : (2 : R3) = -1 := by
    simpa only [map_ofNat, map_neg, map_one] using
      congrArg (C : ZMod 3 →+* R3) (show (2 : ZMod 3) = -1 by decide)
  have hd (f : R3) : derivative (derivative f) = -hasseDeriv 2 f := by
    rw [← hasseDeriv_one, ← LinearMap.comp_apply, hasseDeriv_comp, LinearMap.smul_apply,
      show Nat.choose (1 + 1) 1 = 2 by decide, nsmul_eq_mul, Nat.cast_ofNat, htwo, neg_one_mul]
  apply neg_injective
  rw [← hd, ← mul_neg, ← hd]
  simp only [derivative_mul, jet_derivative_cube, zero_mul, zero_add]

/-- The unscaled product is the derivative of a square times the numerator. -/
theorem res_W_kernel (P A : R3) : hasseDeriv 2 (P * W P A) = 0 := by
  have h : P * W P A = derivative (P ^ 2 * A) := by
    rw [W, hasseDeriv_one, derivative_mul, derivative_sq,
      show (2 : ZMod 3) = -1 by decide, map_neg, map_one]
    ring
  rw [h, ← hasseDeriv_one, ← LinearMap.comp_apply, hasseDeriv_comp, LinearMap.smul_apply,
    show Nat.choose (2 + 1) 2 = 3 by decide, nsmul_eq_mul, CharP.cast_eq_zero R3 3, zero_mul]

/-- A change of representative modulo Q² changes the differentiated product
by a multiple of Q³. This assertion has no degree restriction. -/
theorem reduced_kernel_dvd {Q p B : R3} (q A : R3)
    (hB : Q ^ 2 ∣ B - q ^ 3 * W (Q * p) A) :
    Q ^ 3 ∣ hasseDeriv 2 (Q * p * B) := by
  obtain ⟨T, hT⟩ := hB
  have h : Q * p * B = q ^ 3 * (Q * p * W (Q * p) A) + Q ^ 3 * (p * T) := by
    rw [sub_eq_iff_eq_add.mp hT]
    ring
  rw [h, map_add, res_hasse_cube, res_hasse_cube, res_W_kernel, mul_zero, zero_add]
  exact dvd_mul_right _ _

/-- Multiply by the cube before taking the canonical residue. The strict
degree bound then forces the multiple of Q³ to vanish. -/
theorem reduced_kernel {Q : R3} (hQ : Q.Monic) (p q A : R3)
    (hd : p.natDegree + ((q ^ 3 * W (Q * p) A) %ₘ (Q ^ 2)).natDegree < 2 * Q.natDegree) :
    hasseDeriv 2 (Q * p * ((q ^ 3 * W (Q * p) A) %ₘ (Q ^ 2))) = 0 := by
  let B := (q ^ 3 * W (Q * p) A) %ₘ (Q ^ 2)
  change p.natDegree + B.natDegree < 2 * Q.natDegree at hd
  change hasseDeriv 2 (Q * p * B) = 0
  by_contra hn
  have hdvd : Q ^ 3 ∣ hasseDeriv 2 (Q * p * B) :=
    reduced_kernel_dvd q A (dvd_modByMonic_sub _ _)
  have hlow := (hQ.pow 3).natDegree_le_of_dvd hn hdvd
  rw [hQ.natDegree_pow] at hlow
  have h₁ : (Q * p).natDegree ≤ Q.natDegree + p.natDegree := natDegree_mul_le
  have h₂ : (Q * p * B).natDegree ≤ (Q * p).natDegree + B.natDegree := natDegree_mul_le
  have h₃ := natDegree_hasseDeriv_le (Q * p * B) 2
  omega

/-- With Q = ZY the short polynomial V = pYB lies in the Z-kernel
and vanishes modulo Y. -/
theorem reduced_kernel_pair {Z Y : R3} (hQ : (Z * Y).Monic) (p q A : R3)
    (hd : p.natDegree + ((q ^ 3 * W (Z * Y * p) A) %ₘ ((Z * Y) ^ 2)).natDegree <
      2 * (Z * Y).natDegree) :
    let V := p * Y * ((q ^ 3 * W (Z * Y * p) A) %ₘ ((Z * Y) ^ 2))
    hasseDeriv 2 (Z * V) = 0 ∧ Y ∣ V := by
  let B := (q ^ 3 * W (Z * Y * p) A) %ₘ ((Z * Y) ^ 2)
  change hasseDeriv 2 (Z * (p * Y * B)) = 0 ∧ Y ∣ p * Y * B
  constructor
  · rw [show Z * (p * Y * B) = Z * Y * p * B by ring]
    exact reduced_kernel hQ p q A hd
  · exact ⟨p * B, by ring⟩

end Chowla02

/- ResSlope -/
namespace Chowla02
open Polynomial

/-- The polynomial whose slope at Y is needed in the local phase. -/
noncomputable def resSlopeV (Z Y M L C₁ C₂ p q : R3) : R3 :=
  let Q := Z * Y
  let A := (Y*M^2*C₁ + Z*L^2*C₂) %ₘ Q
  let B := (q^3 * W (Q*p) A) %ₘ (Q^2)
  p*Y*B

private theorem resSlope_quot_zero (Y f : R3) :
    Ideal.Quotient.mk (Ideal.span ({Y} : Set R3)) f = 0 ↔ Y ∣ f :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

/-- Both remainders are invisible modulo Y, even when Y is reducible. -/
theorem resSlope_dvd (Z Y M L C₁ C₂ p q : R3) :
    Y ∣ resSlopeV Z Y M L C₁ C₂ p q ∧
    Y ∣ derivative (resSlopeV Z Y M L C₁ C₂ p q) +
      q^3*(p*derivative Y)^2*Z^2*L^2*C₂ := by
  let π := Ideal.Quotient.mk (Ideal.span ({Y} : Set R3))
  have hy : π Y = 0 := (resSlope_quot_zero Y Y).mpr dvd_rfl
  let Q := Z*Y
  let A := (Y*M^2*C₁ + Z*L^2*C₂) %ₘ Q
  let B := (q^3 * W (Q*p) A) %ₘ (Q^2)
  have hA : π A = π Z * π L ^ 2 * π C₂ := by
    simp only [A, modByMonic_eq_sub_mul_div, Q, map_add, map_sub, map_mul, map_pow, hy,
      zero_mul, mul_zero, zero_add, sub_zero]
  have hB : π B = -(π q ^ 3 * π Z ^ 2 * π L ^ 2 * π C₂ * π p * π (derivative Y)) := by
    change π ((q^3 * W (Q*p) A) %ₘ (Q^2)) = _
    rw [modByMonic_eq_sub_mul_div, W, hasseDeriv_one, derivative_mul (f := Q) (g := p)]
    simp only [Q, derivative_mul (f := Z) (g := Y), map_add, map_sub, map_mul, map_pow, hy, hA]
    ring
  change Y ∣ p*Y*B ∧ Y ∣ derivative (p*Y*B) + _
  refine ⟨dvd_mul_of_dvd_left (dvd_mul_left Y p) B, (resSlope_quot_zero Y _).mp ?_⟩
  change π (derivative (p*Y*B) + _) = 0
  rw [derivative_mul, derivative_mul (f := p) (g := Y)]
  simp only [map_add, map_mul, map_pow, hy, hB]
  ring

/-- Clearing the inverse of M² in the determinant recovers the slope identity. -/
theorem resSlope_pair (Z Y M L C₁ C₂ p q J F₁ F₂ : R3)
    (hJ : Y ∣ J*M^2 - 1) :
    Y ∣ (q^3*(p*derivative Y)^2*Z^2*L^2*M^2) * (C₂*(F₂-L^2*(J*F₁))) +
      derivative (resSlopeV Z Y M L C₁ C₂ p q) * (M^2*F₂-L^2*F₁) := by
  let D := q^3*(p*derivative Y)^2*Z^2*L^2
  let V := resSlopeV Z Y M L C₁ C₂ p q
  have hV : Y ∣ derivative V + D*C₂ := (resSlope_dvd Z Y M L C₁ C₂ p q).2
  have ht := dvd_sub (dvd_mul_of_dvd_left hV (M^2*F₂-L^2*F₁))
    (dvd_mul_of_dvd_left hJ (D*C₂*L^2*F₁))
  change Y ∣ (D*M^2) * (C₂*(F₂-L^2*(J*F₁))) + derivative V * (M^2*F₂-L^2*F₁)
  convert ht using 1
  ring

end Chowla02

/- ResOffset -/
namespace Chowla02
open Polynomial

variable {Z Y : R3}

/-- Split the offset after lifting the first coordinate by an inverse of M². -/
theorem resOffset (hZ : Z.Monic) (hY : Y.Monic) (M L C₁ C₂ J F₁ F₂ : R3)
    (hJ : Z*Y ∣ J*M^2 - 1) :
    res3 Z (C₁*F₁) + res3 Y (C₂*F₂) =
      res3 (Z*Y) (((Y*M^2*C₁ + Z*L^2*C₂) %ₘ (Z*Y)) * (J*F₁)) +
      res3 Y (C₂*(F₂ - L^2*(J*F₁))) := by
  let T := Y*M^2*C₁ + Z*L^2*C₂
  have he : res3 (Z*Y) ((T %ₘ (Z*Y)) * (J*F₁)) =
      res3 Z (C₁*F₁) + res3 Y (C₂*(L^2*(J*F₁))) := by
    rw [← res3_split hZ hY]
    apply res3_congr (hZ.mul hY)
    have ht := dvd_add (dvd_mul_of_dvd_left (dvd_modByMonic_sub T (Z*Y)) (J*F₁))
      (dvd_mul_of_dvd_left hJ (Y*C₁*F₁))
    convert ht using 1
    unfold T
    ring
  rw [he, mul_sub C₂, res3_sub]
  ring

/-- At the second modulus the offset is a multiple of the first derivative of V. -/
theorem resOffset_slope (hZ : Z.Monic) (hY : Y.Monic) (M L C₁ C₂ p q J I F₁ F₂ : R3)
    (hJ : Z*Y ∣ J*M^2 - 1)
    (hI : Y ∣ I*(q^3*(p*derivative Y)^2*Z^2*L^2*M^2) - 1) :
    res3 Z (C₁*F₁) + res3 Y (C₂*F₂) =
      res3 (Z*Y) (((Y*M^2*C₁ + Z*L^2*C₂) %ₘ (Z*Y)) * (J*F₁)) -
      res3 Y (I*derivative (resSlopeV Z Y M L C₁ C₂ p q)*(M^2*F₂-L^2*F₁)) := by
  let D := q^3*(p*derivative Y)^2*Z^2*L^2*M^2
  let E := C₂*(F₂ - L^2*(J*F₁))
  let H := M^2*F₂-L^2*F₁
  let V := resSlopeV Z Y M L C₁ C₂ p q
  have hs : Y ∣ D*E + derivative V*H :=
    resSlope_pair Z Y M L C₁ C₂ p q J F₁ F₂ ((dvd_mul_left Y Z).trans hJ)
  have hi : Y ∣ I*D - 1 := hI
  have he : res3 Y E = res3 Y (0 - I*derivative V*H) := by
    apply res3_congr hY
    have ht := dvd_sub (dvd_mul_of_dvd_right hs I) (dvd_mul_of_dvd_left hi E)
    convert ht using 1
    ring
  rw [resOffset hZ hY M L C₁ C₂ J F₁ F₂ hJ, he, res3_sub, res3_zero]
  ring

end Chowla02

/- ResInjective -/
namespace Chowla02

open Polynomial

/-- Reduce the scaled Wronskian modulo Q. We keep both factors of p
until cancellation modulo Q, including when Q is constant. -/
theorem resSlope_numerator_dvd (Q p q U : R3) :
    Q ∣ p * ((q ^ 3 * W (Q * p) (U %ₘ Q)) %ₘ (Q ^ 2)) +
      q ^ 3 * derivative Q * p ^ 2 * U := by
  let π := Ideal.Quotient.mk (Ideal.span ({Q} : Set R3))
  have hz (f : R3) : π f = 0 ↔ Q ∣ f :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hQ : π Q = 0 := (hz Q).mpr dvd_rfl
  apply (hz _).mp
  rw [modByMonic_eq_sub_mul_div, W, hasseDeriv_one, derivative_mul (f := Q) (g := p)]
  simp only [modByMonic_eq_sub_mul_div, map_mul, map_add, map_sub, map_pow, hQ]
  ring

variable {Z Y M L p q : R3}

/-- Equality of two slope polynomials determines the two input residues,
without imposing degree bounds on their representatives. -/
theorem resSlopeV_pair_dvd (hY : Y ≠ 0)
    (hQ : IsCoprime (Z * Y) (derivative (Z * Y)))
    (hz : IsCoprime Z (Y * M)) (hy : IsCoprime Y (Z * L))
    (hu : IsCoprime (Z * Y) (p * q)) {a b c d : R3}
    (h : resSlopeV Z Y M L a b p q = resSlopeV Z Y M L c d p q) :
    Z ∣ a - c ∧ Y ∣ b - d := by
  let Q := Z * Y
  let U := Y * M ^ 2 * a + Z * L ^ 2 * b
  let U' := Y * M ^ 2 * c + Z * L ^ 2 * d
  let B (u : R3) := (q ^ 3 * W (Q * p) (u %ₘ Q)) %ₘ (Q ^ 2)
  change p * Y * B U = p * Y * B U' at h
  rw [mul_comm p Y, mul_assoc Y p, mul_assoc Y p] at h
  have hb := mul_left_cancel₀ hY h
  have ht := dvd_sub (resSlope_numerator_dvd Q p q U) (resSlope_numerator_dvd Q p q U')
  change Q ∣ p * B U + q ^ 3 * derivative Q * p ^ 2 * U -
    (p * B U' + q ^ 3 * derivative Q * p ^ 2 * U') at ht
  rw [hb, add_sub_add_left_eq_sub, ← mul_sub] at ht
  have hc : IsCoprime Q (q ^ 3 * derivative Q * p ^ 2) :=
    (hu.of_mul_right_right.pow_right.mul_right hQ).mul_right hu.of_mul_right_left.pow_right
  have hr := hc.dvd_of_dvd_mul_left ht
  rw [show U - U' = Y * M ^ 2 * (a - c) + Z * L ^ 2 * (b - d) by unfold U U'; ring] at hr
  have hcZ : IsCoprime Z (Y * M ^ 2) :=
    hz.of_mul_right_left.mul_right hz.of_mul_right_right.pow_right
  have hcY : IsCoprime Y (Z * L ^ 2) :=
    hy.of_mul_right_left.mul_right hy.of_mul_right_right.pow_right
  constructor
  · apply hcZ.dvd_of_dvd_mul_left
    have hd : Z ∣ Z * L ^ 2 * (b - d) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact (dvd_add_left hd).mp ((dvd_mul_right Z Y).trans hr)
  · apply hcY.dvd_of_dvd_mul_left
    have hd : Y ∣ Y * M ^ 2 * (a - c) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact (dvd_add_right hd).mp ((dvd_mul_left Y Z).trans hr)

private theorem resSlope_coord_eq {P : R3} (hP : P.Monic)
    {a b : V3 P.natDegree} (h : P ∣ a.val - b.val) : a = b := by
  have he := (modByMonic_eq_zero_iff_dvd hP).mpr h
  have hd : (a.val - b.val).degree < P.degree := by
    rw [degree_eq_natDegree hP.ne_zero]
    exact mem_degreeLT.mp (a - b).property
  rw [(modByMonic_eq_self_iff hP).mpr hd] at he
  exact Subtype.ext (sub_eq_zero.mp he)

/-- No multiplicity is lost when enlarging the two residue boxes to a
box of slope polynomials. No separate nonvanishing condition on p is needed. -/
theorem resSlopeV_injective (hZ : Z.Monic) (hY : Y.Monic)
    (hQ : IsCoprime (Z * Y) (derivative (Z * Y)))
    (hz : IsCoprime Z (Y * M)) (hy : IsCoprime Y (Z * L))
    (hu : IsCoprime (Z * Y) (p * q)) :
    Function.Injective (fun a : V3 Z.natDegree × V3 Y.natDegree =>
      resSlopeV Z Y M L a.1.val a.2.val p q) := by
  intro a b h
  obtain ⟨h₁, h₂⟩ := resSlopeV_pair_dvd hY.ne_zero hQ hz hy hu h
  exact Prod.ext (resSlope_coord_eq hZ h₁) (resSlope_coord_eq hY h₂)

end Chowla02

/- ResUnits -/
namespace Chowla02

open Polynomial

variable {Z Y M L p q : R3}

private theorem resUnits_inverse {P D : R3} (hc : IsCoprime P D) :
    ∃ J : R3, P ∣ J * D - 1 := by
  obtain ⟨u, v, h⟩ := hc
  refine ⟨v, -u, ?_⟩
  rw [← h]
  ring

/-- The three inverses can be fixed independently of the input polynomial. -/
theorem resUnits_uniform (hQ : IsCoprime (Z * Y) (derivative (Z * Y)))
    (hM : IsCoprime (Z * Y) M) (hL : IsCoprime Y L)
    (hu : IsCoprime (Z * Y) (p * q)) :
    ∃ J I K : R3, Z * Y ∣ J * M ^ 2 - 1 ∧
      Y ∣ I * (q ^ 3 * (p * derivative Y) ^ 2 * Z ^ 2 * L ^ 2 * M ^ 2) - 1 ∧
      (Z * Y) ^ 2 ∣ M * q ^ 3 * K - 1 ∧
      IsCoprime Z (Y * M) ∧ IsCoprime Y (Z * L) := by
  have hd : IsCoprime Y (Z * derivative Y) := by
    rw [derivative_mul] at hQ
    exact hQ.of_mul_left_right.of_mul_add_right_right
  have hYZ := hd.of_mul_right_left
  have hp : IsCoprime Y (p * derivative Y) :=
    hu.of_mul_left_right.of_mul_right_left.mul_right hd.of_mul_right_right
  have hD : IsCoprime Y (q ^ 3 * (p * derivative Y) ^ 2 * Z ^ 2 * L ^ 2 * M ^ 2) := by
    refine IsCoprime.mul_right ?_ hM.of_mul_left_right.pow_right
    refine IsCoprime.mul_right ?_ hL.pow_right
    refine IsCoprime.mul_right ?_ hYZ.pow_right
    exact hu.of_mul_left_right.of_mul_right_right.pow_right.mul_right hp.pow_right
  have hK' : IsCoprime ((Z * Y) ^ 2) (M * q ^ 3) :=
    (hM.mul_right hu.of_mul_right_right.pow_right).pow_left
  obtain ⟨J, hJ⟩ := resUnits_inverse (show IsCoprime (Z * Y) (M ^ 2) from hM.pow_right)
  obtain ⟨I, hI⟩ := resUnits_inverse hD
  obtain ⟨K, hK⟩ := resUnits_inverse hK'
  rw [mul_comm K] at hK
  exact ⟨J, I, K, hJ, hI, hK, hYZ.symm.mul_right hM.of_mul_left_left, hYZ.mul_right hL⟩

/-- Choose both offset inverses and a lift of the first input modulo (ZY)².
The last two conclusions are the coprimality conditions for injectivity. -/
theorem resUnits (hQ : IsCoprime (Z * Y) (derivative (Z * Y)))
    (hM : IsCoprime (Z * Y) M) (hL : IsCoprime Y L)
    (hu : IsCoprime (Z * Y) (p * q)) (f a : R3) :
    ∃ J I U : R3, Z * Y ∣ J * M ^ 2 - 1 ∧
      Y ∣ I * (q ^ 3 * (p * derivative Y) ^ 2 * Z ^ 2 * L ^ 2 * M ^ 2) - 1 ∧
      (Z * Y) ^ 2 ∣ M * q ^ 3 * U - (M * f + a) ∧
      IsCoprime Z (Y * M) ∧ IsCoprime Y (Z * L) := by
  obtain ⟨J, I, K, hJ, hI, hK, hz, hy⟩ := resUnits_uniform hQ hM hL hu
  refine ⟨J, I, K * (M * f + a), hJ, hI, ?_, hz, hy⟩
  have h := dvd_mul_of_dvd_left hK (M * f + a)
  rwa [sub_mul, one_mul, mul_assoc (M * q ^ 3)] at h

end Chowla02

/- ResWindow -/
namespace Chowla02

open Polynomial

variable {r m k N n d e j : ℕ} {q : R3}

/-- Leave room for the extra factor q² in the annihilating multiplier. -/
def resLength (r m k : ℕ) : ℕ := 3*m + (r-18*k-3)

theorem resLength_dual (hr : 100 ≤ r) (hk : k = r / 1000) (hq : q.natDegree ≤ 6*k) :
    resLength r m k + 2*q.natDegree ≤ dualLength r m k := by
  unfold resLength dualLength
  omega

theorem resLength_box (hr : 100 ≤ r) (hk : k = r / 1000) (hrN : r ≤ n-d-e)
    (hq : q.natDegree ≤ 6*k) :
    resLength r (Window.m n d e r) k + 3*q.natDegree ≤ n-d-e := by
  unfold resLength Window.m
  omega

/-- Three times the ceiling first reaches 18k + 3 at N - r = 18k + 1. -/
theorem le_resLength (hrN : r + 18*k + 1 ≤ n-d-e) :
    r ≤ resLength r (Window.m n d e r) k := by
  unfold resLength Window.m
  omega

theorem resLength_window (H : Window n d e r) (hr : 100 ≤ r) (hk : k = r / 1000)
    (hq : q.natDegree ≤ 6*k) :
    resLength r (Window.m n d e r) k + 2*q.natDegree ≤ dualLength r (Window.m n d e r) k ∧
    resLength r (Window.m n d e r) k + 3*q.natDegree ≤ n-d-e ∧
    r ≤ resLength r (Window.m n d e r) k := by
  have hb := H.budget
  exact ⟨resLength_dual hr hk hq, resLength_box hr hk (by omega) hq, le_resLength (by omega)⟩

/-- A shorter test box allows the multiplier to be cubed. -/
theorem resLength_cube (χ : AddChar (V3 N) ℂ)
    (hj : j + 2*q.natDegree ≤ dualLength r m k)
    (hχ : ∀ x : V3 N, (∃ v : R3, v.degree < dualLength r m k ∧ x.val = q*v) → χ x = 1) :
    ∀ x : V3 N, (∃ v : R3, v.degree < ↑j ∧ x.val = q^3*v) → χ x = 1 := by
  rintro x ⟨v, hv, hx⟩
  apply hχ x
  refine ⟨q^2*v, ?_, by rw [hx]; ring⟩
  by_cases hv₀ : v = 0
  · simp [hv₀]
  have hv' := (natDegree_lt_iff_degree_lt hv₀).mpr hv
  apply degree_le_natDegree.trans_lt
  apply WithBot.coe_lt_coe.mpr
  change (q^2*v).natDegree < dualLength r m k
  apply natDegree_mul_le.trans_lt
  have hp : (q^2).natDegree ≤ 2*q.natDegree := natDegree_pow_le
  omega

theorem resLength_annihilator (hr : 100 ≤ r) (hk : k = r / 1000)
    (hq : q.natDegree ≤ 6*k) (χ : AddChar (V3 N) ℂ)
    (hχ : ∀ x : V3 N, (∃ v : R3, v.degree < dualLength r m k ∧ x.val = q*v) → χ x = 1) :
    ∀ x : V3 N, (∃ v : R3, v.degree < resLength r m k ∧ x.val = q^3*v) → χ x = 1 :=
  resLength_cube χ (resLength_dual hr hk hq) hχ

end Chowla02

/- ResSmall -/
namespace Chowla02

open Polynomial

variable {N j : ℕ} {q P Q : R3}

/-- Absorb the inverse leading coefficient into the short multiplier.
The degree condition on the multiplier also covers zero and the case j = 0. -/
theorem resSmall_monic (hq : q ≠ 0) (χ : AddChar (V3 N) ℂ)
    (hχ : ∀ x : V3 N, (∃ v : R3, v.degree < ↑j ∧ x.val = q * v) → χ x = 1) :
    ∃ q' : R3, q'.Monic ∧ q'.natDegree = q.natDegree ∧
      ∀ x : V3 N, (∃ v : R3, v.degree < ↑j ∧ x.val = q' * v) → χ x = 1 := by
  refine ⟨q * C q.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hq,
    natDegree_mul_leadingCoeff_self_inv q, ?_⟩
  rintro x ⟨v, hv, hx⟩
  apply hχ x
  refine ⟨v * C q.leadingCoeff⁻¹, ?_, ?_⟩
  · rwa [degree_mul_leadingCoeff_inv v hq]
  · rw [hx, mul_assoc, mul_comm (C q.leadingCoeff⁻¹) v]

/-- A nonzero short polynomial cannot be divisible by a larger irreducible. -/
theorem resSmall_irreducible (hq : q ≠ 0) (hp : Irreducible P)
    (hd : q.natDegree < P.natDegree) : IsCoprime P q := by
  apply hp.coprime_iff_not_dvd.mpr
  exact fun h => hd.not_ge (Polynomial.natDegree_le_of_dvd h hq)

/-- No restriction on the multiplicities of the irreducible factors is required. -/
theorem resSmall_coprime (hq : q ≠ 0)
    (hQ : ∀ P : R3, Irreducible P → P ∣ Q → q.natDegree < P.natDegree) :
    IsCoprime Q q := by
  apply isCoprime_of_irreducible_dvd (fun h => hq h.2)
  intro P hp hd
  exact hp.coprime_iff_not_dvd.mp (resSmall_irreducible hq hp (hQ P hp hd))

/-- It suffices to test the degree of the monic representative of each factor. -/
theorem resSmall_coprime_of_monic (hq : q ≠ 0)
    (hQ : ∀ P : R3, P.Monic → Irreducible P → P ∣ Q → q.natDegree < P.natDegree) :
    IsCoprime Q q := by
  apply resSmall_coprime hq
  intro P hp hd
  have hdiv : P * C P.leadingCoeff⁻¹ ∣ P := by
    refine ⟨C P.leadingCoeff, ?_⟩
    rw [mul_assoc, ← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp.ne_zero),
      map_one, mul_one]
  have hh := hQ _ (monic_mul_leadingCoeff_inv hp.ne_zero)
    (irreducible_mul_leadingCoeff_inv.mpr hp) (hdiv.trans hd)
  rwa [natDegree_mul_leadingCoeff_self_inv] at hh

/-- Direct specialization to a finite set of irreducible witnesses. -/
theorem resSmall_coprime_prod (hq : q ≠ 0) {S : Finset R3}
    (hS : ∀ P ∈ S, Irreducible P ∧ q.natDegree < P.natDegree) :
    IsCoprime (∏ P ∈ S, P) q := by
  exact IsCoprime.prod_left fun P hp =>
    resSmall_irreducible hq (hS P hp).1 (hS P hp).2

end Chowla02

/- ResFirst -/
namespace Chowla02
open Polynomial

/-- Congruence of the input modulo Q² determines its Wronskian modulo Q. -/
theorem W_congr_sq {Q x y : R3} (P : R3) (h : Q^2 ∣ x - y) :
    Q ∣ W P x - W P y := by
  obtain ⟨t, ht⟩ := h
  rw [← Wlinear_apply, ← Wlinear_apply, ← map_sub, ht, Wlinear_apply, sq]
  refine ⟨P * (derivative Q * t + derivative Q * t + Q * derivative t) -
    derivative P * Q * t, ?_⟩
  simp only [W, hasseDeriv_one, derivative_mul]
  ring

theorem W_mul_both (M p x : R3) : W (M*p) (M*x) = M^2 * W p x := by
  simp only [W, hasseDeriv_one, derivative_mul]
  ring

/-- The inverse of M² modulo Q cancels the common factor in the two
Wronskian arguments. The lift of the second argument is only needed modulo Q². -/
theorem res3_first {Q : R3} (hQ : Q.Monic) (p q M a f A J U : R3)
    (hJ : Q ∣ J*M^2 - 1) (hU : Q^2 ∣ M*q^3*U - (M*f+a)) :
    res3 Q (A*(J*W (M*p) (M*f+a))) +
      res3 (Q^2) (((q^3 * W (Q*p) A) %ₘ (Q^2))*U) = 0 := by
  have hu := W_congr_sq (M*p) hU
  rw [mul_assoc M (q^3) U, W_mul_both] at hu
  have he : res3 Q (A * W p (q^3*U)) = res3 Q (A * (J * W (M*p) (M*f+a))) := by
    apply res3_congr hQ
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    rw [show W p (q^3*U) - J * W (M*p) (M*f+a) =
      J * (M^2 * W p (q^3*U) - W (M*p) (M*f+a)) - (J*M^2-1) * W p (q^3*U) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hu J) (dvd_mul_of_dvd_left hJ _)
  rw [← he, res3_adjoint_reduce hQ]

end Chowla02

/- ResTrace -/
namespace Chowla02
open Polynomial
open scoped Classical

variable {Z Y : R3} {N j : ℕ}

noncomputable def resA (Z Y M L : R3) (c : RP Z Y) : R3 :=
  (Y*M^2*c.1.val + Z*L^2*c.2.val) %ₘ (Z*Y)

noncomputable def resB (Z Y M L p q : R3) (c : RP Z Y) : R3 :=
  (q^3 * W (Z*Y*p) (resA Z Y M L c)) %ₘ ((Z*Y)^2)

noncomputable def resV (Z Y M L p q : R3) (c : RP Z Y) : R3 :=
  resSlopeV Z Y M L c.1.val c.2.val p q

def resCompatible (hZ : Z.Monic) (hY : Y.Monic) (p M L : R3)
    (χ : AddChar (V3 N) ℂ) (c : RP Z Y) : Prop :=
  χ + (resChar Z Y c).compAddMonoidHom (witnessMap N hZ hY p M L).toAddMonoidHom = 0

theorem resChar_witness (hZ : Z.Monic) (hY : Y.Monic) (p M L : R3)
    (c : RP Z Y) (x : V3 N) :
    resChar Z Y c (witnessMap N hZ hY p M L x) =
      ZMod.stdAddChar (res3 (Z*Y) (resA Z Y M L c * W p x.val)) := by
  rw [witnessMap_apply, resChar_apply hZ hY, ← res3_split hZ hY]
  congr 1
  symm
  apply res3_congr (hZ.mul hY)
  rw [show Y*(c.1.val*(M^2*W p x.val)) + Z*(c.2.val*(L^2*W p x.val)) =
      (Y*M^2*c.1.val + Z*L^2*c.2.val)*W p x.val by ring, ← sub_mul]
  exact dvd_mul_of_dvd_left (dvd_modByMonic_sub _ _) _

theorem resChar_trace (hZ : Z.Monic) (hY : Y.Monic) (p M L q : R3)
    (χ : AddChar (V3 N) ℂ) (c : RP Z Y) (hc : resCompatible hZ hY p M L χ c)
    (v : R3) (hv : (q^3*v).degree < ↑N) :
    χ ⟨q^3*v, mem_degreeLT.mpr hv⟩ =
      ZMod.stdAddChar (res3 ((Z*Y)^2) (resB Z Y M L p q c * v)) := by
  let x : V3 N := ⟨q^3*v, mem_degreeLT.mpr hv⟩
  have he := DFunLike.congr_fun hc x
  rw [AddChar.add_apply, AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe,
    AddChar.zero_apply, resChar_witness] at he
  have hr := res3_adjoint_reduce (hZ.mul hY) p (resA Z Y M L c) q v
  change res3 (Z*Y) (resA Z Y M L c * W p x.val) +
    res3 ((Z*Y)^2) (resB Z Y M L p q c * v) = 0 at hr
  change χ x = _
  rw [← mul_one (χ x), ← AddChar.map_zero_eq_one (ZMod.stdAddChar : AddChar (ZMod 3) ℂ), ← hr,
    AddChar.map_add_eq_mul, ← mul_assoc, he, one_mul]

theorem resB_short (hZ : Z.Monic) (hY : Y.Monic) (p M L q : R3)
    (χ : AddChar (V3 N) ℂ) (c : RP Z Y) (hc : resCompatible hZ hY p M L χ c)
    (hj : j + 3*q.natDegree ≤ N)
    (hχ : ∀ x : V3 N, (∃ v : R3, v.degree < ↑j ∧ x.val = q^3*v) → χ x = 1) :
    resB Z Y M L p q c = 0 ∨ (resB Z Y M L p q c).natDegree + j < 2*(Z*Y).natDegree := by
  have hQ := (hZ.mul hY).pow 2
  rw [← (hZ.mul hY).natDegree_pow]
  apply res3_short hQ (degree_modByMonic_lt _ hQ)
  intro v hv
  have hv' : (q^3*v).degree < ↑N := jet_mul_degree (by rw [natDegree_pow]; omega) hv
  have ht := resChar_trace hZ hY p M L q χ c hc v hv'
  rw [hχ _ ⟨v,hv,rfl⟩] at ht
  apply ZMod.injective_stdAddChar
  rw [AddChar.map_zero_eq_one]
  exact ht.symm

end Chowla02

/- ResProfile -/
namespace Chowla02
open Polynomial
open scoped Classical

variable {Z Y M L p q : R3} {N j : ℕ}

theorem resV_eq (Z Y M L p q : R3) (c : RP Z Y) :
    resV Z Y M L p q c = p*Y*resB Z Y M L p q c := rfl

theorem resV_zero (Z Y M L p q : R3) : resV Z Y M L p q 0 = 0 := by
  simp [resV_eq, resB, resA, W, zero_modByMonic]

def resProfile (Z Y p : R3) (j : ℕ) (V : R3) : Prop :=
  V ≠ 0 ∧ p*Y ∣ V ∧ hasseDeriv 2 (Z*V) = 0 ∧
    V.natDegree + j < p.natDegree + Y.natDegree + 2*(Z*Y).natDegree

theorem resV_profile (hZ : Z.Monic) (hY : Y.Monic)
    (hQ : IsCoprime (Z*Y) (derivative (Z*Y)))
    (hz : IsCoprime Z (Y*M)) (hy : IsCoprime Y (Z*L))
    (hu : IsCoprime (Z*Y) (p*q))
    (χ : AddChar (V3 N) ℂ) (c : RP Z Y) (hc : resCompatible hZ hY p M L χ c)
    (hc₀ : c ≠ 0) (hp : p.natDegree ≤ j) (hj : j + 3*q.natDegree ≤ N)
    (hχ : ∀ x : V3 N, (∃ v : R3, v.degree < ↑j ∧ x.val = q^3*v) → χ x = 1) :
    resProfile Z Y p j (resV Z Y M L p q c) := by
  have hv : resV Z Y M L p q c ≠ 0 := by
    intro he
    exact hc₀ (resSlopeV_injective hZ hY hQ hz hy hu (he.trans (resV_zero Z Y M L p q).symm))
  have hb : resB Z Y M L p q c ≠ 0 := by
    intro he
    exact hv (by rw [resV_eq, he, mul_zero])
  have hs := (resB_short hZ hY p M L q χ c hc hj hχ).resolve_left hb
  refine ⟨hv, dvd_mul_right _ _, ?_, ?_⟩
  · have hd : p.natDegree + (resB Z Y M L p q c).natDegree < 2*(Z*Y).natDegree := by omega
    exact (reduced_kernel_pair (hZ.mul hY) p q (resA Z Y M L c) hd).1
  · rw [resV_eq]
    have h₁ : (p*Y*resB Z Y M L p q c).natDegree ≤
        (p*Y).natDegree + (resB Z Y M L p q c).natDegree := natDegree_mul_le
    have h₂ : (p*Y).natDegree ≤ p.natDegree + Y.natDegree := natDegree_mul_le
    omega

end Chowla02

/- ResPhase -/
namespace Chowla02
open Polynomial

variable {Z Y : R3}

noncomputable def resPhase (Z Y M L a b p I U B : R3) : ℂ :=
  ZMod.stdAddChar (-res3 ((Z*Y)^2) (B*U) -
    res3 Y (I*derivative (p*Y*B)*W (M*L*p) (M*b-L*a)))

/-- Exact phase of the original affine pair, with one fixed input lift
and a second term supported at Y. Here the numerator involves a slope. -/
theorem resChar_target (N : ℕ) (hZ : Z.Monic) (hY : Y.Monic)
    (M L a b p q J I U : R3) (c : RP Z Y)
    (hJ : Z*Y ∣ J*M^2 - 1)
    (hI : Y ∣ I*(q^3*(p*derivative Y)^2*Z^2*L^2*M^2) - 1)
    (hU : (Z*Y)^2 ∣ M*q^3*U - (M*X^N+a)) :
    resChar Z Y c (pairTarget N hZ hY p M L a b) =
      resPhase Z Y M L a b p I U (resB Z Y M L p q c) := by
  have he := res3_first (hZ.mul hY) p q M a (X^N) (resA Z Y M L c) J U hJ hU
  unfold resA at he
  rw [pairTarget, resChar_apply, resOffset_slope hZ hY M L _ _ p q J I _ _ hJ hI,
    eq_neg_of_add_eq_zero_left he, W_pair_det,
    show M*(L*X^N+b)-L*(M*X^N+a) = M*b-L*a by ring]
  rfl

end Chowla02

/- ResReciprocity -/
namespace Chowla02
open Polynomial

/-- Split B F/(Q H) using the two congruences on its numerator. -/
theorem res3_reciprocity {Q H : R3} (hQ : Q.Monic) (hH : H.Monic)
    (B U F K : R3) (hU : Q ∣ H*U-F) (hK : H ∣ Q*K-F) (hc : IsCoprime Q H) :
    res3 Q (B*U) = res3 (Q*H) (B*F) - res3 H (B*K) := by
  apply eq_sub_iff_add_eq.mpr
  rw [← res3_split hQ hH]
  apply res3_congr (hQ.mul hH)
  rw [show H*(B*U) + Q*(B*K) - B*F = B*(H*U + Q*K - F) by ring]
  apply dvd_mul_of_dvd_right
  apply hc.mul_dvd
  · rw [show H*U + Q*K - F = (H*U-F) + Q*K by ring]
    exact dvd_add hU (dvd_mul_right Q K)
  · rw [show H*U + Q*K - F = H*U + (Q*K-F) by ring]
    exact dvd_add (dvd_mul_right H U) hK

theorem res3_zero_of_degree {P G : R3} (hd : G.natDegree + 1 < P.natDegree) :
    res3 P G = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  apply natDegree_modByMonic_le_left.trans_lt
  omega

theorem res3_mul_zero_of_degree {Q H B F : R3}
    (hd : B.natDegree + F.natDegree + 1 < (Q*H).natDegree) :
    res3 (Q*H) (B*F) = 0 := by
  apply res3_zero_of_degree
  exact (Nat.add_le_add_right natDegree_mul_le 1).trans_lt hd

theorem res3_reciprocity_low {Q H : R3} (hQ : Q.Monic) (hH : H.Monic)
    (B U F K : R3) (hU : Q ∣ H*U-F) (hK : H ∣ Q*K-F) (hc : IsCoprime Q H)
    (hd : B.natDegree + F.natDegree + 1 < (Q*H).natDegree) :
    res3 Q (B*U) = -res3 H (B*K) := by
  rw [res3_reciprocity hQ hH B U F K hU hK hc, res3_mul_zero_of_degree hd, zero_sub]

theorem res3_extend {Q H R : R3} (hQ : Q.Monic) (hH : H.Monic) (hR : R.Monic)
    (B F : R3) : res3 (Q*H) (B*F) = res3 (Q*H*R) ((R*B)*F) := by
  rw [mul_assoc R B F, res3_scale (hQ.mul hH) hR]

end Chowla02

/- ResSum -/
namespace Chowla02

open Polynomial Finset
open scoped Classical

variable {Z Y M L p q : R3} {N j : ℕ}

section Reindex

variable [Fintype (V3 Z.natDegree)] [Fintype (V3 Y.natDegree)]

noncomputable def resIndices (hZ : Z.Monic) (hY : Y.Monic) (p M L : R3)
    (χ : AddChar (V3 N) ℂ) : Finset (RP Z Y) :=
  (univ.erase 0).filter (resCompatible hZ hY p M L χ)

theorem resIndices_mem (hZ : Z.Monic) (hY : Y.Monic) (p M L : R3)
    (χ : AddChar (V3 N) ℂ) (c : RP Z Y) :
    c ∈ resIndices hZ hY p M L χ ↔ c ≠ 0 ∧ resCompatible hZ hY p M L χ c := by
  simp [resIndices]

theorem offZero_resIndices (hZ : Z.Monic) (hY : Y.Monic) (p M L : R3)
    (χ : AddChar (V3 N) ℂ) (b : RP Z Y) :
    offZero (witnessMap N hZ hY p M L).toAddMonoidHom b χ =
      ∑ c ∈ resIndices hZ hY p M L χ, resChar Z Y c b := by
  have hn (c : RP Z Y) : resChar Z Y c ≠ 0 ↔ c ≠ 0 := by
    rw [← resChar_zero Z Y, (resChar_inj hZ hY).ne_iff]
  unfold offZero
  rw [← sum_filter]
  symm
  apply sum_bij (fun c _ => resChar Z Y c)
  · intro c hc
    obtain ⟨hz, he⟩ := (resIndices_mem hZ hY p M L χ c).mp hc
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨(hn c).mpr hz, mem_univ _⟩, he⟩
  · exact fun c _ d _ he => resChar_inj hZ hY he
  · intro η hη
    obtain ⟨c, rfl⟩ := (resChar_bijective hZ hY).surjective η
    obtain ⟨hz, he⟩ := mem_filter.mp hη
    exact ⟨c, (resIndices_mem hZ hY p M L χ c).mpr
      ⟨(hn c).mp (mem_erase.mp hz).1, he⟩, rfl⟩
  · exact fun _ _ => rfl

end Reindex

noncomputable def resSupport (hZ : Z.Monic) (hY : Y.Monic) (p M L q : R3)
    (χ : AddChar (V3 N) ℂ) : Finset R3 :=
  let _ := boxFintype Z.natDegree
  let _ := boxFintype Y.natDegree
  (resIndices hZ hY p M L χ).image (resB Z Y M L p q)

theorem resSupport_mem (hZ : Z.Monic) (hY : Y.Monic) (p M L q : R3)
    (χ : AddChar (V3 N) ℂ) (B : R3) :
    B ∈ resSupport hZ hY p M L q χ ↔
    ∃ c : RP Z Y, (c ≠ 0 ∧ resCompatible hZ hY p M L χ c) ∧ resB Z Y M L p q c = B := by
  simp only [resSupport, mem_image, resIndices_mem]

theorem resB_injective (hZ : Z.Monic) (hY : Y.Monic)
    (hQ : IsCoprime (Z*Y) (derivative (Z*Y)))
    (hz : IsCoprime Z (Y*M)) (hy : IsCoprime Y (Z*L))
    (hu : IsCoprime (Z*Y) (p*q)) : Function.Injective (resB Z Y M L p q) := by
  intro c d he
  exact resSlopeV_injective hZ hY hQ hz hy hu (congrArg (fun t => p*Y*t) he)

theorem dualRemainder_res (hZ : Z.Monic) (hY : Y.Monic)
    (hQ : IsCoprime (Z*Y) (derivative (Z*Y)))
    (hz : IsCoprime Z (Y*M)) (hy : IsCoprime Y (Z*L))
    (hu : IsCoprime (Z*Y) (p*q))
    (a b J I U : R3) (χ : AddChar (V3 N) ℂ)
    (hJ : Z*Y ∣ J*M^2 - 1)
    (hI : Y ∣ I*(q^3*(p*derivative Y)^2*Z^2*L^2*M^2) - 1)
    (hU : (Z*Y)^2 ∣ M*q^3*U - (M*X^N+a)) :
    dualRemainder p M L a b (⟨Z,hZ⟩, ⟨Y,hY⟩) χ =
      ∑ B ∈ resSupport hZ hY p M L q χ, resPhase Z Y M L a b p I U B := by
  let _ := boxFintype Z.natDegree
  let _ := boxFintype Y.natDegree
  unfold dualRemainder resSupport
  rw [offZero_resIndices, sum_image (resB_injective hZ hY hQ hz hy hu).injOn]
  exact sum_congr rfl fun c _ => resChar_target N hZ hY M L a b p q J I U c hJ hI hU

end Chowla02

/- ResCompat -/
namespace Chowla02
open Polynomial

variable {Z Y : R3} {N : ℕ}

/-- Test the character on every lift of x through multiplication by q³ modulo Q². -/
def resTest (Q q B : R3) (χ : AddChar (V3 N) ℂ) : Prop :=
  ∀ (x : V3 N) (u : R3), Q^2 ∣ q^3*u - x.val →
    χ x = ZMod.stdAddChar (res3 (Q^2) (B*u))

theorem resTest_lift {Q q : R3} (hq : IsCoprime Q q) (x : R3) :
    ∃ u : R3, Q^2 ∣ q^3*u - x := by
  have hh : IsCoprime (Q^2) (q^3) := hq.pow_left.pow_right
  obtain ⟨a,b,he⟩ := hh
  refine ⟨b*x, -a*x, ?_⟩
  calc
    _ = q^3 * (b*x) - 1*x := by rw [one_mul]
    _ = _ := by rw [← he]; ring

/-- The two phases cancel for any lift, regardless of its degree. -/
theorem resB_lift (hZ : Z.Monic) (hY : Y.Monic) (p M L q : R3)
    (c : RP Z Y) {x u : R3} (hu : (Z*Y)^2 ∣ q^3*u - x) :
    res3 (Z*Y) (resA Z Y M L c * W p x) +
      res3 ((Z*Y)^2) (resB Z Y M L p q c * u) = 0 := by
  have he : res3 (Z*Y) (resA Z Y M L c * W p (q^3*u)) =
      res3 (Z*Y) (resA Z Y M L c * W p x) := by
    apply res3_congr (hZ.mul hY)
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (W_congr_sq p hu) _
  rw [← he]
  exact res3_adjoint_reduce (hZ.mul hY) p (resA Z Y M L c) q u

theorem resCompatible_iff_resTest (hZ : Z.Monic) (hY : Y.Monic) (p M L q : R3)
    (χ : AddChar (V3 N) ℂ) (c : RP Z Y) (hq : IsCoprime (Z*Y) q) :
    resCompatible hZ hY p M L χ c ↔ resTest (Z*Y) q (resB Z Y M L p q c) χ := by
  constructor
  · intro hc x u hu
    have he := DFunLike.congr_fun hc x
    rw [AddChar.add_apply, AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe,
      AddChar.zero_apply, resChar_witness] at he
    have hr := resB_lift hZ hY p M L q c hu
    rw [← mul_one (χ x), ← AddChar.map_zero_eq_one (ZMod.stdAddChar : AddChar (ZMod 3) ℂ),
      ← hr, AddChar.map_add_eq_mul, ← mul_assoc, he, one_mul]
  · intro hs
    apply DFunLike.ext
    intro x
    obtain ⟨u,hu⟩ := resTest_lift hq x.val
    have hr := resB_lift hZ hY p M L q c hu
    rw [AddChar.add_apply, AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe,
      AddChar.zero_apply, resChar_witness, hs x u hu,
      ← AddChar.map_add_eq_mul, add_comm, hr, AddChar.map_zero_eq_one]

end Chowla02

/- ResConverse -/
namespace Chowla02
open Polynomial

variable {Q p q A B : R3}

/-- In the second Hasse derivative of a double zero, only the product of
the two first derivatives survives reduction modulo Q. -/
theorem resD2_square (Q T : R3) :
    Q ∣ hasseDeriv 2 (Q^2*T) - derivative Q ^ 2*T := by
  have hm (f g : R3) :
      hasseDeriv 2 (f*g) =
        f * hasseDeriv 2 g + (derivative f * derivative g + hasseDeriv 2 f * g) := by
    rw [hasseDeriv_mul, show Finset.antidiagonal (2 : ℕ) = {(0,2),(1,1),(2,0)} by decide]
    simp [hasseDeriv_one]
  rw [sq Q, hm, hm, derivative_mul]
  refine ⟨Q*hasseDeriv 2 T + 2*derivative Q*derivative T + 2*hasseDeriv 2 Q*T, ?_⟩
  ring

/-- A solution of the differentiated congruence is determined modulo Q²
by its residue modulo Q. -/
theorem resConverse_unique (hQ : IsCoprime Q (derivative Q)) (hp : IsCoprime Q p)
    (hB : Q ∣ B) (hD : Q ∣ hasseDeriv 2 (Q*p*B)) : Q^2 ∣ B := by
  obtain ⟨T, rfl⟩ := hB
  rw [show Q*p*(Q*T) = Q^2*(p*T) by ring] at hD
  have ht := (dvd_sub_right hD).mp (resD2_square Q (p*T))
  have hQ' : IsCoprime Q (derivative Q ^ 2) := hQ.pow_right
  rw [sq]
  exact mul_dvd_mul (dvd_refl Q) (hp.dvd_of_dvd_mul_left (hQ'.dvd_of_dvd_mul_left ht))

/-- The first-order congruence upgrades to the second-order congruence
without changing its representative. -/
theorem resConverse_lift (hQ : IsCoprime Q (derivative Q)) (hp : IsCoprime Q p)
    (hA : Q ∣ q^3 * W (Q*p) A - B) (hD : Q ∣ hasseDeriv 2 (Q*p*B)) :
    Q^2 ∣ q^3 * W (Q*p) A - B := by
  apply resConverse_unique hQ hp hA
  rw [mul_sub, map_sub, mul_left_comm (Q*p) (q^3), res_hasse_cube, res_W_kernel, mul_zero]
  exact dvd_sub (dvd_zero _) hD

/-- Bézout on the first residue, followed by the second derivative test. -/
theorem resConverse_dvd (hQ : IsCoprime Q (derivative Q)) (hu : IsCoprime Q (p*q))
    (hD : Q ∣ hasseDeriv 2 (Q*p*B)) :
    ∃ A : R3, Q^2 ∣ q^3 * W (Q*p) A - B := by
  have hc : IsCoprime Q (q^3*p*derivative Q) :=
    (hu.of_mul_right_right.pow_right.mul_right hu.of_mul_right_left).mul_right hQ
  obtain ⟨u, v, huv⟩ := hc
  let F := -v*B
  refine ⟨F, resConverse_lift hQ hu.of_mul_right_left ?_ hD⟩
  let T := q^3*p*derivative F - q^3*derivative p*F - u*B
  refine ⟨T, ?_⟩
  rw [W, hasseDeriv_one, derivative_mul (f := Q) (g := p)]
  calc
    _ = Q*T + (u*Q + v*(q^3*p*derivative Q) - 1)*B := by unfold T F; ring
    _ = Q*T := by rw [huv, sub_self, zero_mul, add_zero]

theorem resConverse (hQ : IsCoprime Q (derivative Q)) (hu : IsCoprime Q (p*q))
    (hD : hasseDeriv 2 (Q*p*B) = 0) :
    ∃ A : R3, Q^2 ∣ q^3 * W (Q*p) A - B :=
  resConverse_dvd hQ hu (by rw [hD]; exact dvd_zero _)

/-- The representative may always be taken in the canonical residue box. -/
theorem resConverse_short (hm : Q.Monic) (hQ : IsCoprime Q (derivative Q))
    (hu : IsCoprime Q (p*q)) (hD : Q ∣ hasseDeriv 2 (Q*p*B)) :
    ∃ A : R3, A.degree < Q.degree ∧ Q^2 ∣ q^3 * W (Q*p) A - B := by
  obtain ⟨F, hF⟩ := resConverse_dvd hQ hu hD
  obtain ⟨T, hT⟩ := dvd_modByMonic_sub F Q
  refine ⟨F %ₘ Q, degree_modByMonic_lt F hm, ?_⟩
  have he : q^3 * W (Q*p) (F %ₘ Q) - B =
      (q^3 * W (Q*p) F - B) + Q^2*(q^3 * W p T) := by
    rw [sub_eq_iff_eq_add.mp hT]
    simp only [W, hasseDeriv_one, map_add, derivative_mul]
    ring
  rw [he]
  exact dvd_add hF (dvd_mul_right _ _)

/-- The converse for two moduli and V = pYB. -/
theorem resConverse_pair {Z Y V : R3}
    (hQ : IsCoprime (Z*Y) (derivative (Z*Y))) (hu : IsCoprime (Z*Y) (p*q))
    (hV : V = p*Y*B) (hD : hasseDeriv 2 (Z*V) = 0) :
    ∃ A : R3, (Z*Y)^2 ∣ q^3 * W (Z*Y*p) A - B := by
  apply resConverse hQ hu
  rw [hV, show Z*(p*Y*B) = Z*Y*p*B by ring] at hD
  exact hD

end Chowla02

/- ResOnto -/
namespace Chowla02

open Polynomial

variable {Z Y M L : R3}

/-- Solve one coordinate in the canonical short box. -/
private theorem resA_coordinate {P D : R3} (hP : P.Monic) (hc : IsCoprime P D)
    (A : R3) : ∃ c : V3 P.natDegree, P ∣ D * c.val - A := by
  obtain ⟨u, v, h⟩ := hc
  refine ⟨residue3 hP (v * A), ?_⟩
  change P ∣ D * ((v * A) %ₘ P) - A
  rw [modByMonic_eq_sub_mul_div]
  refine ⟨-u * A - D * ((v * A) /ₘ P), ?_⟩
  calc
    _ = D * (v * A - P * ((v * A) /ₘ P)) - (u * P + v * D) * A := by rw [h, one_mul]
    _ = _ := by ring

/-- The two coordinates reach every residue modulo ZY. -/
theorem resA_onto (hZ : Z.Monic) (hY : Y.Monic)
    (hz : IsCoprime Z (Y * M)) (hy : IsCoprime Y (Z * L)) (A : R3) :
    ∃ c : RP Z Y, Z * Y ∣ resA Z Y M L c - A := by
  have hz' : IsCoprime Z (Y * M ^ 2) :=
    hz.of_mul_right_left.mul_right hz.of_mul_right_right.pow_right
  have hy' : IsCoprime Y (Z * L ^ 2) :=
    hy.of_mul_right_left.mul_right hy.of_mul_right_right.pow_right
  obtain ⟨c₁, h₁⟩ := resA_coordinate hZ hz' A
  obtain ⟨c₂, h₂⟩ := resA_coordinate hY hy' A
  let T := Y * M ^ 2 * c₁.val + Z * L ^ 2 * c₂.val
  have ht : Z * Y ∣ T - A := by
    apply hz.of_mul_right_left.mul_dvd
    · unfold T
      rw [add_sub_right_comm]
      exact dvd_add h₁ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    · unfold T
      rw [add_sub_assoc]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h₂
  refine ⟨(c₁, c₂), ?_⟩
  change Z * Y ∣ T %ₘ (Z * Y) - A
  have hh := dvd_add (dvd_modByMonic_sub T (Z * Y)) ht
  rwa [sub_add_sub_cancel] at hh

/-- The common factor Q in the first argument upgrades congruence of the
second argument modulo Q to congruence of the Wronskian modulo Q². -/
theorem W_congr_mul {Q A A' : R3} (p : R3) (h : Q ∣ A - A') :
    Q ^ 2 ∣ W (Q * p) A - W (Q * p) A' := by
  obtain ⟨t, ht⟩ := h
  rw [← Wlinear_apply, ← Wlinear_apply, ← map_sub, ht, Wlinear_apply, W_mul_both]
  exact dvd_mul_right _ _

/-- Every reduced scaled Wronskian is realized by a pair of short coordinates. -/
theorem resB_onto (hZ : Z.Monic) (hY : Y.Monic)
    (hz : IsCoprime Z (Y * M)) (hy : IsCoprime Y (Z * L)) (p q A : R3) :
    ∃ c : RP Z Y, resB Z Y M L p q c =
      (q ^ 3 * W (Z * Y * p) A) %ₘ ((Z * Y) ^ 2) := by
  obtain ⟨c, hc⟩ := resA_onto hZ hY hz hy A
  refine ⟨c, ?_⟩
  unfold resB
  apply modByMonic_eq_of_dvd_sub ((hZ.mul hY).pow 2)
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (W_congr_mul p hc) _

end Chowla02

/- ResExact -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {Z Y M L p q : R3} {N j : ℕ}

/-- A description independent of the two auxiliary residue parameters. -/
def resAdmissible (Z Y p q : R3) (j : ℕ) (χ : AddChar (V3 N) ℂ) (B : R3) : Prop :=
  B ≠ 0 ∧ B.natDegree + j < 2*(Z*Y).natDegree ∧
    hasseDeriv 2 (Z*(p*Y*B)) = 0 ∧ resTest (Z*Y) q B χ

theorem resB_zero (Z Y M L p q : R3) : resB Z Y M L p q 0 = 0 := by
  simp [resB, resA, W, zero_modByMonic]

theorem resSupport_iff (hZ : Z.Monic) (hY : Y.Monic)
    (hQ : IsCoprime (Z*Y) (derivative (Z*Y)))
    (hz : IsCoprime Z (Y*M)) (hy : IsCoprime Y (Z*L))
    (hu : IsCoprime (Z*Y) (p*q))
    (χ : AddChar (V3 N) ℂ) (hp : p.natDegree ≤ j) (hj : j + 3*q.natDegree ≤ N)
    (hχ : ∀ x : V3 N, (∃ v : R3, v.degree < ↑j ∧ x.val = q^3*v) → χ x = 1)
    (B : R3) :
    B ∈ resSupport hZ hY p M L q χ ↔ resAdmissible Z Y p q j χ B := by
  rw [resSupport_mem]
  constructor
  · rintro ⟨c, ⟨hc₀, hc⟩, rfl⟩
    have hv := resV_profile hZ hY hQ hz hy hu χ c hc hc₀ hp hj hχ
    have hb : resB Z Y M L p q c ≠ 0 := by
      intro he
      exact hv.1 (by rw [resV_eq, he, mul_zero])
    exact ⟨hb, (resB_short hZ hY p M L q χ c hc hj hχ).resolve_left hb, hv.2.2.1,
      (resCompatible_iff_resTest hZ hY p M L q χ c hu.of_mul_right_right).mp hc⟩
  · rintro ⟨hb, hdeg, hd, ht⟩
    obtain ⟨A, hA⟩ := resConverse_pair hQ hu rfl hd
    obtain ⟨c,hc⟩ := resB_onto hZ hY hz hy p q A
    have hQm := (hZ.mul hY).pow 2
    have hlt : B.degree < ((Z*Y)^2).degree := by
      rw [degree_eq_natDegree hb, degree_eq_natDegree hQm.ne_zero, Nat.cast_lt, natDegree_pow]
      omega
    rw [modByMonic_eq_of_dvd_sub hQm hA, (modByMonic_eq_self_iff hQm).mpr hlt] at hc
    refine ⟨c, ⟨?_, ?_⟩, hc⟩
    · intro he
      exact hb (hc.symm.trans (he ▸ resB_zero Z Y M L p q))
    · rw [resCompatible_iff_resTest hZ hY p M L q χ c hu.of_mul_right_right, hc]
      exact ht

noncomputable def resBox (Z Y p q : R3) (j : ℕ) (χ : AddChar (V3 N) ℂ) : Finset R3 :=
  let _ := boxFintype (2*(Z*Y).natDegree - j)
  (univ.image (fun u : V3 (2*(Z*Y).natDegree - j) => u.val)).filter
    (resAdmissible Z Y p q j χ)

theorem resBox_mem (Z Y p q : R3) (j : ℕ) (χ : AddChar (V3 N) ℂ) (B : R3) :
    B ∈ resBox Z Y p q j χ ↔ resAdmissible Z Y p q j χ B := by
  let _ := boxFintype (2*(Z*Y).natDegree - j)
  unfold resBox
  rw [mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hd : B.natDegree < 2*(Z*Y).natDegree - j := Nat.lt_sub_of_add_lt h.2.1
  exact mem_image.mpr ⟨⟨B, mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt h.1).mp hd)⟩,
    mem_univ _, rfl⟩

theorem dualRemainder_short (hZ : Z.Monic) (hY : Y.Monic)
    (hQ : IsCoprime (Z*Y) (derivative (Z*Y))) (hM : IsCoprime (Z*Y) M)
    (hL : IsCoprime Y L) (hu : IsCoprime (Z*Y) (p*q))
    (a b : R3) (χ : AddChar (V3 N) ℂ)
    (hp : p.natDegree ≤ j) (hj : j + 3*q.natDegree ≤ N)
    (hχ : ∀ x : V3 N, (∃ v : R3, v.degree < ↑j ∧ x.val = q^3*v) → χ x = 1) :
    ∃ I U : R3, Y ∣ I*(q^3*(p*derivative Y)^2*Z^2*L^2*M^2) - 1 ∧
      (Z*Y)^2 ∣ M*q^3*U - (M*X^N+a) ∧
      dualRemainder p M L a b (⟨Z,hZ⟩, ⟨Y,hY⟩) χ =
        ∑ B ∈ resBox Z Y p q j χ, resPhase Z Y M L a b p I U B := by
  obtain ⟨J,I,U,hJ,hI,hU,hz,hy⟩ := resUnits hQ hM hL hu (X^N) a
  have he : resSupport hZ hY p M L q χ = resBox Z Y p q j χ := by
    ext B
    rw [resBox_mem, resSupport_iff hZ hY hQ hz hy hu χ hp hj hχ]
  exact ⟨I,U,hI,hU,by rw [← he]; exact dualRemainder_res hZ hY hQ hz hy hu a b J I U χ hJ hI hU⟩

/-- Apply the low frequency hypothesis of axis_estimate_of_mixture. -/
theorem dualRemainder_window {n d e r k : ℕ}
    (H : Window n d e r) (hr : 100 ≤ r) (hk : k = r / 1000)
    (hZ : Z.Monic) (hY : Y.Monic) (hp : p.natDegree = r)
    (hQ : IsCoprime (Z*Y) (derivative (Z*Y))) (hM : IsCoprime (Z*Y) M)
    (hL : IsCoprime Y L) (hu : IsCoprime (Z*Y) (p*q))
    (hq : q.natDegree ≤ 6*k) (a b : R3) (χ : AddChar (V3 (n-d-e)) ℂ)
    (hχ : ∀ x : V3 (n-d-e), (∃ v : R3, v.degree < dualLength r (Window.m n d e r) k ∧
      x.val = q*v) → χ x = 1) :
    ∃ I U : R3, Y ∣ I*(q^3*(p*derivative Y)^2*Z^2*L^2*M^2) - 1 ∧
      (Z*Y)^2 ∣ M*q^3*U - (M*X^(n-d-e)+a) ∧
      dualRemainder p M L a b (⟨Z,hZ⟩, ⟨Y,hY⟩) χ =
        ∑ B ∈ resBox Z Y p q (resLength r (Window.m n d e r) k) χ, resPhase Z Y M L a b p I U B := by
  obtain ⟨hl, hj, hp'⟩ := resLength_window H hr hk hq
  exact dualRemainder_short hZ hY hQ hM hL hu a b χ (hp.trans_le hp') hj
    (resLength_cube χ hl hχ)

end Chowla02

/- ResTrivial -/
namespace Chowla02
open Polynomial

variable {Q q B B' : R3} {N : ℕ} {χ : AddChar (V3 N) ℂ}

/-- With unit multiplier, the trivial character detects exactly the short
representatives of the numerator. -/
theorem resTest_zero_iff (hQ : Q.Monic) (hb : B.degree < (Q^2).degree) :
    resTest Q 1 B (0 : AddChar (V3 N) ℂ) ↔
      B = 0 ∨ B.natDegree + N < 2*Q.natDegree := by
  rw [← hQ.natDegree_pow]
  constructor
  · intro ht
    apply res3_short (hQ.pow 2) hb
    intro v hv
    let x : V3 N := ⟨v, mem_degreeLT.mpr hv⟩
    have he := ht x v (by simp [x])
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_zero_eq_one]
    exact he.symm
  · intro hs x u hu
    rw [one_pow, one_mul] at hu
    have he : res3 (Q^2) (B*u) = res3 (Q^2) (B*x.val) := by
      apply res3_congr (hQ.pow 2)
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right hu B
    have hz : res3 (Q^2) (B*x.val) = 0 := by
      rcases hs with rfl | hs
      · rw [zero_mul, res3_zero]
      by_cases hx : x.val = 0
      · rw [hx, mul_zero, res3_zero]
      have hd : x.val.natDegree < N :=
        (natDegree_lt_iff_degree_lt hx).mpr (mem_degreeLT.mp x.property)
      apply res3_zero_of_degree
      have hu' : (B*x.val).natDegree ≤ B.natDegree + x.val.natDegree := natDegree_mul_le
      omega
    rw [he, hz, AddChar.map_zero_eq_one, AddChar.zero_apply]

/-- Tests at a fixed character form a translate of the trivial test space. -/
theorem resTest_sub_iff (h' : resTest Q q B' χ) :
    resTest Q q B χ ↔ resTest Q q (B-B') (0 : AddChar (V3 N) ℂ) := by
  constructor
  · intro h x u hu
    have he := ZMod.injective_stdAddChar ((h x u hu).symm.trans (h' x u hu))
    rw [sub_mul, res3_sub, he, sub_self, AddChar.map_zero_eq_one, AddChar.zero_apply]
  · intro h x u hu
    have he := h x u hu
    rw [sub_mul, res3_sub, AddChar.zero_apply,
      ← AddChar.map_zero_eq_one (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)] at he
    rw [sub_eq_zero.mp (ZMod.injective_stdAddChar he.symm)]
    exact h' x u hu

/-- Testing on the actual multiples q³v needs no inverse of q modulo Q. -/
theorem resTest_sub_short (hQ : Q.Monic) (h : resTest Q q B χ) (h' : resTest Q q B' χ)
    (hb : (B-B').degree < (Q^2).degree) :
    B-B' = 0 ∨ (B-B').natDegree + (N-3*q.natDegree) < 2*Q.natDegree := by
  rw [← hQ.natDegree_pow]
  apply res3_short (hQ.pow 2) hb
  intro v hv
  by_cases hv₀ : v = 0
  · rw [hv₀, mul_zero, res3_zero]
  have hd : v.natDegree < N-3*q.natDegree := (natDegree_lt_iff_degree_lt hv₀).mpr hv
  have hx : (q^3*v).degree < ↑N := jet_mul_degree (by rw [natDegree_pow]; omega) hv
  let x : V3 N := ⟨q^3*v, mem_degreeLT.mpr hx⟩
  have he := (resTest_sub_iff h').mp h x v (by simp [x])
  apply ZMod.injective_stdAddChar
  rw [AddChar.map_zero_eq_one]
  exact he.symm

end Chowla02

/- ResTestSmall -/
namespace Chowla02
open Polynomial

variable {Q q B B' : R3} {N j : ℕ}

/-- Nondegeneracy with unrestricted representatives on the left. -/
theorem res3_dvd_of_forall {P D : R3} (hP : P.Monic)
    (h : ∀ K : R3, res3 P (D*K) = 0) : P ∣ D := by
  rw [← modByMonic_eq_zero_iff_dvd hP]
  have ht (K : R3) (_ : K.degree < ↑P.natDegree) : res3 P ((D %ₘ P)*K) = 0 := by
    rw [← h K]
    apply res3_congr hP
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_modByMonic_sub D P) K
  exact (res3_short hP (degree_modByMonic_lt D hP) ht).resolve_right (by omega)

/-- Test at the short representative of Q² K modulo q³. Only a proper
numerator is required, including the case B = 0. -/
theorem resTest_small_eval (hQ : Q.Monic) (hq : q.Monic) (hc : IsCoprime Q q)
    (χ : AddChar (V3 N) ℂ) (ht : resTest Q q B χ) (hb : B.degree < (Q^2).degree)
    (K : R3) (x : V3 N) (hx : x.val = (Q^2*K) %ₘ (q^3)) :
    χ x = ZMod.stdAddChar (-res3 (q^3) (B*K)) := by
  obtain ⟨u,hu⟩ := resTest_lift hc x.val
  have hK : q^3 ∣ Q^2*K - x.val := by
    rw [hx, dvd_sub_comm]
    exact dvd_modByMonic_sub _ _
  rw [ht x u hu, res3_reciprocity (hQ.pow 2) (hq.pow 3) B u x.val K hu hK
    hc.pow_left.pow_right]
  have hz : res3 (Q^2*q^3) (B*x.val) = 0 := by
    by_cases h₁ : B = 0
    · rw [h₁, zero_mul, res3_zero]
    by_cases h₂ : x.val = 0
    · rw [h₂, mul_zero, res3_zero]
    have hd : x.val.degree < (q^3).degree := by rw [hx]; exact degree_modByMonic_lt _ (hq.pow 3)
    rw [degree_eq_natDegree h₁, degree_eq_natDegree (hQ.pow 2).ne_zero, Nat.cast_lt] at hb
    rw [degree_eq_natDegree h₂, degree_eq_natDegree (hq.pow 3).ne_zero, Nat.cast_lt] at hd
    apply res3_mul_zero_of_degree
    rw [natDegree_mul (hQ.pow 2).ne_zero (hq.pow 3).ne_zero]
    omega
  rw [hz, zero_sub]

theorem resTest_small_of_degree (hQ : Q.Monic) (hq : q.Monic) (hc : IsCoprime Q q)
    (χ : AddChar (V3 N) ℂ) (ht : resTest Q q B χ) (ht' : resTest Q q B' χ)
    (hb : B.degree < (Q^2).degree) (hb' : B'.degree < (Q^2).degree)
    (hn : 3*q.natDegree ≤ N) : q^3 ∣ B - B' := by
  apply res3_dvd_of_forall (hq.pow 3)
  intro K
  have hd : ((Q^2*K) %ₘ (q^3)).degree < ↑N := by
    apply (degree_modByMonic_lt _ (hq.pow 3)).trans_le
    rw [degree_eq_natDegree (hq.pow 3).ne_zero, natDegree_pow, Nat.cast_le]
    exact hn
  let x : V3 N := ⟨_, mem_degreeLT.mpr hd⟩
  have he := (resTest_small_eval hQ hq hc χ ht hb K x rfl).symm.trans
    (resTest_small_eval hQ hq hc χ ht' hb' K x rfl)
  rw [sub_mul, res3_sub, sub_eq_zero]
  exact neg_inj.mp (ZMod.injective_stdAddChar he)

theorem resTest_small (hQ : Q.Monic) (hq : q.Monic) (hc : IsCoprime Q q)
    (χ : AddChar (V3 N) ℂ) (ht : resTest Q q B χ) (ht' : resTest Q q B' χ)
    (hb : B.natDegree + j < 2*Q.natDegree) (hb' : B'.natDegree + j < 2*Q.natDegree)
    (hn : 3*q.natDegree ≤ N) : q^3 ∣ B - B' := by
  apply resTest_small_of_degree hQ hq hc χ ht ht' _ _ hn
  all_goals
    apply degree_le_natDegree.trans_lt
    rw [degree_eq_natDegree (hQ.pow 2).ne_zero, natDegree_pow, Nat.cast_lt]
    omega

end Chowla02

/- ResAffine -/
namespace Chowla02
open Polynomial

variable {Q q B B' : R3} {N : ℕ} {χ : AddChar (V3 N) ℂ}

/-- The kernel of the full frequency test is a short box scaled by q³. -/
theorem resTest_affine (hQ : Q.Monic) (hq : q.Monic) (hc : IsCoprime Q q)
    (hn : 3*q.natDegree ≤ N) (hb : B.degree < (Q^2).degree)
    (hb' : B'.degree < (Q^2).degree) (ht' : resTest Q q B' χ) :
    resTest Q q B χ ↔ ∃ D : R3, B-B' = q^3*D ∧
      D.degree < ↑(2*Q.natDegree - N) := by
  constructor
  · intro ht
    obtain ⟨D, he⟩ := resTest_small_of_degree hQ hq hc χ ht ht' hb hb' hn
    refine ⟨D, he, ?_⟩
    by_cases hd : D = 0
    · simp [hd]
    have hs := resTest_sub_short hQ ht ht'
      ((degree_sub_le B B').trans_lt (max_lt hb hb'))
    rw [he, natDegree_mul (hq.pow 3).ne_zero hd, natDegree_pow] at hs
    have := hs.resolve_left (mul_ne_zero (hq.pow 3).ne_zero hd)
    exact (natDegree_lt_iff_degree_lt hd).mp (by omega)
  · rintro ⟨D, he, hd⟩
    rw [resTest_sub_iff ht', he]
    have ht : resTest Q 1 D (0 : AddChar (V3 N) ℂ) := by
      by_cases hz : D = 0
      · subst D
        intro x u _
        rw [zero_mul, res3_zero, AddChar.map_zero_eq_one, AddChar.zero_apply]
      have hs := (natDegree_lt_iff_degree_lt hz).mpr hd
      have hlt : D.degree < (Q^2).degree := by
        rw [degree_eq_natDegree hz, degree_eq_natDegree (hQ.pow 2).ne_zero,
          Nat.cast_lt, natDegree_pow]
        omega
      exact (resTest_zero_iff hQ hlt).mpr (Or.inr (by omega))
    intro x u hu
    rw [mul_comm (q^3) D, mul_assoc D]
    exact ht x (q^3*u) (by rw [one_pow, one_mul]; exact hu)

end Chowla02

/- Local source credit: Chowla02, Task02Residues.lean. The proof text is included here. -/
