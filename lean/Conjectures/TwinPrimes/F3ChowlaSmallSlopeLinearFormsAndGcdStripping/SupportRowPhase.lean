import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportRows

/- CrtQuot -/
namespace Chowla02
open Polynomial

variable {K : Type*} [Field K] {B D Z I J U T : K}

theorem crtQuot (hI : I * (B * (U * (D * T))^2 * Z^2) = 1) (hJ : T*J = 1)
    (V H : K) :
    Z ≠ 0 ∧ U ≠ 0 ∧ B*D^2 ≠ 0 ∧
      (-H/(B*D^2)/T^3)*V/Z^2 = -(J*(I*U^2*V*H)) := by
  have hz : Z ≠ 0 := by rintro rfl; simp at hI
  have hu : U ≠ 0 := by rintro rfl; simp at hI
  have ht : T ≠ 0 := by rintro rfl; simp at hJ
  have hb : B*D^2 ≠ 0 := by
    intro he
    rw [show B*(U*(D*T))^2*Z^2 = B*D^2 * (U*T*Z)^2 by ring,
      he, zero_mul, mul_zero] at hI
    exact zero_ne_one hI
  refine ⟨hz,hu,hb,?_⟩
  rw [div_div, div_mul_eq_mul_div, div_div,
    div_eq_iff (mul_ne_zero (mul_ne_zero hb (pow_ne_zero 3 ht)) (pow_ne_zero 2 hz))]
  calc
    -H*V = (-H*V) * (T*J) * (I * (B * (U * (D*T))^2 * Z^2)) := by
      rw [hI, hJ, mul_one, mul_one]
    _ = _ := by ring

theorem crtFactor_derivative {P : R3} (φ : R3 →+* K) (hp : φ P = 0) (U T : R3) :
    φ (derivative (U*(P*T))) = φ U * (φ (derivative P) * φ T) := by
  simp only [derivative_mul, map_add, map_mul, hp, zero_mul, mul_zero, zero_add, add_zero]

end Chowla02

/- CrtTrim -/
namespace Chowla02
open Polynomial

variable {Y U D p E F : R3} {t : R3 × R3}

/-- A common factor of the two raw coefficients enters the value cubed. -/
theorem basisValue_scale (E F U : R3) (t : R3 × R3) :
    basisValue E F (U*t.1,U*t.2) = U^3 * basisValue E F t := by
  simp only [basisValue, mul_pow, mul_add, mul_assoc]

theorem crtTrim_dvd (hY : Y = U*D) (hc : IsCoprime D U) (E F : R3) (t : R3 × R3) :
    Y ∣ basisValue E F (U*t.1,U*t.2) ↔ D ∣ basisValue E F t := by
  rw [hY, basisValue_scale]
  have hc' : IsCoprime D (U^3) := hc.pow_right
  constructor
  · intro hd
    exact hc'.dvd_of_dvd_mul_left ((dvd_mul_left D U).trans hd)
  · rintro ⟨B,hB⟩
    refine ⟨U^2*B, ?_⟩
    rw [hB]
    ring

theorem crtTrim_axis_dvd (hY : Y = U*D) (hc : IsCoprime (p*D) U) (E F : R3)
    (t : R3 × R3) :
    p*Y ∣ basisValue E F (U*t.1,U*t.2) ↔ p*D ∣ basisValue E F t :=
  crtTrim_dvd (show p*Y = U*(p*D) by rw [hY]; ring) hc E F t

/-- After division by the modulus, two copies of the common factor remain.
Only U must be monic, since multiplication by U preserves monicity. -/
theorem crtTrim_quot_right (hY : Y = U*D) (hU : U.Monic)
    (hd : p*D ∣ basisValue E F t) :
    basisValue E F (U*t.1,U*t.2) /ₘ (p*Y) = U^2 * (basisValue E F t /ₘ (p*D)) := by
  have he : p*Y = U*(p*D) := by rw [hY]; ring
  rw [he, basisValue_scale]
  by_cases hm : (p*D).Monic
  · obtain ⟨B,hB⟩ := hd
    rw [hB, show U^3*(p*D*B) = U*(p*D)*(U^2*B) by ring,
      mul_divByMonic_cancel_left _ (hU.mul hm), mul_divByMonic_cancel_left _ hm]
  · have hn : ¬ (U*(p*D)).Monic := by
      intro h
      apply hm
      rw [Monic.def, leadingCoeff_mul, show U.leadingCoeff = 1 from hU, one_mul] at h
      exact h
    rw [divByMonic_eq_of_not_monic _ hn, divByMonic_eq_of_not_monic _ hm, mul_zero]

theorem crtTrim_quot (hY : Y = U*D) (hU : U.Monic) (hc : IsCoprime (p*D) U)
    (hd : p*Y ∣ basisValue E F (U*t.1,U*t.2)) :
    basisValue E F (U*t.1,U*t.2) /ₘ (p*Y) = U^2 * (basisValue E F t /ₘ (p*D)) :=
  crtTrim_quot_right hY hU ((crtTrim_axis_dvd hY hc E F t).mp hd)

end Chowla02

/- CrtPhase -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

noncomputable def crtPhaseBase (B H : R3) : CrtBase := fun P =>
  if hi : Irreducible P then
    let _ : Fact (Irreducible P) := ⟨hi⟩
    (-(AdjoinRoot.mk P H)) / (AdjoinRoot.mk P B * (AdjoinRoot.mk P (derivative P))^2)
  else 0

variable {S : Finset R3} {P B H I U J E K : R3} {t : R3 × R3}

theorem crtPhase_local (hP : P.Monic ∧ Irreducible P) (hp : P ∈ S)
    (hI : U*(∏ Q ∈ S, Q) ∣ I*(B*(derivative (U*(∏ Q ∈ S, Q)))^2*(W E K)^2)-1)
    (hJ : P ∣ crtCof S P*J-1)
    (hv : P ∣ basisValue E K t) (H : R3) :
    crtPart (crtPhaseBase B H) S t P E K =
      ZMod.stdAddChar (-res3 P (J*(I*U^2*derivative (basisValue E K t)*H))) ∧
      (¬P ∣ H → crtPhaseBase B H P ≠ 0) := by
  let _ : Fact (Irreducible P) := ⟨hP.2⟩
  let φ := AdjoinRoot.mk P
  have h0 : P ∣ U*(∏ Q ∈ S, Q) := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun Q => Q) hp) _
  have hi := (AdjoinRoot.mk_eq_zero (f := P)).mpr (h0.trans hI)
  have hj := (AdjoinRoot.mk_eq_zero (f := P)).mpr hJ
  have h := (AdjoinRoot.mk_eq_zero (f := P)).mpr hv
  simp only [map_sub, map_one, sub_eq_zero, map_mul, map_pow] at hi hj
  rw [← crtCof_mul hp, crtFactor_derivative φ (AdjoinRoot.mk_self (f := P))] at hi
  obtain ⟨hz,_,hb,he⟩ := crtQuot hi hj (φ (derivative (basisValue E K t))) (φ H)
  constructor
  · have hw : φ (W E K) = φ E * φ (derivative K) - φ (derivative E) * φ K := by
      rw [W, hasseDeriv_one, map_sub, map_mul, map_mul]
    simp only [basisValue, map_add, map_mul, map_pow] at h
    rw [crtPart, dite_eq_left hP]
    simp only [crtEval, crtLine, crtPhaseBase, dite_eq_left hP.2, crtRow]
    rw [← hw, ite_eq_left ⟨hz,h⟩]
    rw [basisValue_deriv, map_add, map_mul, map_mul, map_pow, map_pow] at he
    rw [he, AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, ← jetResidueChar_mk hP.1]
    simp only [map_mul, map_pow, basisValue_deriv, map_add, φ]
  · intro hH
    simp only [crtPhaseBase, dite_eq_left hP.2]
    exact div_ne_zero (neg_ne_zero.mpr (fun h1 => hH (AdjoinRoot.mk_eq_zero.mp h1))) hb

theorem crtPhase_off (hP : P.Monic ∧ Irreducible P)
    (hv : ¬P ∣ basisValue E K t) (Z : CrtBase) (S : Finset R3) :
    crtPart Z S t P E K = 0 := by
  let _ : Fact (Irreducible P) := ⟨hP.2⟩
  have hn : AdjoinRoot.mk P (basisValue E K t) ≠ 0 :=
    fun h => hv (AdjoinRoot.mk_eq_zero.mp h)
  simp only [basisValue, map_mul, map_add, map_pow] at hn
  rw [crtPart, dite_eq_left hP]
  simp only [crtEval, crtLine, crtRow, hn, and_false, ite_false]

end Chowla02

/- CrtPhaseProd -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {S : Finset R3} {B H I U E K : R3} {t : R3 × R3}

theorem crtPhase_zero (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hv : ¬(∏ P ∈ S, P) ∣ basisValue E K t) (Z : CrtBase) :
    crtValue Z S t E K = 0 := by
  have hx := mt (varShared_prod_dvd hS) hv
  push Not at hx
  obtain ⟨P,hp,h⟩ := hx
  exact prod_eq_zero hp (crtPhase_off (hS P hp) h Z S)

theorem crtPhase_prod (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hI : U*(∏ Q ∈ S, Q) ∣ I*(B*(derivative (U*(∏ Q ∈ S, Q)))^2*(W E K)^2)-1)
    (hv : (∏ P ∈ S, P) ∣ basisValue E K t) (H : R3) :
    crtValue (crtPhaseBase B H) S t E K =
      ZMod.stdAddChar (-res3 (∏ P ∈ S, P) (I*U^2*derivative (basisValue E K t)*H)) ∧
      ∀ P ∈ S, ¬P ∣ H → crtPhaseBase B H P ≠ 0 := by
  obtain ⟨J,hJ,hr⟩ := crtResidue hS 1
  simp only [pow_one] at hJ hr
  have hf (P : R3) (hp : P ∈ S) := crtPhase_local (hS P hp) hp hI (hJ P hp)
    ((dvd_prod_of_mem (fun Q => Q) hp).trans hv) H
  refine ⟨?_,fun P hp => (hf P hp).2⟩
  rw [crtValue, hr, ← sum_neg_distrib, crtAdd_product]
  exact prod_congr rfl fun P hp => (hf P hp).1

end Chowla02

/- CrtSplit -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {S : Finset R3} {p q Y E K U M L I : R3} {t : R3 × R3}

noncomputable def crtFront (Z Y p A V : R3) : ℂ :=
  ZMod.stdAddChar (-res3 ((Z*Y)^2) ((V /ₘ (p*Y))*A))

theorem crtFront_norm (Z Y p A V : R3) : ‖crtFront Z Y p A V‖ = 1 :=
  AddChar.norm_apply _ _

theorem crtPhase_split (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hU : U.Monic) (hY : Y = U*(∏ P ∈ S,P)) (hc : IsCoprime (∏ P ∈ S,P) U)
    (hI : Y ∣ I*(q^3*(p*derivative Y)^2*(W E K)^2*L^2*M^2)-1)
    (hv : Y ∣ basisValue E K (U*t.1,U*t.2)) (a b A : R3) :
    basisPhase (W E K) Y M L a b p I A E K (U*t.1,U*t.2) =
      crtFront (W E K) Y p A (basisValue E K (U*t.1,U*t.2)) *
        crtValue (crtPhaseBase (q^3*p^2*L^2*M^2) (W (M*L*p) (M*b-L*a))) S t E K := by
  let H := W (M*L*p) (M*b-L*a)
  have hy := (crtTrim_dvd hY hc E K t).mp hv
  have hi : Y ∣ I*(q^3*p^2*L^2*M^2*(derivative Y)^2*(W E K)^2)-1 := by
    convert hI using 1
    ring
  rw [hY] at hi
  have he := (crtPhase_prod hS hi hy H).1
  have hd : (∏ P ∈ S,P).Monic := monic_prod_of_monic S _ (fun P hp => (hS P hp).1)
  have hr :
      res3 Y (I*((U*t.1)^3*derivative E+(U*t.2)^3*derivative K)*H) =
      res3 (∏ P ∈ S,P) (I*U^2*derivative (basisValue E K t)*H) := by
    rw [hY, mul_comm U (∏ P ∈ S,P), ← res3_scale hd hU (I*U^2*derivative (basisValue E K t)*H),
      basisValue_deriv]
    congr 1
    ring
  simp only [basisPhase, crtFront]
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, hr, he]

end Chowla02

/- Local source credit: Chowla02, Task02RowPhase.lean. The proof text is included here. -/
