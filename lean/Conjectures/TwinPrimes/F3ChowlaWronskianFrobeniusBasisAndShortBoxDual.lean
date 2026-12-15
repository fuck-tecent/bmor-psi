import Mathlib
open Polynomial
namespace W3Basis
open EuclideanDomain
variable {R : Type} [EuclideanDomain R]

lemma factors (a b : R) :
    ∃ A B u v g : R, a = g*A ∧ b = g*B ∧ A*u+B*v=1 ∧
      ∀ d, d ∣ a → d ∣ b → d ∣ g := by
  classical
  by_cases h : EuclideanDomain.gcd a b = 0
  · have ha := gcd_dvd_left a b
    have hb := gcd_dvd_right a b
    rw [h,zero_dvd_iff] at ha hb
    exact ⟨1,0,1,0,0,by simp [ha],by simp [hb],by simp,fun _ _ _ => dvd_zero _⟩
  obtain ⟨A,hA⟩ := gcd_dvd_left a b
  obtain ⟨B,hB⟩ := gcd_dvd_right a b
  refine ⟨A,B,gcdA a b,gcdB a b,EuclideanDomain.gcd a b,hA,hB,?_,fun _ ha hb => dvd_gcd ha hb⟩
  apply mul_left_cancel₀ h
  rw [mul_one,mul_add,← mul_assoc,← mul_assoc,← hA,← hB]
  exact (gcd_eq_gcd_ab a b).symm

lemma bez (a b : R) (h : ∀ d, d ∣ a → d ∣ b → IsUnit d) :
    ∃ p q : R, a*p+b*q=1 := by
  classical
  obtain ⟨t,ht⟩ := (h _ (gcd_dvd_left a b) (gcd_dvd_right a b)).dvd (a := 1)
  rw [gcd_eq_gcd_ab,add_mul,mul_assoc,mul_assoc] at ht
  exact ⟨_,_,ht.symm⟩
end W3Basis
namespace W3Basis
abbrev P := Polynomial (ZMod 3)
lemma three : (3 : P) = 0 := by simpa using CharP.cast_eq_zero P 3
lemma dc (a : P) : derivative (a^3) = 0 := by
  rw [derivative_pow,CharP.cast_eq_zero (ZMod 3) 3];simp
lemma dp (a b c : P) : derivative (a^3+X*b^3+X^2*c^3) = b^3 + 2*X*c^3 := by
  simp only [map_add,dc,derivative_mul,derivative_X]
  rw [derivative_pow, map_natCast];norm_num
lemma dd (b c : P) : derivative (b^3 + 2*X*c^3) = 2*c^3 := by
  simp [derivative_mul,dc]
lemma hh (a : P) : derivative (derivative a) = 2 * hasseDeriv 2 a := by
  have h := congrFun (factorial_smul_hasseDeriv (R := ZMod 3) 2) a
  simpa [Nat.factorial,Function.iterate_succ_apply, two_smul,two_mul] using h.symm
end W3Basis
open W3Basis

theorem Conjectures.TwinPrimes.F3ChowlaWronskianFrobeniusBasisAndShortBoxDual : ((∀ (a₀ a₁ a₂ b₀ b₁ b₂ : Polynomial (ZMod 3)),
  let pack : Polynomial (ZMod 3) → Polynomial (ZMod 3) → Polynomial (ZMod 3) → Polynomial (ZMod 3) :=
    fun u₀ u₁ u₂ => u₀ ^ 3 + Polynomial.X * u₁ ^ 3 + Polynomial.X ^ 2 * u₂ ^ 3
  let wron : Polynomial (ZMod 3) → Polynomial (ZMod 3) → Polynomial (ZMod 3) :=
    fun A B => A * Polynomial.hasseDeriv 1 B - Polynomial.hasseDeriv 1 A * B
  (Polynomial.hasseDeriv 2 (pack a₀ a₁ a₂ * pack b₀ b₁ b₂) = 0 ↔
    a₂ * b₀ + a₁ * b₁ + a₀ * b₂ = 0) ∧
  wron (pack a₀ a₁ a₂) (pack b₀ b₁ b₂) =
    pack (a₀ * b₁ - a₁ * b₀) (a₂ * b₀ - a₀ * b₂) (a₁ * b₂ - a₂ * b₁)) ∧
(∀ (R : Type) [CommRing R] (D : R →+ R),
  (3 : R) = 0 →
  (∀ x y : R, D (x * y) = x * D y + D x * y) →
  let wron : R → R → R := fun A B => A * D B - D A * B
  (∀ w : R, D (w ^ 3) = 0) ∧
  (∀ π L₁ L₂ F₁ F₂ h w : R,
    L₁ * F₂ - L₂ * F₁ = h →
    wron (π * L₁) (F₁ + (π * L₁) * w ^ 3) = wron (π * L₁) F₁ ∧
    L₁ ^ 2 * wron (π * L₂) F₂ - L₂ ^ 2 * wron (π * L₁) F₁ = wron (π * L₁ * L₂) h)) ∧
((∀ (b u w : ℕ),
    (2 * b - (3 * u + 3)) + (2 * b - (3 * w + 3)) ≤
      3 * (b - (u + 1)) + 3 * (b - (w + 1))) ∧
 (∀ (R : Type) [EuclideanDomain R] (z₀ z₁ z₂ : R),
    (∀ d : R, d ∣ z₀ → d ∣ z₁ → d ∣ z₂ → IsUnit d) →
    ∃ M : Matrix (Fin 3) (Fin 3) R,
      Matrix.det M = 1 ∧
      M 0 1 * M 1 2 - M 1 1 * M 0 2 = z₀ ∧
      M 2 1 * M 0 2 - M 0 1 * M 2 2 = z₁ ∧
      M 1 1 * M 2 2 - M 2 1 * M 1 2 = z₂ ∧
      z₂ * M 0 1 + z₁ * M 1 1 + z₀ * M 2 1 = 0 ∧
      z₂ * M 0 2 + z₁ * M 1 2 + z₀ * M 2 2 = 0))) := by
  refine ⟨?_,?_,by intros; omega,?_⟩
  · intro a b c d e f
    dsimp only
    rw [hasseDeriv_one,dp,dp]
    constructor
    · have ht : (2:P) ≠ 0 := by
        intro h
        have h1 : (1:P) = 0 := by linear_combination three - h
        exact one_ne_zero h1
      have eq : derivative (derivative ((a^3+X*b^3+X^2*c^3)*(d^3+X*e^3+X^2*f^3))) = 2*(c*d+b*e+a*f)^3 := by
        rw [derivative_mul,map_add,derivative_mul,derivative_mul,dp,dp,dd,dd]
        simp only [add_pow_char _ _ 3,mul_pow]
        linear_combination (2*X*(c^3*e^3+b^3*f^3)+4*X^2*c^3*f^3)*three
      rw [← mul_eq_zero_iff_left ht,← hh,eq,mul_eq_zero_iff_left ht,pow_eq_zero_iff (by decide)]
    · simp only [sub_pow_char (p := 3),mul_pow]
      linear_combination X*(a^3*f^3-c^3*d^3)*three
  · intro R _ D h3 hD
    dsimp only
    have dc' (w : R) : D (w ^ 3) = 0 := by
      rw [pow_succ, pow_two,hD,hD]
      linear_combination w^2*D w*h3
    refine ⟨dc', ?_⟩
    intro p a b c d h w eq
    subst h
    simp only [map_add,map_sub,hD,dc']
    constructor <;> ring
  · intro R _ c b a prim
    obtain ⟨A,B,u,v,g,ha,hb,hu,_⟩ := factors a b
    obtain ⟨p,q,hp⟩ := bez g c (fun d hd hc => prim d hc
      (hd.trans ⟨B,hb⟩) (hd.trans ⟨A,ha⟩))
    subst a b
    refine ⟨!![u*p,-B,-u*c;v*p,A,-v*c;q,0,g],?_⟩
    simp [Matrix.det_fin_three]
    refine ⟨?_,?_,by ring,by ring,by ring,?_⟩
    · linear_combination (g*p+c*q)*hu+hp
    · linear_combination c*hu
    · linear_combination -g*c*hu
