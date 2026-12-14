import Conjectures.Goldbach.AgfQuatOneThreeMaximalAllspaceUniversalConjecture.Core

open MaxCore
namespace MaxGeom

private lemma even_shift {x y : ℤ} (h : Even (x-y)) (l m : ℤ) :
    Even (x + 12*l - (y+12*m)) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t + 6*(l-m), by linear_combination ht⟩

private lemma expand (a b c d x y u v C D B F G r s t : ℤ)
    (hC : x^2+y^2+3*u^2+3*v^2 = 4*C)
    (hD : D = 9 * (a^2+b^2+3*c^2+3*d^2))
    (hB : B = 6*(-x*b+y*a+3*u*d-3*v*c))
    (hF : F = 6*(-3*x*c-3*y*d+3*u*a+3*v*b))
    (hG : G = 6*(-3*x*d+3*y*c-3*u*b+3*v*a)) :
    (x+12*(-b*r-3*c*s-3*d*t))^2 + (y+12*(a*r-3*d*s+3*c*t))^2 +
      3*(u+12*(d*r+a*s-b*t))^2 + 3*(v+12*(-c*r+b*s+a*t))^2 =
      4*(C + (4*D*r^2+B*r) + (4*(3*D)*s^2+F*s) + (4*(3*D)*t^2+G*t)) := by
  rw [hD,hB,hF,hG]
  linear_combination hC

theorem conclude
    (ini : ∀ (a b c d : ℤ) (D : ℕ), 0 < D → Even (a-c) → Even (b-d) →
      ∃ x y u v C : ℤ, Even (x-u) ∧ Even (y-v) ∧ x^2+y^2+3*u^2+3*v^2=4*C ∧
      (a-x)^2+(b-y)^2+3*(c-u)^2+3*(d-v)^2=4*C ∧ 0<C ∧
      ∀ p : ℕ, p.Prime → p ∣ 4*D → ¬ (p:ℤ) ∣ C)
    (primeval : ∀ P : QuadParams, ∃ r s t : ℤ, (P.FInt r s t).natAbs.Prime) : (
by
  classical
  exact
    let isMaxPrime13 : ℤ → ℤ → ℤ → ℤ → Prop := fun y₀ y₁ y₂ y₃ =>
      Even (y₀ - y₂) ∧ Even (y₁ - y₃) ∧
      (4 : ℤ) ∣ (y₀ ^ 2 + y₁ ^ 2 + 3 * y₂ ^ 2 + 3 * y₃ ^ 2) ∧
      ((y₀ ^ 2 + y₁ ^ 2 + 3 * y₂ ^ 2 + 3 * y₃ ^ 2) / 4).natAbs.Prime
    ∀ z₀ z₁ z₂ z₃ : ℤ,
      Even (z₀ - z₂) → Even (z₁ - z₃) →
      ∃ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : ℤ,
        isMaxPrime13 p₀ p₁ p₂ p₃ ∧ isMaxPrime13 q₀ q₁ q₂ q₃ ∧
        p₀ + q₀ = z₀ ∧ p₁ + q₁ = z₁ ∧ p₂ + q₂ = z₂ ∧ p₃ + q₃ = z₃
) := by
  dsimp only
  intro a b c d hac hbd
  by_cases hz : a^2+b^2+3*c^2+3*d^2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]
    have hb : b = 0 := by nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d]
    have hc : c = 0 := by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c]
    subst a b c d
    refine ⟨1,1,1,1,-1,-1,-1,-1,?_⟩
    norm_num
  let D := 9 * (a^2+b^2+3*c^2+3*d^2).natAbs
  have hD : 0 < D := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hz)
  have hcast : (D : ℤ) = 9 * (a^2+b^2+3*c^2+3*d^2) := by
    simp only [D, Nat.cast_mul, Nat.cast_ofNat, Int.natCast_natAbs, abs_of_nonneg
      (show 0 ≤ a^2+b^2+3*c^2+3*d^2 by positivity)]
  obtain ⟨x,y,u,v,C,hxu,hyv,h1,h2,hC,hcop⟩ := ini a b c d D hD hac hbd
  let P : QuadParams := {
    D := D, hD := hD, h3 := dvd_mul_of_dvd_left (by decide : 3 ∣ (9:ℕ)) _
    b₁ := 6*(-x*b+y*a+3*u*d-3*v*c)
    b₂ := 6*(-3*x*c-3*y*d+3*u*a+3*v*b)
    b₃ := 6*(-3*x*d+3*y*c-3*u*b+3*v*a)
    c := C, hc := hC, hcop := hcop
    hb_even := by
      refine ⟨?_,?_,?_⟩ <;> exact dvd_mul_of_dvd_left (by decide : (2:ℤ) ∣ 6) _ }
  obtain ⟨r,s,t,hpr⟩ := primeval P
  let l := -b*r-3*c*s-3*d*t
  let m := a*r-3*d*s+3*c*t
  let n := d*r+a*s-b*t
  let o := -c*r+b*s+a*t
  have hp : (x+12*l)^2+(y+12*m)^2+3*(u+12*n)^2+3*(v+12*o)^2=4*P.FInt r s t := by
    unfold QuadParams.FInt QuadParams.fInt QuadParams.A
    push_cast
    exact expand a b c d x y u v C D P.b₁ P.b₂ P.b₃ r s t h1 hcast rfl rfl rfl
  have hq : (a-x+12*(-l))^2+(b-y+12*(-m))^2+3*(c-u+12*(-n))^2+
      3*(d-v+12*(-o))^2=4*P.FInt r s t := by
    have h := expand a b c d (x-a) (y-b) (u-c) (v-d) C D P.b₁ P.b₂ P.b₃ r s t
      (by linear_combination h2) hcast (by change 6 * (-x*b+y*a+3*u*d-3*v*c) = _; ring)
      (by change 6 * (-3*x*c-3*y*d+3*u*a+3*v*b) = _; ring)
      (by change 6 * (-3*x*d+3*y*c-3*u*b+3*v*a) = _; ring)
    unfold QuadParams.FInt QuadParams.fInt QuadParams.A
    push_cast
    change _ = 4*(C + (4*(D:ℤ)*r^2+P.b₁*r) + (4*(3*(D:ℤ))*s^2+P.b₂*s) +
      (4*(3*(D:ℤ))*t^2+P.b₃*t))
    unfold l m n o
    linear_combination h
  have hxu' : Even (a-x-(c-u)) := by
    rw [show a-x-(c-u) = a-c-(x-u) by ring]
    exact hac.sub hxu
  have hyv' : Even (b-y-(d-v)) := by
    rw [show b-y-(d-v) = b-d-(y-v) by ring]
    exact hbd.sub hyv
  refine ⟨x+12*l,y+12*m,u+12*n,v+12*o,a-x+12*(-l),b-y+12*(-m),c-u+12*(-n),d-v+12*(-o),
    ⟨even_shift hxu _ _,even_shift hyv _ _,⟨_,hp⟩,?_⟩,
    ⟨even_shift hxu' _ _,even_shift hyv' _ _,⟨_,hq⟩,?_⟩,?_,?_,?_,?_⟩
  · rwa [hp,Int.mul_ediv_cancel_left _ (by decide : (4:ℤ) ≠ 0)]
  · rwa [hq,Int.mul_ediv_cancel_left _ (by decide : (4:ℤ) ≠ 0)]
  all_goals ring

end MaxGeom
