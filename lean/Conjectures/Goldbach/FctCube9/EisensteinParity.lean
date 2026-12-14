import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
namespace FctCube9
private theorem parity_cases : ∀ A B : ZMod 2, (A ≠ 0 ∨ B ≠ 0) →
    A^3 - 3*A*B^2 + B^3 = 1 ∧ 3*A*B*(A-B) = 0 := by decide
theorem eisenstein_cube_mod_two (A B : ℤ) (h : A % 2 ≠ 0 ∨ B % 2 ≠ 0) :
    (A^3 - 3*A*B^2 + B^3) % 2 = 1 ∧ (3*A*B*(A-B)) % 2 = 0 := by
  have zz (x : ℤ) : ((x : ZMod 2) = 0) ↔ x % 2 = 0 := by
    rw [← ZMod.val_eq_zero]
    have hv : ((x : ZMod 2).val : ℤ) = x % 2 := by rw [ZMod.val_intCast]; omega
    omega
  obtain ⟨h₁, h₂⟩ := parity_cases (A : ZMod 2) (B : ZMod 2)
    (h.imp (fun a ha => a ((zz A).mp ha)) (fun b hb => b ((zz B).mp hb)))
  have h₁' : ((A^3 - 3*A*B^2 + B^3 - 1 : ℤ) : ZMod 2) = 0 := by push_cast; rw [h₁]; ring
  have h₂' : ((3*A*B*(A-B) : ℤ) : ZMod 2) = 0 := by push_cast; exact h₂
  have e₁ := (zz _).mp h₁'
  have e₂ := (zz _).mp h₂'
  omega
theorem rotate_cube_to_integral_sqrt {R : Type*} [CommRing R] (w : R)
    (hw : w^2 + w + 1 = 0) (A B : ℤ) :
    ∃ r s : ℤ, ((A : R) + (B : R)*w)^3 = ((r : R) + (s : R)*(1+2*w))^3 := by
  have h2 : w^2 = -1-w := by linear_combination hw
  have h3 : w^3 = 1 := by linear_combination (w-1)*hw
  have mid (C D : ℤ) (hd : D % 2 = 0) :
      ∃ r s : ℤ, (C : R) + (D : R)*w = (r : R) + (s : R)*(1+2*w) := by
    refine ⟨C-D/2,D/2,?_⟩
    have E : D = 2*(D/2) := by omega
    have E' : (D : R) = 2*((D/2 : ℤ) : R) := by simpa using congrArg (fun z : ℤ => (z : R)) E
    push_cast
    rw [E']
    ring
  by_cases hb : B % 2 = 0
  · obtain ⟨r,s,e⟩ := mid A B hb
    exact ⟨r,s,congrArg (·^3) e⟩
  · by_cases ha : A % 2 = 0
    · obtain ⟨r,s,e⟩ := mid (B-A) (-A) (by omega)
      refine ⟨r,s,?_⟩
      have rot : ((A : R) + (B : R)*w)*w^2 = ((B-A : ℤ) : R) + ((-A : ℤ) : R)*w := by
        push_cast; linear_combination (A : R)*hw + (B : R)*(h3)
      calc
        _ = (((A : R) + (B : R)*w)*w^2)^3 := by rw [mul_pow, ← pow_mul, show 2*3=3*2 by decide, pow_mul, h3, one_pow, mul_one]
        _ = _ := by rw [rot,e]
    · obtain ⟨r,s,e⟩ := mid (-B) (A-B) (by omega)
      refine ⟨r,s,?_⟩
      have rot : ((A : R) + (B : R)*w)*w = ((-B : ℤ) : R) + ((A-B : ℤ) : R)*w := by
        push_cast; linear_combination (B : R)*hw
      calc
        _ = (((A : R) + (B : R)*w)*w)^3 := by rw [mul_pow,h3,mul_one]
        _ = _ := by rw [rot,e]
theorem no_common_prime_norm {R : Type*} [CommRing R] (a b c d : R)
    (hd : d^2 = -3) (hn : (a+b*d)*(a-b*d)=c^3)
    (hab : IsCoprime a b) (hc : IsCoprime c (12 : R))
    (p : R) (hp : Prime p) (h₁ : p ∣ a+b*d) (h₂ : p ∣ a-b*d) : False := by
  have ha : p ∣ 2*a := by convert dvd_add h₁ h₂ using 1 <;> ring
  have hb : p ∣ 2*(b*d) := by convert dvd_sub h₁ h₂ using 1 <;> ring
  obtain ⟨u,v,eq⟩ := hab
  have h_d : p ∣ 2*d := by
    have H := dvd_add (dvd_mul_of_dvd_right ha (u*d)) (dvd_mul_of_dvd_right hb v)
    convert H using 1
    linear_combination -(2*d)*eq
  have h12 : p ∣ (12 : R) := by
    have H := dvd_mul_of_dvd_right h_d (-2*d)
    convert H using 1
    linear_combination 4*hd
  have h_c : p ∣ c := by
    apply hp.dvd_of_dvd_pow (n:=3)
    rw [← hn]
    exact dvd_mul_of_dvd_left h₁ _
  obtain ⟨x,y,e⟩ := hc
  exact hp.not_unit (isUnit_of_dvd_one (e ▸ dvd_add (dvd_mul_of_dvd_right h_c x)
    (dvd_mul_of_dvd_right h12 y)))



end FctCube9

