import Conjectures.Erdos.Oai14Nagell.Cubes.Foundation
import Conjectures.Erdos.Oai14Beal.EisensteinPart01
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination

namespace NagellCubes

open OAI.NumberTheory.Beal QuadraticAlgebra

theorem triple_residue {x y p : ℕ} (hp : 2 ≤ p) (he : x^2+x+1=y^p) :
    ∃ k : ℕ, x^2+x+1 = 3*k+1 := by
  let t := x / 3
  have hh : x = 3*t ∨ x = 3*t+1 ∨ x = 3*t+2 := by dsimp [t];omega
  rcases hh with r|r|r
  · refine ⟨3*t^2+t,?_⟩
    rw [r]
    ring
  · have h : y^p = 9*(t^2+t)+3 := by rw [←he,r]; ring
    have d : 3 ∣ y := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ y^p by omega)
    have d9 : 9 ∣ y^p := (pow_dvd_pow_of_dvd d 2).trans (pow_dvd_pow y hp)
    omega
  · refine ⟨3*t^2+5*t+2,?_⟩
    rw [r]
    ring

theorem quad_norm (x : ℕ) :
    (⟨(x:ℤ),-1⟩ : Eisenstein).norm = ((x^2+x+1 : ℕ):ℤ) := by
  rw [norm_def]
  push_cast
  ring

theorem split_power {x y p : ℕ} (hp : 2 ≤ p) (he : x^2+x+1=y^p) :
    ∃ u z : Eisenstein, IsUnit u ∧ (⟨(x:ℤ),-1⟩ : Eisenstein) = u*z^p ∧
      z.norm = (y:ℤ) := by
  let a : Eisenstein := ⟨(x:ℤ),-1⟩
  let d := Eisenstein.sqrtm3
  have hn : a.norm = ((x^2+x+1 : ℕ):ℤ) := quad_norm x
  have nr : a*star a = ((x^2+x+1 : ℕ):Eisenstein) := by
    rw [←Eisenstein.cast_norm,hn]
    simp
  have cd : d*(a-star a)=3 := by
    have sq : a-star a= -d := by
      ext <;> simp [d,a,Eisenstein.sqrtm3] <;> ring
    rw [sq,mul_neg,←pow_two]
    exact neg_eq_iff_eq_neg.mpr Eisenstein.sqrtm3_sq
  obtain ⟨k,hk⟩ := triple_residue hp he
  have cp : IsCoprime a (star a) := by
    have h : a*star a=3*(k:Eisenstein)+1 := by rw [nr,hk];push_cast;ring
    refine ⟨star a - k*d,k*d,?_⟩
    linear_combination h - (k:Eisenstein)*cd
  have ma : a*star a = (y:Eisenstein)^p := by rw [nr,he,Nat.cast_pow]
  obtain ⟨z,u,hzu⟩ := exists_associated_pow_of_mul_eq_pow' cp ma
  have ea : a = (u:Eisenstein)*z^p := by rw [mul_comm]; exact hzu.symm
  refine ⟨u,z,u.isUnit,ea,?_⟩
  have he' : a.norm = (y:ℤ)^p := by rw [hn,he,Nat.cast_pow]
  rw [ea,map_mul,map_pow,Eisenstein.isUnit_iff.mp u.isUnit,one_mul] at he'
  exact (pow_left_inj₀ (Eisenstein.norm_nonneg z) (by omega : 0 ≤ (y:ℤ))
    (show p ≠ 0 by omega)).mp he'

theorem split_cube (x y : ℕ) (_hx : 1 < x) (_hy : 1 < y) (he : x^2+x+1=y^3) :
    ∃ u z : Eisenstein, IsUnit u ∧ (⟨(x:ℤ),-1⟩ : Eisenstein) = u*z^3 ∧
      z.norm = (y:ℤ) :=
  split_power (by decide : 2 ≤ 3) he

theorem third_coords (z : Eisenstein) :
    (z^3).re = z.re^3+z.im^3-3*z.re*z.im^2 ∧
    (z^3).im = 3*z.re*z.im*(z.re-z.im) := by
  rw [pow_succ,sq]
  simp only [re_mul,im_mul]
  constructor <;> ring

theorem thue_reduction (x y : ℕ) (hx : 1 < x) (hy : 1 < y) (he : x^2+x+1=y^3) :
    ∃ a b : ℤ, a^3-3*a*b^2-b^3=1 ∧ a^2+a*b+b^2=(y:ℤ) := by
  obtain ⟨u,z,hu,h,hz⟩ := split_cube x y hx hy he
  have hi := congrArg (fun v : Eisenstein => v.im) h
  change -1 = (u*z^3).im at hi
  rw [norm_def] at hz
  obtain ⟨hr,hj⟩ := third_coords z
  have bad : ¬ ((z^3).im = 1 ∨ (z^3).im = -1) := by
    have h3 : 3 ∣ (z^3).im := ⟨z.re*z.im*(z.re-z.im),by rw [hj]; ring⟩
    omega
  rcases Eisenstein.unit_cases hu with e|e|e|e|e|e
  · rw [e,one_mul] at hi
    exact (bad (.inr hi.symm)).elim
  · rw [e,neg_one_mul,im_neg] at hi
    exact (bad (.inl (by omega))).elim
  · rw [e,im_mul,re_omega,im_omega,hr,hj] at hi
    exact ⟨-z.im,z.re,by linear_combination hi,by linear_combination hz⟩
  · rw [e,neg_mul,im_neg,im_mul,re_omega,im_omega,hr,hj] at hi
    exact ⟨z.im,-z.re,by linear_combination hi,by linear_combination hz⟩
  · rw [e,Eisenstein.omega_sq,im_mul,re_sub,im_sub,re_neg,im_neg,re_one,im_one,
      re_omega,im_omega,hr,hj] at hi
    exact ⟨z.re,-z.im,by linear_combination hi,by linear_combination hz⟩
  · rw [e,neg_mul,im_neg,Eisenstein.omega_sq,im_mul,re_sub,im_sub,re_neg,im_neg,
      re_one,im_one,re_omega,im_omega,hr,hj] at hi
    exact ⟨-z.re,z.im,by linear_combination hi,by linear_combination hz⟩

theorem solve_cube (thue : ∀ a b : ℤ, a^3-3*a*b^2-b^3=1 →
    a^2+a*b+b^2=1 ∨ a^2+a*b+b^2=7) (x y : ℕ)
    (hx : 1 < x) (hy : 1 < y) (he : x^2+x+1=y^3) : x=18 ∧ y=7 := by
  obtain ⟨a,b,h,h'⟩ := thue_reduction x y hx hy he
  have h7 := thue a b h
  have yy : y=7 := by omega
  rw [yy] at he
  exact ⟨by nlinarith,yy⟩

end NagellCubes
