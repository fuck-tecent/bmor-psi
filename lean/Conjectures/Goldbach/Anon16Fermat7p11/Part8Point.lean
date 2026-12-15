import Conjectures.Goldbach.Anon16Fermat7p11.Part8Pole

noncomputable section
namespace F711.Infinity
open Polynomial LocalC Descent
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem order_infinite {x y v : K} (on : OnD x y) (hv : (piC*x)^5 = v*y)
    (hv0 : v ≠ 0) (s : R) (hs : inc s*(piC*x) = 1) (hs0 : red s = 0)
    (q : R[X]) (hq : (7*q).map inc = C v^2*substX d0) : ¬ Torsion (abel d0 x y) := by
  intro ht
  obtain ⟨n,z,hn,hz,hdz,hzn,hdm⟩ := principal_data on hv ht
  let p : R[X] := 7*q
  have hp : p.map red = 0 := by
    rw [show p = 7*q from rfl,Polynomial.map_mul,Polynomial.map_ofNat,
      ← map_ofNat (C : ZMod 7 →+* (ZMod 7)[X]) 7,show (7:ZMod 7) = 0 by decide,map_zero,zero_mul]
  let d := (1-C s*X)^n
  have hd : d.map red = 1 := by simp [d,hs0]
  have hs1 : inc s ≠ 0 := left_ne_zero_of_mul (hs ▸ one_ne_zero : inc s*(piC*x) ≠ 0)
  have hdn : (d.map inc).natDegree = n := by
    simp only [d,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,map_C,map_X]
    rw [natDegree_pow,natDegree_sub_eq_right_of_natDegree_lt (by
      rw [natDegree_one,natDegree_C_mul hs1,natDegree_X];decide),natDegree_C_mul hs1,natDegree_X,mul_one]
  have div (f : K[X]) (hf : (X-C x)^n ∣ f) : d.map inc ∣ substX f := by
    have hdv : substX ((X-C x)^n) ∣ substX f := substX.map_dvd hf
    apply dvd_trans _ hdv
    simp only [d,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,
      map_C,map_X,map_pow,map_sub,subst_X,subst_C]
    apply pow_dvd_pow_of_dvd
    refine ⟨-C x,?_⟩
    have e : inc s*x = piC⁻¹ := by
      apply mul_left_cancel₀ pi_ne
      rw [mul_inv_cancel₀ pi_ne,mul_left_comm,hs]
    rw [← e,map_mul]
    ring
  have hvn : (n:K)*v ≠ 0 := mul_ne_zero (by exact_mod_cast hn.ne') hv0
  have nz : C ((n:K)*v)*substX z.re ≠ 0 ∨ substX z.im ≠ 0 := by
    by_cases h : z.re = 0
    · exact Or.inr (subst_ne (fun e => hz (QuadraticAlgebra.ext h e)))
    exact Or.inl (mul_ne_zero (C_ne_zero.mpr hvn) (subst_ne h))
  obtain ⟨c,a,b,hc,ha,hb,hab⟩ := J4.scale _ _ nz
  obtain ⟨w,hw,hw'⟩ := scaled_im (p := p) (q := q) rfl n hn
  let u := (Hx p ^ n).re
  have e₁ : (a^2-(C (n:R)^2*p)*b^2).map inc =
      C ((c*((n:K)*v))^2)*substX z.norm := by
    simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_natCast,map_natCast,
      ha,hb,show p.map inc = _ from hq,norm_formula,map_pow,map_sub,map_mul]
    ring
  have e₂ : (a*w+b*u).map inc = C c*substX (z*test v^n).im := by
    obtain ⟨h₁,h₂⟩ := power (p := p) hq n
    rw [hw,Polynomial.map_mul,map_C,map_natCast] at h₂
    simp only [Polynomial.map_add,Polynomial.map_mul,ha,hb,QuadraticAlgebra.im_mul,
      zero_mul,add_zero,map_add,map_mul,h₁,h₂,u]
    ring
  refine exclude (p := C (n:R)^2*p) hn hd hdn (by simp [hp]) (real_red hp n) hw' hab ?_ ?_ ?_ ?_
  · rw [e₁]
    exact dvd_mul_of_dvd_right (div _ hdz) _
  · rw [e₁,natDegree_C_mul (pow_ne_zero 2 (mul_ne_zero hc hvn)),subst_deg]
    exact hzn
  · rw [e₂]
    exact dvd_mul_of_dvd_right (div _ hdm) _
  · rw [e₂,natDegree_C_mul hc,subst_deg]
    intro h
    exact norm_degree hzn v (fun e => h (by rw [e,map_zero,mul_zero]))

end F711.Infinity
end
