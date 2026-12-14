import Conjectures.Goldbach.Anon16Fermat5p11.Part037
import Conjectures.Goldbach.Anon16Fermat5p11.Part013

section
/-!
The terminal dyadic test. Lift a simple root to sufficiently high precision
before evaluating the rational quotient. This avoids making any integrality
assumption on the interpolation polynomial itself.
-/
namespace F511Half

open Polynomial
open F511Weighted (quintic terminal8)

private theorem lift_root {q₀ q₁ q₂ x : ℤ} (h₁ : Odd q₁)
    (hx : 8 ∣ q₀+q₁*x+q₂*x^2) (n : ℕ) :
    ∃ y : ℤ, (y : ZMod 8) = x ∧ 8*2^n ∣ q₀+q₁*y+q₂*y^2 := by
  induction n with
  | zero => exact ⟨x,rfl,by simpa using hx⟩
  | succ n ih =>
    obtain ⟨y,hy,c,hc⟩ := ih
    rcases Int.even_or_odd c with ⟨d,hd⟩ | ⟨d,hd⟩
    · exact ⟨y,hy,d,by rw [hc,hd]; ring⟩
    obtain ⟨l,hl⟩ := h₁
    refine ⟨y+8*2^n,?_,d+l+1+q₂*y+q₂*4*2^n,?_⟩
    · rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, show (8:ZMod 8)=0 by decide,
        zero_mul,add_zero,hy]
    · rw [hd,hl] at hc
      rw [hl]
      linear_combination hc

private theorem clear_eval (R : ℚ[X]) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ x : ℤ, ∃ j : ℤ, (d:ℚ)*R.eval (x:ℚ) = j := by
  induction R using Polynomial.induction_on' with
  | monomial n a =>
    refine ⟨a.den, a.den_nz, fun x => ⟨a.num*x^n,?_⟩⟩
    rw [eval_monomial, ← mul_assoc, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_pow]
  | add P R hP hR =>
    obtain ⟨a,ha,hp⟩ := hP
    obtain ⟨b,hb,hr⟩ := hR
    refine ⟨a*b,mul_ne_zero ha hb,fun x => ?_⟩
    obtain ⟨u,hu⟩ := hp x
    obtain ⟨v,hv⟩ := hr x
    refine ⟨b*u+a*v,?_⟩
    rw [eval_add,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_mul,
      Int.cast_natCast,Int.cast_natCast,←hu,←hv]
    ring

private def fval (x : ℤ) := x^5+3025*x^4+175*121^2*x^3+500*121^3*x^2+
  625*121^4*x+3125*11^9

private theorem fval_eval (x : ℤ) : f.eval (x:ℚ) = (fval x:ℚ) := by
  simp [f,fval]
  ring

private theorem fval_mod (x : ℤ) : (fval x:ZMod 8) = quintic x := by
  have h : ∀ z : ZMod 8, z^5+3025*z^4+175*121^2*z^3+500*121^3*z^2+
      625*121^4*z+3125*11^9=quintic z := by decide +kernel
  simpa only [fval, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using h x

private theorem odd8 {d : ℤ} (h : Odd d) :
    (d:ZMod 8)^2 = 1 ∧ (d:ZMod 8).val % 2 = 1 := by
  obtain ⟨a,rfl⟩ := h
  have t : ∀ x : ZMod 8, (2*x+1)^2 = 1 ∧ (2*x+1).val % 2 = 1 := by decide +kernel
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using t a

private theorem even8 {d : ℤ} (h : Even d) : (d:ZMod 8).val % 2 = 0 := by
  obtain ⟨a,rfl⟩ := h
  have t : ∀ x : ZMod 8, (x+x).val % 2 = 0 := by decide +kernel
  simpa only [Int.cast_add] using t a

private theorem square8_of_clear {m : ℕ} (hm : Odd m) {z j : ℤ} {u : ℚ}
    (he : (m:ℚ)*((z:ℚ)-u^2) = 8*(j:ℚ)) : ∃ y : ZMod 8, (z:ZMod 8) = y^2 := by
  let N : ℤ := (m:ℤ)^2*z - 8*m*j
  have h : ((m:ℚ)*u)^2 = (N:ℚ) := by
    simp only [N, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
    linear_combination -(m:ℚ)*he
  have hd := congrArg Rat.den h
  rw [Rat.den_pow, Rat.den_intCast] at hd
  have hi := (Rat.den_eq_one_iff ((m:ℚ)*u)).mp (by nlinarith)
  rw [← hi, ← Int.cast_pow] at h
  have ht := Int.cast_injective (α:=ℚ) h
  refine ⟨(((m:ℚ)*u).num:ZMod 8),?_⟩
  have hcast : ((m:ℤ):ZMod 8)^2 = 1 := (odd8 (by exact_mod_cast hm : Odd (m:ℤ))).1
  rw [← Int.cast_pow, ht]
  unfold N
  rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, hcast, one_mul,
    Int.cast_mul, Int.cast_mul, Int.cast_ofNat, show (8:ZMod 8)=0 by decide,
    zero_mul, zero_mul, sub_zero]

private theorem roots_square {q₀ q₁ q₂ : ℤ} {P R : ℚ[X]} (h₁ : Odd q₁)
    (he : f-P^2 = (C (q₀:ℚ)+C (q₁:ℚ)*X+C (q₂:ℚ)*X^2)*R)
    {x : ZMod 8} (hx : (q₀:ZMod 8)+q₁*x+q₂*x^2 = 0) :
    ∃ y : ZMod 8, quintic x = y^2 := by
  obtain ⟨d,hd,hdR⟩ := clear_eval R
  obtain ⟨n,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd
  have hz : ((x.val:ℤ):ZMod 8) = x := by simp
  have hx' : 8 ∣ q₀ + q₁*(x.val:ℤ) + q₂*(x.val:ℤ)^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_pow,hz] using hx
  obtain ⟨z,hz',k,hk⟩ := lift_root h₁ hx' n
  obtain ⟨j,hj⟩ := hdR z
  have eQ : (q₀:ℚ)+q₁*z+q₂*(z:ℚ)^2=8*2^n*k := by exact_mod_cast hk
  have e := congrArg (Polynomial.eval (z:ℚ)) he
  simp only [eval_sub,eval_pow,eval_mul,eval_add,eval_X,eval_C,fval_eval,eQ] at e
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hj
  have eq : (m:ℚ)*((fval z:ℚ)-(P.eval (z:ℚ))^2) = 8*((k*j:ℤ):ℚ) := by
    rw [e,Int.cast_mul,←hj]
    ring
  rw [← hz,← hz',← fval_mod]
  exact square8_of_clear hm eq

theorem terminal {P Q : ℚ[X]} (hdq : Q.natDegree ≤ 2) (hdv : Q ∣ f-P^2)
    {k : ℚ} (hk : k ≠ 0) {q₀ q₁ q₂ : ℤ}
    (he : C k*Q = C (q₀:ℚ)+C (q₁:ℚ)*X+C (q₂:ℚ)*X^2)
    (h0 : Even q₀) (h1 : Odd q₁) (h2 : Odd q₂) :
    Q.natDegree=2 ∧ ∃ a b c : ℤ, Odd a ∧
      (a:ℚ)*Q.coeff 1=((a+4*b:ℤ):ℚ)*Q.coeff 2 ∧
      (a:ℚ)*Q.coeff 0=((2*a+4*c:ℤ):ℚ)*Q.coeff 2 := by
  have e (i : ℕ) : k*Q.coeff i = (if i=0 then (q₀:ℚ) else 0)+
      (q₁:ℚ)*(if 1=i then 1 else 0)+(q₂:ℚ)*(if i=2 then 1 else 0) := by
    simpa only [coeff_C_mul, coeff_add, coeff_C, coeff_X, coeff_X_pow]
      using congrArg (fun g : ℚ[X] => g.coeff i) he
  have e0 : k*Q.coeff 0 = (q₀:ℚ) := by simpa using e 0
  have e1 : k*Q.coeff 1 = (q₁:ℚ) := by simpa using e 1
  have e2 : k*Q.coeff 2 = (q₂:ℚ) := by simpa using e 2
  have deg : Q.natDegree=2 := by
    apply le_antisymm hdq
    apply le_natDegree_of_ne_zero
    intro h
    have hz : q₂=0 := by exact_mod_cast (show (q₂:ℚ)=0 by rw [←e2,h,mul_zero])
    exact Int.not_even_iff_odd.mpr h2 (by rw [hz]; exact ⟨0,by ring⟩)
  obtain ⟨R,hR⟩ := hdv
  have eq : f-P^2 = (C (q₀:ℚ)+C (q₁:ℚ)*X+C (q₂:ℚ)*X^2)*(C k⁻¹ * R) := by
    rw [hR, ← he, mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ hk, map_one,one_mul]
  have ht := (odd8 h2).1
  have hodd : ((q₁:ZMod 8)*q₂).val % 2 = 1 := by
    simpa only [Int.cast_mul] using (odd8 (h1.mul h2)).2
  have heven : ((q₀:ZMod 8)*q₂).val % 2 = 0 := by
    simpa only [Int.cast_mul] using even8 (h0.mul_right q₂)
  have roots : ∀ x : ZMod 8, x^2+((q₁:ZMod 8)*q₂)*x+q₀*q₂=0 →
      ∃ y : ZMod 8, quintic x=y^2 := by
    intro x hx
    apply roots_square h1 eq
    linear_combination q₂*hx - (q₁*x+q₀)*ht
  obtain ⟨ep,eq'⟩ := terminal8 hodd heven roots
  have ep' : (q₁:ZMod 8) = q₂ := by linear_combination q₂*ep - q₁*ht
  have eq'' : (q₀:ZMod 8) = 2*q₂ := by linear_combination q₂*eq' - q₀*ht
  have db : (8:ℤ) ∣ q₁-q₂ := (ZMod.intCast_eq_intCast_iff_dvd_sub q₂ q₁ 8).mp ep'.symm
  have dc : (8:ℤ) ∣ q₀-2*q₂ := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub (2*q₂) q₀ 8).mp
    simpa only [Int.cast_mul,Int.cast_ofNat] using eq''.symm
  obtain ⟨b,hb⟩ := db
  obtain ⟨c,hc⟩ := dc
  refine ⟨deg,q₂,2*b,2*c,h2,?_,?_⟩
  · rw [show q₂+4*(2*b) = q₁ by omega,←e1,←e2]
    ring
  · rw [show 2*q₂+4*(2*c) = q₀ by omega,←e0,←e2]
    ring

end F511Half

end

section
namespace F511Half
open Polynomial

theorem after_step {m n : ℕ} {P Q : ℚ[X]} (hm : 1 ≤ m) (hn : n=2*m-2)
    (hdq : Q.natDegree ≤ 2) (hdv : Q ∣ f-P^2)
    {k : ℚ} (hk : k ≠ 0) {q₀ q₁ q₂ : ℤ}
    (he : C k*Q = C (q₀:ℚ)+C (q₁:ℚ)*X+C (q₂:ℚ)*X^2)
    (h : (0<n → q₀ ≠ 0 ∧ ∃ i j t : ℤ, Odd i ∧ Odd j ∧
        i*q₁=2^n*j*q₀ ∧ i*q₂=(2^n)^2*t*q₀) ∧
        (n=0 → Even q₀ ∧ Odd q₁ ∧ Odd q₂)) :
    (1<m → Shape (m-1) Q) ∧
    (m=1 → Q.natDegree=2 ∧ ∃ a b c : ℤ, Odd a ∧
      (a:ℚ)*Q.coeff 1=((a+4*b:ℤ):ℚ)*Q.coeff 2 ∧
      (a:ℚ)*Q.coeff 0=((2*a+4*c:ℤ):ℚ)*Q.coeff 2) := by
  have _ := hm
  have hnm : n=2*(m-1) := by rw [hn,Nat.mul_sub,Nat.mul_one]
  constructor
  · intro hgt
    obtain ⟨hnz,i,j,t,hi,hj,h1,h2⟩ := h.1 (by rw [hnm]; exact Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hgt))
    have e (l : ℕ) : k*Q.coeff l = (if l=0 then (q₀:ℚ) else 0)+
        (q₁:ℚ)*(if 1=l then 1 else 0)+(q₂:ℚ)*(if l=2 then 1 else 0) := by
      simpa only [coeff_C_mul, coeff_add, coeff_C, coeff_X, coeff_X_pow]
        using congrArg (fun g : ℚ[X] => g.coeff l) he
    have e0 : k*Q.coeff 0 = (q₀:ℚ) := by simpa using e 0
    have e1 : k*Q.coeff 1 = (q₁:ℚ) := by simpa using e 1
    have e2 : k*Q.coeff 2 = (q₂:ℚ) := by simpa using e 2
    refine ⟨?_,i,j,t,hi,hj,?_,?_⟩
    · intro hz
      rw [hz,mul_zero] at e0
      exact hnz (by exact_mod_cast e0.symm)
    · have h' : (i:ℚ)*q₁=2^n*j*q₀ := by exact_mod_cast h1
      apply mul_left_cancel₀ hk
      rw [← e1,← e0] at h'
      rw [← hnm]
      linear_combination h'
    · have h' : (i:ℚ)*q₂=(2^n)^2*t*q₀ := by exact_mod_cast h2
      apply mul_left_cancel₀ hk
      rw [← e2,← e0] at h'
      rw [show 4*(m-1)=n*2 by rw [hnm]; ring, pow_mul]
      linear_combination h'
  · intro hm1
    obtain ⟨h0,h1,h2⟩ := h.2 (by rw [hnm,hm1])
    exact terminal hdq hdv hk he h0 h1 h2

end F511Half

end
