import Mathlib.Tactic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Goldbach.FctCube10.Cubic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

section
-- Cube10Split
namespace FctCube10
def Orient (a b c : ℕ) : Prop :=
  a^2 + b^3 = c^10 ∨ a^2 + c^10 = b^3 ∨ b^3 + c^10 = a^2
def Difference : Prop := ∀ a b c : ℤ,
  a ≠ 0 → b ≠ 0 → IsCoprime a c → IsCoprime a b → IsCoprime b c →
  a^2 + b^3 = c^10 → c.natAbs ≤ 1
def Sum : Prop := ∀ a b c : ℤ,
  a ≠ 0 → c ≠ 0 → IsCoprime a c → IsCoprime a b → IsCoprime b c →
  a^2 + c^10 = b^3 → c.natAbs ≤ 1
theorem rule_out (hd : Difference) (hs : Sum) {a b c : ℕ}
    (ha : 1<a) (hb : 1<b) (hc : 1<c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c) :
    ¬ Orient a b c := by
  intro he
  have ab : IsCoprime (a : ℤ) (b : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa)
  have ac : IsCoprime (a : ℤ) (c : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa)
  have bc : IsCoprime (b : ℤ) (c : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa)
  have an : (a : ℤ) ≠ 0 := by omega
  have bn : (b : ℤ) ≠ 0 := by omega
  have cn : (c : ℤ) ≠ 0 := by omega
  rcases he with e|e|e
  · have h := hd _ _ _ an bn ac ab bc (by exact_mod_cast e)
    simp at h
    omega
  · have h := hs _ _ _ an cn ac ab bc (by exact_mod_cast e)
    simp at h
    omega
  · have E : (b : ℤ)^3 + (c : ℤ)^10 = (a : ℤ)^2 := by exact_mod_cast e
    have e' : (a : ℤ)^2 + (-(b : ℤ))^3 = (c : ℤ)^10 := by linear_combination -E
    have h := hd _ _ _ an (neg_ne_zero.mpr bn) ac ab.neg_right bc.neg_left e'
    simp at h
    omega
private theorem mod_cube (x : ℤ) : x^3 % 2 = x % 2 := by
  rw [show x^3=(x*x)*x by ring, Int.mul_emod (x*x) x 2, Int.mul_emod x x 2]
  rcases (show x % 2=0 ∨ x % 2=1 by omega) with h|h <;> norm_num [h]
theorem cube_split_odd {a b c : ℤ} (hac : IsCoprime a c)
    (hbo : b % 2 = 1) (he : a^2+b^3=c^10) :
    ∃ u v : ℤ, IsCoprime u v ∧ u % 2 = 1 ∧ v % 2 = 1 ∧
      a + c^5 = u^3 ∧ a - c^5 = v^3 ∧ 2*c^5 = u^3-v^3 := by
  let s := a+c^5
  let t := a-c^5
  have prod : s*t=(-b)^3 := by dsimp [s,t]; linear_combination he
  have hm := congrArg (· % (2:ℤ)) prod
  rw [Int.mul_emod, mod_cube] at hm
  have hnb : (-b) % 2 = 1 := by omega
  rw [hnb] at hm
  have hso : s % 2 = 1 := by
    by_contra hs
    rw [show s % 2=0 by omega, zero_mul] at hm
    contradiction
  have hto : t % 2 = 1 := by
    by_contra ht
    rw [show t % 2=0 by omega, mul_zero] at hm
    contradiction
  have hsc : IsCoprime s (2:ℤ) := Int.isCoprime_two_right.mpr ⟨s/2, by omega⟩
  have hc : IsCoprime s t := by
    apply isCoprime_of_irreducible_dvd (by intro e; omega)
    intro p pi hps hpt
    have hpa : p ∣ 2*a := by
      convert dvd_add hps hpt using 1
      dsimp [s,t]
      ring
    have hpz : p ∣ 2*c^5 := by
      convert dvd_sub hps hpt using 1
      dsimp [s,t]
      ring
    obtain ⟨r,k,hbez⟩ := hac.pow_right (n:=5)
    have hp2 : p ∣ (2 : ℤ) := by
      have H := dvd_add (dvd_mul_of_dvd_right hpa r) (dvd_mul_of_dvd_right hpz k)
      convert H using 1
      linear_combination -2*hbez
    exact pi.not_isUnit (hsc.isUnit_of_dvd' hps hp2)
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hc (show Odd (3:ℕ) by decide) prod
  have huv : IsCoprime u v := by
    rw [hu,hv] at hc
    obtain ⟨r,k,hh⟩ := hc
    exact ⟨r*u^2,k*v^2,by linear_combination hh⟩
  have up : u % 2 = 1 := by rw [hu,mod_cube] at hso; exact hso
  have vp : v % 2 = 1 := by rw [hv,mod_cube] at hto; exact hto
  refine ⟨u,v,huv,up,vp,hu,hv,?_⟩
  dsimp [s,t] at hu hv
  linear_combination hu-hv
theorem even_branch_locally_excludes_3 {u v z : ℤ}
    (h : u^3 - 2*v^3 = z^5) (hc : IsCoprime u v) : ¬(3:ℤ) ∣ z := by
  intro hz
  have H8 : ∀ (a b c : ZMod 9), c.val % 3=0 →
      a^3 - 2*b^3 = c^5 → a.val % 3=0 ∧ b.val % 3=0 := by decide
  have hv (x : ℤ) : ((x : ZMod 9).val : ℤ) = x % 9 := by rw [ZMod.val_intCast]; omega
  have e := congrArg (fun x : ℤ => (x : ZMod 9)) h
  push_cast at e
  have hzz : (z : ZMod 9).val % 3=0 := by have := hv z; omega
  obtain ⟨hu,hv'⟩ := H8 u v z hzz e
  have hdu : (3:ℤ) ∣ u := by have := hv u; omega
  have hdv : (3:ℤ) ∣ v := by have := hv v; omega
  have hh := hc.isUnit_of_dvd' hdu hdv
  norm_num [Int.isUnit_iff] at hh
theorem odd_leaf_curve_map {u v a b : ℤ} (ha : a ≠ 0) (huv : u+v ≠ 0)
    (h1 : u-v=2*a^5) (h2 : u^2+u*v+v^2=b^5) :
    ∃ X Y : ℚ, Y^2 = 3*(X^5-1) ∧ Y ≠ 0 := by
  have qa : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have qv : (u:ℚ)+(v:ℚ) ≠ 0 := by exact_mod_cast huv
  have e1 : (u:ℚ)-(v:ℚ)=2*(a:ℚ)^5 := by exact_mod_cast h1
  have e2 : (u:ℚ)^2+(u:ℚ)*(v:ℚ)+(v:ℚ)^2=(b:ℚ)^5 := by exact_mod_cast h2
  refine ⟨(b:ℚ)/(a:ℚ)^2, 3*((u:ℚ)+(v:ℚ))/(2*(a:ℚ)^5),?_,?_⟩
  · have he : 4*(a:ℚ)^10+3*((u:ℚ)+(v:ℚ))^2=4*(b:ℚ)^5 := by
      linear_combination 4*e2 - ((u:ℚ)-(v:ℚ)+2*(a:ℚ)^5)*e1
    field_simp [qa]
    linear_combination he
  · exact div_ne_zero (mul_ne_zero (by decide) qv) (mul_ne_zero (by decide) (pow_ne_zero _ qa))
end FctCube10
end
section
-- Cube10Odd
namespace FctCube10
theorem case1_extract {u v z : ℤ} (hc : IsCoprime u v)
    (hu : u % 2 = 1) (hv : v % 2 = 1)
    (hz : z ≠ 0) (h3 : ¬ (3 : ℤ) ∣ z)
    (eq : 2*z^5=u^3-v^3) :
    ∃ a b : ℤ, a ≠ 0 ∧ u-v=2*a^5 ∧ u^2+u*v+v^2=b^5 ∧ IsCoprime a b := by
  let f := u^2+u*v+v^2
  have hfac : (u-v)*f=2*z^5 := by dsimp [f]; linear_combination -eq
  have hn : u-v ≠ 0 := by
    intro e
    rw [e,zero_mul] at hfac
    exact (mul_ne_zero (by decide : (2:ℤ)≠0) (pow_ne_zero _ hz)) hfac.symm
  have HP3 : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have HC3 : IsCoprime (3:ℤ) (2*z^5) :=
    (HP3.coprime_iff_not_dvd.mpr (by decide : ¬(3:ℤ)∣2)).mul_right
      ((HP3.coprime_iff_not_dvd.mpr h3).pow_right)
  have hh : IsCoprime (u-v) f := by
    apply isCoprime_of_irreducible_dvd (fun h => hn h.1)
    intro p hp hpd hpf
    have hpp := hp.prime
    have H : p ∣ (v+2*u)*(u-v)+f :=
      dvd_add (dvd_mul_of_dvd_right hpd _) hpf
    have H3 : p ∣ 3*u^2 := by convert H using 1; dsimp [f]; ring
    have hpu : ¬p∣u := by
      intro E
      have pv : p∣v := by
        convert dvd_sub E hpd using 1
        ring
      exact hp.not_isUnit (hc.isUnit_of_dvd' E pv)
    have hp3 := (hpp.dvd_mul.mp H3).resolve_right (fun E => hpu (hpp.dvd_of_dvd_pow E))
    have hpz : p ∣ 2*z^5 := hfac ▸ dvd_mul_of_dvd_left hpd f
    exact hp.not_isUnit (HC3.isUnit_of_dvd' hp3 hpz)
  let w := (u-v)/2
  have e : u-v=2*w := by dsimp [w]; omega
  have hhalf : w*f=z^5 := by
    rw [e] at hfac
    nlinarith
  rw [e] at hh
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd
    hh.of_mul_left_right (show Odd (5:ℕ) by decide) hhalf
  refine ⟨a,b,?_,(by simpa only [ha] using e),hb,?_⟩
  · intro E
    subst a
    simp [ha] at e
    exact hn e
  · have cop := hh.of_mul_left_right
    rw [ha,hb] at cop
    exact (cop.of_isCoprime_of_dvd_left (⟨a^4, by ring⟩ : a ∣ a^5)).of_isCoprime_of_dvd_right
      (⟨b^4, by ring⟩ : b ∣ b^5)
theorem odd_coprime_three_reduces_to_genus2 {x y z : ℤ}
    (hx : x ≠ 0) (hz : z ≠ 0) (hc : IsCoprime x z)
    (ho : y % 2=1) (h3 : ¬(3:ℤ)∣z) (he : x^2+y^3=z^10) :
    ∃ X Y : ℚ, Y^2=3*(X^5-1) ∧ Y ≠ 0 := by
  obtain ⟨u,v,hc,hu,hv,e1,e2,eq⟩ := cube_split_odd hc ho he
  obtain ⟨a,b,ha,h1,h2,_⟩ := case1_extract hc hu hv hz h3 eq
  have huv : u+v ≠ 0 := by
    intro E
    have V : v = -u := by omega
    rw [V] at e2
    have ex : 2*x=0 := by linear_combination e1+e2
    exact hx (by omega)
  exact odd_leaf_curve_map ha huv h1 h2
end FctCube10
end
section
-- Cube10OddThree
namespace FctCube10
private theorem prime3 : Prime (3:ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by decide)
theorem odd_three_extract {u v z : ℤ} (hc : IsCoprime u v)
    (hu : u % 2 = 1) (hv : v % 2 = 1)
    (hz : z ≠ 0) (h3 : (3:ℤ) ∣ z)
    (eq : 2*z^5=u^3-v^3) :
    ∃ a b : ℤ, a ≠ 0 ∧ u-v=2*3^4*a^5 ∧ u^2+u*v+v^2=3*b^5 := by
  have z3 : (3 : ZMod 3)=0 := by decide
  have z0 : (z : ZMod 3) = 0 := by
    obtain ⟨j,jj⟩ := h3
    rw [jj]
    push_cast
    simp [z3]
  have eq3 := congrArg (fun x : ℤ => (x : ZMod 3)) eq
  push_cast at eq3
  rw [z0] at eq3
  have H : ∀ x : ZMod 3, x^3=x := by decide +kernel
  rw [H u,H v] at eq3
  have ed : ((u-v : ℤ) : ZMod 3) = 0 := by
    push_cast
    norm_num at eq3
    exact eq3.symm
  have cast0 (x : ℤ) : (x : ZMod 3)=0 ↔ (3:ℤ)∣x := by
    rw [← ZMod.val_eq_zero]
    have h : ((x : ZMod 3).val : ℤ) = x % 3 := by rw [ZMod.val_intCast]; omega
    omega
  have d3 : (3:ℤ) ∣ u-v := (cast0 _).mp ed
  obtain ⟨k,hk⟩ := d3
  have v3 : ¬ (3:ℤ) ∣ v := by
    intro h
    have hU : (3:ℤ) ∣ u := by
      convert dvd_add (show (3:ℤ)∣u-v from ⟨k,hk⟩) h using 1
      ring
    exact prime3.not_isUnit (hc.isUnit_of_dvd' hU h)
  let B := v^2+(v*3)*k+3*k^2
  have f3 : u^2+u*v+v^2=3*B := by
    have eu : u=v+3*k := by omega
    unfold B
    rw [eu]
    ring
  have BC : ¬ (3:ℤ) ∣ B := by
    intro h
    have E := (cast0 B).mpr h
    unfold B at E
    push_cast at E
    simp [z3] at E
    exact v3 ((cast0 v).mp E)
  let w := (u-v)/2
  have ew : u-v=2*w := by dsimp [w]; omega
  have ef : (u-v)*(u^2+u*v+v^2)=2*z^5 := by linear_combination -eq
  have ee : (3*w)*B=z^5 := by
    rw [ew,f3] at ef
    nlinarith only [ef]
  have hWB : IsCoprime w B := by
    apply isCoprime_of_irreducible_dvd (by
      intro h
      rw [h.1, mul_zero, zero_mul] at ee
      exact (pow_ne_zero _ hz) ee.symm)
    intro p hp hpw hpB
    have hpd : p ∣ u-v := by rw [ew]; exact dvd_mul_of_dvd_right hpw _
    have hpf : p ∣ u^2+u*v+v^2 := by rw [f3]; exact dvd_mul_of_dvd_right hpB _
    have H3 : p ∣ 3*v^2 := by
      have H := dvd_sub hpf (dvd_mul_of_dvd_right hpd (u+2*v))
      convert H using 1
      ring
    have hpv : ¬p∣v := by
      intro e
      have hpu : p ∣ u := by convert dvd_add hpd e using 1; ring
      exact hp.not_isUnit (hc.isUnit_of_dvd' hpu e)
    have hp3 := (hp.prime.dvd_mul.mp H3).resolve_right (fun e => hpv (hp.prime.dvd_of_dvd_pow e))
    exact hp.not_isUnit ((prime3.coprime_iff_not_dvd.mpr BC).isUnit_of_dvd' hp3 hpB)
  have H : IsCoprime (3*w) B := (prime3.coprime_iff_not_dvd.mpr BC).mul_left hWB
  obtain ⟨⟨d,hd⟩,⟨b,hb⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd H (show Odd (5:ℕ) by decide) ee
  have h3d : (3:ℤ) ∣ d := prime3.dvd_of_dvd_pow (by rw [← hd]; exact dvd_mul_right _ _)
  obtain ⟨a,ha⟩ := h3d
  have eD : u-v=2*3^4*a^5 := by rw [ha] at hd; nlinarith only [ew,hd]
  have hA : a ≠ 0 := by
    intro ea
    rw [ea] at eD
    have hW : w=0 := by norm_num at eD; omega
    rw [hW,mul_zero,zero_mul] at ee
    exact (pow_ne_zero _ hz) ee.symm
  refine ⟨a,b,hA,eD,?_⟩
  simpa only [hb] using f3
theorem odd_three_reduces_to_genus2 {x y z : ℤ}
    (hz : z ≠ 0) (hc : IsCoprime x z) (ho : y % 2=1)
    (h3 : (3:ℤ)∣z) (he : x^2+y^3=z^10) :
    ∃ X Y : ℚ, Y^2 = X^5-3^7 := by
  obtain ⟨u,v,hc,hu,hv,_,_,eq⟩ := cube_split_odd hc ho he
  obtain ⟨a,b,ha,e1,e2⟩ := odd_three_extract hc hu hv hz h3 eq
  have aq : (a:ℚ)≠0 := by exact_mod_cast ha
  have e1' : (u:ℚ)-(v:ℚ)=2*3^4*(a:ℚ)^5 := by exact_mod_cast e1
  have e2' : (u:ℚ)^2+(u:ℚ)*(v:ℚ)+(v:ℚ)^2=3*(b:ℚ)^5 := by exact_mod_cast e2
  refine ⟨(b:ℚ)/(a:ℚ)^2,((u:ℚ)+(v:ℚ))/(2*(a:ℚ)^5),?_⟩
  have e : 4*3^8*(a:ℚ)^10+3*((u:ℚ)+(v:ℚ))^2=12*(b:ℚ)^5 := by
    linear_combination 4*e2' - ((u:ℚ)-(v:ℚ)+2*3^4*(a:ℚ)^5)*e1'
  field_simp [aq]
  linear_combination e/3
end FctCube10
end
section
-- Cube10Even
namespace FctCube10
private theorem oddmod {x : ℤ} (h : Odd x) : x % 2 = 1 := by
  obtain ⟨k,e⟩ := h
  omega
theorem cube_split_even {x y z : ℤ} (hxy : IsCoprime x y) (hxz : IsCoprime x z)
    (hyz : IsCoprime y z) (heven : y % 2 = 0) (he : x^2+y^3=z^10) :
    ∃ u v : ℤ, IsCoprime u v ∧ u % 2=1 ∧ y = -2*u*v ∧
      u^3-2*v^3=z^5 ∧ ¬ (3:ℤ) ∣ z := by
  have hdy : (2:ℤ) ∣ y := by omega
  have xo : x % 2=1 := by
    by_contra hh
    exact (by decide : ¬IsUnit (2:ℤ)) (hxy.isUnit_of_dvd' (by omega) hdy)
  have zo : z % 2=1 := by
    by_contra hh
    exact (by decide : ¬IsUnit (2:ℤ)) (hyz.isUnit_of_dvd' hdy (by omega))
  have z5o : z^5 % 2=1 := oddmod ((show Odd z from ⟨z/2, by omega⟩).pow)
  obtain ⟨w,hw,hwmod,hcw⟩ : ∃ w : ℤ, w^2=x^2 ∧ (w-z^5) % 4=0 ∧ IsCoprime w z := by
    by_cases h : (x-z^5) % 4=0
    · exact ⟨x,rfl,h,hxz⟩
    · exact ⟨-x,by ring,by omega,hxz.neg_left⟩
  let a := (w+z^5)/2
  let b := (w-z^5)/4
  let q := -(y/2)
  have eA : 2*a=w+z^5 := by dsimp [a]; omega
  have eB : 4*b=w-z^5 := by dsimp [b]; omega
  have eY : y = -2*q := by dsimp [q]; omega
  have hao : a % 2=1 := by omega
  have hc2 : IsCoprime a (2:ℤ) := Int.isCoprime_two_right.mpr ⟨a/2,by omega⟩
  have hab : IsCoprime a b := by
    apply isCoprime_of_irreducible_dvd (by intro h; omega)
    intro p hp hpa hpb
    have hpA : p∣w+z^5 := by rw [← eA]; exact dvd_mul_of_dvd_right hpa _
    have hpB : p∣w-z^5 := by rw [← eB]; exact dvd_mul_of_dvd_right hpb _
    have h2w : p∣2*w := by convert dvd_add hpA hpB using 1; ring
    have h2z : p∣2*z^5 := by convert dvd_sub hpA hpB using 1; ring
    obtain ⟨j,k,H⟩ := hcw.pow_right (n:=5)
    have hp2 : p∣(2:ℤ) := by
      convert dvd_add (dvd_mul_of_dvd_right h2w j) (dvd_mul_of_dvd_right h2z k) using 1
      linear_combination -2*H
    exact hp.not_isUnit (hc2.isUnit_of_dvd' hpa hp2)
  have hprod : a*b=q^3 := by
    apply mul_left_cancel₀ (show (8:ℤ)≠0 by decide)
    calc
      8*(a*b)=(2*a)*(4*b) := by ring
      _=(w+z^5)*(w-z^5) := by rw [eA,eB]
      _=8*q^3 := by
        rw [← hw,eY] at he
        linear_combination he
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hab (show Odd (3:ℕ) by decide) hprod
  have huv : IsCoprime u v := by
    rw [hu,hv] at hab
    obtain ⟨j,k,H⟩ := hab
    exact ⟨j*u^2,k*v^2,by linear_combination H⟩
  have ue : u % 2=1 := by
    have H := congrArg (· % (2:ℤ)) hu
    rw [hao,show u^3=u^2*u by ring,Int.mul_emod] at H
    by_contra hh
    rw [show u % 2=0 by omega, mul_zero] at H
    contradiction
  have ey : y = -2*u*v := by
    rw [hu,hv] at hprod
    have hQ : q = u*v := (show Odd (3:ℕ) by decide).pow_injective (by linear_combination -hprod)
    rw [hQ] at eY
    simpa [mul_assoc] using eY
  have Hz : u^3-2*v^3=z^5 := by
    rw [hu] at eA
    rw [hv] at eB
    nlinarith only [eA,eB]
  exact ⟨u,v,huv,ue,ey,Hz,even_branch_locally_excludes_3 Hz huv⟩
end FctCube10
end
section
-- Cube10Gaussian
namespace FctCube10
open Zsqrtd
private theorem unit_four (e : (GaussianInt)) (he : IsUnit e) : e^4=1 := by
  obtain ⟨r,s⟩ := e
  have h := (Zsqrtd.norm_eq_one_iff' (d:= -1) (by decide) (⟨r,s⟩ : (GaussianInt))).mpr he
  change r*r - (-1)*s*s=1 at h
  have R : -1 ≤ r ∧ r ≤ 1 := by constructor <;> nlinarith [sq_nonneg r,sq_nonneg s]
  have S : -1 ≤ s ∧ s ≤ 1 := by constructor <;> nlinarith [sq_nonneg r,sq_nonneg s]
  obtain ⟨R₁,R₂⟩ := R
  obtain ⟨S₁,S₂⟩ := S
  interval_cases r <;> interval_cases s <;> norm_num at h <;> decide +kernel
theorem gaussian_cube (x y z : ℤ) (hc : IsCoprime x z) (hy : y % 2=1)
    (he : x^2+z^10=y^3) :
    ∃ u v : ℤ, x=u*(u^2-3*v^2) ∧ z^5=v*(3*u^2-v^2) := by
  let A : (GaussianInt) := ⟨x,z^5⟩
  let ii : (GaussianInt) := ⟨0,1⟩
  have prod : A*star A=(y:(GaussianInt))^3 := by
    have eq : A.norm = y^3 := by
      change x*x - (-1)*(z^5)*(z^5) = y^3
      linear_combination he
    rw [← Zsqrtd.norm_eq_mul_conj,eq]
    norm_cast
  have normOdd : IsCoprime (4:ℤ) A.norm := by
    have H : A.norm = y^3 := by
      change x*x - (-1)*(z^5)*(z^5) = y^3
      linear_combination he
    rw [H]
    have h : IsCoprime (2:ℤ) y := (Int.isCoprime_two_right.mpr ⟨y/2, by omega⟩).symm
    convert (h.pow_right (n:=3)).pow_left (m:=2) using 1 <;> norm_num
  have nprod : A.norm ≠ 0 := by
    have H : A.norm = y^3 := by
      change x*x - (-1)*(z^5)*(z^5) = y^3
      linear_combination he
    exact H ▸ pow_ne_zero 3 (by omega : y≠0)
  have hcA : IsCoprime A (star A) := by
    apply isCoprime_of_irreducible_dvd (by
      intro e
      apply nprod
      rw [e.1]
      exact Zsqrtd.norm_zero)
    intro p hp ha hb
    have ep : A+star A=(2:(GaussianInt))*(x:(GaussianInt)) := by
      apply Zsqrtd.ext <;> simp [A, Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
    have em : (A-star A)*(-ii)=(2:(GaussianInt))*(z:(GaussianInt))^5 := by
      apply Zsqrtd.ext <;> simp [A,ii,pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
    have hpx : p ∣ (2:(GaussianInt))*(x:(GaussianInt)) := ep ▸ dvd_add ha hb
    have hpz : p ∣ (2:(GaussianInt))*(z:(GaussianInt))^5 := em ▸ dvd_mul_of_dvd_left (dvd_sub ha hb) _
    obtain ⟨r,s,H⟩ := (hc.pow_right (n:=5)).map (Int.castRingHom (GaussianInt))
    change r*(x:(GaussianInt))+s*((z^5:ℤ):(GaussianInt))=1 at H
    rw [Int.cast_pow] at H
    have hp2 : p ∣ (2:(GaussianInt)) := by
      convert dvd_add (dvd_mul_of_dvd_right hpx r) (dvd_mul_of_dvd_right hpz s) using 1
      linear_combination -2*H
    have hnorm (B : (GaussianInt)) (h : p∣B) : p.norm ∣ B.norm := by
      obtain ⟨k,hk⟩ := h
      exact ⟨k.norm,by rw [hk,Zsqrtd.norm_mul]⟩
    have Hp4 : p.norm ∣ (4:ℤ) := by
      have H := hnorm 2 hp2
      rw [show (2:(GaussianInt))=((2:ℤ):(GaussianInt)) by norm_num, Zsqrtd.norm_intCast] at H
      exact H
    have u := normOdd.isUnit_of_dvd' Hp4 (hnorm A ha)
    exact hp.not_isUnit ((Zsqrtd.isUnit_iff_norm_isUnit p).mpr u)
  obtain ⟨q,⟨ε,hε⟩⟩ := exists_associated_pow_of_mul_eq_pow' hcA prod
  have e4 : (ε:(GaussianInt))^4=1 := unit_four _ ε.isUnit
  let B := q*(ε:(GaussianInt))^3
  have hB : B^3=A := by
    dsimp [B]
    have H : ((ε:(GaussianInt))^3)^3 = (ε:(GaussianInt)) := by
      rw [← pow_mul, show (3:ℕ)*3=4*2+1 by decide, pow_add, pow_mul, e4, one_pow, one_mul, pow_one]
    rw [mul_pow,H,hε]
  obtain ⟨u,v,hB'⟩ : ∃ u v : ℤ, B=(⟨u,v⟩:(GaussianInt)) := ⟨B.re,B.im,by rfl⟩
  rw [hB'] at hB
  have hre := congrArg Zsqrtd.re hB
  have him := congrArg Zsqrtd.im hB
  refine ⟨u,v,?_,?_⟩
  · simp [A,pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul] at hre
    nlinarith only [hre]
  · simp [A,pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul] at him
    nlinarith only [him]
theorem sum_cube_odd {x y z : ℤ} (h1 : IsCoprime x y) (h2 : IsCoprime y z)
    (he : x^2+z^10=y^3) : y % 2=1 := by
  by_contra hh
  have y2 : (2:ℤ)∣y := by omega
  have xo : x % 2=1 := by
    by_contra h
    exact (by decide : ¬IsUnit (2:ℤ)) (h1.isUnit_of_dvd' (by omega) y2)
  have zo : z % 2=1 := by
    by_contra h
    exact (by decide : ¬IsUnit (2:ℤ)) (h2.isUnit_of_dvd' y2 (by omega))
  have H : ∀ (a b c : ZMod 4), a.val % 2=1 → b.val % 2=0 → c.val % 2=1 →
      a^2+c^10≠b^3 := by decide +kernel
  have V (x : ℤ) : ((x : ZMod 4).val : ℤ) = x % 4 := by rw [ZMod.val_intCast]; omega
  have E := congrArg (fun w : ℤ => (w : ZMod 4)) he
  push_cast at E
  exact H x y z (by have := V x; omega) (by have := V y; omega) (by have := V z; omega) E
theorem gaussian_primitive_cube {x y z : ℤ}
    (h1 : IsCoprime x y) (h2 : IsCoprime y z) (h3 : IsCoprime x z)
    (he : x^2+z^10=y^3) :
    ∃ u v : ℤ, IsCoprime u v ∧ x=u*(u^2-3*v^2) ∧ z^5=v*(3*u^2-v^2) := by
  obtain ⟨u,v,hu,hv⟩ := gaussian_cube x y z h3 (sum_cube_odd h1 h2 he) he
  have H := h3.pow_right (n:=5)
  rw [hu,hv] at H
  exact ⟨u,v,H.of_mul_left_left.of_mul_right_left,hu,hv⟩
end FctCube10
end
section
-- Cube10SumCurves
namespace FctCube10
private theorem pp3 : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
theorem sum_no3 {u v z : ℤ} (hc : IsCoprime u v) (h3 : ¬(3:ℤ)∣v)
    (hv : v ≠ 0) (he : z^5=v*(3*u^2-v^2)) :
    ∃ a b : ℤ, a ≠ 0 ∧ (3*u^2 = b^5+a^10) ∧ z^5=(a*b)^5 ∧ IsCoprime a b := by
  have h : IsCoprime v (3*u^2-v^2) := by
    apply isCoprime_of_irreducible_dvd (fun h => hv h.1)
    intro p hp hpv hpw
    have H := dvd_add hpw (dvd_pow hpv (by decide : 2 ≠ 0))
    have H' : p ∣ 3*u^2 := by convert H using 1; ring
    rcases hp.prime.dvd_mul.mp H' with h|h
    · exact hp.not_isUnit ((pp3.coprime_iff_not_dvd.mpr h3).isUnit_of_dvd' h hpv)
    · exact hp.not_isUnit (hc.isUnit_of_dvd' (hp.prime.dvd_of_dvd_pow h) hpv)
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd h (show Odd (5:ℕ) by decide) he.symm
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · intro h0
    simp [h0] at ha
    exact hv ha
  · rw [ha] at hb
    linear_combination hb
  · rw [he,hb,ha,mul_pow]
  · rw [hb,ha] at h
    exact (h.of_isCoprime_of_dvd_left (⟨a^4, by ring⟩ : a ∣ a^5)).of_isCoprime_of_dvd_right
      (⟨b^4, by ring⟩ : b ∣ b^5)
theorem sum_three {u v z : ℤ} (hc : IsCoprime u v) (h3 : (3:ℤ)∣v)
    (hv : v ≠ 0) (he : z^5=v*(3*u^2-v^2)) :
    ∃ a b : ℤ, a ≠ 0 ∧ (u^2 = b^5+3^7*a^10) ∧ z^5=(3*a*b)^5 := by
  obtain ⟨k,hk⟩ := h3
  have hu3 : ¬(3:ℤ)∣u := by
    intro h
    exact pp3.not_isUnit (hc.isUnit_of_dvd' h ⟨k,hk⟩)
  let B := u^2-3*k^2
  have eB : 3*B=3*u^2-v^2 := by
    dsimp [B]
    rw [hk]
    ring
  have B3 : ¬(3:ℤ)∣B := by
    intro h
    have H := dvd_add h (dvd_mul_right (3:ℤ) (k^2))
    have H' : (3:ℤ)∣u^2 := by convert H using 1; dsimp [B]; ring
    exact hu3 (pp3.dvd_of_dvd_pow H')
  have H : IsCoprime (3*v) B := by
    have h : IsCoprime v B := by
      apply isCoprime_of_irreducible_dvd (fun h => hv h.1)
      intro p hp hpv hpB
      have hd : p∣3*u^2 := by
        have h := dvd_add (dvd_mul_of_dvd_right hpB 3) (dvd_pow hpv (by decide : 2≠0))
        convert h using 1
        linear_combination -eB
      rcases hp.prime.dvd_mul.mp hd with h|h
      · exact hp.not_isUnit ((pp3.coprime_iff_not_dvd.mpr B3).isUnit_of_dvd' h hpB)
      · exact hp.not_isUnit (hc.isUnit_of_dvd' (hp.prime.dvd_of_dvd_pow h) hpv)
    exact (pp3.coprime_iff_not_dvd.mpr B3).mul_left h
  have hE : (3*v)*B=z^5 := by rw [← eB] at he; linear_combination -he
  obtain ⟨⟨d,hd⟩,⟨b,hb⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd H (show Odd (5:ℕ) by decide) hE
  obtain ⟨a,ha⟩ := pp3.dvd_of_dvd_pow (show (3:ℤ)∣d^5 by rw [← hd]; exact dvd_mul_right _ _)
  rw [ha] at hd
  have ek : k=27*a^5 := by rw [hk] at hd; nlinarith only [hd]
  have ea : a ≠ 0 := by
    intro ee
    simp [ee] at ek
    exact hv (by simp [hk,ek])
  refine ⟨a,b,ea,?_,?_⟩
  · dsimp [B] at hb
    rw [ek] at hb
    linear_combination hb
  · rw [← hE,hd,hb]; ring
theorem sum_reduces_to_two_genus2 {x y z : ℤ}
    (hx : x ≠ 0) (hz : z ≠ 0) (h1 : IsCoprime x y) (h2 : IsCoprime y z)
    (h3 : IsCoprime x z) (he : x^2+z^10=y^3) :
    (∃ X Y : ℚ, Y^2=3*(X^5+1) ∧ Y≠0) ∨ (∃ X Y : ℚ, Y^2=X^5+3^7) := by
  obtain ⟨u,v,hc,hu,hv⟩ := gaussian_primitive_cube h1 h2 h3 he
  have vun : v ≠ 0 := by intro e; simp [e,hz] at hv
  have uun : u ≠ 0 := by intro e; simp [e,hx] at hu
  by_cases H : (3:ℤ)∣v
  · obtain ⟨a,b,ha,eq,_⟩ := sum_three hc H vun hv
    have qa : (a:ℚ)≠0 := by exact_mod_cast ha
    have E : (u:ℚ)^2=(b:ℚ)^5+3^7*(a:ℚ)^10 := by exact_mod_cast eq
    right
    refine ⟨(b:ℚ)/(a:ℚ)^2,(u:ℚ)/(a:ℚ)^5,?_⟩
    field_simp [qa]
    linear_combination E
  · obtain ⟨a,b,ha,eq,_⟩ := sum_no3 hc H vun hv
    have qa : (a:ℚ)≠0 := by exact_mod_cast ha
    have qu : (u:ℚ)≠0 := by exact_mod_cast uun
    have E : 3*(u:ℚ)^2=(b:ℚ)^5+(a:ℚ)^10 := by exact_mod_cast eq
    left
    refine ⟨(b:ℚ)/(a:ℚ)^2,3*(u:ℚ)/(a:ℚ)^5,?_,div_ne_zero (mul_ne_zero (by decide) qu) (pow_ne_zero _ qa)⟩
    field_simp [qa]
    linear_combination E
end FctCube10
end
section
-- Cube10FeasibleInterface
namespace FctCube10
def LeafMinus : Prop := ∀ X Y : ℚ, Y^2=3*(X^5-1) → Y=0
def LeafPlus : Prop := ∀ X Y : ℚ, Y^2=3*(X^5+1) → Y=0
def LeafCut (s : ℚ) : Prop := ∀ X Y : ℚ, Y^2=X^5+s → False
def TwistedEven : Prop :=
  ∀ u v z : ℤ, u ≠ 0 → v ≠ 0 → IsCoprime u v → u % 2=1 → ¬(3:ℤ)∣z →
     u^3-2*v^3=z^5 → z.natAbs ≤ 1
theorem difference_interface (hM : LeafMinus) (h3 : LeafCut (-(3^7))) (hE : TwistedEven) :
    Difference := by
  intro a b c ha hb hac hab hbc h
  by_cases hc : c=0
  · simp [hc]
  by_cases hy : b % 2=0
  · obtain ⟨u,v,huv,hu,hyv,he,h3c⟩ := cube_split_even hab hac hbc hy h
    apply hE u v c (by intro e; simp [e] at hyv; exact hb hyv)
      (by intro e; simp [e] at hyv; exact hb hyv) huv hu h3c he
  · have hbo : b % 2=1 := by omega
    by_cases Hd : (3:ℤ)∣c
    · obtain ⟨X,Y,E⟩ := odd_three_reduces_to_genus2 hc hac hbo Hd h
      exact (h3 X Y (by simpa [sub_eq_add_neg] using E)).elim
    · obtain ⟨X,Y,E,N⟩ := odd_coprime_three_reduces_to_genus2 ha hc hac hbo Hd h
      exact (N (hM X Y E)).elim
theorem sum_interface (hP : LeafPlus) (h3 : LeafCut (3^7)) : Sum := by
  intro a b c ha hc hac hab hbc h
  rcases sum_reduces_to_two_genus2 ha hc hab hbc hac h with ⟨X,Y,E,N⟩|⟨X,Y,E⟩
  · exact (N (hP X Y E)).elim
  · exact (h3 X Y E).elim
theorem conditional_exact_orient (hM : LeafMinus) (hP : LeafPlus)
    (hN : LeafCut (-(3^7))) (hB : LeafCut (3^7)) (hE : TwistedEven) :
    ∀ a b c : ℕ, 1<a → 1<b → 1<c → a.Coprime b → a.Coprime c → b.Coprime c →
      ¬ Orient a b c := by
  intro a b c ha hb hc hab hac hbc
  exact rule_out (difference_interface hM hN hE) (sum_interface hP hB) ha hb hc hab hac hbc
end FctCube10
end
section
-- C10S2Units
namespace FctCube10.S2
section
variable {R : Type*} [CommRing R]
set_option maxHeartbeats 1800000 in
def eta (x:R) : R := -x^13 + x^10 + 2*x^9 - 5*x^8 + x^6 - 2*x^3 + x^2 - 1
set_option maxHeartbeats 1800000 in
def adjust (x:R) : R := -x^13 + x^12 - x^11 + 2*x^10 - 2*x^9 - 3*x^8 - 2*x^6 + 4*x^5 - 2*x^4 - x^2 + 1
set_option maxHeartbeats 1800000 in
def etaInv (x:R) : R := 60*x^14 - 79*x^13 + 123*x^12 - 148*x^11 + 223*x^10 + 68*x^9 - 68*x^8 + 178*x^7 - 130*x^6 + 286*x^5 + 39*x^4 - 8*x^3 + 77*x^2 - 38*x + 103
set_option maxHeartbeats 1800000 in
def adjustInv (x:R) : R := -553*x^14 + 945*x^13 + 81*x^12 - 825*x^11 + 265*x^10 - 2734*x^9 + 5212*x^8 + 182*x^7 - 4443*x^6 + 1640*x^5 - 259*x^4 + 3060*x^3 - 1021*x^2 - 2152*x + 1723
set_option maxHeartbeats 1800000 in
def rel (x:R) : R := x^15 + 6*x^10 + 6*x^5 + 2
set_option maxHeartbeats 1800000 in
theorem eta_unit (x:R) (h:rel x=0) : eta x * etaInv x=1 := by
  unfold eta etaInv
  unfold rel at h
  linear_combination (-60*x^12 + 79*x^11 - 123*x^10 + 208*x^9 - 182*x^8 - 43*x^7 + 87*x^6 - 68*x^5 + 57*x^4 - 118*x^3 + 13*x^2 + 19*x - 52)*h
set_option maxHeartbeats 1800000 in
theorem adjust_unit (x:R) (h:rel x=0) : adjust x * adjustInv x=1 := by
  unfold adjust adjustInv
  unfold rel at h
  linear_combination (553*x^12 - 1498*x^11 + 1417*x^10 - 1145*x^9 + 1825*x^8 + 437*x^7 - 3870*x^6 + 2305*x^5 - 1342*x^4 + 2606*x^3 - 1372*x^2 - 1076*x + 861)*h
set_option maxHeartbeats 1800000 in
theorem units (x:R) (h:rel x=0) : IsUnit (eta x) ∧ IsUnit (adjust x) :=
  ⟨IsUnit.of_mul_eq_one _ (eta_unit x h),IsUnit.of_mul_eq_one _ (adjust_unit x h)⟩
set_option maxHeartbeats 1800000 in
theorem two_div (x:R) (h:rel x=0) : x^15 ∣ 2 := by
  unfold rel at h
  refine ⟨-6*x^10 - 33*x^5 - 19, ?_⟩
  linear_combination (6*x^10 - 3*x^5 + 1)*h
set_option maxHeartbeats 1800000 in
theorem eta_div (x:R) (h:rel x=0) :
    x^13 ∣ eta x - (1+x+x^3+x^4+x^5)^2 := by
  unfold eta
  unfold rel at h
  refine ⟨-3*x^14 + 3*x^13 - 6*x^11 - 2*x^10 - 17*x^9 + 16*x^8 - x^7 - 34*x^6 - 10*x^5 - 12*x^4 + 7*x^3 - 5*x^2 - 24*x - 1, ?_⟩
  linear_combination (3*x^12 - 3*x^11 + 6*x^9 + 2*x^8 - x^7 + 2*x^6 + x^5 - 2*x^4 - 2*x^3 - x - 1)*h
set_option maxHeartbeats 1800000 in
theorem even_div (x:R) (h:rel x=0) :
    x^18 ∣ -3*(1-x^6*(1+x^10)) - (1+x^3+x^8)^2 := by
  unfold rel at h
  refine ⟨-10*x^13 - 19*x^12 + 3*x^10 - 56*x^8 - 102*x^7 + 16*x^5 - 37*x^3 - 48*x^2 + 7, ?_⟩
  linear_combination (10*x^16 + 19*x^15 - 3*x^13 - 4*x^11 - 12*x^10 + 2*x^8 + x^6 + 6*x^5 - x^3 - 2)*h
set_option maxHeartbeats 1800000 in
theorem odd_div (x:R) (h:rel x=0) :
    x^18 ∣ -3*(1-x^6*(1+x^5))*adjust x - (1+x+x^3+x^6+x^7+x^8)^2 := by
  unfold adjust
  unfold rel at h
  refine ⟨11*x^14 - 12*x^13 + 3*x^12 - 3*x^11 + 10*x^10 + 59*x^9 - 65*x^8 + 19*x^7 - 16*x^6 + 59*x^5 + 26*x^4 - 30*x^3 + 18*x^2 - 2*x + 40, ?_⟩
  linear_combination (-11*x^17 + 12*x^16 - 3*x^15 + 3*x^14 - 10*x^13 + 7*x^12 - 7*x^11 - x^10 - 5*x^9 + 4*x^8 - 5*x^7 + 6*x^6 + 2*x^4 - x^3 + x^2 - x - 2)*h
set_option maxHeartbeats 1800000 in
theorem five_div (x:R) (h:x^3+6*x^2+6*x+2=0) :
    (25:R) ∣ x^25-x-5*(1+2*x) := by
  refine ⟨-299668095759360*x^2 - 345420790758595*x - 123642741069005, ?_⟩
  linear_combination (x^22 - 6*x^21 + 30*x^20 - 146*x^19 + 708*x^18 - 3432*x^17 + 16636*x^16 - 80640*x^15 + 390888*x^14 - 1894760*x^13 + 9184512*x^12 - 44520288*x^11 + 215804176*x^10 - 1046072352*x^9 + 5070649632*x^8 - 24579072032*x^7 + 119142679104*x^6 - 577522941696*x^5 + 2799439719616*x^4 - 13569786025728*x^3 + 65777123720064*x^2 - 318842905605248*x + 1545534263362560)*h
set_option maxHeartbeats 1800000 in
theorem eta_quartic (x:R) (h:x^4+x^3+x^2+x+1=0) (h3:(3:R)=0) :
    eta x ^ 40 = -1 := by
  have h0 : eta x = -x^3 - x^2 - x + 1 := by
    unfold eta
    linear_combination (-x^9 + x^8 + x^6 + x^5 - 8*x^4 + 6*x^3 + x^2 + 1)*h + (-3*x^3 - 1)*h3
  have h1 : (-x^3 - x^2 - x + 1)^2 = -x^2 - x := by
    linear_combination (x^2 + x + 1)*h + (-x^3 - x^2 - x)*h3
  have h2 : (-x^2 - x)^2 = x^3 - x - 1 := by
    linear_combination (1)*h + (0)*h3
  have h3 : (x^3 - x - 1)^2 = -x := by
    linear_combination (x^2 - x - 2)*h + (x^2 + 2*x + 1)*h3
  have h5 : x^5=1 := by linear_combination (x-1)*h
  rw [show (40:ℕ)=2*2*2*5 by decide,pow_mul,pow_mul,pow_mul,h0,h1,h2,h3]
  linear_combination -h5
end
set_option maxHeartbeats 1800000 in
theorem eta_nonsquare {R:Type*} [Field R] [Fintype R] (x:R)
    (h:x^4+x^3+x^2+x+1=0) (h3:(3:R)=0) (hc:Fintype.card R=81) :
    ¬IsSquare (eta x) := by
  have he := eta_quartic x h h3
  rintro ⟨z,hz⟩
  rw [hz,←sq,←pow_mul] at he
  have hn : z ≠ 0 := by intro h0; simp [h0] at he
  have hq := FiniteField.pow_card_sub_one_eq_one z hn
  rw [hc] at hq
  change z^80=1 at hq
  change z^80= -1 at he
  rw [hq] at he
  have h1 : (1:R)=0 := by linear_combination h3-he
  exact one_ne_zero h1
set_option maxHeartbeats 1800000 in
theorem eta_pos (x:ℝ) (h:rel x=0) : 0 < eta x := by
  let a := 2+5*x^5+x^10
  have ha : a^3=2 := by
    dsimp [a]; unfold rel at h
    linear_combination (x^15 + 9*x^10 + 21*x^5 + 3)*h
  have h1 : 1 < a := by
    apply (Odd.strictMono_pow (n:=3) (by decide)).lt_iff_lt.mp
    rw [ha]; norm_num
  have hb : (a-1)*(x^5+1)= -1 := by
    dsimp [a];unfold rel at h; linear_combination h
  have hx : x < -1 := by
    by_contra! hge
    have ht := (Odd.strictMono_pow (n:=5) (by decide)).monotone hge
    have hs : 0 ≤ x^5+1 := by norm_num at ht; linarith
    have hm := mul_nonneg (sub_nonneg.mpr h1.le) hs
    linarith
  have ht : 0 < etaInv x := by
    have hh : 0 < -1-x := by linarith
    rw [show etaInv x = 60*(-1-x)^14 + 919*(-1-x)^13 + 6610*(-1-x)^12 + 29626*(-1-x)^11 + 92623*(-1-x)^10 + 213967*(-1-x)^9 + 376513*(-1-x)^8 + 511330*(-1-x)^7 + 535610*(-1-x)^6 + 426601*(-1-x)^5 + 250201*(-1-x)^4 + 101628*(-1-x)^3 + 25350*(-1-x)^2 + 2961*(-1-x) + 168 by unfold etaInv; ring]
    positivity
  exact pos_of_mul_pos_left (by rw [eta_unit x h]; norm_num) ht.le
end FctCube10.S2
end
section
-- C10EvenFiveDual
namespace FctCube10.PureCubic.Five
abbrev F := ZMod 5
abbrev R := ZMod 25
abbrev V (S : Type) := S × S × S × S × S × S
def form {S : Type} [CommRing S] (u x : V S) : S :=
  u.1*x.1 + u.2.1*x.2.1 + u.2.2.1*x.2.2.1 +
    u.2.2.2.1*x.2.2.2.1 + u.2.2.2.2.1*x.2.2.2.2.1 +
    u.2.2.2.2.2*x.2.2.2.2.2
def InRows {S : Type} [CommRing S] (x y z v : V S) : Prop :=
  ∃ i j k : S, v=i • x + j • y + k • z
theorem excluded {S : Type} [CommRing S] (L : V S) {x y z v : V S}
    (hx : form L x=0) (hy : form L y=0) (hz : form L z=0)
    (hv : form L v≠0) : ¬ InRows x y z v := by
  rintro ⟨i,j,k,rfl⟩
  apply hv
  have H : form L (i • x + j • y + k • z) =
      i*form L x + j*form L y + k*form L z := by
    simp only [form,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [H,hx,hy,hz];ring
def quad (a b c d : F) : V F := (a,b,c,d,0,0)
def negTwo := InRows (quad 4 4 2 0) 0 0
def zeroCase := InRows (quad 3 0 4 0) (quad 2 2 3 0) 0
def posOne := InRows (quad 1 4 4 1) (quad 1 2 4 1) (quad 3 1 0 0)
def posTwo := InRows (0 : V F) 0 0
def negOne := InRows ((14,1,5,0,15,0):V R) (12,24,22,24,21,24) (15,18,15,22,1,19)
def negOneMod := InRows ((14,1,5,0,15,0):V F) (12,24,22,24,21,24) (15,18,15,22,1,19)
def det3 (a b c d e f g h i : F) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
theorem unit_minors :
    (4:F)≠0 ∧ (3*2-0*2:F)≠0 ∧ det3 1 4 4 1 2 4 3 1 0 ≠ 0 ∧
    det3 14 1 5 12 24 22 15 18 15 ≠ 0 := by decide +kernel
theorem negTwo_tests : ¬negTwo (quad 4 3 0 3) ∧ ¬negTwo (quad 1 0 2 0) := by
  constructor <;> apply excluded (quad 0 1 3 0) <;> decide +kernel
theorem zero_tests : ¬zeroCase (quad 0 2 0 3) ∧ ¬zeroCase (quad 1 2 4 3) ∧
    ¬zeroCase (quad 4 0 3 0) := by
  refine ⟨?_,?_,?_⟩ <;> apply excluded (quad 1 2 3 0) <;> decide +kernel
theorem posOne_tests : ¬posOne (quad 3 3 3 4) ∧ ¬posOne (quad 2 1 4 2) := by
  constructor <;> apply excluded (quad 0 0 1 1) <;> decide +kernel
theorem posTwo_test : ¬posTwo (quad 4 0 3 0) := by
  apply excluded (quad 0 0 1 0) <;> decide +kernel
theorem negOne_tangent : ¬negOneMod (3,4,1,0,4,1) := by
  apply excluded ((12,7,2,0,1,2):V F) <;> decide +kernel
def negOneLift (i : R) : V R :=
  (4+20*i,8+15*i,22+20*i,8+20*i,13+20*i,12+10*i)
theorem last_value (i : R) :
    form (12,7,2,0,1,2) (negOneLift i)=10 := by
  exact (show ∀ j:R, form (12,7,2,0,1,2) (negOneLift j)=10 by decide +kernel) i
theorem negOne_extra (i : R) : ¬negOne (negOneLift i) := by
  apply excluded ((12,7,2,0,1,2):V R)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [last_value];decide
end FctCube10.PureCubic.Five
end
section
-- C10EvenFiveRank
namespace FctCube10.PureCubic.Five
open Module Matrix
variable {G : Type*} {L O S : Type} [AddCommGroup G] [Module.Finite ℤ G]
  [Field L] [CharZero L] [CommRing O] [CommRing S] {n : ℕ}
set_option maxHeartbeats 1200000 in
theorem reduced_det_zero (h : finrank ℤ G ≤ n) (l : G →+ (Fin (n+1) → L))
    (g : Fin (n+1) → G) (u : Fin (n+1) → L) (hu : ∀ i, u i ≠ 0)
    (ι : O →+* L) (hι : Function.Injective ι) (ρ : O →+* S)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) O)
    (hm : ∀ i j, l (g i) j = u i * ι (M i j)) : (ρ.mapMatrix M).det = 0 := by
  rw [← RingHom.map_det]
  suffices M.det=0 by rw [this,map_zero]
  by_contra hh
  have h' : (ι.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ hι).mpr hh
  let N := Matrix.of (fun i j => u i * (ι.mapMatrix M) i j)
  have hN : N.det ≠ 0 := by
    rw [show N = Matrix.of (fun i j => u i * (ι.mapMatrix M) i j) by rfl,det_mul_column]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hu i)) h'
  have he : l.toIntLinearMap ∘ g=N.row := by
    funext i j
    exact hm i j
  have hi : Function.Injective (fun z : ℤ => z • (1:L)) := by
    simpa only [zsmul_eq_mul,mul_one] using (Int.cast_injective (α:=L))
  have hk : LinearIndependent ℤ g := by
    apply LinearIndependent.of_comp l.toIntLinearMap
    rw [he]
    exact LinearIndependent.restrict_scalars hi
      (Matrix.linearIndependent_rows_of_det_ne_zero hN)
  have ht := hk.fintype_card_le_finrank
  rw [Fintype.card_fin] at ht
  omega
set_option maxHeartbeats 1200000 in
structure Lifted (ι : O →+* L) (ρ : O →+* S) (l : G →+ V L)
    (g : G) (w : V S) : Prop where
  data : ∃ (u : L) (t : V O), u≠0 ∧
    l g = u • (ι t.1, ι t.2.1, ι t.2.2.1, ι t.2.2.2.1, ι t.2.2.2.2.1, ι t.2.2.2.2.2) ∧
    w = (ρ t.1, ρ t.2.1, ρ t.2.2.1, ρ t.2.2.2.1, ρ t.2.2.2.2.1, ρ t.2.2.2.2.2)
set_option maxHeartbeats 1200000 in
def coord {T : Type} [Zero T] (v : V T) : ℕ → T
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | _ => 0
set_option maxHeartbeats 1200000 in
def testrow {T : Type} [CommRing T] (d : V ℤ) (x : V T) : Fin (n+1) → T :=
  Fin.cons (form (d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2.1,d.2.2.2.2.2) x)
    (fun i : Fin n => coord x i.val)
set_option maxHeartbeats 1200000 in
def testHom {T : Type} [CommRing T] (d : V ℤ) : V T →+ (Fin (n+1) → T) where
  toFun := testrow d
  map_zero' := by
    ext j;cases j using Fin.cases with
    | zero => simp [testrow,form]
    | succ i =>
       simp [testrow]
       unfold coord;split <;> rfl
  map_add' := by
    intro x y;ext j;cases j using Fin.cases with
    | zero => simp [testrow,form];ring
    | succ i =>
       simp [testrow]
       unfold coord;split <;> simp
set_option maxHeartbeats 1200000 in
theorem test_map {T U : Type} [CommRing T] [CommRing U] (d : V ℤ)
    (φ : T →+* U) (t : V T) (u : U) (j : Fin (n+1)) :
    testrow d (u • (φ t.1, φ t.2.1, φ t.2.2.1, φ t.2.2.2.1, φ t.2.2.2.2.1, φ t.2.2.2.2.2)) j =
      u * φ (testrow d t j) := by
  cases j using Fin.cases with
  | zero => simp [testrow,form];ring
  | succ i =>
     simp [testrow]
     unfold coord;split <;> simp
set_option maxHeartbeats 1200000 in
theorem rank_exclusion (h : finrank ℤ G ≤ n)
    (ι : O →+* L) (hι : Function.Injective ι) (ρ : O →+* S)
    (l : G →+ V L) (d : V ℤ) (g : Fin (n+1) → G) (W : Fin (n+1) → V S)
    (hg : ∀ i, Lifted ι ρ l (g i) (W i))
    (hv : (Matrix.of (fun i => testrow (n:=n) d (W i))).det ≠ 0) : False := by
  choose u t hu ht hw using fun i => (hg i).data
  let M : Matrix (Fin (n+1)) (Fin (n+1)) O := Matrix.of fun i => testrow d (t i)
  have hd := reduced_det_zero h ((testHom d).comp l) g u hu ι hι ρ M (by
    intro i j
    change testrow d (l (g i)) j = _
    rw [ht i]
    exact test_map d ι (t i) (u i) j)
  have he : ρ.mapMatrix M = Matrix.of (fun i => testrow (n:=n) d (W i)) := by
    ext i j
    rw [RingHom.mapMatrix_apply,Matrix.map_apply, Matrix.of_apply, hw i]
    simpa only [M,Matrix.of_apply,one_smul,one_mul] using (test_map d ρ (t i) 1 j).symm
  exact hv (he ▸ hd)
end FctCube10.PureCubic.Five
namespace FctCube10.PureCubic.Five
open Matrix Module
variable {G : Type*} [AddCommGroup G] [Module.Finite ℤ G]
  {L O S : Type} [Field L] [CharZero L] [CommRing O] [CommRing S]
  {n : ℕ}
set_option maxHeartbeats 1200000 in
def block (d : V ℤ) (W : Fin (n+1) → V S) :=
  Matrix.of (fun i => testrow (n:=n) d (W i))
set_option maxHeartbeats 1200000 in
theorem det_step (d : V ℤ) (W : Fin (n+1) → V S)
    (hz : ∀ i : Fin n, testrow (n:=n) d (W i.succ) 0 = 0) :
    (block d W).det = testrow (n:=n) d (W 0) 0 *
      (Matrix.of (fun i j : Fin n => coord (W i.succ) j.val)).det := by
  have he : (block d W).submatrix Fin.succ Fin.succ =
      Matrix.of (fun i j : Fin n => coord (W i.succ) j.val) := by
    ext i j
    simp [block,testrow]
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ,Fin.succAbove_zero,he]
  simp only [block, Matrix.of_apply, hz, mul_zero,zero_mul,Finset.sum_const_zero,add_zero,
      Fin.val_zero,pow_zero,one_mul]
set_option maxHeartbeats 1200000 in
def B₁ (v : V R) : Fin 4 → V R :=
  ![v,(14,1,5,0,15,0),(12,24,22,24,21,24),(15,18,15,22,1,19)]
set_option maxHeartbeats 1200000 in
def d₁ : V ℤ := (12,7,2,0,1,2)
set_option maxHeartbeats 1200000 in
theorem det_bad_lift (i : R) : (block d₁ (B₁ (negOneLift i))).det ≠ 0 := by
  rw [det_step _ _ (by intro j;fin_cases j <;> decide +kernel +revert)]
  have hv : testrow (n:=3) d₁ (B₁ (negOneLift i) 0) 0 = 10 := by
    simpa [d₁,B₁,testrow] using last_value i
  rw [hv,det_fin_three]
  decide +kernel +revert
end FctCube10.PureCubic.Five
namespace FctCube10.PureCubic.Five
open Matrix Module
set_option maxHeartbeats 1500000 in
def Bm₁ (v : V F) : Fin 4 → V F :=
  ![v,(14,1,5,0,15,0),(12,24,22,24,21,24),(15,18,15,22,1,19)]
set_option maxHeartbeats 1500000 in
def Bm₂ (v : V F) : Fin 2 → V F := ![v,quad 4 4 2 0]
set_option maxHeartbeats 1500000 in
def B₀ (v : V F) : Fin 3 → V F := ![v,quad 3 0 4 0,quad 2 2 3 0]
set_option maxHeartbeats 1500000 in
def Bp₁ (v : V F) : Fin 4 → V F := ![v,quad 1 4 4 1,quad 1 2 4 1,quad 3 1 0 0]
set_option maxHeartbeats 1500000 in
def Bp₂ (v : V F) : Fin 1 → V F := ![v]
set_option maxHeartbeats 1500000 in
def dm₂ : V ℤ := (0,1,3,0,0,0)
set_option maxHeartbeats 1500000 in
def d₀ : V ℤ := (1,2,3,0,0,0)
set_option maxHeartbeats 1500000 in
def dp₁ : V ℤ := (0,0,1,1,0,0)
set_option maxHeartbeats 1500000 in
def dp₂ : V ℤ := (0,0,1,0,0,0)
set_option maxHeartbeats 1500000 in
theorem det_bad_tangent : (block d₁ (Bm₁ (3,4,1,0,4,1))).det ≠ 0 := by
  rw [det_step _ _ (by decide +kernel),det_fin_three]
  decide +kernel
set_option maxHeartbeats 1500000 in
theorem det_minus : (block dm₂ (Bm₂ (quad 4 3 0 3))).det ≠ 0 ∧
    (block dm₂ (Bm₂ (quad 1 0 2 0))).det ≠ 0 := by
  constructor <;> rw [det_fin_two] <;> decide +kernel
set_option maxHeartbeats 1500000 in
theorem det_zeroCase : (block d₀ (B₀ (quad 0 2 0 3))).det ≠ 0 ∧
    (block d₀ (B₀ (quad 1 2 4 3))).det ≠ 0 ∧ (block d₀ (B₀ (quad 4 0 3 0))).det ≠ 0 := by
  refine ⟨?_,?_,?_⟩ <;> rw [det_fin_three] <;> decide +kernel
set_option maxHeartbeats 1500000 in
theorem det_plus : (block dp₁ (Bp₁ (quad 3 3 3 4))).det ≠ 0 ∧
    (block dp₁ (Bp₁ (quad 2 1 4 2))).det ≠ 0 := by
  constructor <;> rw [det_step _ _ (by decide +kernel),det_fin_three] <;> decide +kernel
set_option maxHeartbeats 1500000 in
theorem det_empty : (block dp₂ (Bp₂ (quad 4 0 3 0))).det ≠ 0 := by
  rw [det_fin_one];decide +kernel
end FctCube10.PureCubic.Five
end
