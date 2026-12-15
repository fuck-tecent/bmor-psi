import Conjectures.Goldbach.Anon16Fermat5p17.BTwist
import Conjectures.Goldbach.Anon16Fermat5p17.BClass
import Conjectures.Goldbach.Anon16Fermat5p17.BPrimary

section
noncomputable section
namespace F517Real

def Kap : R := lam^7-7*lam^6+26*lam^5-55*lam^4+66*lam^3-42*lam^2+12*lam-1

def Q (b d : R) : R :=
  b^8+12*lam*b^7*d+42*lam^2*b^6*d^2+66*lam^3*b^5*d^3+55*lam^4*b^4*d^4+
  26*lam^5*b^3*d^5+7*lam^6*b^2*d^6+lam^7*b*d^7+Kap*d^8

def D (c : R) : R :=
  -8*c^7+84*lam*c^6-252*lam^2*c^5+330*lam^3*c^4-220*lam^4*c^3+
  78*lam^5*c^2-14*lam^6*c+lam^7

theorem Q_id (b d : R) : H b (lam*d)=17*Q b d := by
  unfold H Q Kap
  linear_combination d^8*lam_eq

theorem Q_coprime {b d z : R} (hc : IsCoprime z b) (hd : z ∣ d) :
    IsCoprime z (Q b d) := by
  obtain ⟨e,rfl⟩ := hd
  rw [show Q b (z*e)=b^8+z*(e*(12*lam*b^7+42*lam^2*b^6*(z*e)+66*lam^3*b^5*(z*e)^2+
      55*lam^4*b^4*(z*e)^3+26*lam^5*b^3*(z*e)^4+7*lam^6*b^2*(z*e)^5+
      lam^7*b*(z*e)^6+Kap*(z*e)^7)) by unfold Q; ring]
  exact hc.pow_right.add_mul_left_right _

def c2 : R := lam^7-13*lam^6+67*lam^5-174*lam^4+239*lam^3-166*lam^2+50*lam-4

theorem c2inv : c2*(4-lam)=1 := by unfold c2; linear_combination -lam_eq

theorem c2diff : IsUnit (1-c2) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨-lam^7+14*lam^6-77*lam^5+211*lam^4-302*lam^3+216*lam^2-66*lam+7,?_⟩
  unfold c2
  linear_combination (lam^6-10*lam^5+37*lam^4-63*lam^3+50*lam^2-16*lam+2)*lam_eq

theorem Q_root1 : Q (-1) 1=0 ∧ IsUnit (D 1) := by
  constructor
  · unfold Q Kap; ring
  · apply isUnit_iff_exists_inv.mpr
    refine ⟨lam^7-15*lam^6+90*lam^5-275*lam^4+450*lam^3-378*lam^2+140*lam-15,?_⟩
    unfold D
    linear_combination (lam^6-12*lam^5+55*lam^4-120*lam^3+126*lam^2-56*lam+7)*lam_eq

private theorem c2prod (i j : ℕ) :
    c2^i*(4-lam)^(i+j)=(4-lam)^j := by
  rw [pow_add,←mul_assoc,←mul_pow,c2inv,one_pow,one_mul]

set_option maxHeartbeats 1500000 in
theorem Q_root2 : Q (-c2) 1=0 ∧ IsUnit (D c2) := by
  have h : 4-lam ≠ 0 := fun hh => one_ne_zero (by rw [← c2inv,hh,mul_zero])
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero 8 h)
    have hs : Q (-c2) 1*(4-lam)^8 = 1-12*lam*(4-lam)+42*lam^2*(4-lam)^2-
        66*lam^3*(4-lam)^3+55*lam^4*(4-lam)^4-26*lam^5*(4-lam)^5+
        7*lam^6*(4-lam)^6-lam^7*(4-lam)^7+Kap*(4-lam)^8 := by
      unfold Q
      linear_combination c2prod 8 0 - 12*lam*c2prod 7 1 + 42*lam^2*c2prod 6 2 -
        66*lam^3*c2prod 5 3 + 55*lam^4*c2prod 4 4 - 26*lam^5*c2prod 3 5 +
        7*lam^6*c2prod 2 6 - lam^7*c2prod 1 7
    rw [hs,zero_mul]
    unfold Kap
    linear_combination (lam^7-21*lam^6+194*lam^5-1025*lam^4+3346*lam^3-6734*lam^2+7708*lam-3855)*lam_eq
  · apply isUnit_iff_exists_inv.mpr
    refine ⟨(4-lam)^7*(2-lam),?_⟩
    have hs : D c2*(4-lam)^7 = -8+84*lam*(4-lam)-252*lam^2*(4-lam)^2+
        330*lam^3*(4-lam)^3-220*lam^4*(4-lam)^4+78*lam^5*(4-lam)^5-
        14*lam^6*(4-lam)^6+lam^7*(4-lam)^7 := by
      unfold D
      linear_combination -8*c2prod 7 0 + 84*lam*c2prod 6 1 - 252*lam^2*c2prod 5 2 +
        330*lam^3*c2prod 4 3 - 220*lam^4*c2prod 3 4 + 78*lam^5*c2prod 2 5 -
        14*lam^6*c2prod 1 6
    rw [←mul_assoc,hs]
    linear_combination (lam^7-13*lam^6+66*lam^5-165*lam^4+210*lam^3-126*lam^2+28*lam-1)*lam_eq

set_option maxHeartbeats 2500000 in
theorem Q_factor {b d c : R} (hc : Q (-c) 1=0 ∧ IsUnit (D c)) (hb : IsCoprime b d) :
    ∃ z : R, Q b d = (b+c*d)*z ∧ IsCoprime (b+c*d) z := by
  let t := b+c*d
  let w := t^6 +
    (-8*c+12*lam)*t^5*d +
    (28*c^2-84*lam*c+42*lam^2)*t^4*d^2 +
    (-56*c^3+252*lam*c^2-252*lam^2*c+66*lam^3)*t^3*d^3 +
    (70*c^4-420*lam*c^3+630*lam^2*c^2-330*lam^3*c+55*lam^4)*t^2*d^4 +
    (-56*c^5+420*lam*c^4-840*lam^2*c^3+660*lam^3*c^2-220*lam^4*c+26*lam^5)*t*d^5 +
    (28*c^6-252*lam*c^5+630*lam^2*c^4-660*lam^3*c^3+330*lam^4*c^2-78*lam^5*c+7*lam^6)*d^6
  refine ⟨D c*d^7+t*w,?_,?_⟩
  · have h0 := hc.1
    unfold w t Q D
    unfold Q at h0
    linear_combination d^8*h0
  · have h1 : IsCoprime t d := hb.add_mul_right_left _
    have h2 : IsCoprime t (D c) := by
      obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hc.2
      exact ⟨0,v,by rw [zero_mul,zero_add,mul_comm,hv]⟩
    exact (h2.mul_right h1.pow_right).add_mul_left_right _

theorem Q_extract {b d z : R} (hb : IsCoprime b d) (hz : Associated (z^17) (Q b d))
    {c : R} (hc : Q (-c) 1=0 ∧ IsUnit (D c)) : ∃ x : R, Associated (x^17) (b+c*d) := by
  let _ := pid
  obtain ⟨k,hk,hcp⟩ := Q_factor hc hb
  rw [hk] at hz
  exact exists_associated_pow_of_associated_pow_mul hcp hz

end F517Real
end
end

section
noncomputable section
namespace F517Real

theorem ratio_power {x y u : R} (hu : IsUnit u) (hx : ¬lam ∣ x^17)
    (he : (17:R) ∣ x^17*u-y^17) : ∃ v : R, u=v^17 := by
  obtain ⟨m,hm⟩ := Digits.rational_pow x
  obtain ⟨n,hn⟩ := Digits.rational_pow y
  have hcm : IsCoprime (17:ℤ) m := by
    apply p17.coprime_iff_not_dvd.mpr
    intro h
    exact hx ((dvd_sub_left ((lam_dvd_iff m).mpr h)).mp
      ((dvd_pow_self lam (by decide : 8 ≠ 0)).trans hm))
  obtain ⟨a,b,hb⟩ := hcm
  have hbi : (a:R)*17+(b:R)*m=1 := by exact_mod_cast hb
  obtain ⟨r,hr⟩ := lam_ramified.symm.dvd.trans hm
  obtain ⟨s,hs⟩ := lam_ramified.symm.dvd.trans hn
  obtain ⟨t,ht⟩ := he
  apply primary hu
  refine ⟨b*n, a*u+b*(t-r*u+s), ?_⟩
  rw [Int.cast_mul]
  linear_combination -u*hbi + b*(ht-u*hr+hs)

theorem split_pair {b d z : R} (hb : IsCoprime b d) (hd : (17:R) ∣ d)
    (hz : Associated (z^17) (Q b d)) :
    ∃ A B : R, IsCoprime A B ∧ Associated d (A^17-B^17) := by
  obtain ⟨x,ε,hx⟩ := Q_extract hb hz Q_root1
  obtain ⟨y,η,hy⟩ := Q_extract hb hz Q_root2
  rw [one_mul] at hx
  have hbd : IsCoprime (b+d) d := by simpa using hb.add_mul_right_left 1
  have hld : lam ∣ d :=
    (dvd_pow_self lam (by decide : 8 ≠ 0)).trans (lam_ramified.dvd.trans hd)
  have hnx : ¬ lam ∣ x^17 := by
    intro hh
    apply lam_prime.not_isUnit
    exact hbd.isUnit_of_dvd' (by rw [←hx]; exact dvd_mul_of_dvd_left hh _) hld
  let u := (ε:R)*(↑η⁻¹:R)
  have hu : IsUnit u := ε.isUnit.mul (η⁻¹).isUnit
  have hxx : x^17*u=(b+d)*(↑η⁻¹:R) := by rw [←hx,mul_assoc]
  have hyy : y^17=(b+c2*d)*(↑η⁻¹:R) := by rw [←hy,mul_assoc,η.mul_inv,mul_one]
  have he : x^17*u-y^17=d*((1-c2)*(↑η⁻¹:R)) := by rw [hxx,hyy]; ring
  obtain ⟨v,hv⟩ := ratio_power (y:=y) hu hnx (by rw [he];exact dvd_mul_of_dvd_left hd _)
  refine ⟨x*v,y,?_,?_⟩
  · have hcp : IsCoprime (b+d) ((1-c2)*d) :=
      (isCoprime_mul_unit_left_right c2diff _ _).mpr hbd
    have hc : IsCoprime (b+d) (b+c2*d) := by
      rw [show b+c2*d=(b+d)-(1-c2)*d by ring]
      simpa [sub_eq_add_neg] using hcp.neg_right.mul_add_left_right 1
    have h' := (isCoprime_mul_unit_right (η⁻¹).isUnit _ _).mpr hc
    rw [←hxx,←hyy,hv,←mul_pow] at h'
    exact (h'.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide : 17 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self _ (by decide : 17 ≠ 0))
  · rw [mul_pow,←hv,he]
    exact ⟨(c2diff.mul (η⁻¹).isUnit).unit,rfl⟩

end F517Real
end
end

section
noncomputable section
namespace F517Real

/-- The unresolved prime factors can lie above 5 or 17. -/
def Supported (m : R) : Prop := ∃ n : ℕ, m ∣ (5*lam)^n

theorem Supported.mul {m t : R} (hm : Supported m) (ht : Supported t) :
    Supported (m*t) := by
  obtain ⟨i,hi⟩ := hm
  obtain ⟨j,hj⟩ := ht
  exact ⟨i+j,by rw [pow_add];exact mul_dvd_mul hi hj⟩

theorem Supported.pow {m : R} (hm : Supported m) (n : ℕ) : Supported (m^n) := by
  obtain ⟨i,hi⟩ := hm
  exact ⟨i*n,by rw [pow_mul]; exact pow_dvd_pow_of_dvd hi _⟩

theorem support_lam : Supported lam := ⟨1,by rw [pow_one]; exact dvd_mul_left _ _⟩
theorem support17 : Supported 17 :=
  ⟨8,lam_ramified.symm.dvd.trans (pow_dvd_pow_of_dvd (dvd_mul_left lam 5) _)⟩

theorem Supported.coprime {m z : R} (hm : Supported m)
    (h5 : IsCoprime 5 z) (hl : IsCoprime lam z) : IsCoprime m z := by
  obtain ⟨n,hn⟩ := hm
  exact (h5.mul_left hl).pow_left.of_isCoprime_of_dvd_left hn

def Almost (x : R) : Prop := ∃ m z : R, Supported m ∧ Associated (z^17) (x*m)

theorem almost_split {q a b d : R} (h5 : (5:R) ∣ q) (hl : lam ∣ q)
    (hb : IsCoprime q b) (hd : q ∣ d) (he : lam*d=a*q^2)
    (h : Almost (q*H b (a*q^2))) :
    Almost q ∧ ∃ z : R, Associated (z^17) (Q b d) := by
  let _ := pid
  obtain ⟨m,z,hm,hz⟩ := h
  have hs := support17.mul hm
  have hq := Q_coprime hb hd
  have hc : IsCoprime (q*(17*m)) (Q b d) :=
    hq.mul_left (hs.coprime (hq.of_isCoprime_of_dvd_left h5)
      (hq.of_isCoprime_of_dvd_left hl))
  rw [←he,Q_id,show q*(17*Q b d)*m=q*(17*m)*Q b d by ring] at hz
  obtain ⟨w,hw⟩ := exists_associated_pow_of_associated_pow_mul hc hz
  rw [mul_comm (q*(17*m))] at hz
  exact ⟨⟨17*m,w,hs,hw⟩,exists_associated_pow_of_associated_pow_mul hc.symm hz⟩

theorem almost_next {q a d z : R} (ha : a=1 ∨ a=5)
    (he : lam*d=a*q^2) (hq : Almost q) (hz : Associated d z) : Almost z := by
  obtain ⟨m,w,hm,hw⟩ := hq
  have hs : Supported a := by
    rcases ha with rfl|rfl
    · exact ⟨0,one_dvd _⟩
    · exact ⟨1,by rw [pow_one]; exact dvd_mul_right _ _⟩
  refine ⟨lam*(a^16*m^2),a*w^2,support_lam.mul ((hs.pow _).mul (hm.pow _)),?_⟩
  apply Associated.trans _ (hz.mul_right _)
  rw [show d*(lam*(a^16*m^2))=a^17*(q*m)^2 by
    linear_combination (a^16*m^2)*he]
  rw [mul_pow,←pow_mul w,mul_comm (2:ℕ) 17,pow_mul]
  exact hw.pow_pow.mul_left _

theorem diff_coprime {x y : R} (hc : IsCoprime x y) : IsCoprime (x-y) (x*y) := by
  have h1 : IsCoprime (x-y) x := by simpa [sub_eq_add_neg] using hc.symm.neg_left.mul_add_right_left 1
  have h2 : IsCoprime (x-y) y := by simpa [sub_eq_add_neg] using hc.add_mul_right_left (-1)
  exact h1.mul_right h2

theorem diff_lam {x y : R} (hc : IsCoprime x y) (hl : lam^17 ∣ x^17-y^17) :
    lam^9 ∣ x-y := by
  rw [←H_diff] at hl
  have h1 : lam ∣ x-y := by
    rcases lam_prime.dvd_or_dvd ((dvd_pow_self lam (by decide : 17 ≠ 0)).trans hl) with h|h
    · exact h
    have h17 : lam ∣ (17:R) := (dvd_pow_self lam (by decide : 8 ≠ 0)).trans lam_ramified.dvd
    let b := x*y
    let t := (x-y)^2
    let c := b^8+12*b^7*t+42*b^6*t^2+66*b^5*t^3+55*b^4*t^4+26*b^3*t^5+7*b^2*t^6+b*t^7
    have he : H b t = t^8+17*c := by unfold H c; ring
    change lam ∣ H b t at h
    rw [he] at h
    have h2 : lam ∣ t^8 := (dvd_add_left (dvd_mul_of_dvd_left h17 c)).mp h
    exact lam_prime.dvd_of_dvd_pow (lam_prime.dvd_of_dvd_pow h2)
  obtain ⟨e,he⟩ := h1
  have ht : lam*(lam*e^2)=(x-y)^2 := by rw [he];ring
  have hp := Q_coprime ((diff_coprime hc).of_isCoprime_of_dvd_left ⟨e,he⟩)
    (dvd_mul_right lam (e^2))
  rw [←ht,Q_id] at hl
  have h2 : (17:R)*lam^9 ∣ 17*((x-y)*Q (x*y) (lam*e^2)) := by
    rw [show 17*((x-y)*Q (x*y) (lam*e^2))=(x-y)*(17*Q (x*y) (lam*e^2)) by ring]
    exact (mul_dvd_mul lam_ramified.symm.dvd (dvd_refl (lam^9))).trans
      (by rw [← pow_add]; exact hl)
  exact hp.pow_left.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left (by norm_num : (17:R) ≠ 0)).mp h2)

structure Datum (q b a : R) : Prop where
  nz : q ≠ 0
  c : a=1 ∨ a=5
  cp : IsCoprime q b
  five : (5:R) ∣ q
  ram : lam^9 ∣ q
  prod : Almost (q*H b (a*q^2))

theorem Datum.step {q b a : R} (h : Datum q b a) :
    ∃ d x y : R, lam*d=a*q^2 ∧ Associated d (x^17-y^17) ∧ Datum (x-y) (x*y) 1 := by
  obtain ⟨t,ht⟩ := h.ram
  let d := a*lam^17*t^2
  have he : lam*d=a*q^2 := by unfold d; rw [ht];ring
  have hd : q ∣ d := ⟨a*lam^8*t,by unfold d; rw [ht];ring⟩
  have hd17 : lam^17 ∣ d := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd' : (17:R) ∣ d := lam_ramified.symm.dvd.trans ((pow_dvd_pow _ (by decide : 8 ≤ 17)).trans hd17)
  have hld : lam ∣ q := (dvd_pow_self lam (by decide : 9 ≠ 0)).trans h.ram
  obtain ⟨hq,z,hz⟩ := almost_split h.five hld h.cp hd he h.prod
  have ha : a ∣ q := h.c.elim (fun e => e.symm ▸ one_dvd q) (fun e => e.symm ▸ h.five)
  have htb : IsCoprime b t := h.cp.symm.of_isCoprime_of_dvd_right
    (show t ∣ q by rw [ht]; exact dvd_mul_left _ _)
  have hdb : IsCoprime b d :=
    ((h.cp.symm.of_isCoprime_of_dvd_right ha).mul_right
      (h.cp.symm.of_isCoprime_of_dvd_right hld).pow_right).mul_right htb.pow_right
  obtain ⟨x,y,hc,hxy⟩ := split_pair hdb hd' hz
  have hd0 : d ≠ 0 := by
    intro h0
    have han := ne_zero_of_dvd_ne_zero h.nz ha
    exact (mul_ne_zero han (pow_ne_zero 2 h.nz)) (he.symm.trans (by rw [h0,mul_zero]))
  have hn : x-y ≠ 0 := by
    intro h1
    rw [sub_eq_zero.mp h1,sub_self] at hxy
    exact hd0 ((associated_zero_iff_eq_zero d).mp hxy)
  have h5 : (5:R) ∣ x-y := by
    apply (five_coprime hc).dvd_of_dvd_mul_right
    rw [H_diff]
    exact (h.five.trans hd).trans hxy.dvd
  refine ⟨d,x,y,he,hxy,hn,Or.inl rfl,diff_coprime hc,h5,diff_lam hc (hd17.trans hxy.dvd),?_⟩
  rw [one_mul,H_diff]
  exact almost_next h.c he hq hxy

end F517Real
end
end

section
noncomputable section

namespace F517Real

theorem descent {q b a : R} (h : Datum q b a) : False := by
  classical
  induction q using WellFounded.induction (measure ht).wf generalizing b a with
  | h q ih =>
    obtain ⟨d,x,y,hd,he,h'⟩ := h.step
    exact ih _ (ht_descend h.nz h.ram h.c hd he) h'

open Fermat517 F517Twist

theorem noRamified : NoRamified := by
  apply from_D_integral
  intro u b v w hd
  obtain ⟨q,hq⟩ := to_lucas hd
  obtain ⟨hc,h5,h17⟩ := q17 hd hq
  have hqn : q ≠ 0 := by
    intro e
    have hu := hd.nz
    rw [e,zero_mul] at hq
    exact (by positivity : (5:ℤ)^31*u^34 ≠ 0) hq.symm
  have he : (q:R)*H (b:R) (5*(q:R)^2) = (5:R)^31*(u:R)^34 := by
    simpa only [H,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using
      congrArg (fun z : ℤ => (z:R)) hq
  have hc' : IsCoprime (q:R) (b:R) := hc.map (Int.castRingHom R)
  have h5' : (5:R) ∣ (q:R) := by simpa only [map_ofNat, Int.coe_castRingHom] using map_dvd (Int.castRingHom R) h5
  have h17' : (17:R)^2 ∣ (q:R) := by
    simpa only [map_pow,map_ofNat, Int.coe_castRingHom] using map_dvd (Int.castRingHom R) h17
  have hl : lam^9 ∣ (q:R) := by
    apply dvd_trans _ h17'
    apply dvd_trans _ (pow_dvd_pow_of_dvd lam_ramified.dvd 2)
    rw [←pow_mul]
    exact pow_dvd_pow _ (by decide)
  apply descent (q:=q) (b:=b) (a:=5)
  refine ⟨by exact_mod_cast hqn,Or.inr rfl,hc',h5',hl,?_⟩
  have hs : Supported 5 := ⟨1,by rw [pow_one];exact dvd_mul_right _ _⟩
  refine ⟨5^3,(5*u:R)^2,hs.pow _,?_⟩
  rw [he]
  apply Associated.of_eq
  ring

end F517Real

namespace Fermat517

theorem from_C17 (hC : ∀ x y : ℚ, 5*y^2=4*x^17+1 → x=1) :
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
      x*y*z ≠ 0 → x^5+y^5 ≠ z^17 :=
  from_C17_and_branch
    (fun u v hv => hC u (v/5) (by linear_combination hv / 5))
    F517Real.noRamified

end Fermat517
end
end
