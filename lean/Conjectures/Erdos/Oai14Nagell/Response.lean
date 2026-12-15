import Conjectures.Erdos.Oai14Nagell.Order
import Conjectures.Erdos.Oai14Nagell.Dual
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Conjectures.Erdos.Oai14Nagell.Frame
import Mathlib.Analysis.Complex.Basic

noncomputable section

namespace NagellFive.Fifth

open scoped ComplexConjugate

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] (F : Fifth R)

def norm4 (a : R) : R := (a*F.c a)*F.s (a*F.c a)

def leftTerm (a : R) : R := a*F.c a*(F.s (F.c a))^3

def midTerm (a : R) : R := a^2*(F.s a)^2*F.s (F.c a)

def rightTerm (a : R) : R := F.z^2*(F.c a)^2*(F.s a)^3

def testTerm (a : R) (j k : ℕ) : R :=
  F.z^j * F.midTerm a + F.z^k*(F.z^(4*j)*F.rightTerm a) - (1+F.z^k)*F.leftTerm a

lemma testTerm_mod (a : R) (j k : ℕ) : F.toFive (F.testTerm a j k) = 0 := by
  simp [testTerm,leftTerm,midTerm,rightTerm]
  ring

lemma norm4_mul (a b : R) : F.norm4 (a*b)=F.norm4 a * F.norm4 b := by
  simp only [norm4,map_mul]
  ring

lemma norm4_pow (a : R) (n : ℕ) : F.norm4 (a^n)=F.norm4 a ^ n := by
  simp only [norm4,map_mul,map_pow,mul_pow]

lemma norm4_s (a : R) : F.norm4 (F.s a) = F.norm4 a := by
  unfold norm4
  rw [←F.sc,←map_mul,F.ss,map_mul F.c,F.cc]
  ring

lemma norm4_c (a : R) : F.norm4 (F.c a) = F.norm4 a := by rw [←F.ss,F.norm4_s,F.norm4_s]

lemma norm4_shift (x : R) (fix : F.s x=x) :
    F.norm4 (x-F.z) = 1+x+x^2+x^3+x^4 := by
  have fc : F.c x=x := by rw [←F.ss,fix,fix]
  rw [norm4,map_sub,fc,map_mul F.s,map_sub F.s,map_sub F.s,fix,F.s_z,F.sc_z,F.c_z]
  rw [←F.fifth_product]
  ring

lemma norm_left {x : ℕ} {a : R} (e : (x:R)-F.z= -(1+F.z)*a^5) :
    F.norm4 (F.leftTerm a)=1+(x:R)+(x:R)^2+(x:R)^3+(x:R)^4 := by
  have ε : F.norm4 (-(1+F.z))=1 := by
    rw [show -(1+F.z)= -1-F.z by ring,F.norm4_shift _ (by simp)]
    ring
  have h := F.norm4_shift (x:R) (map_natCast _ _)
  rw [e,F.norm4_mul,ε,one_mul,F.norm4_pow] at h
  rw [leftTerm,F.norm4_mul,F.norm4_mul,F.norm4_pow,F.norm4_s,F.norm4_c,←h]
  ring


lemma phase_complex {z : ℂ} (h : z^5=1) : z^4=conj z := by
  have hn := Complex.norm_eq_one_of_pow_eq_one h (by decide : 5≠0)
  have nz : z ≠ 0 := by intro e; rw [e,norm_zero] at hn; exact zero_ne_one hn
  apply mul_left_cancel₀ nz
  rw [← pow_succ',h,Complex.mul_conj',hn]
  norm_num

lemma complex_compat (f : R →+* ℂ) (a : R) : f (F.c a)=conj (f a) := by
  refine F.map_eq (f:=f.comp F.c) (g:=(starRingEnd ℂ).comp f) ?_ a
  change f (F.c F.z)=conj (f F.z)
  rw [F.c_z,map_pow]
  exact phase_complex (by rw [← map_pow,F.fifth,map_one])

def spin (w : ℂ) : ℂ := w/conj w

private lemma spin_norm {w : ℂ} (h : w≠0) : ‖spin w‖=1 := by
  rw [spin,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr h)]

private lemma spin_conj {w : ℂ} : spin (conj w)=(spin w)⁻¹ := by
  simp [spin]

private lemma spin_ratio {x : ℝ} {z w : ℂ} (hx : 1024≤ x) (hz : ‖z‖=1)
    (eq : (x:ℂ)-z= -(1+z)*w^5) :
    w ≠ 0 ∧ ratio x z=z*(spin w)^5 := by
  have he : (x:ℂ)-z≠0 := by
    apply norm_pos_iff.mp
    have h := norm_sub_norm_le (x:ℂ) z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤ x),hz] at h
    linarith
  have hw : w≠0 := by
    intro g
    rw [g,zero_pow (by decide : 5≠0),mul_zero] at eq
    exact he eq
  have hb := congrArg (starRingEnd ℂ) eq
  simp only [map_sub,Complex.conj_ofReal,map_mul,map_neg,map_add,map_one,map_pow] at hb
  have hd : (x:ℂ)-conj z≠0 := by
    simpa only [map_sub,Complex.conj_ofReal] using ((map_ne_zero (starRingEnd ℂ)).mpr he)
  have hwc : conj w≠0 := (map_ne_zero (starRingEnd ℂ)).mpr hw
  have h0 : z*conj z=1 := by rw [Complex.mul_conj',hz];norm_num
  refine ⟨hw, (div_eq_iff hd).mpr ?_⟩
  rw [eq,hb,spin]
  field_simp [hwc]
  linear_combination h0

private lemma response {x : ℝ} {z w v : ℂ} (hx : 1024≤ x) (hz : z^5=1)
    (eq : (x:ℂ)-z= -(1+z)*w^5) (sq : (x:ℂ)-z^2= -(1+z^2)*v^5) :
    w≠0 ∧ v≠0 ∧ Resp x z (spin w*(spin v)^2) (z^2*(spin w)⁻¹*(spin v)^3) := by
  have zn := Complex.norm_eq_one_of_pow_eq_one hz (by decide : 5≠0)
  obtain ⟨wn, rw0⟩ := spin_ratio hx zn eq
  obtain ⟨vn, rv0⟩ := spin_ratio hx (by rw [norm_pow,zn,one_pow]) sq
  have hc : (x:ℂ)-conj z = -(1+conj z)*(conj w)^5 := by
    simpa only [map_sub,Complex.conj_ofReal,map_mul,map_neg,map_add,map_one,map_pow]
      using congrArg (starRingEnd ℂ) eq
  have rc0 := (spin_ratio hx (by rw [Complex.norm_conj,zn]) hc).2
  have nw := spin_norm wn
  have nv := spin_norm vn
  have n0 : spin w ≠ 0 := norm_ne_zero_iff.mp (by rw [nw]; exact one_ne_zero)
  refine ⟨wn,vn,?_,?_,?_,?_,?_⟩
  · rw [norm_mul,norm_pow,nw,nv,one_pow,one_mul]
  · simp only [norm_mul,norm_pow,norm_inv,nw,nv,zn,one_pow,one_mul,inv_one]
  · rw [rv0]
    field_simp [n0]
    <;> ring
  · rw [rw0,rv0]
    linear_combination -(spin w)^5 * (spin v)^10 * hz
  · rw [rc0,rv0,spin_conj,←phase_complex hz]
    ring

def host (f : R →+* ℂ) (a : R) : ℂ := f (F.midTerm a)/f (F.leftTerm a)
def guest (f : R →+* ℂ) (a : R) : ℂ := f (F.rightTerm a)/f (F.leftTerm a)

lemma make_response {x : ℕ} {a : R} (hx : 1024≤ x)
    (eq : (x:R)-F.z= -(1+F.z)*a^5) (f : R →+* ℂ) :
    f (F.leftTerm a)≠0 ∧ Resp x (f F.z) (F.host f a) (F.guest f a) := by
  have he : ((x:ℝ):ℂ)-f F.z= -(1+f F.z)*(f a)^5 := by
    simpa only [map_natCast,Complex.ofReal_natCast,map_sub,map_mul,map_add,map_neg,map_one,map_pow]
      using congrArg f eq
  have hs : ((x:ℝ):ℂ)-(f F.z)^2= -(1+(f F.z)^2)*(f (F.s a))^5 := by
    simpa only [RingHom.comp_apply,map_natCast,Complex.ofReal_natCast,map_sub,map_mul,map_add,
      map_neg,map_one,map_pow,F.s_z] using congrArg (f.comp F.s) eq
  obtain ⟨nw,nv,r⟩ := response (by exact_mod_cast hx) (by rw [← map_pow,F.fifth,map_one]) he hs
  have nbw : conj (f a)≠0 := (map_ne_zero (starRingEnd ℂ)).mpr nw
  have nbv : conj (f (F.s a))≠0 := (map_ne_zero (starRingEnd ℂ)).mpr nv
  have hleft : f (F.leftTerm a)≠0 := by
    rw [leftTerm,F.sc,map_mul,map_mul,map_pow,F.complex_compat,F.complex_compat]
    exact mul_ne_zero (mul_ne_zero nw nbw) (pow_ne_zero _ nbv)
  have hm : F.host f a=spin (f a)*spin (f (F.s a))^2 := by
    simp only [host,leftTerm,midTerm,F.sc,map_mul,map_pow,F.complex_compat,spin]
    field_simp [nw,nbw,nbv]
    <;> ring
  have hr : F.guest f a=(f F.z)^2*(spin (f a))⁻¹*spin (f (F.s a))^3 := by
    simp only [guest,leftTerm,rightTerm,F.sc,map_mul,map_pow,F.complex_compat,spin]
    field_simp [nw,nbw,nbv]
    <;> ring
  exact ⟨hleft,by rw [hm,hr];exact r⟩

lemma test_eval {a : R} {f : R →+* ℂ} (n : f (F.leftTerm a)≠0) (j k : ℕ) :
    f (F.testTerm a j k)=f (F.leftTerm a)*residual j k (f F.z) (F.host f a) (F.guest f a) := by
  simp only [testTerm,map_mul,map_add,map_sub,map_one,map_pow,residual,host,guest]
  field_simp [n]
  <;> ring

lemma test_bound {x : ℕ} {a : R} (hx : 1024 ≤ x)
    (eq : (x:R)-F.z= -(1+F.z)*a^5) :
    ∃ (f : R →+* ℂ) (D : R), F.toFive D=0 ∧ f D ≠ 0 ∧
      ((x:ℝ)*‖f D‖)*((x:ℝ)*‖f (F.s D)‖) < 2*‖f (F.leftTerm a)‖*‖f (F.s (F.leftTerm a))‖ := by
  have hp := Complex.isPrimitiveRoot_exp 5 (by decide)
  obtain ⟨f,hf⟩ := F.lift (Complex.exp (2*Real.pi*Complex.I/((5:ℕ):ℂ))) (by
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one]
      using hp.geom_sum_eq_zero (by decide))
  have prim : IsPrimitiveRoot (f F.z) 5 := by rw [hf];exact hp
  let g := f.comp F.s
  obtain ⟨nf,one⟩ := F.make_response hx eq f
  obtain ⟨ng,two⟩ := F.make_response hx eq g
  have g2 : g F.z=(f F.z)^2 := by rw [show g=f.comp F.s from rfl,RingHom.comp_apply,F.s_z,map_pow]
  rw [g2] at two
  obtain ⟨j,k,dn,small⟩ := dual_bound (by exact_mod_cast hx) prim one two
  refine ⟨f,F.testTerm a j k,F.testTerm_mod a j k,?_,?_⟩
  · rw [F.test_eval nf]
    exact mul_ne_zero nf dn
  · change ((x:ℝ)*‖f _‖)*((x:ℝ)*‖g _‖) < 2*‖f (F.leftTerm a)‖*‖g (F.leftTerm a)‖
    rw [F.test_eval nf,F.test_eval ng,g2,norm_mul,norm_mul]
    have hpos := mul_pos (norm_pos_iff.mpr nf) (norm_pos_iff.mpr ng)
    convert mul_lt_mul_of_pos_right small hpos using 1 <;> ring

end NagellFive.Fifth
end
