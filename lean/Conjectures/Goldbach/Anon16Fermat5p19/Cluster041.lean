import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ComputeDegree
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster038
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster039
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster040

section
namespace F519Half
open Polynomial
noncomputable section
private abbrev modTwo := Int.castRingHom (ZMod 2)
private def qr : ℤ[X] := X^4+X^3+X^2+X
private def pr : ℤ[X] := X^3+X^2+1

def lastQ : ℤ[X] := X^4+3*X^3+3*X^2+X+2

private theorem two_zero : (2 : (ZMod 2)[X]) = 0 := by
  rw [← map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 2,
    show (2:ZMod 2) = 0 by decide, map_zero]

private theorem even_poly {f : ℤ[X]} (h : f.map modTwo = 0) :
    ∃ v : ℤ[X], f = 2*v := by
  change (2:ℤ[X]) ∣ f
  rw [← map_ofNat (C : ℤ →+* ℤ[X]) 2, C_dvd_iff_dvd_coeff]
  intro i
  have h' := congrArg (fun g : (ZMod 2)[X] => g.coeff i) h
  simp only [coeff_map,coeff_zero] at h'
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h'

private theorem qr_deg : (qr.map modTwo).natDegree = 4 := by
  simp only [qr,Polynomial.map_add,Polynomial.map_pow,map_X]
  compute_degree!

private theorem cancel_qr (a b c : ℤ[X])
    (he : 2*pr*a = qr*b + 4*c) (ha : a.natDegree ≤ 3) :
    ∃ v : ℤ[X], a = 2*v := by
  have hqr : qr.map modTwo ≠ 0 := by
    intro hz
    have h := qr_deg
    rw [hz, natDegree_zero] at h
    contradiction
  have eb : b.map modTwo = 0 := by
    have h := congrArg (fun f : ℤ[X] => f.map modTwo) he
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_ofNat,
      two_zero,show (4 : (ZMod 2)[X])=0 by linear_combination 2*two_zero,
      zero_mul,add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hqr
  obtain ⟨r,rfl⟩ := even_poly eb
  have e : pr*a = qr*r + 2*c := by
    apply mul_left_cancel₀ (by norm_num : (2:ℤ[X]) ≠ 0)
    linear_combination he
  have aux : a = qr*((X^2+X+1)*r-(X+1)*a)+2*((X^2+X+1)*c) := by
    unfold qr pr at *
    linear_combination (X^2+X+1)*e
  have hd : qr.map modTwo ∣ a.map modTwo := by
    conv_rhs => rw [aux]
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_ofNat,two_zero,
      zero_mul,add_zero]
    exact dvd_mul_right _ _
  exact even_poly (eq_zero_of_dvd_of_natDegree_lt hd
    (by rw [qr_deg];exact lt_of_le_of_lt ((natDegree_map_le).trans ha) (by decide)))

private theorem remainder_control {q a : ℤ[X]} (h : q.natDegree ≤ 4)
    (he : q-C (q.coeff 4)*lastQ = 2*a) : a.natDegree ≤ 3 := by
  have ht : lastQ.natDegree ≤ 4 := by unfold lastQ; compute_degree!
  have hc : lastQ.coeff 4 = 1 := by
    simp only [lastQ,coeff_add,coeff_X_pow,coeff_X]
    norm_num [← map_ofNat (C : ℤ →+* ℤ[X]) 3, coeff_C_mul,coeff_X_pow, coeff_X,
      ← map_ofNat (C : ℤ →+* ℤ[X]) 2,coeff_C]
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  have ha := congrArg (fun f : ℤ[X] => f.coeff i) he
  rw [coeff_sub,coeff_C_mul,←map_ofNat (C : ℤ →+* ℤ[X]) 2,coeff_C_mul] at ha
  by_cases e : i=4
  · subst i
    rw [hc] at ha
    simpa using ha.symm
  · rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega),
      coeff_eq_zero_of_natDegree_lt (show lastQ.natDegree < i by omega)] at ha
    simp at ha
    exact ha

private theorem algebra_step {R : Type*} [CommRing R] (P Q u k r v w A m g l : R)
    (h : (P+2*r+k*Q)^2+(1+2*w)*(P+2*r+k*Q)*((1+2*v)*(Q+2*P)+2*u)-
      A*((1+2*v)*(Q+2*P)+2*u)^2=(1+2*m)^2*(3*P^2+Q*g+4*l)) :
    ∃ b c : R, 2*P*u=Q*b+4*c := by
  let d := 1+2*v
  let j := P+u+2*v*P
  let a := P+2*r
  let s := 1+2*w
  refine ⟨(1+2*m)^2*g + A*(d^2*Q+4*d*j) - k*(2*a+k*Q) -
    s*(k*(d*Q+2*j)+d*a),
    (1+2*m)^2*l+3*(m+m^2)*P^2+A*j^2-(P*r+r^2)-
      ((w*P+s*r)*j+v*P^2),?_⟩
  unfold s a j d
  linear_combination h

private def fm : ℤ[X] :=
  X^9-X^8+2*X^7-X^5-X^4-X^3+X-1

private theorem fc : ∃ g l : ℤ[X], fm=3*pr^2+qr*g+4*l := by
  refine ⟨X^5-2*X^4-X^3-X^2+X+1,X^7-X^5-X^4-2*X^3-2*X^2-1,?_⟩
  · unfold fm qr pr
    ring

private theorem fm_eq {f : ℤ[X]}
    (h : f.map (Int.castRingHom (ZMod 4)) =
      X^9-X^8+2*X^7-X^5-X^4-X^3+X-1) :
    ∃ g l : ℤ[X], f=3*pr^2+qr*g+4*l := by
  have h1 : (f-fm).map (Int.castRingHom (ZMod 4))=0 := by
    rw [Polynomial.map_sub,h]
    simp only [fm,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_pow,map_X,Polynomial.map_one,Polynomial.map_ofNat,sub_self]
  have hdiv : (4:ℤ[X]) ∣ f-fm := by
    rw [←map_ofNat (C : ℤ →+* ℤ[X]) 4,C_dvd_iff_dvd_coeff]
    intro i
    have h' := congrArg (fun g : (ZMod 4)[X] => g.coeff i) h1
    simp only [coeff_map,coeff_zero] at h'
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h'
  obtain ⟨e,he⟩ := hdiv
  obtain ⟨g,l,hg⟩ := fc
  exact ⟨g,l+e,by linear_combination hg + he⟩

theorem terminal_mod_four {p q A M f : ℤ[X]} {s : ℤ}
    (hd : q.natDegree ≤ 4) (hs : Odd s)
    (hq : q.map (Int.castRingHom (ZMod 2)) = X^4+X^3+X^2+X)
    (hp : p.map (Int.castRingHom (ZMod 2)) = X^3+X^2+1 ∨
      p.map (Int.castRingHom (ZMod 2)) = (X^3+X^2+1)+(X^4+X^3+X^2+X))
    (hM : M.map (Int.castRingHom (ZMod 2))=1)
    (hf : f.map (Int.castRingHom (ZMod 4)) = X^9-X^8+2*X^7-X^5-X^4-X^3+X-1)
    (he : p^2+C s*p*q-A*q^2=M^2*f) :
    Odd (q.coeff 4) ∧ (4:ℤ[X]) ∣ q - C (q.coeff 4)*lastQ := by
  have hc : Odd (q.coeff 4) := by
    apply ZMod.intCast_eq_one_iff_odd.mp
    change modTwo (q.coeff 4) = 1
    rw [←coeff_map]
    change (q.map (Int.castRingHom (ZMod 2))).coeff 4=1
    rw [hq]
    simp [coeff_add,coeff_X_pow,coeff_X]
  have h2 : (q-C (q.coeff 4)*lastQ).map modTwo=0 := by
    have hh : lastQ=qr+2*pr := by unfold lastQ qr pr;ring
    have hq' : q.map modTwo=qr.map modTwo := by
      simpa only [qr,modTwo,Polynomial.map_add,Polynomial.map_pow,map_X] using hq
    rw [hh,Polynomial.map_sub,Polynomial.map_mul,map_C,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_ofNat,two_zero,zero_mul,add_zero,hq']
    rw [show modTwo (q.coeff 4)=1 from ZMod.intCast_eq_one_iff_odd.mpr hc,map_one,one_mul,sub_self]
  obtain ⟨u,hu⟩ := even_poly h2
  have hub := remainder_control hd hu
  obtain ⟨k,r,hp'⟩ : ∃ k r : ℤ[X], p=pr+2*r+k*qr := by
    have h : ∃ k : ℤ[X], (p-(pr+k*qr)).map modTwo=0 := by
      rcases hp with hp|hp
      · refine ⟨0,?_⟩
        rw [zero_mul,add_zero,Polynomial.map_sub]
        simpa only [pr,modTwo,Polynomial.map_add,Polynomial.map_pow,map_X,
          Polynomial.map_one,sub_eq_zero] using hp
      · refine ⟨1,?_⟩
        rw [one_mul,Polynomial.map_sub]
        simpa only [pr,qr,modTwo,Polynomial.map_add,Polynomial.map_pow,map_X,
          Polynomial.map_one,sub_eq_zero] using hp
    obtain ⟨k,hk⟩ := h
    obtain ⟨r,hr⟩ := even_poly hk
    exact ⟨k,r,by linear_combination hr⟩
  obtain ⟨m,hm⟩ := even_poly (f:=M-1)
    (by rw [Polynomial.map_sub,Polynomial.map_one];exact sub_eq_zero.mpr hM)
  obtain ⟨g,l,hf'⟩ := fm_eq hf
  refine ⟨hc,?_⟩
  obtain ⟨v,hv⟩ := hc
  obtain ⟨w,hw⟩ := hs
  have eq : q=(1+2*C v)*(qr+2*pr)+2*u := by
    rw [hv,map_add,map_mul,map_ofNat,map_one] at hu
    rw [show qr+2*pr=lastQ by unfold qr pr lastQ;ring]
    linear_combination hu
  have es : C s=1+2*C w := by rw [hw,map_add,map_mul,map_ofNat,map_one];ring
  rw [hp',es,eq,show M=1+2*m by linear_combination hm,hf'] at he
  obtain ⟨b,c,hbc⟩ := algebra_step pr qr u k r (C v) (C w) A m g l he
  obtain ⟨t,ht⟩ := cancel_qr u b c hbc hub
  exact ⟨t,by rw [hu,ht];ring⟩

end
end F519Half
end

section
noncomputable section
namespace Fermat519.RealNine
open F519Half Polynomial NumberField Module
local instance hirForNineLocal : Fact (Irreducible F519Half.f) := Fermat519.RealNine.hir

def HasRep (A : ℚ[X]) : Prop := ∃ i j k l : Bool, ∃ z : K,
  AdjoinRoot.mk f ((-1)^A.natDegree * A) = ((cand theta i j k l : O):K) * z^2
           
theorem integral_rep {w : ℚ[X]} {e d : O} {z : K} {a : ℚ} {u : ℤ[X]}
    (hz : AdjoinRoot.mk f w = (e:K)*z^2)
    (ha : a ≠ 0) (hrep : C a*w = u.map rat) (hd : d = aeval beta u) :
    (e:K)*z^2 = ((a⁻¹:ℚ):K)*(d:K) := by
  have he : (d:K) = (a:K)*AdjoinRoot.mk f w := by
    rw [hd,RingOfIntegers.coe_eq_algebraMap,←aeval_algebraMap_apply]
    change aeval (AdjoinRoot.root f) u = _
    rw [←aeval_map_algebraMap ℚ]
    refine (AdjoinRoot.aeval_eq _).trans ?_
    change AdjoinRoot.mk f (u.map rat) = _
    rw [←hrep,map_mul,mkC]
  rw [he,hz,Rat.cast_inv,inv_mul_cancel_left₀ (by exact_mod_cast ha : (a:K) ≠ 0)]

theorem near_rep {m : ℕ} {A : ℚ[X]} (hm : 1 ≤ m) (hA : A.Monic)
    (hd : A.natDegree ≤ 4) (h : Shape m A) (hr : HasRep A) :
    IsSquare (AdjoinRoot.mk f ((-1)^A.natDegree*A)) := by
  obtain ⟨i,j,k,l,z,hz⟩ := hr
  have hn : z ≠ 0 := by
    intro h0
    exact signed_ne hA hd (by rw [hz,h0];norm_num)
  let w := (-1:ℚ[X])^A.natDegree*A
  have hw : w=C ((-1:ℚ)^A.natDegree)*A := by simp [w]
  have hshape : Shape m w := hw ▸ h.scale (by positivity : (-1:ℚ)^A.natDegree ≠ 0)
  obtain ⟨a,U,ha,h0,_,hrep⟩ := hshape
  let d := aeval ((2:O)^(2*m)*beta) U
  have he : C a*w = (U.comp (C (2^(2*m))*X)).map rat := by
    rw [Polynomial.map_comp,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,hrep]
    simp [rat]
  have hde : d = aeval beta (U.comp (C (2^(2*m))*X)) := by
    rw [aeval_comp,map_mul,aeval_C,aeval_X,map_pow,map_ofNat]
  have hzero : (2:O4)^(2*m) = 0 := by
    rw [pow_mul,show (2:O4)^2=0 by norm_num;exact four_eq,zero_pow (by omega)]
  have hd0 : res4 d = (U.coeff 0:O4)*1 := by
    rw [mul_one]
    change res4 (eval₂ (algebraMap ℤ O) ((2:O)^(2*m)*beta) U) = _
    rw [hom_eval₂,map_mul,map_pow,map_ofNat,hzero,zero_mul,eval₂_at_zero]
    simp
  have hs := compare_scaled (cand_unit theta_eq i j k l) hn
    (integral_rep hz ha he hde) h0 hd0 (one_pow 1022)
  rw [cand_map,one_pow] at hs
  obtain ⟨rfl,rfl,rfl,rfl⟩ := cand_near hs
  rw [hz]
  refine ⟨z,?_⟩
  simp [cand,pow_two]

private theorem lip_order : (lip (res4 beta))^1022 = 1 := by
  have ht : g (res4 theta) = 0 := by
    simpa only [g,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_zero]
      using congrArg res4 theta_eq
  have hb : (res4 theta-2)*res4 beta = 1805 := by
    simpa only [map_mul,map_sub,map_ofNat] using congrArg res4 beta_spec
  rw [show 1022 = 511*2 by decide,pow_mul,lip_power ht four_eq hb]
  linear_combination (dlip (res4 theta)+(dlip (res4 theta))^2)*four_eq

theorem terminal_rep {A : ℚ[X]} {u : ℤ[X]} {c : ℚ}
    (hA : A.Monic) (hd : A.natDegree = 4) (hc : C c*A=u.map rat)
    (hu : Odd (u.coeff 4)) (hm : (4:ℤ[X]) ∣ u - C (u.coeff 4)*lastQ)
    (hr : HasRep A) : False := by
  obtain ⟨i,j,k,l,z,hz⟩ := hr
  have hn : z ≠ 0 := by
    intro h0
    exact signed_ne hA hd.le (by rw [hz,h0];norm_num)
  have hc0 : c ≠ 0 := by
    have hu0 := congrArg (fun p : ℚ[X] => p.coeff 4) hc
    intro h0
    have hne : u.coeff 4 ≠ 0 := by intro e; rw [e] at hu; simp at hu
    simp [h0,rat] at hu0
    exact hne (by exact_mod_cast hu0.symm)
  rw [hd,show (-1:ℚ[X])^4 = 1 by ring,one_mul] at hz
  obtain ⟨q,hq⟩ := hm
  have hd0 : res4 (aeval beta u) = (u.coeff 4:O4)*lip (res4 beta) := by
    have hm := congrArg (fun p => res4 (aeval beta p)) hq
    simp only [map_sub,map_mul,map_ofNat,four_eq,zero_mul,aeval_C,algebraMap_int_eq,
      Int.coe_castRingHom,map_intCast,sub_eq_zero] at hm
    rw [hm]
    simp only [lastQ,lip,map_add,map_pow,map_mul,map_ofNat,aeval_X]
  have hs := compare_scaled (cand_unit theta_eq i j k l) hn
    (integral_rep hz hc0 hc rfl) hu hd0 lip_order
  rw [cand_map] at hs
  exact hs.elim (cand_terminal i j k l).1 (cand_terminal i j k l).2

end Fermat519.RealNine
end
end
