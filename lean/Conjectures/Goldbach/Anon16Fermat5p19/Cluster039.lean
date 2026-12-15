import Conjectures.Goldbach.Anon16Fermat5p19.Cluster038
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster032

section
namespace Fermat519.RealNine
variable {R : Type*} [CommRing R] {t b : R}

def du23 (t : R) := t^5+t^3+t^2+t

set_option maxHeartbeats 1500000 in
theorem power_u23 (hf : g t=0) (h4 : (4:R)=0) :
    (u23 t)^511=1+2*du23 t := by
  have ht := frob_t hf
  have hy : FrobNine (t^8+t^6+t^5+t^4+t^2+t) := by
    repeat' first | exact ht | exact FrobNine.one | apply FrobNine.add | apply FrobNine.pow
  apply hy.power h4
  unfold g at hf
  unfold du23 u23
  linear_combination (-t^14+t^13-4*t^12+3*t^11-10*t^10+12*t^9-28*t^8+44*t^7-82*t^6+162*t^5-286*t^4+618*t^3-1086*t^2+2391*t-4277)*hf + (2339*t^8-1914*t^7-13775*t^6+9918*t^5+24581*t^4-14203*t^3-13410*t^2+4748*t+1069)*h4

def du45 (t : R) := t^8+t^7+t^5+t^3-1

set_option maxHeartbeats 1500000 in
theorem power_u45 (hf : g t=0) (h4 : (4:R)=0) :
    (u45 t)^511=1+2*du45 t := by
  have ht := frob_t hf
  have hy : FrobNine (t^7+t^4+t^2+t) := by
    repeat' first | exact ht | exact FrobNine.one | apply FrobNine.add | apply FrobNine.pow
  apply hy.power h4
  unfold g at hf
  unfold du45 u45
  linear_combination (-t^10-3*t^8-2*t^7-8*t^6-7*t^5-25*t^4-13*t^3-74*t^2-9*t-219)*hf + (20*t^8-149*t^7-175*t^6+815*t^5+612*t^4-1024*t^3-518*t^2+276*t+55)*h4

def du67 (t : R) := t^8+t^6+t^5+t

set_option maxHeartbeats 1500000 in
theorem power_u67 (hf : g t=0) (h4 : (4:R)=0) :
    (u67 t)^511=1+2*du67 t := by
  have ht := frob_t hf
  have hy : FrobNine (t^6+t^4+t^3+t) := by
    repeat' first | exact ht | exact FrobNine.one | apply FrobNine.add | apply FrobNine.pow
  apply hy.power h4
  unfold g at hf
  unfold du67 u67
  linear_combination (t^10+4*t^8+2*t^7+9*t^6+9*t^5+20*t^4+27*t^3+51*t^2+87*t+147)*hf + (77*t^8+194*t^7-218*t^6-801*t^5-26*t^4+882*t^3+246*t^2-206*t-37)*h4

def du89 (t : R) := t^8+t^6+t^4+t^2-1

set_option maxHeartbeats 1500000 in
theorem power_u89 (hf : g t=0) (h4 : (4:R)=0) :
    (u89 t)^511=1+2*du89 t := by
  have ht := frob_t hf
  have hy : FrobNine (t^8+t^7+t^6+t^5) := by
    repeat' first | exact ht | exact FrobNine.one | apply FrobNine.add | apply FrobNine.pow
  apply hy.power h4
  unfold g at hf
  unfold du89 u89
  linear_combination (-t^14-t^13-3*t^12-2*t^11-4*t^10-5*t^8+6*t^7-9*t^6+24*t^5-16*t^4+89*t^3-15*t^2+323*t+61)*hf + (288*t^8+422*t^7-1156*t^6-1370*t^5+1241*t^4+1109*t^3-248*t^2-157*t-15)*h4

def dlip (t : R) := t^8+t^5+t^2

set_option maxHeartbeats 1500000 in
theorem power_lip (hf : g t=0) (h4 : (4:R)=0) :
    (2*t^8-t^7+t^6-t^5-t^3+t+1)^511=1+2*dlip t := by
  have ht := frob_t hf
  have hy : FrobNine (t^7+t^4+1) := by
    repeat' first | exact ht | exact FrobNine.one | apply FrobNine.add | apply FrobNine.pow
  apply hy.power h4
  unfold g at hf
  unfold dlip
  linear_combination (2*t^13-3*t^12+20*t^11-27*t^10+122*t^9-164*t^8+616*t^7-843*t^6+2824*t^5-3968*t^4+12260*t^3-17719*t^2+51461*t-76428)*hf + (52820*t^8-27630*t^7-289412*t^6+154577*t^5+485280*t^4-234404*t^3-250967*t^2+82670*t+19107)*h4

def lip (b : R) := b^4+3*b^3+3*b^2+b+2

set_option maxHeartbeats 1500000 in
theorem lip_power (hf : g t=0) (h4 : (4:R)=0) (hb : (t-2)*b=1805) :
    (lip b)^511 = 1+2*dlip t := by
  have e : (t-2)*b=1 := by linear_combination hb+451*h4
  have hu : IsUnit (t-2) := IsUnit.of_mul_eq_one b e
  rw [←power_lip hf h4]
  congr 1
  apply (hu.pow 4).mul_left_cancel
  unfold lip
  have he : (t-2)^4*(b^4+3*b^3+3*b^2+b+2) =
      1+3*(t-2)+3*(t-2)^2+(t-2)^3+2*(t-2)^4 := by
    generalize (t-2) = u at *
    linear_combination (1+u*b+(u*b)^2+(u*b)^3+3*u*(1+u*b+(u*b)^2)+3*u^2*(1+u*b)+u^3)*e
  rw [he]
  unfold g at hf
  linear_combination (-2*t^3+19*t^2-92*t+327)*hf + (-246*t^8+419*t^7+960*t^6-1272*t^5-1642*t^4+1378*t^3+941*t^2-397*t-78)*h4

end Fermat519.RealNine
end

section
namespace Fermat519.RealNine
open F519Half Polynomial
noncomputable section
local instance hirForNineLin : Fact (Irreducible F519Half.f) := Fermat519.RealNine.hir

private def revLin (a b c d e z : ℤ) : ℤ[X] :=
  C (z-b-d)*X^8 + C (a+c)*X^7 + C (a+d+e)*X^6 + C (a+b)*X^5 +
  C d*X^4 + C (a+b+c+e)*X^3 + C (c+d)*X^2 + C b*X + C (b+c+d+e)

private theorem revLin_zero {a b c d e z : ℤ} (h : (revLin a b c d e z).map two=0) :
    (a:ZMod 2)=0 ∧ (b:ZMod 2)=0 ∧ (c:ZMod 2)=0 ∧ (d:ZMod 2)=0 ∧ (e:ZMod 2)=0 := by
  have zero (n : ℕ) := congrArg (fun v : (ZMod 2)[X] => v.coeff n) h
  have hb := zero 1
  have hd := zero 4
  have hc := zero 2
  have ha := zero 5
  have he := zero 6
  simp only [coeff_map,coeff_zero,two,Int.coe_castRingHom,revLin,coeff_add,
    coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,ite_false,ite_true,reduceCtorEq,
    Int.cast_add, mul_zero,mul_one,add_zero,zero_add] at hb hd hc ha he
  norm_num at hb hd hc ha he
  rw [hd,add_zero] at hc
  rw [hb,add_zero] at ha
  rw [ha,hd,zero_add,zero_add] at he
  exact ⟨ha,hb,hc,hd,he⟩

private def linNine {R : Type*} [CommRing R] (v : R) (a b c d e z : ℤ) :=
  (z:R)+a*du23 v+b*du45 v+c*du67 v+d*du89 v+e*dlip v

private theorem res_cancel {x : O} (h : 2*(res4 x)=0) : res2 x=0 := by
  rw [←map_ofNat res4 2,←map_mul,res4,Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at h
  obtain ⟨u,hu⟩ := h
  rw [res2_eq_zero]
  exact ⟨u,by apply mul_left_cancel₀ (by norm_num : (2:O)≠0);linear_combination hu⟩

private theorem valLin (a b c d e z : ℤ) :
    res2 (aeval beta (revLin a b c d e z)) =
      res2 (linNine theta a b c d e z)*(res2 beta)^8 := by
  have h := congrArg res2 beta_spec
  have h2 : (2:O2)=0 := by rw [←map_ofNat res2 2,res2_eq_zero]
  simp only [map_mul,map_sub,map_ofNat,h2,sub_zero] at h
  have hab : res2 theta * res2 beta = 1 := by linear_combination h+902*h2
  have hi (i j : ℕ) (hij : i+j=8) :
      res2 theta^i * res2 beta^8=res2 beta^j := by
    rw [←hij,pow_add,←mul_assoc,←mul_pow,hab,one_pow,one_mul]
  simp only [revLin,linNine,du23,du45,du67,du89,dlip,map_add,map_sub,map_mul,
    map_pow,map_one,aeval_X,aeval_C,algebraMap_int_eq,Int.coe_castRingHom,map_intCast,
    Int.cast_sub,Int.cast_add]
  linear_combination
    -((a:O2)+c)*(hi 1 7 rfl) - ((a:O2)+d+e)*(hi 2 6 rfl) -
    ((a:O2)+b)*(hi 3 5 rfl) - (d:O2)*(hi 4 4 rfl) -
    ((a:O2)+b+c+e)*(hi 5 3 rfl) - ((c:O2)+d)*(hi 6 2 rfl) -
    (b:O2)*(hi 7 1 rfl) - ((b:O2)+c+d+e)*(hi 8 0 rfl)

theorem lin_separation {a b c d e z : ℤ} (h :
    2*((z:O4)+a*du23 (res4 theta)+b*du45 (res4 theta)+c*du67 (res4 theta)+
      d*du89 (res4 theta)+e*dlip (res4 theta))=0) :
    (a:ZMod 2)=0 ∧ (b:ZMod 2)=0 ∧ (c:ZMod 2)=0 ∧ (d:ZMod 2)=0 ∧ (e:ZMod 2)=0 := by
  have h0 : 2*res4 (linNine theta a b c d e z)=0 := by
    simpa only [linNine,du23,du45,du67,du89,dlip,map_add,map_sub,map_mul,map_pow,
      map_one,map_intCast] using h
  have h1 : 2 ∣ aeval beta (revLin a b c d e z) := by
    rw [←res2_eq_zero,valLin,res_cancel h0,zero_mul]
  apply revLin_zero (z:=z)
  by_contra hn
  exact eval_odd hn (by unfold revLin;compute_degree!) h1

end
end Fermat519.RealNine
end

section
namespace Fermat519.RealNine
noncomputable section
local instance hirForNineTerminal : Fact (Irreducible F519Half.f) := Fermat519.RealNine.hir

private def indN (i : Bool) : ℤ := if i then 1 else 0

private theorem selected_pow (x y : O4) (h : x^511=1+2*y) (i : Bool) :
    (if i then x else 1)^511 = 1+2*((indN i:O4)*y) := by
  cases i <;> simp [indN,h]

private theorem sum_mul (a b : O4) :
    (1+2*a)*(1+2*b) = 1+2*(a+b) := by
  linear_combination a*b*four_eq

private theorem g4 : g (res4 theta) = 0 := by
  simpa only [g,map_pow,map_add,map_sub,map_mul,map_ofNat,map_one,map_zero]
    using congrArg res4 theta_eq

private theorem cand_pow (i j k l : Bool) :
    (cand (res4 theta) i j k l)^511 =
      1+2*((indN i:O4)*du23 (res4 theta)+(indN j:O4)*du45 (res4 theta)+
        (indN k:O4)*du67 (res4 theta)+(indN l:O4)*du89 (res4 theta)) := by
  unfold cand
  rw [mul_pow,mul_pow,mul_pow,selected_pow _ _ (power_u23 g4 four_eq),
    selected_pow _ _ (power_u45 g4 four_eq),selected_pow _ _ (power_u67 g4 four_eq),
    selected_pow _ _ (power_u89 g4 four_eq),sum_mul,sum_mul,sum_mul]

private theorem ind_zero (i : Bool) (h : (indN i : ZMod 2)=0) : i=false := by
  cases i <;> simp [indN] at *

private theorem separate_bit {i j k l : Bool} {e z : ℤ}
    (h : (cand (res4 theta) i j k l)^511+2*((z:O4)+e*dlip (res4 theta))=1) :
    i=false ∧ j=false ∧ k=false ∧ l=false ∧ (e:ZMod 2)=0 := by
  rw [cand_pow] at h
  obtain ⟨ha,hb,hc,hd,he⟩ := lin_separation (a:=indN i) (b:=indN j)
    (c:=indN k) (d:=indN l) (e:=e) (z:=z) (by linear_combination h)
  exact ⟨ind_zero _ ha,ind_zero _ hb,ind_zero _ hc,ind_zero _ hd,he⟩

theorem cand_near {i j k l : Bool}
    (h : (cand (res4 theta) i j k l)^511=1 ∨ (cand (res4 theta) i j k l)^511= -1) :
    i=false ∧ j=false ∧ k=false ∧ l=false := by
  have hh : ∃ z : ℤ, (cand (res4 theta) i j k l)^511+2*((z:O4)+(0:ℤ)*dlip (res4 theta))=1 := by
    rcases h with h|h
    · exact ⟨0,by rw [h];simp⟩
    · exact ⟨1,by rw [h];norm_num⟩
  obtain ⟨z,hz⟩ := hh
  obtain ⟨ha,hb,hc,hd,_⟩ := separate_bit (e:=0) (z:=z) hz
  exact ⟨ha,hb,hc,hd⟩

theorem cand_terminal (i j k l : Bool) :
    (cand (res4 theta) i j k l)^511 ≠ (lip (res4 beta))^511 ∧
    (cand (res4 theta) i j k l)^511 ≠ -(lip (res4 beta))^511 := by
  have hb : (res4 theta-2)*res4 beta=1805 := by
    simpa only [map_sub,map_ofNat,map_mul] using congrArg res4 beta_spec
  rw [lip_power g4 four_eq hb]
  constructor <;> intro h
  · have he := separate_bit (i:=i) (j:=j) (k:=k) (l:=l) (e:= -1) (z:=0)
      (by rw [h,Int.cast_zero,Int.cast_neg,Int.cast_one];ring)
    exact (by decide : (((-1):ℤ):ZMod 2) ≠ 0) he.2.2.2.2
  · have he := separate_bit (i:=i) (j:=j) (k:=k) (l:=l) (e:=1) (z:=1)
      (by rw [h,Int.cast_one];ring)
    exact (by decide : (((1):ℤ):ZMod 2) ≠ 0) he.2.2.2.2

end
end Fermat519.RealNine
end
