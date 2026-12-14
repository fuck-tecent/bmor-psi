import Conjectures.Goldbach.FctCube10.TwoData
import Conjectures.Goldbach.FctCube10.Jacobian
import Conjectures.Goldbach.FctCube10.OneHalves

section
-- C10MinusTwoTiny
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
noncomputable section
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
def Tiny (l y:L) : Prop :=
  ∃ a b c d e:K, y=ι a+ι b*l+ι c*l^2+ι d*l^3+ι e*l^4 ∧
    Ge (ι a) 30 ∧ Ge (ι b) 30 ∧ Ge (ι c) 30 ∧ Ge (ι d) 30 ∧ Ge (ι e) 30
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
theorem tiny_next {l:L} (h:Tiny l (l^5)) : Tiny l (l^6) := by
  obtain ⟨a,b,c,d,e,h,ha,hb,hc,hd,he⟩ := h
  have he1 := he.weak (show (0:ℤ)≤30 by decide)
  refine ⟨e*a,a+e*b,b+e*c,c+e*d,d+e*e,?_,?_,?_,?_,?_,?_⟩
  · simp only [map_mul,map_add]
    linear_combination (l+ι e)*h
  all_goals simp only [map_mul,map_add]
  · exact he1.mul ha
  · exact ha.add (he1.mul hb)
  · exact hb.add (he1.mul hc)
  · exact hc.add (he1.mul hd)
  · exact hd.add (he1.mul he)
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
private abbrev bound (b c:K) := min 0 (min (v (ι b)) (v (ι c)))
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
private theorem big_scale (b c:K) : ∃ a:K, At (ι a) (bound b c) := by
  by_cases h:bound b c=0
  · exact ⟨1,by rw [h,map_one];exact at1⟩
  have e : bound b c = v (ι b) ∨ bound b c = v (ι c) := by
    unfold bound at *
    omega
  rcases e with e|e
  · exact ⟨b,fun h' => h (e.trans (h' ▸ v_zero)),e.symm⟩
  · exact ⟨c,fun h' => h (e.trans (h' ▸ v_zero)),e.symm⟩
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
private theorem unscale {a b c z t w:K} (ha:At (ι a) (bound b c))
    (ht:Ge (ι t) 30) (hw:Ge (ι w) 30)
    (h: Ge (ι (z/a-(b/a)*t-(c/a)*w)) 30) : Ge (ι z) (bound b c+30) := by
  have hb : Ge (ι b) (bound b c) := Or.inr (by unfold bound; omega)
  have hc : Ge (ι c) (bound b c) := Or.inr (by unfold bound; omega)
  have hh := ((ha.ge.mul h).add (hc.mul hw)).add (hb.mul ht)
  rw [show ι a * ι (z/a-b/a*t-c/a*w)+ι c*ι w+ι b*ι t=ι z by
    simp only [map_div₀,map_sub,map_mul]
    have h0:=ha.1
    field_simp;ring] at hh
  exact hh
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
private theorem deep_param {α b c a:K} (hα:Ge (ι α) 0)
    (ha:At (ι a) (bound b c)) {Z:L} (hZ:Ge Z 50) :
    Ge (Z*(1+ι b*lam (ι α)+ι c*lam (ι α)^2)/ι a) 50 := by
  have hl : Ge (lam (ι α)) 0 := (atLam hα).ge.weak (by decide)
  have hl2 : Ge (lam (ι α)^2) 0 := (atLam hα).square.ge.weak (by decide)
  have hb : Ge (ι b) (bound b c) := Or.inr (by unfold bound; omega)
  have hc : Ge (ι c) (bound b c) := Or.inr (by unfold bound; omega)
  have ht := (((at1.ge.weak (show bound b c≤0 from min_le_left _ _)).add
    ((hb.mul hl).weak (by omega))).add ((hc.mul hl2).weak (by omega)))
  exact ((hZ.mul ht).div ha).weak (by omega)
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
theorem coeffs {α b c:K} (ha:Ge (ι α) 0)
    (h5:Tiny (lam (ι α)) (lam (ι α)^5)) {Z:L} (hZ:Ge Z 50)
    (z0 z1 z2 z3 z4:K)
    (h:ι z0+ι z1*lam (ι α)+ι z2*lam (ι α)^2+ι z3*lam (ι α)^3+ι z4*lam (ι α)^4=
        Z*(1+ι b*lam (ι α)+ι c*lam (ι α)^2)+ι b*lam (ι α)^5+ι c*lam (ι α)^6) :
    Ge (ι z0) (min 0 (min (v (ι b)) (v (ι c)))+30) ∧
    Ge (ι z1) (min 0 (min (v (ι b)) (v (ι c)))+30) ∧
    Ge (ι z2) (min 0 (min (v (ι b)) (v (ι c)))+30) ∧
    Ge (ι z3) (min 0 (min (v (ι b)) (v (ι c)))+30) ∧
    Ge (ι z4) (min 0 (min (v (ι b)) (v (ι c)))+30) := by
  obtain ⟨a,ha'⟩ := big_scale b c
  obtain ⟨w0,w1,w2,w3,w4,hw,hw0,hw1,hw2,hw3,hw4⟩ := tiny_next h5
  obtain ⟨t0,t1,t2,t3,t4,ht,ht0,ht1,ht2,ht3,ht4⟩ := h5
  have hy := deep_param ha ha' hZ
  have htab := table ha (z0/a-(b/a)*t0-(c/a)*w0) (z1/a-(b/a)*t1-(c/a)*w1)
    (z2/a-(b/a)*t2-(c/a)*w2) (z3/a-(b/a)*t3-(c/a)*w3) (z4/a-(b/a)*t4-(c/a)*w4)
    (by
      simp only [map_sub,map_mul,map_div₀]
      linear_combination -h/ι a-ι b/ι a*ht-ι c/ι a*hw) hy
  obtain ⟨h0,h1,h2,h3,h4⟩ := htab
  exact ⟨unscale ha' ht0 hw0 h0,unscale ha' ht1 hw1 h1,unscale ha' ht2 hw2 h2,
    unscale ha' ht3 hw3 h3,unscale ha' ht4 hw4 h4⟩
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoHalfMatrix
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
noncomputable section
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 8500 in
theorem square_step {q b c f d e d' u z w r s:L} {k:ℤ}
    (hq:At q k) (hk:10≤k) (hd:At (4*(4*q)*d^2) 0) (he:Ge (2*d*e) 0)
    (hu:Ge u (min 0 (min (v b) (v c))+30)) (hz:Ge z (min 0 (min (v b) (v c))+30))
    (hw:Ge w (min 0 (min (v b) (v c))+30)) (hr:Ge r (min 0 (min (v b) (v c))+30))
    (hs:Ge s (min 0 (min (v b) (v c))+30))
    (hc:c+q+q*s=0)
    (hf:c-2*q*(1+q*w)+4*q*(1-2*q*(q*u))=f*d)
    (hg: -2*q*(b+q*r)+4*q*(b-2*q*(q*z))=f*e)
    (hd': c-2*q*(1+q*w)-b*(b-2*q*(q*z))+(b^2-c)*(1-2*q*(q*u))= -f*d') :
    Ge b (k+30) ∧ Ge (b^2/4-c-q) (k+30) ∧ At (b^2/4-c) k ∧ At (4*(b^2/4-c)*d'^2) 0 := by
  have h0 := hq.1
  have dq : d≠0 := by intro h;have hh:=hd.1;rw [h] at hh;norm_num at hh
  let E : L := 1-s-2*q*w-8*q^2*u
  have hfd : f*d=q*E := by unfold E;linear_combination hc-hf
  have ht : Ge (e/(2*q*d)) 30 := by
    rw [show e/(2*q*d)=4*(2*d*e)/(4*(4*q)*d^2) by field_simp;ring]
    exact (at4.ge.mul he).div hd
  have hb : b/q=r+4*q*z+E*(e/(2*q*d)) := by
    apply mul_right_cancel₀ (show (2*q*d:L)≠0 from mul_ne_zero (mul_ne_zero (by norm_num) h0) dq)
    rw [add_mul,mul_assoc E,div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) h0) dq)]
    rw [show b/q*(2*q*d)=2*b*d by field_simp]
    apply mul_left_cancel₀ h0
    linear_combination d*hg+e*hfd
  let M:=min 0 (min (v b) (v c))
  have hM : M≤0 := min_le_left _ _
  have h8 : At 8 45 := by rw [show (8:L)=2^3 by norm_num];exact at2.pow 3
  have hE : Ge (E-1) (M+30) := by
    rw [show E-1= -s-2*q*w-8*q^2*u by unfold E;ring]
    exact (hs.neg.sub (((at2.ge.mul hq.ge).mul hw).weak (by omega))).sub
      (((h8.ge.mul hq.square.ge).mul hu).weak (by omega))
  have hE' : Ge E M := by
    have h := (hE.weak (by omega:M≤M+30)).add (at1.ge.weak hM)
    simpa using h
  have hb' : Ge (b/q) (M+30) := by
    rw [hb]
    exact (hr.add (((at4.ge.mul hq.ge).mul hz).weak (by omega))).add (hE'.mul ht)
  have hb'' : Ge b (k+(M+30)) := by
    have hh:=hq.ge.mul hb'
    rwa [mul_div_cancel₀ _ h0] at hh
  have hc' : Ge c (k+M) := by
    rw [show c= -q-q*s by linear_combination hc]
    exact (hq.ge.neg.weak (by omega)).sub ((hq.ge.mul hs).weak (by dsimp [M];omega))
  have hM0 : M=0 := by
    by_contra hn
    have hb0 : M<v b := by rcases hb'' with h|h;rw [h,v_zero];omega;omega
    have hc0 : M<v c := by rcases hc' with h|h;rw [h,v_zero];omega;omega
    dsimp [M] at *
    omega
  rw [hM0,zero_add] at hb'' hE
  have hb3 := hb''
  have hc3 := hc'.weak (by omega:0≤k+M)
  have hδ : Ge (b^2/4-c-q) (k+30) := by
    rw [show b^2/4-c-q=b^2/4+q*s by linear_combination -hc]
    exact (((hb3.raise 2).div at4).weak (by omega)).add ((hq.ge.mul hs).weak (by dsimp [M] at *;omega))
  have hn : At (b^2/4-c) k := by simpa using hq.add hδ (by omega)
  refine ⟨hb3,hδ,hn,?_⟩
  have hf' : At (f*d) k := by
    have hE0 : At E 0 := by simpa using at1.add hE (by decide)
    rw [hfd]
    simpa using hq.mul hE0
  have hu' : Ge (b^2-c) 0 := ((hb3.raise 2).weak (by omega)).sub hc3
  let R := q*w-b*q*z+(b^2-c)*q*u
  have hR : Ge R 30 := by
    have hu0 : Ge u 30 := hu.weak (by dsimp [M] at *;omega)
    have hw0 : Ge w 30 := hw.weak (by dsimp [M] at *;omega)
    have hz0 : Ge z 30 := hz.weak (by dsimp [M] at *;omega)
    exact (((hq.ge.mul hw0).weak (by omega)).sub (((hb3.mul hq.ge).mul hz0).weak (by omega))).add
      (((hu'.mul hq.ge).mul hu0).weak (by omega))
  have hfd' : At (f*d') (15+k) := by
    rw [show f*d'=2*q*(1+R) by unfold R;linear_combination hd']
    simpa using (at2.mul hq).mul (at1.add hR (by decide))
  have hdf := hf'.2
  have hdf' := hfd'.2
  have hf0 := left_ne_zero_of_mul hf'.1
  have hd'0 := right_ne_zero_of_mul hfd'.1
  rw [v_mul hf0 dq] at hdf
  rw [v_mul hf0 hd'0] at hdf'
  have hpower := hd.2
  have hd2 : At d (v d) := ⟨dq,rfl⟩
  have hd2' : At d' (v d') := ⟨hd'0,rfl⟩
  rw [((at4.mul (at4.mul hq)).mul hd2.square).2] at hpower
  have hend := (at4.mul hn).mul hd2'.square
  exact ⟨hend.1,hend.2.trans (by omega)⟩
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoHalf
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
noncomputable section
set_option maxHeartbeats 3800000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
private theorem signed {α q b c d e d' z0 z1 z2 z3 f:K} {S:L} {k:ℤ}
    (ha:Ge (ι α) 0) (hq:At (ι q) k) (hk:10≤k)
    (hd:At (4*(4*ι q)*ι d^2) 0) (he:Ge (2*ι d*ι e) 0)
    (hS:S=(lam (ι α))^2+ι q*S^2) (hZ:Ge (S^2-(lam (ι α))^4) 50)
    (hz:ι z3+ι z2*lam (ι α)+ι z1*lam (ι α)^2+ι z0*lam (ι α)^3=
        (1-2*ι q*S)*(1+ι b*lam (ι α)+ι c*lam (ι α)^2))
    (hf:z1+4*q*z3=f*d) (hg:z0+4*q*z2=f*e)
    (hd':z1-b*z2+(b^2-c)*z3= -f*d') :
    Ge (ι b) (k+30) ∧ Ge (ι b^2/4-ι c-ι q) (k+30) ∧ At (ι b^2/4-ι c) k ∧
      At (4*(ι b^2/4-ι c)*ι d'^2) 0 := by
  let u := (1-z3)/(2*q^2)
  let v' := (b-z2)/(2*q^2)
  let w := (c-2*q-z1)/(2*q^2)
  let r := (-2*q*b-z0)/(2*q^2)
  let s := (-c-q)/q
  have hq0 := hq.1
  have h0 : q≠0 := by intro h;rw [h,map_zero] at hq0;exact hq0 rfl
  have hu : z3=1-2*q*(q*u) := by unfold u;field_simp;ring
  have hv : z2=b-2*q*(q*v') := by unfold v';field_simp;ring
  have hw : z1=c-2*q*(1+q*w) := by unfold w;field_simp;ring
  have hr : z0= -2*q*(b+q*r) := by unfold r;field_simp;ring
  have hs : c+q+q*s=0 := by unfold s;field_simp;ring
  have hc := coeffs (b:=b) (c:=c) ha (lam5 ha) hZ u v' w r s (by
    rw [hu,hv,hw,hr] at hz
    have hs' := congrArg ι hs
    simp only [map_zero,map_sub,map_add,map_neg,map_mul,map_one,map_ofNat] at hz hs'
    apply mul_left_cancel₀ (show 2*(ι q)^2≠0 from mul_ne_zero (by norm_num) (pow_ne_zero 2 hq0))
    linear_combination -hz+2*ι q*(1+ι b*lam (ι α)+ι c*lam (ι α)^2)*hS+
      2*ι q*lam (ι α)^4*hs')
  obtain ⟨h1,h2,h3,h4,h5⟩ := hc
  rw [hw,hu] at hf
  rw [hr,hv] at hg
  rw [hw,hv,hu] at hd'
  apply square_step (d':=ι d') (f:=ι f) hq hk hd he h1 h2 h3 h4 h5
  · simpa only [map_zero,map_add,map_mul] using congrArg ι hs
  · simpa only [map_sub,map_add,map_mul,map_ofNat,map_one] using congrArg ι hf
  · simpa only [map_sub,map_add,map_mul,map_ofNat,map_neg] using congrArg ι hg
  · simpa only [map_sub,map_add,map_mul,map_ofNat,map_one,map_pow,map_neg] using congrArg ι hd'
set_option maxHeartbeats 3800000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem half_bounds {α q b c d e d' z0 z1 z2 z3 f:K} {k:ℤ}
    (ha:Ge (ι α) 0) (hq:At (ι q) k) (hk:10≤k)
    (hd:At (4*(4*ι q)*ι d^2) 0) (he:Ge (2*ι d*ι e) 0)
    (hs:IsSquare ((θ/4-ι α)^2-4*ι q))
    (ht:let T:=θ/4-ι α; (ι z3*T^3+ι z2*T^2+ι z1*T+ι z0)^2=
        (T^2-ι (4*q))*(T^2+ι b*T+ι c)^2)
    (hf:z1+4*q*z3=f*d) (hg:z0+4*q*z2=f*e)
    (hd':z1-b*z2+(b^2-c)*z3= -f*d') :
    Ge (ι b) (k+30) ∧ Ge (ι b^2/4-ι c-ι q) (k+30) ∧ At (ι b^2/4-ι c) k ∧
      At (4*(ι b^2/4-ι c)*ι d'^2) 0 := by
  have h0 : q≠0 := by intro h;exact hq.1 (by rw [h,map_zero])
  obtain ⟨S,hS,hsq,hZ⟩ := small_root_rat ha h0 (hq.ge.weak hk) hs
  let T := θ/4-ι α
  have hT : T≠0 := (atTh.sub ha (by decide)).1
  have hz : (ι z3+ι z2*lam (ι α)+ι z1*lam (ι α)^2+ι z0*lam (ι α)^3)^2=
        ((1-2*ι q*S)*(1+ι b*lam (ι α)+ι c*lam (ι α)^2))^2 := by
    rw [mul_pow,hsq]
    change (ι z3*T^3+ι z2*T^2+ι z1*T+ι z0)^2=(T^2-ι (4*q))*(T^2+ι b*T+ι c)^2 at ht
    rw [map_mul,map_ofNat] at ht
    rw [show lam (ι α)=T⁻¹ from rfl]
    field_simp
    linear_combination ht
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with h|h
  · exact signed ha hq hk hd he hS hZ h hf hg hd'
  · exact signed (z0:=-z0) (z1:=-z1) (z2:=-z2) (z3:=-z3) (f:=-f) ha hq hk hd he hS hZ
      (by simp only [map_neg];linear_combination -h) (by linear_combination -hf)
      (by linear_combination -hg) (by linear_combination -hd')
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoTangent
open Polynomial
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
open Mum
noncomputable section
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 14000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem root_f : aeval θ (f (-2))=0 := by
  rw [θ,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 14000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem raw {α δ e d : K} (hδ : δ≠0)
    (hd : U (-8*α) (16*(α^2-δ)) ∣ (Mum.V (32*(e-d*α)) (8*d))^2-f (-2))
    (hμ : IsSquare ((θ/4-algebraMap K L α)^2 - algebraMap K L δ)) :
    ∃ a b c t : K, ∃ W : K[X],
      U a b ∣ (Mum.V c t)^2-f (-2) ∧ W.natDegree=3 ∧
      W^2-f (-2)=C (W.leadingCoeff^2) * ((U a b)^2 * U (-8*α) (16*(α^2-δ))) ∧
      U (-8*α) (16*(α^2-δ)) ∣ W+Mum.V (32*(e-d*α)) (8*d) ∧ U a b ∣ W-Mum.V c t := by
  exact DirectHalf.raw_shift (f := f (-2)) (θ := θ) (AlgEquiv.refl (R:=K) (A₁:=L)) rfl
    (degree_f (-2)) (irreducible_f (-2)) hδ hd hμ
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 14000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem line {W v : K[X]} (hw : W.natDegree=3) (hv : v.natDegree≤1)
    {a b : K} (hd : U a b ∣ W-v) :
    ∃ t : K, W-v=U a b * (C W.leadingCoeff * X + C t) := by
  obtain ⟨q,hq⟩ := hd
  have ht : v.natDegree<W.natDegree := by omega
  have hq0 : q≠0 := by
    intro he
    rw [he,mul_zero,sub_eq_zero] at hq
    exact ht.ne (congrArg natDegree hq.symm)
  have hh := natDegree_sub_eq_left_of_natDegree_lt ht
  rw [hq,natDegree_mul (monic_U _ _).ne_zero hq0,natDegree_U,hw] at hh
  have h1 : q.natDegree=1 := by omega
  have hl := leadingCoeff_sub_of_degree_lt (degree_lt_degree ht)
  rw [hq,leadingCoeff_mul,(monic_U _ _).leadingCoeff,one_mul] at hl
  refine ⟨q.coeff 0,?_⟩
  rw [hq,←hl,leadingCoeff,h1]
  exact congrArg (fun r => U a b * r) (eq_X_add_C_of_natDegree_le_one h1.le)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 14000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev U₀ (α δ : K) := U (-8*α) (16*(α^2-δ))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 14000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev V₀ (α e d : K) := Mum.V (32*(e-d*α)) (8*d)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 14000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem slope {α δ e d b c e' d' k t j f₁ l m : K} {W : K[X]}
    (hk : k≠0) (hf : 2*k*f₁= -1)
    (hl : 4*k*l=4*k*α+t) (hm : 4*k*m=4*k*α+j)
    (h0 : W+V₀ α e d=U₀ α δ * (C k*X+C t))
    (h1 : W-V₀ (α-b/2) e' d'=U₀ (α-b/2) (b^2/4-c)*(C k*X+C j)) :
    (-δ+f₁*d)-b*l+(b^2-c)*1= -f₁*d' := by
  have h (x:K) : (x^2-δ)*(x+l)+f₁*(e+d*x)=
      (x^2+b*x+c)*(x+m)-f₁*(e'+d'*(x+b/2)) := by
    have L := congrArg (Polynomial.eval (4*(x+α))) h0
    have R := congrArg (Polynomial.eval (4*(x+α))) h1
    simp only [U₀,V₀,U,Mum.V,eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_pow] at L R
    apply mul_left_cancel₀ (show (64:K)*k≠0 from mul_ne_zero (by norm_num) hk)
    linear_combination -L+R+32*(e+d*x+e'+d'*(x+b/2))*hf+
      16*(x^2-δ)*hl-16*(x^2+b*x+c)*hm
  have hlm : l=m+b := by linear_combination (h 1+h (-1)-2*h 0)/2
  linear_combination (h 1-h (-1))/2-b*hlm
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 14000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem root_identity {α δ e d b c k t f₁ l : K} {W : K[X]}
    (hk : k≠0) (hf : 2*k*f₁= -1) (hl : 4*k*l=4*k*α+t)
    (h0 : W+V₀ α e d=U₀ α δ * (C k*X+C t))
    (hs : W^2-f (-2)=C (k^2) * ((U₀ (α-b/2) (b^2/4-c))^2 * U₀ α δ)) :
    let T:=θ/4-algebraMap K L α
    ((1:L)*T^3+algebraMap K L l*T^2+algebraMap K L (-δ+f₁*d)*T+algebraMap K L (-δ*l+f₁*e))^2=
      (T^2-algebraMap K L δ)*(T^2+algebraMap K L b*T+algebraMap K L c)^2 := by
  intro T
  have hW := congrArg (aeval θ) h0
  have hS := congrArg (aeval θ) hs
  have hf' := congrArg (algebraMap K L) hf
  have hl' := congrArg (algebraMap K L) hl
  simp only [U₀,V₀,U,Mum.V,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,root_f,
    map_neg,map_one,map_ofNat,map_div₀,sub_zero] at hW hS hf' hl' ⊢
  have hZ : 64*algebraMap K L k*(1*T^3+algebraMap K L l*T^2+
      (-algebraMap K L δ+algebraMap K L f₁*algebraMap K L d)*T+
      (-algebraMap K L δ*algebraMap K L l+algebraMap K L f₁*algebraMap K L e)) = aeval θ W := by
    unfold T
    linear_combination -hW+32*(algebraMap K L e+algebraMap K L d*(θ/4-algebraMap K L α))*hf'+
      16*((θ/4-algebraMap K L α)^2-algebraMap K L δ)*hl'
  apply mul_left_cancel₀ (pow_ne_zero 2 (show 64*algebraMap K L k≠0 from mul_ne_zero
    (by norm_num) ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hk)))
  rw [← mul_pow,hZ,hS]
  unfold T;ring
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 14000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem tangent {α δ e d:K} (hδ : δ≠0)
    (hd : U (-8*α) (16*(α^2-δ)) ∣ (Mum.V (32*(e-d*α)) (8*d))^2 - f (-2))
    (hμ : IsSquare ((θ/4-algebraMap K L α)^2 - algebraMap K L δ)) :
    ∃ b c e' d' z0 z1 z2 z3 f₁:K,
      U (-8*(α-b/2)) (16*((α-b/2)^2-(b^2/4-c))) ∣
        (Mum.V (32*(e'-d'*(α-b/2))) (8*d'))^2-f (-2) ∧ f₁≠0 ∧ z3≠0 ∧
      (let T:=θ/4-algebraMap K L α; (algebraMap K L z3*T^3+algebraMap K L z2*T^2+
        algebraMap K L z1*T+algebraMap K L z0)^2=(T^2-algebraMap K L δ)*
        (T^2+algebraMap K L b*T+algebraMap K L c)^2) ∧
      z1+δ*z3=f₁*d ∧ z0+δ*z2=f₁*e ∧ z1-b*z2+(b^2-c)*z3= -f₁*d' := by
  obtain ⟨a,a₀,r,r₁,W,hh,hw,hs,hU,hV⟩ := raw hδ hd hμ
  let b := (a+8*α)/4
  let c := a₀/16-α^2+b*α
  let d' := r₁/8
  let e' := r/32+d'*(α-b/2)
  have hub : U₀ (α-b/2) (b^2/4-c) = U a a₀ := by
    unfold U₀ b c
    congr 1 <;> ring
  have hvb : V₀ (α-b/2) e' d'=Mum.V r r₁ := by
    unfold V₀ e' d';congr 1 <;> ring
  have hv0 (x y:K) : (Mum.V x y).natDegree≤1 := by
    rw [Mum.V,add_comm];exact natDegree_linear_le
  obtain ⟨t,ht⟩ := line hw (v:= -V₀ α e d) (by rw [natDegree_neg];apply hv0)
    (a:= -8*α) (b:=16*(α^2-δ)) (by rw [sub_neg_eq_add];exact hU)
  rw [sub_neg_eq_add] at ht
  obtain ⟨j,hj⟩ := line hw (hv0 r r₁) hV
  rw [←hub] at hs hh hj
  rw [←hvb] at hh hj
  let k := W.leadingCoeff
  have hk : k≠0 := leadingCoeff_ne_zero.mpr (fun he => by rw [he,natDegree_zero] at hw;omega)
  let f₁ : K := -1/(2*k)
  let l := (4*k*α+t)/(4*k)
  let m := (4*k*α+j)/(4*k)
  have hf : 2*k*f₁= -1 := by unfold f₁;field_simp
  have hl : 4*k*l=4*k*α+t := by unfold l; field_simp
  have hm : 4*k*m=4*k*α+j := by unfold m; field_simp
  refine ⟨b,c,e',d',-δ*l+f₁*e,-δ+f₁*d,l,1,f₁,hh,?_,one_ne_zero,?_,?_,?_,?_⟩
  · unfold f₁; exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hk)
  · simpa only [map_one] using root_identity (e:=e) (d:=d) (δ:=δ) (b:=b) (c:=c)
      hk hf hl ht hs
  · ring
  · ring
  · exact slope (e:=e) (d:=d) (e':=e') (d':=d') (δ:=δ) (b:=b) (c:=c) hk hf hl hm ht hj
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoDescentCore
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
open Polynomial
noncomputable section
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def Normalized : Prop := ∀ {α δ c d : K}, Ge (ι α) 0 →
    Mum.U (-8*α) (16*(α^2-δ)) ∣ (Mum.V c d)^2-f (-2) →
    ∃ u:Lˣ, (u:L)=1-ι δ*lam (ι α)^2 ∧
      ∃ j : ImageElt (-2), SignedImage.project (f (-2)) j=(u:Units.ModPow L 2)
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def IntegralCof : Prop := ∀ {α δ d e:K}, Ge (ι α) 0 → Ge (ι δ) 0 →
    Mum.U (-8*α) (16*(α^2-δ)) ∣ (Mum.V (32*(e-d*α)) (8*d))^2-f (-2) →
    Ge (2*ι d*ι e) 0
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem force_square (H:Trivial18) (normalized_mu:Normalized) {α δ d e:K} (ha:Ge (ι α) 0) (hδ:Ge (ι δ) 10)
    (h:Mum.U (-8*α) (16*(α^2-δ)) ∣ (Mum.V (32*(e-d*α)) (8*d))^2-f (-2)) :
    IsSquare (1-ι δ*lam (ι α)^2) := by
  obtain ⟨u,hu,j,hu'⟩ := normalized_mu ha h
  have hmu := H j u hu' (by rw [hu];exact (near22 ha hδ).weak (by decide))
  obtain ⟨x,hx⟩ := Units.ModPow.mk_eq_one_iff_exists_val_eq_pow.mp hmu
  exact ⟨x, by rw [←hu,hx,sq]⟩
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem undo_scale {α δ:L} (ha:Ge α 0) (h:IsSquare (1-δ*lam α^2)) :
    IsSquare ((θ/4-α)^2-δ) := by
  obtain ⟨z,hz⟩ := h
  let T:=θ/4-α
  have hT : T≠0 := (atTh.sub ha (by decide)).1
  change 1-δ*T⁻¹^2=z*z at hz
  refine ⟨T*z,?_⟩
  change T^2-δ=T*z*(T*z)
  rw [inv_pow,←div_eq_mul_inv] at hz
  field_simp at hz
  linear_combination hz
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem descend_core (H:Trivial18) (hn:Normalized) (e_ge:IntegralCof) {n:ℕ} {α δ d e s:K} (ha:Ge (ι α) 0)
    (hδ:At (ι δ) (30*(n:ℤ)+10)) (hs:Ge (ι s-P^5) 10)
    (hh:Ge (ι δ-4^n*(ι s)^2) (30*(n:ℤ)+40)) (hd:At (4*ι δ*ι d^2) 0)
    (h:Mum.U (-8*α) (16*(α^2-δ)) ∣ (Mum.V (32*(e-d*α)) (8*d))^2-f (-2)) : False := by
  induction n generalizing α δ d e with
  | zero =>
    have hns := force_square H hn ha (hδ.ge.weak (by omega)) h
    rw [pow_zero,one_mul] at hh
    exact critical_reject ha hs hh hns
  | succ n ih =>
    have he := e_ge ha (hδ.ge.weak (by omega)) h
    have hns := force_square H hn ha (hδ.ge.weak (by omega)) h
    have hr := undo_scale ha hns
    obtain ⟨q,rfl⟩ : ∃ q:K, δ=4*q := ⟨δ/4,by ring⟩
    have h0 : 4*q≠0 := fun hh => hδ.1 (by rw [hh,map_zero])
    obtain ⟨b,c,e',d',z0,z1,z2,z3,f',h',_,_,ht,hf,hg,hd'⟩ := tangent h0 h hr
    rw [map_mul,map_ofNat] at hr hd hδ hh
    have hq : At (ι q) (30*(n:ℤ)+10) := by
      have hq' := hδ.div at4
      rw [mul_div_cancel_left₀ _ at4.1] at hq'
      exact ⟨hq'.1,hq'.2.trans (by omega)⟩
    have hq' : Ge (ι q-4^n*ι s^2) (30*(n:ℤ)+40) := by
      have hh' := hh.div at4
      rw [pow_succ',show (4*ι q-4*4^n*ι s^2)/4=ι q-4^n*ι s^2 by ring] at hh'
      exact hh'.weak (by omega)
    obtain ⟨hb,hc,hp,hdp⟩ := half_bounds ha hq (by omega) hd he hr ht hf hg hd'
    have ha' : Ge (ι (α-b/2)) 0 := by
      rw [map_sub,map_div₀,map_ofNat]
      exact ha.sub ((hb.div at2).weak (by omega))
    have hh' : Ge (ι b^2/4-ι c-4^n*ι s^2) (30*(n:ℤ)+40) := by
      have hsum := (hc.weak (by omega:30*(n:ℤ)+40≤30*(n:ℤ)+10+30)).add hq'
      rwa [sub_add_sub_cancel] at hsum
    apply ih ha' _ _ _ h'
    · rw [map_sub,map_div₀,map_ofNat,map_pow];exact hp
    · rw [map_sub,map_div₀,map_ofNat,map_pow];exact hh'
    · rw [map_sub,map_div₀,map_ofNat,map_pow];exact hdp
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoValue
open Polynomial
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
noncomputable section
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 12000 in
theorem normalized_mu {α δ c d : K} (ha : Ge ((algebraMap K L) α) 0)
    (h : Mum.U (-8*α) (16*(α^2-δ)) ∣ (Mum.V c d)^2-f (-2)) :
    ∃ u:Lˣ, (u:L)=1-(algebraMap K L) δ*lam ((algebraMap K L) α)^2 ∧
      ∃ j : ImageElt (-2), SignedImage.project (f (-2)) j=(u:Units.ModPow L 2) := by
  apply twist_normalized (s := (-2)) (α := α) (δ := δ) _ h
  exact (atTh.sub ha (by decide)).1
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoInitialMu
open Polynomial
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
open Mum
noncomputable section
set_option maxRecDepth 7000 in
set_option maxHeartbeats 45000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 24000 in
theorem e_eq {α δ d e:K} (h : U (-8*α) (16*(α^2-δ)) ∣
    (Mum.V (32*(e-d*α)) (8*d))^2-f (-2)) :
    2*d*e=5*α^4+10*α^2*δ+δ^2 := by
  have hh := (dvd_U (-2) _ _ _ _).mp h
  unfold r₁ at hh
  linear_combination -(hh.2)/256
set_option maxRecDepth 7000 in
set_option maxHeartbeats 45000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 24000 in
theorem e_ge {α δ d e:K} (ha:Ge ((algebraMap K L) α) 0) (hd:Ge ((algebraMap K L) δ) 0)
    (h : U (-8*α) (16*(α^2-δ)) ∣ (Mum.V (32*(e-d*α)) (8*d))^2-f (-2)) :
    Ge (2*(algebraMap K L) d*(algebraMap K L) e) 0 := by
  have he := congrArg (algebraMap K L) (e_eq h)
  simp only [map_mul,map_add,map_pow,map_ofNat] at he
  rw [he]
  have c5 : At (5:L) 0 := ⟨by norm_num, v_odd (n:=5) (by decide)⟩
  have c10 : At (10:L) 15 := by
    rw [show (10:L)=2*5 by norm_num]
    simpa using at2.mul c5
  exact ((c5.ge.mul (show Ge (((algebraMap K L) α)^4) 0 by simpa using ha.raise 4)).add
    ((((c10.ge.weak (by decide : (0:ℤ) ≤ 15)).mul (show Ge (((algebraMap K L) α)^2) 0 by simpa using ha.raise 2)).mul hd))).add (show Ge (((algebraMap K L) δ)^2) 0 by simpa using hd.raise 2)
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoDescend
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
open Polynomial
noncomputable section
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5000 in
set_option synthInstance.maxSize 2048 in
theorem descend (H:Trivial18) {n:ℕ} {α δ d e s:K} (ha:Ge (ι α) 0)
    (hδ:At (ι δ) (30*(n:ℤ)+10)) (hs:Ge (ι s-P^5) 10)
    (hh:Ge (ι δ-4^n*(ι s)^2) (30*(n:ℤ)+40)) (hd:At (4*ι δ*ι d^2) 0)
    (h:Mum.U (-8*α) (16*(α^2-δ)) ∣ (Mum.V (32*(e-d*α)) (8*d))^2-f (-2)) : False :=
  descend_core H (fun h₀ h₁ => normalized_mu h₀ h₁)
    (fun h₀ h₁ h₂ => e_ge h₀ h₁ h₂) ha hδ hs hh hd h
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoSecant
open Polynomial
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
open Mum
noncomputable section
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 24000 in
theorem secant {x x₀ y y₀:K} (h : (32*y)^2=(f (-2)).eval (4*x))
    (h₀ : (32*y₀)^2=(f (-2)).eval (4*x₀)) (hne:x≠x₀) :
    let α := (x+x₀)/2
    let r := (x-x₀)/2
    let δ := r^2
    let d := (y+y₀)/(2*r)
    let e := (y-y₀)/2
    U (-8*α) (16*(α^2-δ)) ∣ (Mum.V (32*(e-d*α)) (8*d))^2-f (-2) := by
  dsimp only
  have hr : x-x₀ ≠ 0 := sub_ne_zero.mpr hne
  let v := Mum.V (32*((y-y₀)/2-(y+y₀)/(2*((x-x₀)/2))*((x+x₀)/2))) (8*((y+y₀)/(2*((x-x₀)/2))))
  change U (-8*((x+x₀)/2)) (16*(((x+x₀)/2)^2-((x-x₀)/2)^2)) ∣ v^2-f (-2)
  have hu : U (-8*((x+x₀)/2)) (16*(((x+x₀)/2)^2-((x-x₀)/2)^2)) =
      (X-C (4*x))*(X-C (4*x₀)) := by
    unfold U
    conv_rhs => simp only [sub_mul,mul_sub,←map_mul]
    rw [show (16:K)*(((x+x₀)/2)^2-((x-x₀)/2)^2)=(4*x)*(4*x₀) by ring]
    rw [show (-8:K)*((x+x₀)/2)= -(4*x+4*x₀) by ring,map_neg,map_add]
    ring
  rw [hu]
  have h4 : (4:K)*x-4*x₀≠0 := by
    rw [←mul_sub];exact mul_ne_zero (by norm_num) hr
  refine (isCoprime_X_sub_C_of_isUnit_sub h4.isUnit).mul_dvd ?_ ?_
  · rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_pow]
    have hv : v.eval (4*x)=32*y := by
      simp only [v,Mum.V,eval_add,eval_mul,eval_C,eval_X]
      field_simp [hr]
      <;> ring
    rw [hv,h,sub_self]
  · rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_pow]
    have hv : v.eval (4*x₀)= -32*y₀ := by
      simp only [v,Mum.V,eval_add,eval_mul,eval_C,eval_X]
      field_simp [hr]
      <;> ring
    rw [hv,show (-32:K)*y₀= -(32*y₀) by ring,neg_sq,h₀,sub_self]
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 24000 in
theorem start_of_center {n:ℕ} {x x₀ y y₀:K}
    (hx : Ge ((algebraMap K L) x₀) 0)
    (hr : At ((algebraMap K L) ((x-x₀)/2)) (15*n+5))
    (hs : Ge ((algebraMap K L) (((x-x₀)/2)/(2:K)^n)-P^5) 10)
    (hv : At ((algebraMap K L) y+(algebraMap K L) y₀) 0)
    (h : (32*y)^2=(f (-2)).eval (4*x))
    (h₀ : (32*y₀)^2=(f (-2)).eval (4*x₀)) :
    ∃ α δ d e s:K, Ge ((algebraMap K L) α) 0 ∧ At ((algebraMap K L) δ) (30*n+10) ∧
      Ge ((algebraMap K L) s-P^5) 10 ∧ Ge ((algebraMap K L) δ-4^n*((algebraMap K L) s)^2) (30*n+40) ∧
      At (4*(algebraMap K L) δ*((algebraMap K L) d)^2) 0 ∧
      U (-8*α) (16*(α^2-δ)) ∣ (Mum.V (32*(e-d*α)) (8*d))^2-f (-2) := by
  let r : K := (x-x₀)/2
  have hr0 : r≠0 := fun h => hr.1 (by change (algebraMap K L) r=0; rw [h,map_zero])
  have hne : x≠x₀ := fun h => hr0 (by simp [r,h])
  refine ⟨(x+x₀)/2,r^2,(y+y₀)/(2*r),(y-y₀)/2,r/2^n,?_,?_,hs,?_,?_,secant h h₀ hne⟩
  · rw [show (x+x₀)/2=x₀+r by dsimp [r];ring,map_add]
    exact hx.add (hr.ge.weak (by positivity))
  · rw [map_pow]
    have hrd : At ((algebraMap K L) r) (15*(n:ℤ)+5) := hr
    convert hrd.square using 1 <;> omega
  · left
    simp only [map_pow,map_div₀,map_ofNat]
    field_simp
    have hpow : ((2:L)^n)^2=4^n := by
      rw [←pow_mul,show (4:L)=2^2 by norm_num,←pow_mul,Nat.mul_comm 2 n]
    simp [hpow]
  · have hrL : (algebraMap K L) r≠0 := hr.1
    simp only [map_pow,map_div₀,map_add,map_mul,map_ofNat]
    convert hv.square using 1
    · field_simp [hrL]
      <;> ring
    · norm_num
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoNoCenter
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
open Polynomial
noncomputable section
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5000 in
set_option synthInstance.maxSize 2048 in
theorem no_center (H:Trivial18) {n:ℕ} {x x₀ y y₀:K}
    (hx : Ge (ι x₀) 0)
    (hr : At (ι ((x-x₀)/2)) (15*n+5))
    (hs : Ge (ι (((x-x₀)/2)/(2:K)^n)-P^5) 10)
    (hv : At (ι y+ι y₀) 0)
    (h : (32*y)^2=(f (-2)).eval (4*x))
    (h₀ : (32*y₀)^2=(f (-2)).eval (4*x₀)) : False := by
  obtain ⟨_,_,_,_,_,ha,hδ,hs',hh,hd,hdv⟩ := start_of_center hx hr hs hv h h₀
  exact descend H ha hδ hs' hh hd hdv
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoStartVal
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
open NumberField IsDedekindDomain WithZero
noncomputable section
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem sum_at {y y₀ s t E:L} (hs:Ge s 5) (ht:Ge t 5) (hE:At E 0)
    (hy:y*(1-s)=3*E*(1+s)) (hy₀:y₀*(1-t)=3*E*(1+t)) :
    At ((12/E)^2*y/32+(12/E)^2*y₀/32) 0 := by
  have he : ((12/E)^2*y/32+(12/E)^2*y₀/32)*E*(1-s)*(1-t)=27*(1-s*t) := by
    have hscl : (12/E)^2*E^2=144 := by rw [←mul_pow,div_mul_cancel₀ _ hE.1];norm_num
    apply mul_left_cancel₀ hE.1
    linear_combination (y+y₀)*(1-s)*(1-t)*hscl/32 + 9*(1-t)*hy/2 + 9*(1-s)*hy₀/2
  apply start_peel _ hE
  apply start_peel _ (at1.sub hs (by decide))
  apply start_peel _ (at1.sub ht (by decide))
  rw [he,show (27:L)=3^3 by norm_num]
  exact (at3.pow 3).mul (at1.sub (hs.mul ht) (by decide))
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem start_val {x x₀ y y₀ t t₀:K} {n:ℕ}
    (ht:Ge (ι t) 0) (ht₀:Ge (ι t₀) 0) (hn:At (ι (t-t₀)) (15*(n+1)))
    (h : x^5*(1-a*t)^2=(eps (-2))^3*(1+a*t+(a*t)^2) ∧ y*(1-a*t)=3*eps (-2)*(1+a*t))
    (h₀ : x₀^5*(1-a*t₀)^2=(eps (-2))^3*(1+a*t₀+(a*t₀)^2) ∧ y₀*(1-a*t₀)=3*eps (-2)*(1+a*t₀)) :
    Ge (ι (c (-2)*x₀/4)) 0 ∧ At (ι ((c (-2)*x/4-c (-2)*x₀/4)/2)) (15*n+5) ∧
      Ge (ι (((c (-2)*x/4-c (-2)*x₀/4)/2)/(2:K)^n)-P^5) 10 ∧
      At (ι ((c (-2))^2*y/32)+ι ((c (-2))^2*y₀/32)) 0 := by
  have hE : At (ι (eps (-2))) 0 := by
    have he : eps (-2)=((1-a)^2)⁻¹ := by
      have hh : eps (-2)*((1-a)^2)=1 := by
        rw [←eps_one,sq,←eps_add,←eps_add,show (-2:ℤ)+(1+1)=0 by decide,eps_zero]
      exact eq_inv_of_mul_eq_one_left hh
    rw [he,map_inv₀,map_pow,map_sub,map_one]
    exact (at1.sub atT.ge (by decide)).square.inv
  have hs : Ge (ι a*ι t) 5 := atT.ge.mul ht
  have hs₀ : Ge (ι a*ι t₀) 5 := atT.ge.mul ht₀
  have hd : At (ι a*ι t-ι a*ι t₀) (5+15*(n+1)) := by
    rw [←mul_sub,←map_sub];exact atT.mul hn
  have hx := congrArg ι h.1
  have hy := congrArg ι h.2
  have hx₀ := congrArg ι h₀.1
  have hy₀ := congrArg ι h₀.2
  simp only [map_mul,map_add,map_pow,map_sub,map_one,map_ofNat] at hx hy hx₀ hy₀
  have hdx := start_diff_at hs hs₀ hE hx hx₀ hd
  have hc : At (ι (c (-2)/4)) 0 := by
    rw [show c (-2)/4=3/eps (-2) by rw [c];ring,map_div₀,map_ofNat]
    exact at3.div hE
  have hA : At (ι ((c (-2)*x/4-c (-2)*x₀/4)/2)) (15*n+5) := by
    rw [show (c (-2)*x/4-c (-2)*x₀/4)/2=(c (-2)/4)*(x-x₀)/2 by ring,map_div₀,map_mul,map_sub,map_ofNat]
    have hh := (hc.mul hdx).div at2
    exact ⟨hh.1,hh.2.trans (by omega)⟩
  refine ⟨?_,hA,initial_digit ?_,?_⟩
  · rw [show c (-2)*x₀/4=c (-2)/4*x₀ by ring,map_mul]
    exact (hc.mul (start_val_x hs₀ hE hx₀)).ge
  · rw [map_div₀,map_pow,map_ofNat]
    have hh := hA.div (at2.pow n)
    exact ⟨hh.1,hh.2.trans (by omega)⟩
  · simp only [c,map_div₀,map_pow,map_mul,map_ofNat]
    exact sum_at hs hs₀ hE hy hy₀
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoCenters
open Polynomial
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 12000 in
theorem center : Proj (-2) 1 (-1) (a^2+a+1) (-(a+1)^2) := by
  refine ⟨isCoprime_one_left,?_,?_⟩
  · rw [IsTwist]
    field_simp [eps_ne (-2)]
    rw [eps_minus_two]
    linear_combination (-12*a^7-60*a^6-180*a^5-384*a^4-576*a^3-632*a^2-432*a-184)*a_relation
  · rw [eps_minus_two];push_cast
    linear_combination 8*a_relation
set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 12000 in
theorem scaled_monic {x y:K} (h : IsTwist (-2) x y) :
    (32*((c (-2))^2*y/32))^2=(f (-2)).eval (4*(c (-2)*x/4)) := by
  convert on_model h using 2 <;> ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 12000 in
theorem u_ne_at {u:ℤ} (hu:u % 2=1) : At ((algebraMap K L) (u:K)) 0 := by
  have hd : ¬2∣u := fun h => by
    have hh := Int.emod_eq_zero_of_dvd h
    omega
  have h0 : (u:ℤ)≠0 := by omega
  rw [map_intCast]
  exact ⟨Int.cast_ne_zero.mpr h0,v_odd hd⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 12000 in
theorem normalized_proj {u v:ℤ} {x y:K} (hu:u % 2=1) (h:Proj (-2) u v x y) :
    let t := (v:K)/u
    x^5*(1-a*t)^2=(eps (-2))^3*(1+a*t+(a*t)^2) ∧
    y*(1-a*t)=3*eps (-2)*(1+a*t) := by
  dsimp only
  have hu0 : (u:K)≠0 := by
    have hn : u≠0 := by omega
    exact Int.cast_ne_zero.mpr hn
  have h1 : eps (-2)*y^2=3*(4*x^5-eps (-2)^3) := by
    rw [h.2.1]
    field_simp [eps_ne (-2)]
  have h2 : x^5*(u-v*a)^2 = eps (-2)^3*((u:K)^2+u*v*a+(v:K)^2*a^2) := by
    linear_combination
      -(u-v*a)^2/12*h1+eps (-2)*(y*(u-v*a)+3*eps (-2)*(u+v*a))/12*h.2.2
  constructor
  · field_simp [hu0]
    linear_combination h2
  · field_simp [hu0]
    linear_combination h.2.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 12000 in
theorem diff_normalized {R:Type} [Field R] (x y w z E:R)
    (hw : w^5*(1-x)^2=E^3*(1+x+x^2))
    (hz : z^5*(1-y)^2=E^3*(1+y+y^2)) :
    (w^5-z^5)*(1-x)^2*(1-y)^2=3*E^3*(x-y)*(1-x*y) := by
  linear_combination (1-y)^2*hw-(1-x)^2*hz
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoRatio
open NumberField
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
noncomputable section
set_option maxHeartbeats 150000 in
set_option maxRecDepth 4000 in
theorem atUnitDen {q:ℤ} (hq : q % 2=1) : At ((algebraMap K L) (q:K)) 0 := by
  have hd : ¬2∣q := fun h => by have hh:=Int.emod_eq_zero_of_dvd h; omega
  have hn : (q:ℤ)≠0 := by omega
  rw [map_intCast]
  exact ⟨Int.cast_ne_zero.mpr hn,v_odd hd⟩
set_option maxHeartbeats 150000 in
set_option maxRecDepth 4000 in
theorem atNumerator {d:ℤ} (hd:d≠0) (h2:2∣d) :
    ∃ n:ℕ, At ((algebraMap K L) (d:K)) (15*((n:ℤ)+1)) := by
  obtain ⟨z,hz⟩ := h2
  have hz0 : z≠0 := fun h => hd (by rw [hz,h,mul_zero])
  refine ⟨multiplicity (2:ℤ) z, ?_⟩
  rw [hz,map_intCast,Int.cast_mul, Int.cast_ofNat]
  have hv : At (z:L) (15*(multiplicity (2:ℤ) z:ℤ)) :=
    ⟨Int.cast_ne_zero.mpr hz0,v_int hz0⟩
  convert at2.mul hv using 1
  ring
set_option maxHeartbeats 150000 in
set_option maxRecDepth 4000 in
theorem raw_ratio {u v q p:ℤ} (hu:u % 2=1) (hq:q % 2=1)
    (hneq:q*v-p*u≠0) (h2:2∣q*v-p*u) :
    Ge ((algebraMap K L) ((v:K)/u)) 0 ∧ Ge ((algebraMap K L) ((p:K)/q)) 0 ∧ ∃ n:ℕ,
    At ((algebraMap K L) ((v:K)/u-(p:K)/q)) (15*((n:ℤ)+1)) := by
  have hu0 := atUnitDen hu
  have hq0 := atUnitDen hq
  have hint (a:ℤ) : Ge ((algebraMap K L) (a:K)) 0 := by
    rw [map_intCast]
    by_cases h:a=0
    · exact Or.inl (by simp [h])
    · exact Or.inr (by rw [v_int h]; positivity)
  have hl : (u:K)≠0 := fun h => hu0.1 (by rw [h,map_zero])
  have hr : (q:K)≠0 := fun h => hq0.1 (by rw [h,map_zero])
  refine ⟨?_,?_,?_⟩
  · rw [map_div₀]; simpa using (hint v).div hu0
  · rw [map_div₀]; simpa using (hint p).div hq0
  · obtain ⟨n,hn⟩ := atNumerator hneq h2
    refine ⟨n,?_⟩
    rw [show (v:K)/u-(p:K)/q=(((q*v-p*u:ℤ):K))/((u:K)*q) by
      push_cast; field_simp [hl,hr],map_div₀,map_mul]
    simpa using hn.div (hu0.mul hq0)
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoProjection
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
noncomputable section
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 90000 in
theorem odd_project (H:Trivial18) {u v:ℤ} {x y:K}
    (hu:u % 2=1) (hv:v % 2=1) (h:Proj (-2) u v x y) : u = -v := by
  by_contra hne
  have h1 : 1*v-(-1)*u ≠ 0 := by omega
  have h2 : 2 ∣ 1*v-(-1)*u := by omega
  obtain ⟨ht,ht₀,n,hn⟩ := raw_ratio hu (by decide : (1:ℤ) % 2=1) h1 h2
  obtain ⟨ha,hr,hs,hy⟩ := start_val ht ht₀ hn (normalized_proj hu h)
    (normalized_proj (by decide) center)
  exact no_center H ha hr hs hy (scaled_monic h.2.1) (scaled_monic center.2.1)
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 90000 in
theorem projected (H:Trivial18) {u v:ℤ} {x y:K}
    (hu:u % 2=1) (h:Proj (-2) u v x y) : u = -v := by
  by_cases hv:v % 2=1
  · exact odd_project H hu hv h
  have he : Ge (ι ((v:K)/u)) 15 := by
    obtain ⟨z,hz⟩ := (show 2 ∣ v by omega)
    rw [map_div₀,map_intCast,hz,Int.cast_mul,Int.cast_ofNat]
    simpa only [sub_zero,add_zero] using (at2.ge.mul (even_cast z)).div (u_ne_at hu)
  exact (even_project H h.2.1 he (normalized_proj hu h).1).elim
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end

