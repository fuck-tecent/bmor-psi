import Conjectures.Goldbach.Anon16Fermat5p37.Part9Classes

noncomputable section
namespace F537Curve
open Polynomial F537Profile F537Half F537Half.COverlap F537Half.CLocalTwo F513Half.Ideals Ideals
open F537Half.LocalTwo (B up down upP M downKer upInj)
local instance : IsDomain A := rationalDomain
local instance : CharZero B := baseZero

theorem vFive : padicValRat 2 (5:ℚ) = 0 := by
  rw [show (5 : ℚ) = ↑(5 : ℕ) from by norm_num, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
  rfl

theorem vTwo : padicValRat 2 (2:ℚ) = 1 := by
  simpa using padicValRat.self (p := 2) (by decide)

theorem vUp (a : B) : 0 ≤ padicValRat 2 (up a) ∧ (down a ≠ 0 → padicValRat 2 (up a) = 0) := by
  obtain ⟨m,s,rfl⟩ := IsLocalization.exists_mk'_eq M a
  have he := IsLocalization.mk'_spec B m s
  have hv (z : ℤ) (hz : (z : ZMod 2) ≠ 0) : padicValRat 2 (z:ℚ) = 0 := by
    rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mpr hz),Nat.cast_zero]
  have hs : (s.val:ZMod 2) ≠ 0 := s.prop
  have hs' : (s.val:ℚ) ≠ 0 := by
    intro e
    exact hs (by rw [Int.cast_eq_zero.mp e,Int.cast_zero])
  let a := IsLocalization.mk' B m s
  rw [show algebraMap ℤ B = Int.castRingHom B from Subsingleton.elim _ _] at he
  change a * (s.val:B) = (m:B) at he
  have hu := congrArg up he
  rw [map_mul,map_intCast,map_intCast] at hu
  by_cases ha : up a = 0
  · change 0 ≤ padicValRat 2 (up a) ∧ (down a ≠ 0 → padicValRat 2 (up a) = 0)
    simp [ha]
  have hh := congrArg (padicValRat 2) hu
  rw [padicValRat.mul ha hs',hv _ hs,add_zero] at hh
  change 0 ≤ padicValRat 2 (up a) ∧ (down a ≠ 0 → padicValRat 2 (up a) = 0)
  rw [hh]
  constructor
  · rw [padicValRat.of_int];simp
  · intro h
    apply hv
    have hd := congrArg down he
    rw [map_mul,map_intCast,map_intCast] at hd
    rw [←hd];exact mul_ne_zero h hs

theorem vOdd {a : B} (h : down a ≠ 0) :
    up a ≠ 0 ∧ padicValRat 2 (up a) = 0 := by
  refine ⟨?_,(vUp a).2 h⟩
  intro e
  exact h (by rw [upInj (e.trans (map_zero up).symm),map_zero])

theorem fromVal {x : ℚ} (h : 0 ≤ padicValRat 2 x) : ∃ a : B, up a=x := by
  rcases CPole.unit_or_den x with ha|⟨n,hn,a,ha,he⟩
  · exact ha
  obtain ⟨ha',hv⟩ := vOdd ha
  have hx : x ≠ 0 := by rintro rfl;exact ha' (he.symm.trans (zero_mul _))
  rw [←he,padicValRat.mul hx (by positivity),padicValRat.pow,vTwo] at hv
  omega

theorem vLayer {a e : B} {n : ℕ} (he : down e ≠ 0) (ha : a=2^n*e) :
    padicValRat 2 (up a) = n := by
  obtain ⟨h0,hv⟩ := vOdd he
  rw [ha,map_mul,map_pow,map_ofNat,padicValRat.mul (by positivity) h0,hv,
    padicValRat.pow,vTwo,mul_one,add_zero]

theorem barPoint (x y : ℚ) : bar (pt x y) = pt x (-y) := by
  have h : conjugate f (linear f (5^19*y/2)) = -linear f (5^19*(-y)/2) := by
    change star (linear f _) = _
    unfold linear
    rw [QuadraticAlgebra.star_mk]
    simp [neg_div]
  unfold bar pt pointIdeal
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,h,
    show conjugate f (embed f (X-C (5*x))) = embed f (X-C (5*x)) from (conjugate f).commutes _,
    Ideal.span_insert,Ideal.span_insert (embed f (X-C (5*x))) {linear f (5^19*(-y)/2)},
    Ideal.span_singleton_neg]

theorem onModel {x y : ℚ} (h : 5*y^2 = 4*x^37+1) :
    ((5^19*y-5^18)/2)^2+3814697265625*((5^19*y-5^18)/2)=(5*x)^37+5^36 := by
  linear_combination (5^37/4)*h

theorem finiteChart {x y u : B} {k : ℕ} (he : y^2+3814697265625*y=x^37+5^36)
    (hz : down y=0) (hk : 0<k) (hx : x = 5 + 2^k*u) (hu : down u ≠ 0) :
    Origin (finiteI x y * pointP.map (conjugate c13f))
      ((X-C x)*(X-C 5)) (affine (X-C 5)) k 2 1 := by
  have hp : Pinned (finiteI x y) (X-C x) := pin_pair (finiteDiv he)
  have hct : ∀ a : B, ((X-C a)*(X-C (5:B))).natDegree=2 := by
    intro a
    rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero,
      natDegree_X_sub_C,natDegree_X_sub_C]
  have hnorm : (affine (X-C 5)).norm = (X-C 5)*(X-C 5) := by
    rw [QuadraticAlgebra.norm_def]
    change (X-C 5)*(X-C 5)+(-3814697265625)*(X-C 5)*0-(X^37+5^36)*0*0 = (_:B[X])
    ring
  have hm : (affine (X-C 5)).norm.coeff 2=1 := by
    rw [hnorm,←hct 5,coeff_natDegree]
    exact ((monic_X_sub_C _).mul (monic_X_sub_C _)).leadingCoeff
  refine ⟨hk,Or.inl rfl,(monic_X_sub_C _).mul (monic_X_sub_C _),hct _,hp.mul pinP.conj,
    finite_near he hz hx,by rw [hnorm,hct],by rw [hm];exact isUnit_one,?_,
    fun _ => ⟨rfl,hnorm,by simp⟩⟩
  rw [hm,map_one,one_mul,hnorm]
  have hq : Perturb down k 1 1 (X-C x) (X-C 5) := by
    refine ⟨C (-u),?_,?_,?_⟩
    · rw [hx,map_add,map_mul,map_pow,map_ofNat (C : B →+* B[X]) 2,map_neg];ring
    · rw [map_C,map_neg];exact C_ne_zero.mpr (neg_ne_zero.mpr hu)
    · rw [map_C,natDegree_C]
  exact hq.mul_right (m:=1) (by
    unfold Full
    rw [Polynomial.map_sub,map_X,map_C]
    exact ⟨(monic_X_sub_C _).ne_zero,natDegree_X_sub_C _⟩)

theorem finiteStart {x y : ℚ} {k : ℕ} (h : 5*y^2 = 4*x^37+1) (hx : x ≠ 1)
    (hk : 0 < k) (hv : padicValRat 2 (x-1) = k) (hy : ‖((y-1:ℚ):Padic 2)‖ ≤ (1:ℝ)/4) :
    ∃ p H, Origin (pt x y * pt 1 (-1)) p H k 2 1 := by
  obtain ⟨r,hr⟩ := fromVal (x:=x-1) (by omega)
  let a := 5*(r+1)
  have ha : up a = 5*x := by unfold a;rw [map_mul,map_add,map_ofNat,map_one,hr];ring
  obtain ⟨b,hb,he⟩ := integral_y (x:=a) (by rw [ha];exact onModel h)
  have hz : down b = 0 := by
    by_contra hn
    obtain ⟨hb0,hv'⟩ := vOdd hn
    have hn' : ‖((up b:ℚ):Padic 2)‖ = 1 := by
      rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hb0),Padic.valuation_ratCast,hv']
      simp
    have ht : ‖(2:Padic 2)‖ = (1:ℝ)/2 := by simpa [one_div] using Padic.norm_p (p:=2)
    have hf : ‖(5:Padic 2)‖ = 1 := by
      simpa using (Padic.norm_natCast_eq_one_iff (p:=2) (n:=5)).mpr (by decide)
    have hb' : 2*up b = 5^19*(y-1)+4*5^18 := by rw [hb];ring
    have eq := congrArg (fun z : ℚ => ‖(z:Padic 2)‖) hb'
    push_cast at eq hy
    have ht' := Padic.nonarchimedean (5^19*((y:Padic 2)-1)) (4*5^18)
    rw [←eq,norm_mul,ht,hn',norm_mul,norm_pow,hf,one_pow,one_mul,
      norm_mul,norm_pow,hf,one_pow,mul_one,show (4:Padic 2)=2^2 by norm_num,norm_pow,ht] at ht'
    rcases le_max_iff.mp ht' with h|h <;> linarith
  have ha5 : a ≠ 5 := by intro e; rw [e,map_ofNat] at ha;exact hx (by linarith)
  obtain ⟨m,u,hm,hm',hu⟩ := dyadic_finite he ha5
  have hmk := vLayer (a:=a-5) hu (by rw [hm',add_sub_cancel_left])
  rw [map_sub,ha,map_ofNat,show 5*x-5=5*(x-1) by ring,
    padicValRat.mul (by norm_num) (sub_ne_zero.mpr hx),vFive,hv,zero_add] at hmk
  have hm'' : k = m := by omega
  subst m
  have e1 : finiteI a b = pt x y := by
    unfold finiteI pt
    rw [show upP (X-C a) = X-C (5*x) by
      change (X-C a : B[X]).map up=_
      rw [Polynomial.map_sub,map_X,map_C,ha],hb,
      show (5^19*y-5^18)/2+3814697265625/2 = 5^19*y/2 by ring]
    rfl
  have e2 : pointP = pt 1 1 := by unfold pointP pt;norm_num;rfl
  rw [←barPoint,←e1,←e2]
  exact ⟨_,_,finiteChart he hz hk hm' hu⟩

theorem productPrincipal {I J : Ideal A} {s : A} (hs : s ≠ 0)
    (hi : I ≤ Ideal.span {s}) (hj : J ≤ Ideal.span {star s})
    (h : s * star s ∈ I*J) : I = Ideal.span {s} := by
  refine le_antisymm hi ?_
  rw [Ideal.span_singleton_le_iff_mem]
  have hm := Ideal.mul_mono (le_refl I) hj h
  rw [mul_comm I,mul_comm s] at hm
  obtain ⟨b,hb,he⟩ := Ideal.mem_span_singleton_mul.mp hm
  have he' : b = s := mul_left_cancel₀ (star_ne_zero.mpr hs) he
  exact he' ▸ hb

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem poleRelation {x y : ℚ} {p : B[X]} {l t c : B} (hx : (5*x)*up t=1)
    (hy : (5^19*y-5^18)/2=up l*(5*x)^19) (hc : IsUnit c)
    (hp : (1-C t*X)*p=C c*(X^37+5^36-3814697265625*C l*X^19-(C l)^2*X^38)) :
    Same (pt x y * pairIdeal f (upP p) (CPole.v l)) 1 := by
  let u := X-C (5*x)
  let v := CPole.v l
  let s := sectionY f v
  have hs : s ≠ 0 := fun h => one_ne_zero
    (show (1:ℚ[X]) = 0 from congrArg QuadraticAlgebra.im h)
  have hnorm : s*star s = embed f (v^2-f) := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    apply congrArg (embed f)
    rw [QuadraticAlgebra.norm_def]
    change (-v)*(-v)+0*(-v)*1-f*1*1=v^2-f
    ring
  have hv : u ∣ v-C (5^19*y/2) := by
    rw [dvd_iff_isRoot,IsRoot.def]
    unfold v CPole.v
    rw [map_mul,map_pow,show upP X=X from map_X _,show upP (C l)=C (up l) from map_C _,
      eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_C,eval_C]
    linear_combination -hy
  have hpt : pt x y = Ideal.span {embed f u,s} := by
    obtain ⟨d,hd⟩ := hv
    have hlin : linear f (5^19*y/2) = s + embed f d * embed f u := by
      rw [←map_mul]
      apply QuadraticAlgebra.ext
      · change -C _ = -v + d*u
        linear_combination hd
      · change (1:ℚ[X]) = 1+0;ring
    unfold pt pointIdeal
    rw [hlin]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro a (rfl|ha)
      · exact Ideal.subset_span (by simp [u])
      rw [Set.mem_singleton_iff] at ha
      rw [ha]
      exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le]
      rintro a (rfl|ha)
      · exact Ideal.subset_span (by simp [u])
      rw [Set.mem_singleton_iff] at ha
      rw [ha]
      exact Ideal.mem_span_pair.mpr ⟨-embed f d,1,by unfold u;ring⟩
  have he := congrArg upP hp
  simp only [map_sub,map_mul,map_add,map_pow,map_ofNat,map_one,
    show upP X=X from map_X _,show upP (C l)=C (up l) from map_C _,
    show upP (C t)=C (up t) from map_C _] at he
  rw [←CPole.model_identity] at he
  have ht : up t ≠ 0 := right_ne_zero_of_mul (hx.symm ▸ one_ne_zero)
  have hq : C (up t) * (u * upP p) = upP (C c) * (v^2-f) := by
    have hh := congrArg (C : ℚ →+* ℚ[X]) hx
    rw [map_mul,map_one] at hh
    unfold u v f
    unfold CPole.model at he
    linear_combination -he - upP p * hh
  have hd : u * upP p ∣ v^2-f := by
    apply ((hc.map C).map upP).dvd_mul_left.mp
    rw [←hq];exact dvd_mul_left _ _
  have hd' : v^2-f ∣ u * upP p := by
    apply ((isUnit_iff_ne_zero.mpr ht).map C).dvd_mul_left.mp
    rw [hq];exact dvd_mul_left _ _
  let J := pt x y * pairIdeal f (upP p) (CPole.v l)
  have hj : J ≤ Ideal.span {s} := by
    unfold J
    rw [hpt]
    change Ideal.span {embed f u,s} * Ideal.span {embed f (upP p),s} ≤ _
    rw [Ideal.span_pair_mul_span_pair,Ideal.span_le]
    intro a ha
    rw [SetLike.mem_coe,Ideal.mem_span_singleton]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · rw [←map_mul]
      exact dvd_trans (show s ∣ embed f (v^2-f) by rw [←hnorm];exact dvd_mul_right _ _)
        (map_dvd _ hd')
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
  have hb : bar J ≤ Ideal.span {star s} := by
    have h := Ideal.map_mono (f:=conjugate f) hj
    rw [Ideal.map_span,Set.image_singleton] at h
    exact h
  have hint : s*star s ∈ J*bar J := by
    have h' : embed f (u*upP p) ∈ J*bar J := by
      unfold bar J
      rw [Ideal.map_mul,mul_mul_mul_comm,map_mul]
      apply Ideal.mul_mem_mul
      · rw [hpt]
        change embed f u ∈ pairIdeal f u v * Ideal.map (conjugate f) (pairIdeal f u v)
        rw [F537Half.Ideals.pair_conj (f:=f) sep11
          (dvd_sub_comm.mp (dvd_trans (dvd_mul_right _ _) hd))]
        exact Ideal.subset_span (by simp)
      · change embed f (upP p) ∈ pairIdeal f (upP p) v * Ideal.map (conjugate f) (pairIdeal f (upP p) v)
        rw [F537Half.Ideals.pair_conj (f:=f) sep11
          (dvd_sub_comm.mp (dvd_trans (dvd_mul_left _ _) hd))]
        exact Ideal.subset_span (by simp)
    rw [hnorm]
    exact (J*bar J).mem_of_dvd (map_dvd (embed f) hd) h'
  change Same J 1
  rw [productPrincipal hs hj hb hint]
  exact Same.principal hs

theorem poleStart {x y : ℚ} {k : ℕ} (h : 5*y^2 = 4*x^37+1) (hk : 0 < k)
    (hv : padicValRat 2 x = -(2*(k:ℤ))) :
    ∃ I : Ideal A, ∃ p H, Origin I p H k 37 18 ∧ Same (pt x y * (I : Ideal A)) 1 := by
  have hx : x ≠ 0 := by intro e;rw [e,padicValRat.zero] at hv;omega
  have hv5 : padicValRat 2 (5*x) = -(2*(k:ℤ)) := by
    rw [padicValRat.mul (by norm_num) hx,vFive,hv,zero_add]
  have hneg : ¬∃ a : B, up a=5*x := by
    rintro ⟨a,ha⟩
    have h0 := (vUp a).1
    rw [ha,hv5] at h0
    omega
  obtain ⟨t,l,w,ht,htx,hyl,he,_,hw,htw,m,hm,e,he0,hl⟩ :=
    CPole.pole_parameters hneg (onModel h)
  have ht0 : up t ≠ 0 := by intro hz;rw [hz,mul_zero] at htx;exact zero_ne_one htx
  have hv' := congrArg (padicValRat 2) htx
  rw [padicValRat.mul (mul_ne_zero (by norm_num) hx) ht0,hv5,padicValRat.one] at hv'
  let r := 1+5^36*t^37-3814697265625*t^18*l
  have hr : down r ≠ 0 := by
    simp [r,ht]
  have hh : l^2=t*r := by unfold r;linear_combination he
  have hh' := congrArg (fun a => padicValRat 2 (up a)) hh
  obtain ⟨hr0,hrv⟩ := vOdd hr
  change padicValRat 2 (up (l^2)) = padicValRat 2 (up (t*r)) at hh'
  rw [map_pow,map_mul,padicValRat.mul ht0 hr0,hrv,padicValRat.pow,vLayer he0 hl] at hh'
  have hmk : m=k := by omega
  subst m
  obtain ⟨c,hc,hmon,hd,hg⟩ := CPole.normal ht hw he0 hl
  let p := C c * CPole.raw t l w
  have hp : (1-C t*X)*p = C c * (X^37+5^36-3814697265625*C l*X^19-(C l)^2*X^38) := by
    unfold p
    rw [mul_left_comm,CPole.cover htw he]
  have hdiv := CPole.model_dvd hc hp
  have hnear : z + 2^k * affine (-(C e*X^19)) ∈ (CPole.I p l).comap inc := by
    rw [←CPole.H_close hl];exact CPole.H_mem _ _
  refine ⟨CPole.I p l,p,z,?_,poleRelation htx hyl hc hp⟩
  have hn : z.norm = -CPole.base := by
    rw [QuadraticAlgebra.norm_def]
    change 0*0+(-3814697265625)*0*1-(X^37+5^36)*1*1 = -(X^37+5^36:B[X])
    ring
  have hc : z.norm.coeff 37 = -1 := by rw [hn,coeff_neg,CPole.base_coeff]
  refine ⟨hk,Or.inr rfl,hmon,hd,pin_pair hdiv,
    ⟨_,hnear,-affine (-(C e*X^19)),by ring⟩,?_,?_,?_,by intro hbad; omega⟩
  · rw [hn,natDegree_neg,CPole.base,←map_ofNat (C : B →+* B[X]) 5,←map_pow,
      natDegree_X_pow_add_C]
  · rw [hc];exact isUnit_one.neg
  · have ne : C (-1:B)*p = -p := by rw [map_neg,map_one];ring
    rw [hc,ne,hn]
    obtain ⟨E,he,hE,hD⟩ := hg
    refine ⟨-E,by unfold p; rw [he];ring,?_,?_⟩
    · rw [Polynomial.map_neg];exact neg_ne_zero.mpr hE
    · rw [Polynomial.map_neg,natDegree_neg,hD]

end F537Curve
