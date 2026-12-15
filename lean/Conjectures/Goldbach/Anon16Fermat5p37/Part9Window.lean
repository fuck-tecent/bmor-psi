import Conjectures.Goldbach.Anon16Fermat5p37.Part9Origin

/- Degree 37 adaptation of kkkkkkyle's A113–115, FWindow, FColor, FMatch
and FFinite, using the full eighteen coefficients. -/

section
noncomputable section
namespace F537Half.COverlap
open Polynomial GoodTwo F537Profile
open LocalTwo (B down)

def Lo (n : ℕ) (p : K[X]) := p.degree < (n : WithBot ℕ)

variable {n m k : ℕ} {a b c t w : K[X]}

theorem Lo.add (ha : Lo n a) (hb : Lo n b) : Lo n (a+b) :=
  degree_add_le _ _ |>.trans_lt (max_lt ha hb)

theorem Lo.sub (ha : Lo n a) (hb : Lo n b) : Lo n (a-b) :=
  degree_sub_le _ _ |>.trans_lt (max_lt ha hb)

theorem Lo.mul (ha : Lo n a) (hb : b.natDegree ≤ m) : Lo (n+m) (a*b) := by
  unfold Lo
  rw [degree_mul,Nat.cast_add]
  exact lt_of_le_of_lt (add_le_add_right (degree_le_of_natDegree_le hb) _)
    (WithBot.add_lt_add_right (by simp) ha)

theorem Lo.shift (ha : Lo (n+18) (a*X^18)) : Lo n a := by
  rw [Lo,degree_lt_iff_coeff_zero] at ha ⊢
  intro i hi
  rw [←coeff_mul_X_pow a 18 i]
  exact ha _ (by omega)

theorem Lo.sq (ha : Lo n a) : Lo (n+n) (a^2) := by
  by_cases hz : a=0
  · simp [hz,Lo]
  rw [pow_two]
  exact ha.mul ((natDegree_lt_iff_degree_lt hz).mpr ha).le

theorem square_slice (ha : a.natDegree = n) (he : Lo n (b*X^18-a*t))
    (ht : Lo 18 (t*X^18+t^2-w*X^18)) : Lo (n*2) ((a*b+b^2)*X^18-a^2*w) := by
  have hs := (he.mul ha.le).mul (show (X^18:K[X]).natDegree ≤ 18 by rw [natDegree_X_pow])
  have hh := (hs.add (he.sq.mul (show (1:K[X]).natDegree ≤ 18 by simp))).add
    (show Lo (n+n+18) ((t*X^18+t^2-w*X^18)*a^2) by
      rw [add_comm (n+n)]
      exact ht.mul (by rw [natDegree_pow,ha,two_mul]))
  rw [mul_one,show (b*X^18-a*t)^2=(b*X^18)^2-(a*t)^2 by rw [CharTwo.sub_eq_add,CharTwo.add_sq,CharTwo.sub_eq_add]] at hh
  apply Lo.shift
  rw [mul_two]
  convert hh using 1
  ring

def Window (k n : ℕ) (f g : B[X]) (t : K[X]) : Prop :=
  ∃ E : B[X], f=g+2^k*E ∧ Lo n (E.map down*X^18-g.map down*t)

variable {f g p : B[X]}

theorem Window.mul_left (h : Window k n f g t) (hp : Full down m p) :
    Window k (m+n) (p*f) (p*g) t := by
  obtain ⟨E,he,ht⟩ := h
  refine ⟨p*E,by rw [he];ring,?_⟩
  rw [Polynomial.map_mul,Polynomial.map_mul,add_comm m n]
  convert ht.mul hp.2.le using 1
  ring

theorem Window.odd (h : Window k n f g t) (hg : Full down n g)
    (hk : 0 < k) {r : ℕ} (hr : Odd r) : Window k (n*r) (f^r) (g^r) t := by
  obtain ⟨E,he,ht⟩ := h
  have hfg : f.map down=g.map down := by
    rw [he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,
      two_poly (by decide : (2:K)=0),zero_pow hk.ne',zero_mul,add_zero]
  let T := ∑ j ∈ Finset.range r, f^j*g^(r-1-j)
  have hm : T.map down = (g.map down)^(r-1) := by
    change mapRingHom down (∑ j ∈ Finset.range r, f^j*g^(r-1-j)) = _
    rw [map_sum]
    simp only [map_mul,map_pow,show mapRingHom down f = f.map down from rfl,
      show mapRingHom down g = g.map down from rfl,hfg]
    rw [geom_sum₂_self]
    obtain ⟨s,rfl⟩ := hr
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,two_poly (by decide : (2:K)=0),
      zero_mul,zero_add,Nat.cast_one,one_mul]
  refine ⟨E*T,?_,?_⟩
  · rw [← sub_eq_iff_eq_add',← mul_assoc,← sub_eq_iff_eq_add'.mpr he]
    exact (Commute.all f g).mul_geom_sum₂ r |>.symm
  rw [Polynomial.map_mul,hm,Polynomial.map_pow]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.pos.ne'
  rw [Nat.succ_sub_one,pow_succ (g.map down) s,Nat.mul_succ,add_comm]
  convert ht.mul (m:=n*s) (b:=(g.map down)^s) (by rw [natDegree_pow,hg.2,mul_comm]) using 1
  ring

end F537Half.COverlap
end

section
noncomputable section
namespace F537Half.COverlap
open Polynomial GoodTwo F537Profile
open LocalTwo (B down)

def allBits : K[X] := X^17+X^16+X^15+X^14+X^13+X^12+X^11+X^10+X^9+X^8+X^7+X^6+X^5+X^4+X^3+X^2+X^1+1

variable {n m k : ℕ} {t w : K[X]} {f g p : B[X]}

theorem Window.sqOne (h : Window 1 n f g t) (hg : Full down n g)
    (ht : Lo 18 (t*X^18+t^2-w*X^18)) : Window 2 (n*2) (f^2) (g^2) w := by
  obtain ⟨E,he,hs⟩ := h
  refine ⟨g*E+E^2,by rw [he];ring,?_⟩
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow]
  exact square_slice hg.2 hs ht

theorem Window.sqHigh (h : Window (k+2) n f g t) (hg : Full down n g) :
    Window (k+2+1) (n*2) (f^2) (g^2) t := by
  obtain ⟨E,he,hs⟩ := h
  refine ⟨g*E+2^(k+1)*E^2,?_,?_⟩
  · rw [he,pow_succ (2:B[X]) (k+2),pow_succ (2:B[X]) (k+1)];ring
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_ofNat,two_poly (by decide : (2:K)=0),zero_pow (Nat.succ_ne_zero _),
    zero_mul,add_zero,Polynomial.map_pow,mul_two]
  convert hs.mul hg.2.le using 1
  ring

theorem Window.high (h : Window 2 n f g t) (hg : Full down n g) (r : ℕ) :
    Window (r+2) (n*2^r) (f^(2^r)) (g^(2^r)) t := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ (2:ℕ),pow_mul,pow_mul,← mul_assoc]
    exact ih.sqHigh (hg.pow _)

theorem Window.rise (h : Window 1 n f g t) (hg : Full down n g)
    (ht : Lo 18 (t*X^18+t^2-w*X^18)) (r : ℕ) :
    Window (r+2) (n*2^(r+1)) (f^(2^(r+1))) (g^(2^(r+1))) w := by
  rw [pow_succ' (2:ℕ),←mul_assoc,pow_mul,pow_mul g]
  exact (h.sqOne hg ht).high (hg.pow _) r

end F537Half.COverlap
end

section
noncomputable section
namespace F537Half.COverlap
open Polynomial GoodTwo F537Profile
open LocalTwo (B down)

variable {n k m : ℕ} {t w : K[X]} {f g p : B[X]}

theorem Window.flip (h : Window k n f g t) (hk : 0 < k) : Window k n g f t := by
  obtain ⟨E,he,hs⟩ := h
  refine ⟨-E,by rw [he];ring,?_⟩
  rw [Polynomial.map_neg,he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_ofNat,two_poly (by decide : (2:K)=0),zero_pow hk.ne',zero_mul,add_zero,
    CharTwo.neg_eq]
  exact hs

local instance : CharZero B := baseZero

theorem Window.agree (h : Window k n f g t) (h' : Window k n p g w)
    (hg : Full down n g) (ha : TopAgree k n f p) : t=w := by
  obtain ⟨E,rfl,hE⟩ := h
  obtain ⟨F,rfl,hF⟩ := h'
  have hs : Lo n ((E.map down-F.map down)*X^18) := by
    rw [Lo,degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_mul_X_pow']
    split
    · rw [coeff_sub,sub_eq_zero]
      exact ha.eq_residual (by decide : (2:K)=0) _ (by omega)
    · rfl
  have hh : Lo n (g.map down*(t-w)) := by
    convert hs.sub (hE.sub hF) using 1
    ring
  by_contra hne
  have hd := (natDegree_lt_iff_degree_lt (mul_ne_zero hg.1 (sub_ne_zero.mpr hne))).mpr hh
  rw [natDegree_mul hg.1 (sub_ne_zero.mpr hne),hg.2] at hd
  omega

end F537Half.COverlap
end

section
noncomputable section
namespace F537Half.COverlap
open Polynomial GoodTwo CLocalTwo F537Profile
open LocalTwo (B down)
local instance : CharZero B := baseZero

private theorem linear_at_one {a : K[X]} (ha : a.natDegree=1) (he : a.eval 1 = 0) :
    a=X-1 := by
  have hn := ne_zero_of_natDegree_gt (show 0 < a.natDegree by omega)
  have hu : a.leadingCoeff = 1 := (by decide : ∀ t : K, t≠0 → t=1) _ (leadingCoeff_ne_zero.mpr hn)
  have hd := dvd_iff_isRoot.mpr (show a.IsRoot 1 from he)
  have hm := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C 1) hd
    (show a.natDegree ≤ (X-C 1:K[X]).natDegree by rw [ha,natDegree_X_sub_C])
  rwa [hu,map_one,one_mul] at hm

theorem Origin.bits {I : Ideal Rational} {p : B[X]} {H : Integral} {k d : ℕ}
    (ho : Origin I p H k d 1) :
    Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm allBits := by
  obtain ⟨_,_,_,hd,_,_,hD,_,⟨E,he,hE,hn⟩,hh⟩ := ho
  obtain ⟨rfl,hg,hp⟩ := hh rfl
  have hv : E.eval 5=0 := by
    have h := congrArg (fun a : B[X] => a.eval 5) he
    simp only [eval_mul,eval_add,eval_C,eval_pow,eval_ofNat,hp,hg,eval_sub,eval_X,
      sub_self,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by norm_num))
  have he' : E.map down=X-1 := by
    apply linear_at_one (by omega)
    rw [←show down 5=1 by rw [map_ofNat];decide,eval_map_apply,hv,map_zero]
  rw [hd,←coeff_natDegree,hD]
  refine ⟨E,he,?_⟩
  rw [he',hg,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,map_ofNat,show (5:K)=1 by decide,map_one]
  rw [show (X-1)*X^18-(X-1)*(X-1)*allBits=(X-1:K[X]) by unfold allBits;ring]
  exact degree_le_natDegree.trans_lt (by norm_cast;compute_degree!)

end F537Half.COverlap
end

section
/- Adapted from Anon16Fermat5p11.Part113 by bangbangcow. -/
section
namespace F537Half.COverlap
open Polynomial GoodTwo CLocalTwo F537Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero
abbrev barIntegral : Integral ≃ₐ[B[X]] Integral := QuadraticAlgebra.starAlgEquiv

variable {I L : Ideal Rational} {p q : B[X]} {H u : Integral} {k n d i : ℕ}

theorem Pinned.integral (hi : Pinned I p) (hp : p.Monic) :
    I.comap inc * (I.comap inc).map barIntegral = Ideal.span {affine p} := by
  have hf : (I.comap inc).map barIntegral = (I.map (F513Half.Ideals.conjugate c13f)).comap inc := by
    apply Ideal.ext
    intro a
    rw [Ideal.mem_map_iff_of_surjective _ barIntegral.surjective,Ideal.mem_comap,
      Ideal.mem_map_iff_of_surjective _ (F513Half.Ideals.conjugate c13f).surjective]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨inc t,ht,(incStar t).symm⟩
    · rintro ⟨t,ht,he⟩
      change star t=inc a at he
      refine ⟨star a,?_,star_star a⟩
      rw [Ideal.mem_comap,incStar,←he,star_star]
      exact ht
  have hn : red (affine p) ≠ 0 := by
    rw [affineRed]
    exact (map_ne_zero_iff _ QuadraticAlgebra.algebraMap_injective).mpr (hp.map down).ne_zero
  rw [hf,←contractMul,hi,contractPrimitive hn]

theorem affine_dvd (h : affine p ∣ affine q) : p ∣ q := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z.re,?_⟩
  have hh := congrArg QuadraticAlgebra.re hz
  change q = p*z.re+(X^37+5^36)*0*z.im at hh
  simpa using hh

theorem norm_link (hi : Pinned I p) (hp : p.Monic) (hl : Pinned L q) (hq : q.Monic)
    (hh : (L.comap inc)^n=Ideal.span {u}*(I.comap inc)) :
    u.norm*p = C u.norm.leadingCoeff*q^n := by
  have he : Ideal.span {affine (q^n)} = Ideal.span {affine (u.norm*p)} := by
    rw [map_pow,←Ideal.span_singleton_pow,←hl.integral hq,mul_pow,←Ideal.map_pow,hh,
      Ideal.map_mul,mul_mul_mul_comm,hi.integral hp,Ideal.map_span,Set.image_singleton,
      Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,map_mul]
    have hstar : u * barIntegral u=affine u.norm :=
      (QuadraticAlgebra.algebraMap_norm_eq_mul_star u).symm
    rw [hstar]
  have h1 := affine_dvd (Ideal.span_singleton_le_span_singleton.mp he.le)
  have h2 := affine_dvd (Ideal.span_singleton_le_span_singleton.mp he.ge)
  have h := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (hq.pow n) h2
    (natDegree_le_of_dvd h1 (hq.pow n).ne_zero)
  rw [leadingCoeff_mul,hp.leadingCoeff,mul_one] at h
  exact h

theorem Near.scale {J : Ideal Integral} (h : Near J k H) (u : Integral) :
    Near (Ideal.span {u}*J) k (u*H) := by
  obtain ⟨t,ht,c,hc⟩ := h
  exact ⟨u*t,Ideal.mul_mem_mul (Ideal.subset_span (by simp)) ht,u*c,by rw [hc];ring⟩

theorem Near.rise {J : Ideal Integral} (h : Near J 1 H) (n : ℕ) :
    Near (J^(2^n)) (n+1) (H^(2^n)) := by
  obtain ⟨t,ht,c,hc⟩ := h
  rw [pow_one] at hc
  exact powerApprox _ ht hc n

theorem PerturbFlip {a b : B[X]} (h : Perturb down k d i a b) :
    Perturb down k d i b a := by
  obtain ⟨E,he,hE,hd⟩ := h
  exact ⟨-E,by rw [he];ring,by rw [Polynomial.map_neg];exact neg_ne_zero.mpr hE,
    by rw [Polynomial.map_neg,natDegree_neg,hd]⟩

end
end F537Half.COverlap

end

section
namespace F537Half.COverlap
open Polynomial GoodTwo CLocalTwo F537Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

end
end F537Half.COverlap
end
end

section
namespace F537Half.COverlap
open F537Curve.Ideals (normalPair pairNormalize)
open Polynomial CLocalTwo Ideals F513Half.Ideals F537Curve.Ideals
open LocalTwo (B down up upP upInj)
noncomputable section
local instance : CharZero B := baseZero

theorem lift_monic {p : B[X]} {q : ℚ[X]} (hp : p.Monic) (hq : q.Monic)
    (h : q ∣ upP p) : ∃ s : B[X], s.Monic ∧ upP s=q := by
  let _ : Algebra B ℚ := up.toAlgebra
  let _ : FaithfulSMul B ℚ := (faithfulSMul_iff_algebraMap_injective B ℚ).mpr upInj
  let _ : IsFractionRing B ℚ := IsFractionRing.of_field B ℚ (by
    intro z
    obtain ⟨n,b,hb⟩ := LocalTwo.clearQ z
    refine ⟨b,2^n,?_⟩
    change z=up b/up (2^n)
    rw [map_pow,map_ofNat,eq_div_iff (by positivity : (2:ℚ)^n ≠ 0),hb])
  obtain ⟨s,hs⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hp h
  rw [hq.leadingCoeff,map_one,mul_one] at hs
  refine ⟨s,?_,hs⟩
  apply upInj
  rw [map_one,← hq.leadingCoeff,←hs]
  exact (leadingCoeff_map_of_injective upInj _).symm

theorem pin_rational {I : Ideal Rational} {b u v : ℚ[X]} (hu : u ∣ c13f-v^2)
    (hI : I = Ideal.span {embed c13f b} * pairIdeal c13f u v) :
    I*I.map (conjugate c13f)= Ideal.span {embed c13f ((normalize b)^2 * normalize u)} := by
  have HB : Ideal.span {embed c13f b} = Ideal.span {embed c13f (normalize b)} := by
    apply le_antisymm
    · exact Ideal.span_singleton_le_span_singleton.mpr
        (map_dvd _ (normalize_dvd_iff.mpr dvd_rfl))
    · exact Ideal.span_singleton_le_span_singleton.mpr
        (map_dvd _ (dvd_normalize_iff.mpr dvd_rfl))
  have he : conjugate c13f (embed c13f b) = embed c13f b := (conjugate c13f).commutes _
  rw [hI,Ideal.map_mul,mul_mul_mul_comm,Ideal.map_span,Set.image_singleton,he,HB,
    pairNormalize c13f u v,pair_conj sep11 (normalize_dvd_iff.mpr hu),
    Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,
    map_mul,map_pow,sq]

theorem Good.normal {I : Ideal Rational} (hi : Good I) :
    ∃ (b u v : ℚ[X]) (q : B[X]), b ≠ 0 ∧ u.Monic ∧ u ∣ c13f-v^2 ∧
      I = Ideal.span {embed c13f b} * pairIdeal c13f u v ∧
      q.Monic ∧ Pinned I q ∧ upP q=(normalize b)^2 * u := by
  obtain ⟨b,u,v,hb,hu,hI⟩ := normalPair (f:=c13f) I hi.nonzero
  have ho := pin_rational hu hI
  obtain ⟨p,hp,hpI⟩ := hi
  rw [inc_affine] at hpI
  have H : embed c13f (upP p)*embed c13f (upP p) ∈ I*I.map (conjugate c13f) := by
    have hm := Ideal.mem_map_of_mem (conjugate c13f) hpI
    rw [show conjugate c13f (embed c13f (upP p)) = embed c13f (upP p) from (conjugate c13f).commutes _] at hm
    exact Ideal.mul_mem_mul hpI hm
  rw [ho,Ideal.mem_span_singleton,←map_mul] at H
  have hdiv := reflectDvd c13f _ _ H
  have hu0 : u ≠ 0 := ne_zero_of_dvd_ne_zero (show c13f-v^2 ≠ 0 by
    intro h
    have hh := congrArg natDegree (sub_eq_zero.mp h)
    rw [show c13f.natDegree=37 from natDegree_X_pow_sub_C _,natDegree_pow] at hh
    omega) hu
  have hmu := monic_normalize hu0
  obtain ⟨q,hq,hq'⟩ := lift_monic (hp.mul hp) (((monic_normalize hb).pow 2).mul hmu)
    (by rw [map_mul];exact hdiv)
  refine ⟨b,normalize u,v,q,hb,hmu,normalize_dvd_iff.mpr hu,?_,hq,?_,hq'⟩
  · rw [hI,pairNormalize c13f u v]
  · rw [Pinned,inc_affine,hq',ho]
end
end F537Half.COverlap
end

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part115.
   The degree-37 exceptional gap is tracked through a five-term window. -/

section
namespace F537Half.COverlap
open Polynomial GoodTwo CLocalTwo F537Profile F537BoundedPole
open LocalTwo (B down downP downPKer)
noncomputable section
local instance : CharZero B := baseZero

theorem leading_sign (G : Integral) :
    ∃ a : B, G.norm.leadingCoeff=(-1)^G.norm.natDegree*a^2 := by
  have hN : G.norm=normPoly (X^37+5^36) 3814697265625 G.re G.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  have hf : (X^37+5^36 : B[X]).natDegree=37 := by
    rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow,natDegree_X_pow_add_C]
  have hm : (X^37+5^36 : B[X]).Monic := by
    rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow]
    exact monic_X_pow_add_C _ (by decide)
  have hh : (3814697265625:B[X]).natDegree ≤ 18 := by
    rw [←map_ofNat (C : B →+* B[X]) 3814697265625,natDegree_C];decide
  rw [hN]
  by_cases him : G.im=0
  · refine ⟨G.re.leadingCoeff,?_⟩
    simp [normPoly,him,leadingCoeff_pow,natDegree_pow,pow_mul]
  by_cases hv : G.re=0 ∨ 2*G.re.natDegree < 2*G.im.natDegree+37
  · obtain ⟨hd,hl⟩ := norm_odd hf hm hh him hv
    refine ⟨G.im.leadingCoeff,?_⟩
    rw [hl,hd,pow_add,pow_mul];ring
  push Not at hv
  obtain ⟨hd,hl⟩ := norm_even hf hh hv.1 (b:=G.im) (Or.inr (by omega))
  exact ⟨G.re.leadingCoeff,by rw [hl,hd,pow_mul];ring⟩

structure Ready (L : Ideal Rational) (p : B[X]) (G : Integral) (E : B[X]) : Prop where
  near : Near ((L.comap inc)^exponent) 1 G
  degree : G.norm.natDegree = (p^exponent).natDegree
  unit : IsUnit G.norm.leadingCoeff
  error : C G.norm.leadingCoeff*p^exponent = G.norm+2*E
  height : E.natDegree ≤ (p^exponent).natDegree
  vanish : E.coeff (p^exponent).natDegree=0

theorem Pinned.prepare {L : Ideal Rational} {p : B[X]} (hi : Pinned L p) (hp : p.Monic) :
    ∃ G E, Ready L p G E := by
  obtain ⟨g,hg,hg'⟩ := residuePrincipal L (hi.good hp)
  obtain ⟨G,hG,hD,t,ht,e,he⟩ := first _ _ hg hg'
  have hnear : Near ((L.comap inc)^exponent) 1 G := ⟨t,ht,e,he⟩
  have hr := hnear.fixed (by decide : 0 < 1) (by rw [Ideal.map_pow,hg']) hG hD
  have hmod : downP G.norm=downP (p^exponent) := by
    rw [←redNorm,hr,pin_fiber hi hp hg',map_pow];rfl
  have hdeg : (downP G.norm).natDegree=(p^exponent).natDegree := by
    rw [hmod];exact (hp.pow exponent).natDegree_map down
  have hn : G.norm.natDegree=(p^exponent).natDegree := by
    rw [←hr,redNorm] at hD
    rw [hdeg] at hD
    exact hD.antisymm (by rw [←hdeg];exact natDegree_map_le)
  have hl : down G.norm.leadingCoeff=1 := by
    rw [←coeff_natDegree,hn,←coeff_map]
    change (downP G.norm).coeff _=_
    rw [hmod,←hdeg,hmod,coeff_natDegree]
    exact ((hp.pow exponent).map down).leadingCoeff
  have hu := unitLC (by rw [hl];exact one_ne_zero)
  have hz : downP (C G.norm.leadingCoeff*p^exponent - G.norm)=0 := by
    rw [map_sub,map_mul,show downP (C G.norm.leadingCoeff) = C (down G.norm.leadingCoeff) from
      map_C _,hl,map_one,one_mul,hmod,sub_self]
  obtain ⟨E,hE⟩ := downPKer.mp hz
  have h2 : (2:B[X]) ≠ 0 := by norm_num
  refine ⟨G,E,hnear,hn,hu,by linear_combination hE,?_,?_⟩
  · by_cases hE' : E=0
    · simp [hE']
    have h := natDegree_sub_le (C G.norm.leadingCoeff*p^exponent) G.norm
    rw [hE,natDegree_mul h2 hE',natDegree_C_mul hu.ne_zero,hn,max_self] at h
    exact le_trans (Nat.le_add_left _ _) h
  · have h := congrArg (fun f : B[X] => f.coeff (p^exponent).natDegree) hE
    rw [coeff_sub,coeff_C_mul,(hp.pow _).coeff_natDegree,mul_one,←hn,
      coeff_natDegree,sub_self,←map_ofNat (C:B →+* B[X]) 2,coeff_C_mul,hn] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

end
end F537Half.COverlap
end
end
