import Conjectures.Goldbach.Anon16Fermat5p17.APrincipal
import Conjectures.Goldbach.Anon16Fermat5p17.APole
import Conjectures.Goldbach.Anon16Fermat5p17.ANear

section
/- Adapted from Anon16Fermat5p11.Part110 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo
open LocalTwo (B upP downP up down translate)
noncomputable section

theorem translateStar {D E : Type*} [CommRing D] [CommRing E] (φ : D →+* E)
    {A B : D} {F G : E} (c : E)
    (ha : φ A = F+G*c-c^2) (hb : φ B = G-2*c)
    (x : QuadraticAlgebra D A B) :
    translate φ c ha hb (star x) = star (translate φ c ha hb x) := by
  apply QuadraticAlgebra.ext
  · change φ (star x).re - c*φ (star x).im = φ x.re - c*φ x.im + G*φ x.im
    rw [QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,map_add,map_mul,hb,map_neg]; ring
  · change φ (star x).im = -φ x.im
    rw [QuadraticAlgebra.im_star,map_neg]

theorem incStar (x : Integral) : inc (star x) = star (inc x) := by
  unfold inc
  apply translateStar

theorem redStar (x : Integral) : red (star x) = star (red x) := by
  unfold red
  apply translateStar

abbrev barFiber : Fiber ≃ₐ[K[X]] Fiber := QuadraticAlgebra.starAlgEquiv

theorem fiberConj (I : Ideal Rational) :
    (((I.map (Ideals.conjugate c17f)).comap inc).map red) =
      ((I.comap inc).map red).map barFiber := by
  apply Ideal.ext
  intro y
  rw [Ideal.mem_map_iff_of_surjective _ redSurj,
    Ideal.mem_map_iff_of_surjective _ barFiber.surjective]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [Ideal.mem_comap,Ideal.mem_map_iff_of_surjective _
      (Ideals.conjugate c17f).surjective] at hx
    obtain ⟨z,hz,he⟩ := hx
    change star z = inc x at he
    have hm : star x ∈ I.comap inc := by
      rw [Ideal.mem_comap,incStar,←he,star_star]; exact hz
    exact ⟨red (star x),Ideal.mem_map_of_mem red hm,by
      change star (red (star x)) = red x
      rw [redStar,star_star]⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ redSurj).mp hu
    refine ⟨star x,?_,redStar x⟩
    rw [Ideal.mem_comap,incStar]
    exact Ideal.mem_map_of_mem (Ideals.conjugate c17f) (show inc x ∈ I from hx)

theorem affineRed (p : B[X]) :
    red (affine p) = algebraMap K[X] Fiber (p.map down) := by
  apply QuadraticAlgebra.ext
  · change downP p - 0*downP 0 = downP p
    rw [zero_mul,sub_zero]
  · exact map_zero downP

theorem pin_fiber {I : Ideal Rational} {p : B[X]} (hi : Pinned I p) (hp : p.Monic)
    {g : Fiber} (hg : ((I.comap inc).map CLocalTwo.red)^exponent=Ideal.span {g}) :
    g.norm=(p.map down)^exponent := by
  let _ := ASDomain chartSeventeen
  have hn : red (affine p) ≠ 0 := by
    rw [affineRed]
    exact (map_ne_zero_iff _ QuadraticAlgebra.algebraMap_injective).mpr (hp.map down).ne_zero
  have h := congrArg (fun J : Ideal Rational => ((J.comap inc).map red)^exponent) hi
  rw [contractMul,Ideal.map_mul,fiberConj,mul_pow,←Ideal.map_pow barFiber,hg,Ideal.map_span,
      Set.image_singleton,Ideal.span_singleton_mul_span_singleton,contractPrimitive hn,
      Ideal.map_span,Set.image_singleton,affineRed,Ideal.span_singleton_pow,
      ←map_pow,Ideal.span_singleton_eq_span_singleton] at h
  obtain ⟨u,hu⟩ := h
  rw [LocalTwo.fiber_unit u.isUnit,mul_one] at hu
  change g * star g = _ at hu
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hu
  exact QuadraticAlgebra.algebraMap_injective hu

end
end F517Half.COverlap
end

section
/- Adapted from Anon16Fermat5p11.Part111 by bangbangcow. -/
namespace F517Half.COverlap
open Polynomial Ideals CLocalTwo F517Profile
open LocalTwo (B upP up down downKer upInj)
noncomputable section

def Origin (I : Ideal Rational) (p : B[X]) (H : Integral) (k d i : ℕ) :=
  0<k ∧ (i=1 ∨ i=8) ∧ p.Monic ∧ p.natDegree=d ∧ Pinned I p ∧
    Near (I.comap inc) k H ∧ H.norm.natDegree=d ∧ IsUnit (H.norm.coeff d) ∧
    Perturb down k d i (C (H.norm.coeff d)*p) H.norm ∧
    (i = 1 → d = 2 ∧ H.norm = (X-C 5)*(X-C 5) ∧ p.eval 5 = 0)

theorem pinP : Pinned pointP (X-C 5) := by
  rw [←finiteP]
  exact pin_pair (finiteDiv (by norm_num))

theorem finite_near {x y u : B} {k : ℕ} (he : y^2+390625*y=x^17+5^16) (hz : down y=0)
    (hx : x = 5 + 2^k*u) :
    Near ((finiteI x y * pointP.map (conjugate c17f)).comap inc) k (affine (X-C 5)) := by
  have hx' := finite_lift he hz hx
  let J := pointP.map (conjugate c17f)
  have hh : (pointP*J).comap inc ≤ (finiteI x y * J).comap inc ⊔ Ideal.span {(2:Integral)^k} := by
    rw [contractMul,contractMul]
    refine le_trans (Ideal.mul_mono hx' le_rfl) ?_
    rw [Ideal.sup_mul]
    exact sup_le le_sup_left (Ideal.mul_le_left.trans le_sup_right)
  have hf : affine (X-C 5) ∈ (pointP*J).comap inc := by
    rw [Ideal.mem_comap,show pointP*J = _ from pinP]
    exact Ideal.subset_span (by simp)
  obtain ⟨t,ht,r,hr,he'⟩ := Submodule.mem_sup.mp (hh hf)
  obtain ⟨e,hd⟩ := Ideal.mem_span_singleton.mp hr
  exact ⟨t,ht,e,by rw [←he',hd]⟩

theorem finite_origin {x y : B} (he : y^2+390625*y=x^17+5^16)
    (hz : down y=0) (hn : x ≠ 5) :
    ∃ k, Origin (finiteI x y * pointP.map (conjugate c17f))
      ((X-C x)*(X-C 5)) (affine (X-C 5)) k 2 1 := by
  obtain ⟨k,u,hk,hx,hu⟩ := dyadic_finite he hn
  have hp : Pinned (finiteI x y) (X-C x) := pin_pair (finiteDiv he)
  have hct : ∀ a : B, ((X-C a)*(X-C (5:B))).natDegree=2 := by
    intro a
    rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero,
      natDegree_X_sub_C,natDegree_X_sub_C]
  have hnorm : (affine (X-C 5)).norm = (X-C 5)*(X-C 5) := by
    rw [QuadraticAlgebra.norm_def]
    change (X-C 5)*(X-C 5)+(-390625)*(X-C 5)*0-(X^17+5^16)*0*0 = (_:B[X])
    ring
  have hm : (affine (X-C 5)).norm.coeff 2=1 := by
    rw [hnorm,←hct 5,coeff_natDegree]
    exact ((monic_X_sub_C _).mul (monic_X_sub_C _)).leadingCoeff
  refine ⟨k,hk,Or.inl rfl,(monic_X_sub_C _).mul (monic_X_sub_C _),hct _,hp.mul pinP.conj,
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

theorem pole_origin {x y : ℚ} (h : ¬∃ a : B, up a=x) (hy : y^2+390625*y=x^17+5^16) :
    ∃ (I : Ideal Rational) (p : B[X]) (k : ℕ), Origin I p z k 17 8 := by
  obtain ⟨k,hk,p,l,e,hm,hd,_,hg,_,_,hv,hnear⟩ := CPole.at_pole h hy
  have hn : z.norm = -CPole.base := by
    rw [QuadraticAlgebra.norm_def]
    change 0*0+(-390625)*0*1-(X^17+5^16)*1*1 = -(X^17+5^16:B[X])
    ring
  have hc : z.norm.coeff 17 = -1 := by rw [hn,coeff_neg,CPole.base_coeff]
  refine ⟨CPole.I p l,p,k,hk,Or.inr rfl,hm,hd,pin_pair hv,
    ⟨_,hnear,-affine (-(C e*X^9)),by ring⟩,?_,?_,?_,by intro hbad; omega⟩
  · rw [hn,natDegree_neg,CPole.base,←map_ofNat (C : B →+* B[X]) 5,←map_pow,
      natDegree_X_pow_add_C]
  · rw [hc];exact isUnit_one.neg
  · have ne : C (-1:B)*p = -p := by rw [map_neg,map_one];ring
    rw [hc,ne,hn]
    obtain ⟨E,he,hE,hD⟩ := hg
    refine ⟨-E,by rw [he];ring,?_,?_⟩
    · rw [Polynomial.map_neg];exact neg_ne_zero.mpr hE
    · rw [Polynomial.map_neg,natDegree_neg,hD]

theorem integral_y {x : B} {y : ℚ} (hy : y^2+390625*y=(up x)^17+5^16) :
    ∃ l : B, up l=y ∧ l^2+390625*l=x^17+5^16 := by
  rcases CPole.unit_or_den y with ⟨l,hl⟩|⟨n,hn,a,ha,heq⟩
  · refine ⟨l,hl,upInj ?_⟩
    simpa only [map_add,map_pow,map_mul,map_ofNat,hl] using hy
  · have hu : a^2+390625*a*2^n=(x^17+5^16)*(2^n)^2 := by
      apply upInj
      simp only [map_add,map_mul,map_pow,map_ofNat,←heq]
      linear_combination (2^n)^2*hy
    have hd := congrArg down hu
    simp only [map_pow,map_mul,map_add,map_ofNat,show (2:GoodTwo.K)=0 by decide,zero_pow hn.ne',
      zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hd
    exact False.elim (pow_ne_zero 2 ha hd)

theorem origin_model {x y : ℚ} (hy : y^2+390625*y=x^17+5^16) (hn : x ≠ 5) :
    ∃ I p H k d i, Origin I p H k d i := by
  by_cases hx : ∃ a : B, up a=x
  · obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,_,he⟩ := integral_y hy
    have ha : a ≠ 5 := by rintro rfl;exact hn (map_ofNat up _)
    have hc : ∃ t : B, t^2+390625*t=a^17+5^16 ∧ down t=0 := by
      by_cases hb : down b=0
      · exact ⟨b,he,hb⟩
      · refine ⟨-390625-b,by linear_combination he,?_⟩
        rw [map_sub,map_neg,map_ofNat]
        exact (by decide : ∀ t : GoodTwo.K, t ≠ 0 → -390625-t=0) _ hb
    obtain ⟨t,ht,h0⟩ := hc
    obtain ⟨k,hk⟩ := finite_origin ht h0 ha
    exact ⟨_,_,_,k,2,1,hk⟩
  · obtain ⟨I,p,k,hk⟩ := pole_origin hx hy
    exact ⟨I,p,z,k,17,8,hk⟩

theorem origin_of_C17 {x y : ℚ} (hy : 5*y^2=4*x^17+1) (hn : x ≠ 1) :
    ∃ I p H k d i, Origin I p H k d i := by
  apply origin_model (x:=5*x) (y:=(5^9*y-5^8)/2)
  · linear_combination (5^17/4)*hy
  · intro he;apply hn;linarith

end
end F517Half.COverlap
end

section
noncomputable section
namespace F517Half.COverlap
open Polynomial GoodTwo F517Profile
open LocalTwo (B down)

variable {n k m : ℕ} {t w : K[X]} {f g p : B[X]}

theorem Choice.ne (h : Choice t) : t ≠ allBits := by
  intro e
  have h1 := congrArg (fun a : K[X] => a.coeff 1) e
  rcases h with rfl|rfl <;> norm_num [allBits,coeff_add,coeff_X_pow,coeff_X,coeff_one] at h1

theorem Choice.change (h : Choice t) :
    ∃ w : K[X], w ≠ allBits ∧ Lo 5 (t*X^5+t^2-w*X^5) := by
  rcases h with rfl|rfl
  · refine ⟨X^4+X^3+X^2+1,?_,?_⟩
    · intro he
      have h1 := congrArg (fun a : K[X] => a.coeff 1) he
      norm_num [allBits,coeff_add,coeff_X_pow,coeff_X,coeff_one] at h1
    · rw [show (X^4+X^2+1)*X^5+(X^4+X^2+1:K[X])^2-(X^4+X^3+X^2+1)*X^5=X^4+1 by
        simp only [CharTwo.add_sq];ring]
      exact degree_le_natDegree.trans_lt (by norm_cast;compute_degree!)
  · refine ⟨X^4+X^3+X^2,?_,?_⟩
    · intro he
      have h0 := congrArg (fun a : K[X] => a.coeff 0) he
      norm_num [allBits,coeff_add,coeff_X_pow,coeff_X] at h0
    · rw [show (X^4+X^2)*X^5+(X^4+X^2:K[X])^2-(X^4+X^3+X^2)*X^5=X^4 by
        simp only [CharTwo.add_sq];ring]
      exact degree_le_natDegree.trans_lt (by norm_cast;compute_degree!)

theorem Window.lifted (h : Window 1 n f g t) (hg : Full down n g) (ht : Choice t) (r : ℕ) :
    ∃ w : K[X], w ≠ allBits ∧ Window (r+1) (n*2^r) (f^(2^r)) (g^(2^r)) w := by
  cases r with
  | zero => exact ⟨t,ht.ne,by simpa using h⟩
  | succ r =>
    obtain ⟨w,hw,hs⟩ := ht.change
    exact ⟨w,hw,h.rise hg hs r⟩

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
  have hs : Lo n ((E.map down-F.map down)*X^5) := by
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

end F517Half.COverlap
end
end

section
noncomputable section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517Profile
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
  rw [show (X-1)*X^5-(X-1)*(X-1)*allBits=(X-1:K[X]) by unfold allBits;ring]
  exact degree_le_natDegree.trans_lt (by norm_cast;compute_degree!)

end F517Half.COverlap
end
end
