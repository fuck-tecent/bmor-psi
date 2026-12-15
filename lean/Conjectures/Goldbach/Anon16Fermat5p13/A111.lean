import Conjectures.Goldbach.Anon16Fermat5p13.A107

/- Adapted from Anon16Fermat5p11.Part111 by bangbangcow. -/
namespace F513Half.COverlap
open Polynomial Ideals CLocalTwo F513Profile
open LocalTwo (B upP up down downKer upInj)
noncomputable section

def Origin (I : Ideal Rational) (p : B[X]) (H : Integral) (k d i : ℕ) :=
  0<k ∧ (i=1 ∨ i=6) ∧ p.Monic ∧ p.natDegree=d ∧ Pinned I p ∧
    Near (I.comap inc) k H ∧ H.norm.natDegree=d ∧ IsUnit (H.norm.coeff d) ∧
    Perturb down k d i (C (H.norm.coeff d)*p) H.norm ∧
    (i = 1 → d = 2 ∧ H.norm = (X-C 5)*(X-C 5) ∧ p.eval 5 = 0)

theorem pinP : Pinned pointP (X-C 5) := by
  rw [←finiteP]
  exact pin_pair (finiteDiv (by norm_num))

theorem finite_near {x y u : B} {k : ℕ} (he : y^2+15625*y=x^13+5^12) (hz : down y=0)
    (hx : x = 5 + 2^k*u) :
    Near ((finiteI x y * pointP.map (conjugate c13f)).comap inc) k (affine (X-C 5)) := by
  have hx' := finite_lift he hz hx
  let J := pointP.map (conjugate c13f)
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

theorem finite_origin {x y : B} (he : y^2+15625*y=x^13+5^12)
    (hz : down y=0) (hn : x ≠ 5) :
    ∃ k, Origin (finiteI x y * pointP.map (conjugate c13f))
      ((X-C x)*(X-C 5)) (affine (X-C 5)) k 2 1 := by
  obtain ⟨k,u,hk,hx,hu⟩ := dyadic_finite he hn
  have hp : Pinned (finiteI x y) (X-C x) := pin_pair (finiteDiv he)
  have hct : ∀ a : B, ((X-C a)*(X-C (5:B))).natDegree=2 := by
    intro a
    rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero,
      natDegree_X_sub_C,natDegree_X_sub_C]
  have hnorm : (affine (X-C 5)).norm = (X-C 5)*(X-C 5) := by
    rw [QuadraticAlgebra.norm_def]
    change (X-C 5)*(X-C 5)+(-15625)*(X-C 5)*0-(X^13+5^12)*0*0 = (_:B[X])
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

theorem pole_origin {x y : ℚ} (h : ¬∃ a : B, up a=x) (hy : y^2+15625*y=x^13+5^12) :
    ∃ (I : Ideal Rational) (p : B[X]) (k : ℕ), Origin I p z k 13 6 := by
  obtain ⟨k,hk,p,l,e,hm,hd,_,hg,_,_,hv,hnear⟩ := CPole.at_pole h hy
  have hn : z.norm = -CPole.base := by
    rw [QuadraticAlgebra.norm_def]
    change 0*0+(-15625)*0*1-(X^13+5^12)*1*1 = -(X^13+5^12:B[X])
    ring
  have hc : z.norm.coeff 13 = -1 := by rw [hn,coeff_neg,CPole.base_coeff]
  refine ⟨CPole.I p l,p,k,hk,Or.inr rfl,hm,hd,pin_pair hv,
    ⟨_,hnear,-affine (-(C e*X^7)),by ring⟩,?_,?_,?_,by intro hbad; omega⟩
  · rw [hn,natDegree_neg,CPole.base,←map_ofNat (C : B →+* B[X]) 5,←map_pow,
      natDegree_X_pow_add_C]
  · rw [hc];exact isUnit_one.neg
  · have ne : C (-1:B)*p = -p := by rw [map_neg,map_one];ring
    rw [hc,ne,hn]
    obtain ⟨E,he,hE,hD⟩ := hg
    refine ⟨-E,by rw [he];ring,?_,?_⟩
    · rw [Polynomial.map_neg];exact neg_ne_zero.mpr hE
    · rw [Polynomial.map_neg,natDegree_neg,hD]

theorem integral_y {x : B} {y : ℚ} (hy : y^2+15625*y=(up x)^13+5^12) :
    ∃ l : B, up l=y ∧ l^2+15625*l=x^13+5^12 := by
  rcases CPole.unit_or_den y with ⟨l,hl⟩|⟨n,hn,a,ha,heq⟩
  · refine ⟨l,hl,upInj ?_⟩
    simpa only [map_add,map_pow,map_mul,map_ofNat,hl] using hy
  · have hu : a^2+15625*a*2^n=(x^13+5^12)*(2^n)^2 := by
      apply upInj
      simp only [map_add,map_mul,map_pow,map_ofNat,←heq]
      linear_combination (2^n)^2*hy
    have hd := congrArg down hu
    simp only [map_pow,map_mul,map_add,map_ofNat,show (2:GoodTwo.K)=0 by decide,zero_pow hn.ne',
      zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hd
    exact False.elim (pow_ne_zero 2 ha hd)

theorem origin_model {x y : ℚ} (hy : y^2+15625*y=x^13+5^12) (hn : x ≠ 5) :
    ∃ I p H k d i, Origin I p H k d i := by
  by_cases hx : ∃ a : B, up a=x
  · obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,_,he⟩ := integral_y hy
    have ha : a ≠ 5 := by rintro rfl;exact hn (map_ofNat up _)
    have hc : ∃ t : B, t^2+15625*t=a^13+5^12 ∧ down t=0 := by
      by_cases hb : down b=0
      · exact ⟨b,he,hb⟩
      · refine ⟨-15625-b,by linear_combination he,?_⟩
        rw [map_sub,map_neg,map_ofNat]
        exact (by decide : ∀ t : GoodTwo.K, t ≠ 0 → -15625-t=0) _ hb
    obtain ⟨t,ht,h0⟩ := hc
    obtain ⟨k,hk⟩ := finite_origin ht h0 ha
    exact ⟨_,_,_,k,2,1,hk⟩
  · obtain ⟨I,p,k,hk⟩ := pole_origin hx hy
    exact ⟨I,p,z,k,13,6,hk⟩

theorem origin_of_C13 {x y : ℚ} (hy : 5*y^2=4*x^13+1) (hn : x ≠ 1) :
    ∃ I p H k d i, Origin I p H k d i := by
  apply origin_model (x:=5*x) (y:=(5^7*y-5^6)/2)
  · linear_combination (5^13/4)*hy
  · intro he;apply hn;linarith

end
end F513Half.COverlap
