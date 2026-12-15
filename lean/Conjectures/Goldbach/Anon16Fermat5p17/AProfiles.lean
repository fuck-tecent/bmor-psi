import Conjectures.Goldbach.Anon16Fermat5p17.ALocal
import Mathlib.RingTheory.Polynomial.GaussLemma
import Conjectures.Goldbach.Anon16Fermat5p17.AFinite
import Conjectures.Goldbach.Anon16Fermat5p17.APole

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part114. -/
section
namespace F517Half.Ideals
open Polynomial Submodule.IsPrincipal

def imIdeal {f : ℚ[X]} (I : Ideal (Curve f)) : Ideal ℚ[X] := by
  refine { carrier := {b | ∃ z ∈ I, z.im = b}, zero_mem' := ⟨0,I.zero_mem,rfl⟩, add_mem' := ?_, smul_mem' := ?_ }
  · rintro x y ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨z+w,I.add_mem hz hw,rfl⟩
  · rintro a b ⟨z,hz,rfl⟩
    refine ⟨embed f a*z,I.mul_mem_left _ hz,?_⟩
    change a*z.im+0*z.re+0*0*z.im=a*z.im
    ring

theorem spanPairHNF {f : ℚ[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ (a b : ℚ[X]) (z : Curve f), b ≠ 0 ∧ z.im = b ∧ b ∣ a ∧ b ∣ z.re ∧
      (∀ t, embed f t ∈ I ↔ a ∣ t) ∧ I = Ideal.span {embed f a,z} := by
  let a := generator (I.comap (embed f))
  let b := generator (imIdeal I)
  have ha : ∀ t, embed f t ∈ I ↔ a ∣ t :=
    fun _ => mem_iff_generator_dvd (I.comap (embed f))
  have hb : ∀ z ∈ I, b ∣ z.im :=
    fun z hz => (mem_iff_generator_dvd (imIdeal I)).mp ⟨z,hz,rfl⟩
  have hb' : ∀ z ∈ I, b ∣ z.re := by
    intro z hz
    have hh := hb _ (I.mul_mem_left (⟨0,1⟩ : Curve f) hz)
    change b ∣ 0*z.im+1*z.re+0*1*z.im at hh
    simpa using hh
  have h0 : b ≠ 0 := by
    intro e
    apply hi
    apply le_antisymm _ bot_le
    intro z hz
    rw [Submodule.mem_bot]
    apply QuadraticAlgebra.ext
    · exact zero_dvd_iff.mp ((congrArg (fun q : ℚ[X] => q ∣ z.re) e).mp (hb' z hz))
    · exact zero_dvd_iff.mp ((congrArg (fun q : ℚ[X] => q ∣ z.im) e).mp (hb z hz))
  obtain ⟨z,hz,hz'⟩ := (show ∃ z ∈ I, z.im = b from generator_mem (imIdeal I))
  have ha' := (ha a).mpr (dvd_refl _)
  refine ⟨a,b,z,h0,hz',hb' _ ha',hb' z hz,ha,?_⟩
  apply le_antisymm
  · intro t ht
    obtain ⟨c,hc⟩ := hb t ht
    let w := t - embed f c * z
    have hw : w ∈ I := I.sub_mem ht (I.mul_mem_left _ hz)
    have he : embed f w.re = w := by
      apply QuadraticAlgebra.ext
      · rfl
      · change 0=t.im-(c*z.im+0*z.re+0*0*z.im)
        rw [hc,hz'];ring
    have hw' := (ha w.re).mp (he.symm ▸ hw)
    obtain ⟨d,hd⟩ := hw'
    rw [hd,map_mul] at he
    exact Ideal.mem_span_pair.mpr ⟨embed f d,embed f c,by rw [mul_comm,he];unfold w;ring⟩
  · rw [Ideal.span_le]
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact ha'
    · exact hz

theorem normalPair {f : ℚ[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ b u v : ℚ[X], b ≠ 0 ∧ u ∣ f-v^2 ∧
      I = Ideal.span {embed f b} * pairIdeal f u v := by
  obtain ⟨a,b,z,hb,hz,⟨u,hu⟩,⟨w,hw⟩,ha,hI⟩ := spanPairHNF I hi
  let v := -w
  have he : z = embed f b * sectionY f v := by
    apply QuadraticAlgebra.ext
    · change z.re=b*(-v)+f*0*1
      rw [hw];unfold v;ring
    · change z.im=b*1+0*(-v)+0*0*1
      rw [hz];ring
  refine ⟨b,u,v,hb,?_,?_⟩
  · have hl : (sectionY f v)*star (sectionY f v)=embed f (v^2-f) := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
      apply congrArg (embed f)
      rw [QuadraticAlgebra.norm_def]
      change (-v)*(-v)+0*(-v)*1-f*1*1=v^2-f
      ring
    have hz' : z ∈ I := by rw [hI]; exact Ideal.subset_span (by simp)
    have hh := I.mul_mem_right (star (sectionY f v)) hz'
    rw [he,mul_assoc,hl,← map_mul] at hh
    have hd := (ha _).mp hh
    rw [hu] at hd
    exact dvd_sub_comm.mp ((mul_dvd_mul_iff_left hb).mp hd)
  · rw [hI,he,hu,map_mul]
    unfold pairIdeal
    rw [Ideal.span_insert,Ideal.span_insert (embed f u),Ideal.mul_sup,
      Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton]


theorem notFSquare {f : ℚ[X]} (hd : f.natDegree=17) (v : ℚ[X]) : f-v^2 ≠ 0 := by
  intro e
  have hh := congrArg natDegree (sub_eq_zero.mp e)
  rw [hd,natDegree_pow] at hh
  omega

theorem curveNormNe {f : ℚ[X]} (hd : f.natDegree=17) {z : Curve f} (hz : z ≠ 0) :
    QuadraticAlgebra.norm z ≠ 0 := by
  intro h
  rw [QuadraticAlgebra.norm_def] at h
  have hh : z.re^2=f*z.im^2 := by linear_combination h
  by_cases he : z.im=0
  · have he' : z.re = 0 := by
      by_contra h'
      exact pow_ne_zero 2 h' (by rw [hh,he];ring)
    exact hz (QuadraticAlgebra.ext he' he)
  have hf : f ≠ 0 := by intro e; rw [e,natDegree_zero] at hd;omega
  have hh' := congrArg natDegree hh
  rw [natDegree_pow,natDegree_mul hf (pow_ne_zero 2 he),hd,natDegree_pow] at hh'
  omega

theorem curveMulNe {f : ℚ[X]} (hd : f.natDegree=17) {z w : Curve f} (hz : z ≠ 0) (hw : w ≠ 0) :
    z*w ≠ 0 := by
  intro h
  have hh := congrArg QuadraticAlgebra.norm h
  rw [map_mul,QuadraticAlgebra.norm_zero] at hh
  exact mul_ne_zero (curveNormNe hd hz) (curveNormNe hd hw) hh

theorem pairNormalize (f u v : ℚ[X]) : pairIdeal f u v = pairIdeal f (normalize u) v := by
  have he : Ideal.span {embed f u} = Ideal.span {embed f (normalize u)} := by
    apply le_antisymm
    · exact Ideal.span_singleton_le_span_singleton.mpr (map_dvd (embed f) (normalize_dvd_iff.mpr dvd_rfl))
    · exact Ideal.span_singleton_le_span_singleton.mpr (map_dvd (embed f) (dvd_normalize_iff.mpr dvd_rfl))
  unfold pairIdeal
  rw [Ideal.span_insert,Ideal.span_insert (embed f (normalize u)),he]


end F517Half.Ideals
end

namespace F517Half.COverlap
open Polynomial CLocalTwo Ideals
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

theorem pin_rational {I : Ideal Rational} {b u v : ℚ[X]} (hu : u ∣ c17f-v^2)
    (hI : I = Ideal.span {embed c17f b} * pairIdeal c17f u v) :
    I*I.map (conjugate c17f)= Ideal.span {embed c17f ((normalize b)^2 * normalize u)} := by
  have HB : Ideal.span {embed c17f b} = Ideal.span {embed c17f (normalize b)} := by
    apply le_antisymm
    · exact Ideal.span_singleton_le_span_singleton.mpr
        (map_dvd _ (normalize_dvd_iff.mpr dvd_rfl))
    · exact Ideal.span_singleton_le_span_singleton.mpr
        (map_dvd _ (dvd_normalize_iff.mpr dvd_rfl))
  have he : conjugate c17f (embed c17f b) = embed c17f b := (conjugate c17f).commutes _
  rw [hI,Ideal.map_mul,mul_mul_mul_comm,Ideal.map_span,Set.image_singleton,he,HB,
    pairNormalize c17f u v,pair_conj sep11 (normalize_dvd_iff.mpr hu),
    Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,
    map_mul,map_pow,sq]

theorem Good.normal {I : Ideal Rational} (hi : Good I) :
    ∃ (b u v : ℚ[X]) (q : B[X]), b ≠ 0 ∧ u.Monic ∧ u ∣ c17f-v^2 ∧
      I = Ideal.span {embed c17f b} * pairIdeal c17f u v ∧
      q.Monic ∧ Pinned I q ∧ upP q=(normalize b)^2 * u := by
  obtain ⟨b,u,v,hb,hu,hI⟩ := normalPair (f:=c17f) I hi.nonzero
  have ho := pin_rational hu hI
  obtain ⟨p,hp,hpI⟩ := hi
  rw [inc_affine] at hpI
  have H : embed c17f (upP p)*embed c17f (upP p) ∈ I*I.map (conjugate c17f) := by
    have hm := Ideal.mem_map_of_mem (conjugate c17f) hpI
    rw [show conjugate c17f (embed c17f (upP p)) = embed c17f (upP p) from (conjugate c17f).commutes _] at hm
    exact Ideal.mul_mem_mul hpI hm
  rw [ho,Ideal.mem_span_singleton,←map_mul] at H
  have hdiv := reflectDvd c17f _ _ H
  have hu0 : u ≠ 0 := ne_zero_of_dvd_ne_zero (notFSquare (f:=c17f)
    (by exact natDegree_X_pow_sub_C _) v) hu
  have hmu := monic_normalize hu0
  obtain ⟨q,hq,hq'⟩ := lift_monic (hp.mul hp) (((monic_normalize hb).pow 2).mul hmu)
    (by rw [map_mul];exact hdiv)
  refine ⟨b,normalize u,v,q,hb,hmu,normalize_dvd_iff.mpr hu,?_,hq,?_,hq'⟩
  · rw [hI,pairNormalize c17f u v]
  · rw [Pinned,inc_affine,hq',ho]
end
end F517Half.COverlap
end

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part115.
   The degree-17 exceptional gap is tracked through a five-term window. -/

section
namespace F517Half.COverlap
open Polynomial GoodTwo CLocalTwo F517Profile F517BoundedPole
open LocalTwo (B down downP downPKer)
noncomputable section
local instance : CharZero B := baseZero

theorem leading_sign (G : Integral) :
    ∃ a : B, G.norm.leadingCoeff=(-1)^G.norm.natDegree*a^2 := by
  have hN : G.norm=normPoly (X^17+5^16) 390625 G.re G.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  have hf : (X^17+5^16 : B[X]).natDegree=17 := by
    rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow,natDegree_X_pow_add_C]
  have hm : (X^17+5^16 : B[X]).Monic := by
    rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow]
    exact monic_X_pow_add_C _ (by decide)
  have hh : (390625:B[X]).natDegree ≤ 8 := by
    rw [←map_ofNat (C : B →+* B[X]) 390625,natDegree_C];decide
  rw [hN]
  by_cases him : G.im=0
  · refine ⟨G.re.leadingCoeff,?_⟩
    simp [normPoly,him,leadingCoeff_pow,natDegree_pow,pow_mul]
  by_cases hv : G.re=0 ∨ 2*G.re.natDegree < 2*G.im.natDegree+17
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
end F517Half.COverlap

end

section
namespace F517Half.COverlap
open Polynomial CLocalTwo F517Profile Fermat517.C17
open LocalTwo (B down downP downPKer)
noncomputable section
local instance : CharZero B := baseZero

variable {D K : Type*} [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsIntegrallyClosedIn D K]
variable {b : D} {ι : B →+* D} {t : K} {p E : B[X]} {L : Ideal Rational} {G : Integral}

def Bad (b : D) (z : K) : Prop :=
  ∃ (c : D) (r : ℕ), Gap b r c ∧ ¬ b ∣ c ∧ (r ≤ 8 ∨ r=9 ∨ r=13) ∧ (r=9 → Word b c) ∧
    ∃ x : K, z=algebraMap D K c*x^2

omit [IsIntegrallyClosedIn D K] in
theorem signed_ne (h : Dyadic ι down b) (hl : Function.Injective (algebraMap D K))
    (ht : (algebraMap D K b)^2*t= -5) (hp : p.Monic) :
    (-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  intro hz
  obtain ⟨u,he,hu⟩ := h.low (E:=p) (n:=p.natDegree) (i:=0) (by decide)
    (hp.map down).ne_zero (by rw [hp.natDegree_map,add_zero])
  rw [mul_zero,pow_zero,one_mul] at he
  have hw : weighted ι b p.natDegree p=0 := by
    apply hl
    rw [weighted_eval _ _ _ ht le_rfl,hz,mul_zero,map_zero]
  exact hu (by rw [←he,hw];exact dvd_zero _)

omit [IsDomain D] [IsIntegrallyClosedIn D K] in
theorem Ready.bad (a : Ready L p G E) (ι : B →+* D)
    (hc : Bad b ((-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t)) :
    Bad b ((C G.norm.leadingCoeff*p^exponent).eval₂ ((algebraMap D K).comp ι) t) := by
  obtain ⟨c,r,hg,hu,hr,hword,x,hx⟩ := hc
  obtain ⟨v,hv⟩ := leading_sign G
  let f := (algebraMap D K).comp ι
  have he : (C G.norm.leadingCoeff*p^exponent).eval₂ f t =
      (f v)^2*((-1:K)^p.natDegree*p.eval₂ f t)^exponent := by
    rw [eval₂_mul,eval₂_C,eval₂_pow,hv,a.degree,natDegree_pow,map_mul,map_pow,map_neg,map_one,
      map_pow,mul_comm exponent,pow_mul,mul_pow]
    ring
  obtain ⟨k,hk⟩ := exponent_odd
  refine ⟨c,r,hg,hu,hr,hword,f v*(algebraMap D K c*x^2)^k*x,?_⟩
  unfold f at he
  rw [he,hx,hk,pow_succ _ (2*k),mul_comm 2 k,pow_mul]
  unfold f
  ring

theorem profile_window {n : ℕ} {q g : B[X]} (he : q=g+2*E) (hp : Profile down n q E) :
    ∃ t : GoodTwo.K[X], Choice t ∧ Window 1 n q g t := by
  obtain ⟨T,hT,ht⟩ := hp
  refine ⟨T.map down,?_,E,by rw [pow_one];exact he,?_⟩
  · unfold Choice
    rcases hT with rfl|rfl <;>
      simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_one,Polynomial.map_X] <;> tauto
  · have hm : q.map down=g.map down := by
      rw [he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_ofNat,
        two_poly (by decide : (2:GoodTwo.K)=0),zero_mul,add_zero]
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,hm] at ht
    rw [Lo,degree_lt_iff_coeff_zero]
    exact ht

theorem Ready.gap (a : Ready L p G E) (h : Dyadic ι down b)
    (hl : Function.Injective (algebraMap D K)) (ht : (algebraMap D K b)^2*t= -5)
    (hu : ∀ d : D, ¬ b ∣ d → IsUnit d) (hp : p.Monic)
    (hc : Bad b ((-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t)) :
    ∃ j : ℕ, (j=1 ∨ j=2 ∨ j=5) ∧ E.map down ≠ 0 ∧
      (E.map down).natDegree+j=(p^exponent).natDegree ∧
      (j=1 → ∃ w : GoodTwo.K[X], Choice w ∧ Window 1 (p^exponent).natDegree
        (C G.norm.leadingCoeff*p^exponent) G.norm w) := by
  let q := C G.norm.leadingCoeff*p^exponent
  let n := (p^exponent).natDegree
  have hq : q.natDegree=n := natDegree_C_mul a.unit.ne_zero
  have hfull : Full down n q := by
    apply full_unit hq
    rw [show q=C G.norm.leadingCoeff*p^exponent from rfl,coeff_C_mul,(hp.pow _).coeff_natDegree,mul_one]
    exact a.unit
  obtain ⟨u,hz,hbu⟩ := h.low (E:=q) (n:=n) (i:=0) (by decide) hfull.1
    (by rw [hfull.2,add_zero])
  rw [mul_zero,pow_zero,one_mul] at hz
  have hw : ¬ b ∣ weighted ι b n q := by rw [hz];exact hbu
  obtain ⟨c,r,hg,hbc,hr,hword,x,hx⟩ := a.bad ι hc
  have hy : ∃ y : K, algebraMap D K (weighted ι b n q) = algebraMap D K c*y^2 := by
    refine ⟨(algebraMap D K b)^n*x,?_⟩
    rw [weighted_eval _ _ _ ht hq.le]
    unfold q
    rw [hx,mul_comm 2 n,pow_mul];ring
  obtain ⟨w,hw',hbw⟩ := class_to_local hl hw (hu _ hbc) hy
  have hgab : Gap b r (weighted ι b n q) := by rw [hw'];exact hg.mul_square h.prime hbw
  have hbound := (integralBounds G n).mp a.degree.le
  have hh : q=G.re^2-5^8*G.re*G.im-(X^17+5^16)*G.im^2+2*E := by
    unfold q
    rw [a.error,QuadraticAlgebra.norm_def]
    ring
  obtain ⟨s,hs⟩ := weighted_norm ι hl ht h.two hq.le a.height hbound.1 hbound.2 hh
  obtain ⟨hne,hd,hr5⟩ := h.profile a.height hs (by omega) hgab
  have hv : (E.map down).natDegree ≠ (p^exponent).natDegree := by
    intro he
    apply leadingCoeff_ne_zero.mpr hne
    rw [←coeff_natDegree,he,coeff_map,a.vanish,map_zero]
  refine ⟨r-8,by omega,hne,hd,?_⟩
  intro hj
  have hwq : Word b (weighted ι b n q) := by
    rw [hw']
    exact (hword (by omega)).mul_square w
  exact profile_window a.error (h.word_profile hl ht hq.le a.height hs hwq)

theorem Pinned.frontier {b : D} (hi : Pinned L p) (hp : p.Monic)
    (h : Dyadic ι down b) (hl : Function.Injective (algebraMap D K))
    (ht : (algebraMap D K b)^2*t= -5) (hu : ∀ d : D, ¬ b ∣ d → IsUnit d)
    (hc : Bad b ((-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t)) : Frontier L := by
  obtain ⟨G,E,a⟩ := hi.prepare hp
  obtain ⟨j,hj,hne,hd,hw⟩ := a.gap h hl ht hu hp hc
  refine ⟨p,G,j,hp,hi,hj,?_,hw⟩
  exact ⟨by decide,by omega,a.near,a.degree,a.unit,
      E,by rw [pow_one];exact a.error,hne,hd⟩

end
end F517Half.COverlap

end
end
