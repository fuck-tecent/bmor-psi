import Conjectures.Goldbach.Anon16Fermat5p13.A114
import Conjectures.Goldbach.Anon16Fermat5p13.A040
import Conjectures.Goldbach.Anon16Fermat5p13.QWord
import Conjectures.Goldbach.Anon16Fermat5p13.FWindow
import Conjectures.Goldbach.Anon16Fermat5p13.FColor

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part115.
   The degree-13 exceptional gap is tracked through a five-term window. -/

section
namespace F513Half.COverlap
open Polynomial GoodTwo CLocalTwo F513Profile F513BoundedPole
open LocalTwo (B down downP downPKer)
noncomputable section
local instance : CharZero B := baseZero

theorem leading_sign (G : Integral) :
    ∃ a : B, G.norm.leadingCoeff=(-1)^G.norm.natDegree*a^2 := by
  have hN : G.norm=normPoly (X^13+5^12) 15625 G.re G.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  have hf : (X^13+5^12 : B[X]).natDegree=13 := by
    rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow,natDegree_X_pow_add_C]
  have hm : (X^13+5^12 : B[X]).Monic := by
    rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow]
    exact monic_X_pow_add_C _ (by decide)
  have hh : (15625:B[X]).natDegree ≤ 6 := by
    rw [←map_ofNat (C : B →+* B[X]) 15625,natDegree_C];decide
  rw [hN]
  by_cases him : G.im=0
  · refine ⟨G.re.leadingCoeff,?_⟩
    simp [normPoly,him,leadingCoeff_pow,natDegree_pow,pow_mul]
  by_cases hv : G.re=0 ∨ 2*G.re.natDegree < 2*G.im.natDegree+13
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
end F513Half.COverlap

end

section
namespace F513Half.COverlap
open Polynomial CLocalTwo F513Profile Fermat513.C13
open LocalTwo (B down downP downPKer)
noncomputable section
local instance : CharZero B := baseZero

variable {D K : Type*} [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsIntegrallyClosedIn D K]
variable {b : D} {ι : B →+* D} {t : K} {p E : B[X]} {L : Ideal Rational} {G : Integral}

def Bad (b : D) (z : K) : Prop :=
  ∃ (c : D) (r : ℕ), Gap b r c ∧ ¬ b ∣ c ∧ (r ≤ 6 ∨ r=7 ∨ r=8 ∨ r=10) ∧ (r=7 → Word b c) ∧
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
    rcases hT with rfl|rfl|rfl|rfl <;>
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
    ∃ j : ℕ, (j=1 ∨ j=2 ∨ j=4) ∧ E.map down ≠ 0 ∧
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
  have hh : q=G.re^2-5^6*G.re*G.im-(X^13+5^12)*G.im^2+2*E := by
    unfold q
    rw [a.error,QuadraticAlgebra.norm_def]
    ring
  obtain ⟨s,hs⟩ := weighted_norm ι hl ht h.two hq.le a.height hbound.1 hbound.2 hh
  obtain ⟨hne,hd,hr5⟩ := h.profile a.height hs (by omega) hgab
  have hv : (E.map down).natDegree ≠ (p^exponent).natDegree := by
    intro he
    apply leadingCoeff_ne_zero.mpr hne
    rw [←coeff_natDegree,he,coeff_map,a.vanish,map_zero]
  refine ⟨r-6,by omega,hne,hd,?_⟩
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
end F513Half.COverlap

end
