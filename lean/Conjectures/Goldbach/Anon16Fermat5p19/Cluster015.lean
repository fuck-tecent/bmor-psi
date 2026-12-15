import Conjectures.Goldbach.Anon16Fermat5p19.Cluster014
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Prime.Defs
import Mathlib.Algebra.Ring.Divisibility.Basic

section
namespace F519Half.COverlap
open Polynomial Ideals GoodTwo CLocalTwo F519Profile
open LocalTwo (B upP up down downKer upInj)
noncomputable section
local instance : CharZero B := baseZero

def SJet (p : B[X]) (H : Integral) (k a : ℕ) (U V : (ZMod 2)[X]) : Prop :=
  Jet down k p.natDegree a (C H.norm.leadingCoeff*p) H.norm U V

variable {I L : Ideal Rational} {J : Ideal Integral} {p q : B[X]} {H G u : Integral}
  {k n d i j a e : ℕ} {U V W T : (ZMod 2)[X]}

theorem SJet.odd (h : SJet p H k a U V) (hs : Signal J p H k i) :
    SJet (p^exponent) (H^exponent) k a U V := by
  unfold SJet at *
  have h' := h.odd hs.full hs.depth exponent_odd
  rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm exponent]
  rw [mul_pow] at h';exact h'

theorem SJet.scale (h : SJet p H k a U V) (hu : IsUnit u.norm.leadingCoeff)
    (he : u.norm*p=C u.norm.leadingCoeff*q) (hp : p.Monic) :
    SJet q (u*H) k a U V := by
  have hun : u.norm ≠ 0 := leadingCoeff_ne_zero.mp hu.ne_zero
  have hd : u.norm.natDegree+p.natDegree=q.natDegree := by
    rw [←natDegree_mul hun hp.ne_zero,he,natDegree_C_mul hu.ne_zero]
  unfold SJet at *
  have h' := Jet.scale h (full_unit (q:=u.norm) rfl (by rw [coeff_natDegree];exact hu))
  rw [map_mul QuadraticAlgebra.norm,leadingCoeff_mul,map_mul,←hd]
  rw [show C u.norm.leadingCoeff*C H.norm.leadingCoeff*q =
        u.norm*(C H.norm.leadingCoeff*p) by rw [mul_left_comm u.norm, he];ring]
  exact h'

theorem SJet.rise (h : SJet p H 1 1 X 1) (hs : Signal J p H 1 1) (r : ℕ) :
    SJet (p^(2^(r+1))) (H^(2^(r+1))) (r+1+1) 2 (X^2) (X+1) := by
  unfold SJet at *
  have h' := Jet.rise h hs.full hs.error r
  rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm (2^(r+1):ℕ)]
  rw [mul_pow] at h';exact h'

theorem SJet.reject (h : SJet p H k a U V) (hs : Signal J p H k i)
    (h' : SJet p G k e W T) (hs' : Signal J p G k j)
    {g : Fiber} (he : J.map red = Ideal.span {g}) (hd : g.norm.natDegree=p.natDegree)
    (hc : ∀ t : Integral, 2*t ∈ J → t ∈ J)
    (ha : U.natDegree ≤ a) (hw : W.natDegree ≤ e)
    (he' : a+e≤3) (hne : V*W-T*U ≠ 0) : False := by
  have ht := compare he hc hs'.near (hs'.degree.trans hd.symm).le hs'.red_ne hs.near
    (hs.degree.trans hd.symm).le hs.depth
  dsimp at ht
  rw [hd,←hs.degree,coeff_natDegree,hs.degree,←hs'.degree,coeff_natDegree,hs'.degree] at ht
  have hg := full_unit (q:=C G.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact hs'.unit)
  have hh := full_unit (q:=C H.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact hs.unit)
  have hA := Jet.scale h hg
  have hB := Jet.scale h' hh
  have hfull := hg.mul hs.full
  rw [zero_add,mul_left_comm (C G.norm.leadingCoeff) (C H.norm.leadingCoeff)] at hA
  rw [zero_add] at hB hfull
  exact hA.reject hB hfull hs.depth ht ha hw he' hne

theorem Signal.depth_eq (h : Signal J p H k i) (h' : Signal J p G n j)
    {g : Fiber} (he : J.map red = Ideal.span {g}) (hd : g.norm.natDegree=p.natDegree)
    (hc : ∀ t : Integral, 2*t ∈ J → t ∈ J) : k=n := by
  have ht := compare he hc (h'.near.weaken (min_le_right k n))
    (h'.degree.trans hd.symm).le h'.red_ne (h.near.weaken (min_le_left k n))
    (h.degree.trans hd.symm).le (lt_min h.depth h'.depth)
  dsimp at ht
  rw [hd,←h.degree,coeff_natDegree,h.degree,←h'.degree,coeff_natDegree,h'.degree] at ht
  have hA := (PerturbFlip h.error).mul_left
    (full_unit (q:=C G.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact h'.unit))
  have hB := (PerturbFlip h'.error).mul_left
    (full_unit (q:=C H.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact h.unit))
  rw [zero_add,mul_left_comm (C G.norm.leadingCoeff) (C H.norm.leadingCoeff)] at hA
  rw [zero_add] at hB
  rcases lt_trichotomy k n with hm|rfl|hm
  · rw [min_eq_left hm.le] at ht
    exact (hA.no_top h.gap.2 (by decide) (ht.trans (top_of_perturb hm hB))).elim
  · rfl
  · rw [min_eq_right hm.le] at ht
    exact (hB.no_top h'.gap.2 (by decide) (ht.symm.trans (top_of_perturb hm hA))).elim

theorem finite_tag {x : B} {k : ℕ}
    (h : Perturb down k 2 1 ((X-C x)*(X-C 5)) ((X-C 5)*(X-C 5))) :
    SJet ((X-C x)*(X-C 5)) (affine (X-C 5)) k 1 (X+1) 1 := by
  have hd : ∀ t : B, ((X-C t)*(X-C (5:B))).natDegree=2 := by
    intro t
    rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero,
      natDegree_X_sub_C,natDegree_X_sub_C]
  have hnorm : (affine (X-C 5)).norm = (X-C 5)*(X-C 5) := by
    rw [QuadraticAlgebra.norm_def]
    change (X-C 5)*(X-C 5)+(-1953125)*(X-C 5)*0-(X^19+5^18)*0*0 = (_:B[X])
    ring
  obtain ⟨E,he,hE,ht⟩ := h
  have hh : (X-C 5) ∣ E := by
    have hdiv : X-C 5 ∣ 2^k*E := by
      rw [← sub_eq_iff_eq_add'.mpr he]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
    rw [dvd_iff_isRoot,IsRoot.def,eval_mul,eval_pow,eval_ofNat] at hdiv
    exact dvd_iff_isRoot.mpr ((mul_eq_zero.mp hdiv).resolve_left (pow_ne_zero _ (by norm_num)))
  have hx : X+1 ∣ E.map down := by
    have he' := Polynomial.map_dvd down hh
    rw [Polynomial.map_sub,map_X,map_C,map_ofNat,sub_eq_add_neg,
      ←map_neg,show (-5:ZMod 2)=1 by decide,map_one] at he'
    exact he'
  have hm : (E.map down).Monic := by
    have he' := leadingCoeff_ne_zero.mpr hE
    exact (by decide : ∀ t : ZMod 2, t ≠ 0 → t=1) _ he'
  have he' : E.map down = X+1 := eq_of_monic_of_dvd_of_natDegree_le
    (by monicity!) hm hx (by rw [←map_one (C : ZMod 2 →+* (ZMod 2)[X]),natDegree_X_add_C];omega)
  unfold SJet
  rw [hd,hnorm,leadingCoeff_mul,(monic_X_sub_C _).leadingCoeff,mul_one,map_one,one_mul]
  refine ⟨E,he,Or.inl ?_⟩
  rw [he',Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,map_ofNat,
    sub_eq_add_neg X (C _),← map_neg,show (-5:ZMod 2)=1 by decide,map_one,mul_one,sub_self]

end
end F519Half.COverlap
end

section
namespace F519Half.COverlap
open Polynomial Ideals GoodTwo CLocalTwo F519Profile
open LocalTwo (B upP up down downKer upInj)
noncomputable section
local instance : CharZero B := baseZero

def Frontier (L : Ideal Rational) : Prop :=
  ∃ (q : B[X]) (G : Integral) (j : ℕ), q.Monic ∧ Pinned L q ∧ (j=1 ∨ j=5) ∧
    Signal ((L.comap inc)^exponent) (q^exponent) G 1 j ∧
    (j=1 → SJet (q^exponent) G 1 1 X 1)

theorem finite_mark {x y : B} (he : y^2+1953125*y=x^19+5^18) (hz : down y=0)
    (hn : x ≠ 5) :
    ∃ I p H k d i, Origin I p H k d i ∧ (i=1 → SJet p H k 1 (X+1) 1) := by
  obtain ⟨k,hk⟩ := finite_origin he hz hn
  refine ⟨_,_,_,_,_,_,hk,fun _ => finite_tag ?_⟩
  have ht := hk.2.2.2.2.2.2.2.2
  have hnorm : (affine (X-C 5)).norm = (X-C 5)*(X-C 5) := by
    rw [QuadraticAlgebra.norm_def]
    change (X-C 5)*(X-C 5)+(-1953125)*(X-C 5)*0-(X^19+5^18)*0*0 = (_:B[X])
    ring
  have hdeg : ((X-C (5:B))*(X-C 5)).natDegree=2 := by
    rw [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero,
      natDegree_X_sub_C]
  have hl : (affine (X-C 5)).norm.coeff 2 = 1 := by
    rw [hnorm,←hdeg,coeff_natDegree];exact ((monic_X_sub_C _).mul (monic_X_sub_C _)).leadingCoeff
  rwa [hl,map_one,one_mul,hnorm] at ht

theorem marked_model {x y : ℚ} (hy : y^2+1953125*y=x^19+5^18) (hn : x ≠ 5) :
    ∃ I p H k d i, Origin I p H k d i ∧ (i=1 → SJet p H k 1 (X+1) 1) := by
  by_cases hx : ∃ a : B, up a=x
  · obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,_,he⟩ := integral_y hy
    have ha : a ≠ 5 := by rintro rfl;exact hn (map_ofNat up _)
    have hc : ∃ t : B, t^2+1953125*t=a^19+5^18 ∧ down t=0 := by
      by_cases hb : down b=0
      · exact ⟨b,he,hb⟩
      · refine ⟨-1953125-b,by linear_combination he,?_⟩
        rw [map_sub,map_neg,map_ofNat]
        exact (by decide : ∀ t : GoodTwo.K, t ≠ 0 → -1953125-t=0) _ hb
    obtain ⟨t,ht,h0⟩ := hc
    exact finite_mark ht h0 ha
  · obtain ⟨I,p,k,hk⟩ := pole_origin hx hy
    exact ⟨I,p,z,k,19,9,hk,by intro h;contradiction⟩

theorem exact_escape {x y : ℚ} (hy : 5*y^2=4*x^19+1) (hn : x ≠ 1) :
    ∃ L : Ideal Rational, Good L ∧ ¬HasHalf L ∧ ¬Frontier L := by
  obtain ⟨I,p,H,k,d,i,ho,hm⟩ := marked_model (x:=5*x) (y:=(5^10*y-5^9)/2)
    (by linear_combination (5^19/4)*hy) (by intro he;apply hn;linarith)
  obtain ⟨n,L,u,_,hstop,hL,hu,⟨r,hr,hru⟩,he⟩ := ho.stop
  refine ⟨L,hL,hstop,?_⟩
  rintro ⟨q,G,j,hq,hpin,hj,hG,hmark⟩
  have hp := ho.2.2.1
  have hi := ho.2.1
  have hlink := norm_link ho.2.2.2.2.1 hp hpin hq he
  have hA := (ho.signal.scale (normUnit hr hru) hlink hp).odd
  rw [←he,←pow_mul,←pow_mul q,mul_comm (2^n:ℕ) exponent,pow_mul,pow_mul q] at hA
  have hB := hG.rise n
  obtain ⟨g,_,hg⟩ := residuePrincipal L hL
  have hg' : (((L.comap inc)^exponent)^(2^n)).map red = Ideal.span {g^(2^n)} := by
    rw [Ideal.map_pow,Ideal.map_pow,hg,Ideal.span_singleton_pow]
  have hd : (g^(2^n)).norm.natDegree=((q^exponent)^(2^n)).natDegree := by
    rw [map_pow,pin_fiber hpin hq hg,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
      hq.natDegree_map]
  have hs : ∀ t : Integral, 2*t ∈ ((L.comap inc)^exponent)^(2^n) →
      t ∈ ((L.comap inc)^exponent)^(2^n) := by
    rw [←pow_mul,mul_comm exponent,pow_mul,←contractPow]
    exact cancelTwo _
  have hij : i=j := by by_contra h;exact hA.clash hB h hg' hd hs
  have hk := hA.depth_eq hB hg' hd hs
  have hj' : j=1 := by omega
  have hm' := ((hm (by omega)).scale (normUnit hr hru) hlink hp).odd
    (ho.signal.scale (normUnit hr hru) hlink hp)
  rw [←pow_mul q,mul_comm (2^n:ℕ) exponent,pow_mul q] at hm'
  subst k
  clear hij
  subst j
  have hw := hmark rfl
  have h1 : (X+1 : (ZMod 2)[X]).natDegree ≤ 1 := by
    rw [←map_one (C : ZMod 2 →+* (ZMod 2)[X]),natDegree_X_add_C]
  cases n with
  | zero =>
    simp only [pow_zero,pow_one] at hA hB hm' hg' hd hs
    apply hm'.reject hA hw hB hg' hd hs h1 natDegree_X.le (by decide)
    rw [show (1:(ZMod 2)[X])*X - 1*(X+1) = -1 by ring]
    exact neg_ne_zero.mpr one_ne_zero
  | succ n =>
    apply hm'.reject hA (hw.rise hG n) hB hg' hd hs h1 (natDegree_X_pow _).le (by decide)
    rw [show (1:(ZMod 2)[X])*X^2 - (X+1)*(X+1) = -(2*X+1) by ring,
      two_poly (by decide : (2:ZMod 2)=0),zero_mul,zero_add]
    exact neg_ne_zero.mpr one_ne_zero

theorem c19_of_frontier (h : ∀ L : Ideal Rational, Good L → ¬HasHalf L → Frontier L)
    {x y : ℚ} (hy : 5*y^2=4*x^19+1) : x=1 := by
  by_contra hn
  obtain ⟨L,hL,hl,hf⟩ := exact_escape hy hn
  exact hf (h L hL hl)

end
end F519Half.COverlap
end

section
/-!
For the 2-adic square-class test on the genus-five curve.
All identities are local in a completely arbitrary domain in which b is prime and b^19=2.
-/
namespace Fermat519.C19
variable {R : Type*} [CommRing R] {b z w : R} {r s : ℕ}

/-- Distance to a square of exact order 2r+1. -/
def Gap (b : R) (r : ℕ) (z : R) : Prop :=
  ∃ x u : R, z = x^2 + b^(2*r+1)*u ∧ ¬ b ∣ u

private theorem cancelProduct [IsDomain R] (hb : Prime b) (n : ℕ) {x y u : R}
    (he : x*y = b^(2*n+1)*u) (hd : b^(n+1) ∣ x-y) : b ∣ u := by
  induction n generalizing x y with
  | zero =>
    simp only [mul_zero,zero_add,pow_one] at he hd
    have h : b ∣ x*y := ⟨u,he⟩
    have hxy : b ∣ x ∧ b ∣ y := by
      rcases hb.dvd_or_dvd h with hx|hy
      · exact ⟨hx, (sub_sub_cancel x y) ▸ dvd_sub hx hd⟩
      · exact ⟨(sub_add_cancel x y) ▸ dvd_add hd hy,hy⟩
    obtain ⟨⟨a,rfl⟩,⟨c,rfl⟩⟩ := hxy
    refine ⟨a*c,mul_left_cancel₀ hb.ne_zero ?_⟩
    rw [←he];ring
  | succ n ih =>
    have h : b ∣ x*y := by rw [he,pow_succ];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hd' : b ∣ x-y := dvd_trans (dvd_pow_self b (Nat.succ_ne_zero _)) hd
    have hxy : b ∣ x ∧ b ∣ y := by
      rcases hb.dvd_or_dvd h with hx|hy
      · exact ⟨hx, (sub_sub_cancel x y) ▸ dvd_sub hx hd'⟩
      · exact ⟨(sub_add_cancel x y) ▸ dvd_add hd' hy,hy⟩
    obtain ⟨⟨a,rfl⟩,⟨c,rfl⟩⟩ := hxy
    apply ih (x:=a) (y:=c)
    · apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne_zero)
      rw [show 2*(n+1)+1 = 2+(2*n+1) by omega,pow_add,mul_assoc (b^2)] at he
      rw [←he];ring
    · obtain ⟨d,hd⟩ := hd
      refine ⟨d,mul_left_cancel₀ hb.ne_zero ?_⟩
      rw [pow_succ' b (n+1),mul_assoc] at hd
      rw [←hd];ring

theorem Gap.no_square [IsDomain R] (h : Gap b r z) (hb : Prime b) (he : b^19=2)
    (hr : r < 19) (x : R) : z ≠ x^2 := by
  obtain ⟨y,u,hu,hn⟩ := h
  intro hx
  apply hn
  apply cancelProduct hb r (x:=x+y) (y:=x-y)
  · rw [hx] at hu
    linear_combination hu
  · rw [show x+y-(x-y)=2*y by ring, ←he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow b hr) _

theorem Gap.shift (h : Gap b r z) (hd : b^(2*r+2) ∣ w-z) : Gap b r w := by
  obtain ⟨x,u,hu,hn⟩ := h
  obtain ⟨a,ha⟩ := hd
  refine ⟨x,u+b*a,?_,fun ht => hn ?_⟩
  · rw [pow_succ b (2*r+1)] at ha
    linear_combination ha+hu
  · simpa only [add_sub_cancel_right] using dvd_sub ht (dvd_mul_right b a)

theorem Gap.unique [IsDomain R] (h : Gap b r z) (h' : Gap b s z) (hb : Prime b) (he : b^19=2)
    (hr : r < 19) (hs : s < 19) : r = s := by
  rcases lt_trichotomy r s with hlt|heq|hgt
  · obtain ⟨x,u,hu,_⟩ := h'
    have hd : b^(2*r+2) ∣ x^2-z := by
      rw [hu,sub_add_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _)
    exact ((h.shift hd).no_square hb he hr x rfl).elim
  · exact heq
  · obtain ⟨x,u,hu,_⟩ := h
    have hd : b^(2*s+2) ∣ x^2-z := by
      rw [hu,sub_add_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _)
    exact ((h'.shift hd).no_square hb he hs x rfl).elim

theorem Gap.mul_square (h : Gap b r z) (hb : Prime b) {x : R} (hx : ¬ b ∣ x) :
    Gap b r (z*x^2) := by
  obtain ⟨w,u,hu,hn⟩ := h
  refine ⟨w*x,u*x^2,by rw [hu]; ring,fun ht => ?_⟩
  rcases hb.dvd_or_dvd ht with hd|hd
  · exact hn hd
  · exact hx (hb.dvd_of_dvd_pow hd)

private theorem unit_tail (hb : Prime b) (x : R) : ¬ b ∣ 1+b*x := by
  intro ht
  have hd : b ∣ 1 := by simpa only [add_sub_cancel_right] using dvd_sub ht (dvd_mul_right b x)
  exact hb.not_isUnit (isUnit_of_dvd_one hd)


end Fermat519.C19
end
