import Conjectures.Goldbach.Anon16Fermat5p13.A112
import Conjectures.Goldbach.Anon16Fermat5p13.A110
import Conjectures.Goldbach.Anon16Fermat5p13.FFinite

/- Adapted from Anon16Fermat5p11.Part113 by bangbangcow. -/
section
namespace F513Half.COverlap
open Polynomial GoodTwo CLocalTwo F513Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero
abbrev barIntegral : Integral ≃ₐ[B[X]] Integral := QuadraticAlgebra.starAlgEquiv

variable {I L : Ideal Rational} {p q : B[X]} {H u : Integral} {k n d i : ℕ}

theorem Pinned.integral (hi : Pinned I p) (hp : p.Monic) :
    I.comap inc * (I.comap inc).map barIntegral = Ideal.span {affine p} := by
  have hf : (I.comap inc).map barIntegral = (I.map (Ideals.conjugate c13f)).comap inc := by
    apply Ideal.ext
    intro a
    rw [Ideal.mem_map_iff_of_surjective _ barIntegral.surjective,Ideal.mem_comap,
      Ideal.mem_map_iff_of_surjective _ (Ideals.conjugate c13f).surjective]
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
  change q = p*z.re+(X^13+5^12)*0*z.im at hh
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
end F513Half.COverlap

end

section
namespace F513Half.COverlap
open Polynomial GoodTwo CLocalTwo F513Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

structure Signal (I : Ideal Integral) (p : B[X]) (H : Integral) (k i : ℕ) : Prop where
  depth : 0 < k
  gap : 0 < i ∧ i ≤ 6
  near : Near I k H
  degree : H.norm.natDegree = p.natDegree
  unit : IsUnit H.norm.leadingCoeff
  error : Perturb down k p.natDegree i (C H.norm.leadingCoeff * p) H.norm

variable {I L : Ideal Rational} {J : Ideal Integral} {p q : B[X]} {H G u : Integral} {k n d i j : ℕ}

theorem Origin.signal (ho : Origin I p H k d i) : Signal (I.comap inc) p H k i := by
  obtain ⟨hk,hi,_,hd,_,hn,hD,hu,he,_⟩ := ho
  subst d
  rw [← hD,coeff_natDegree] at hu
  rw [← hD,coeff_natDegree,hD] at he
  exact ⟨hk,by omega,hn,hD,hu,he⟩

theorem Signal.full (a : Signal J p H k i) : Full down p.natDegree H.norm := by
  apply full_unit a.degree
  rw [←a.degree,coeff_natDegree]
  exact a.unit

theorem Signal.odd (a : Signal J p H k i) :
    Signal (J^exponent) (p^exponent) (H^exponent) k i := by
  refine ⟨a.depth,a.gap,a.near.pow _,?_,?_,?_⟩
  · rw [map_pow,natDegree_pow,natDegree_pow,a.degree]
  · rw [map_pow,leadingCoeff_pow];exact a.unit.pow _
  · have h := a.error.odd_pow a.full a.depth (by decide) exponent_odd
    rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm exponent]
    rw [mul_pow] at h;exact h

theorem Signal.rise (a : Signal J p H 1 i) (n : ℕ) :
    Signal (J^(2^n)) (p^(2^n)) (H^(2^n)) (n+1) i := by
  refine ⟨Nat.succ_pos n,a.gap,a.near.rise n,?_,?_,?_⟩
  · rw [map_pow,natDegree_pow,natDegree_pow,a.degree]
  · rw [map_pow,leadingCoeff_pow];exact a.unit.pow _
  · have h := a.error.pow_two a.full a.depth a.gap.1 n
    rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm (2^n:ℕ)]
    rw [mul_pow,add_comm 1 n] at h;exact h

theorem Signal.scale (a : Signal J p H k i) (hu : IsUnit u.norm.leadingCoeff)
    (he : u.norm*p=C u.norm.leadingCoeff*q) (hp : p.Monic) :
    Signal (Ideal.span {u}*J) q (u*H) k i := by
  have hun : u.norm ≠ 0 := leadingCoeff_ne_zero.mp hu.ne_zero
  have hn : H.norm ≠ 0 := leadingCoeff_ne_zero.mp a.unit.ne_zero
  have hd : u.norm.natDegree+p.natDegree=q.natDegree := by
    rw [←natDegree_mul hun hp.ne_zero,he,natDegree_C_mul hu.ne_zero]
  refine ⟨a.depth,a.gap,a.near.scale _,?_,?_,?_⟩
  · rw [map_mul,natDegree_mul hun hn,a.degree,hd]
  · rw [map_mul,leadingCoeff_mul];exact hu.mul a.unit
  · have h := a.error.mul_left (full_unit (q:=u.norm) rfl (by rw [coeff_natDegree];exact hu))
    rw [map_mul QuadraticAlgebra.norm,leadingCoeff_mul,map_mul,←hd]
    rw [show C u.norm.leadingCoeff*C H.norm.leadingCoeff*q =
        u.norm*(C H.norm.leadingCoeff*p) by rw [mul_left_comm u.norm, he];ring]
    exact h

theorem scaleBits (hu : IsUnit u.norm.leadingCoeff)
    (he : u.norm*p=C u.norm.leadingCoeff*q) (hp : p.Monic)
    (ht : Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm allBits) :
    Window k q.natDegree (C (u*H).norm.leadingCoeff*q) (u*H).norm allBits := by
  have hun : u.norm ≠ 0 := leadingCoeff_ne_zero.mp hu.ne_zero
  have hd : u.norm.natDegree+p.natDegree=q.natDegree := by
    rw [←natDegree_mul hun hp.ne_zero,he,natDegree_C_mul hu.ne_zero]
  rw [map_mul QuadraticAlgebra.norm,leadingCoeff_mul,map_mul,←hd]
  rw [show C u.norm.leadingCoeff*C H.norm.leadingCoeff*q =
        u.norm*(C H.norm.leadingCoeff*p) by rw [mul_left_comm u.norm, he];ring]
  exact ht.mul_left (full_unit (q:=u.norm) rfl (by rw [coeff_natDegree];exact hu))

theorem Signal.oddBits (a : Signal J p H k i)
    (ht : Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm allBits) :
    Window k (p^exponent).natDegree (C (H^exponent).norm.leadingCoeff*p^exponent)
      (H^exponent).norm allBits := by
  have h := ht.odd a.full a.depth exponent_odd
  rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm exponent]
  rw [mul_pow] at h
  exact h

theorem Signal.riseBits (a : Signal J p H 1 i) (n : ℕ)
    (ht : ∃ t : K[X], Choice t ∧ Window 1 p.natDegree (C H.norm.leadingCoeff*p) H.norm t) :
    ∃ w : K[X], w ≠ allBits ∧ Window (n+1) (p^(2^n)).natDegree
      (C (H^(2^n)).norm.leadingCoeff*p^(2^n)) (H^(2^n)).norm w := by
  obtain ⟨t,hc,ht⟩ := ht
  obtain ⟨w,hw,h⟩ := ht.lifted a.full hc n
  refine ⟨w,hw,?_⟩
  rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,mul_comm (2^n:ℕ)]
  rw [mul_pow] at h
  exact h

theorem Signal.red_ne (a : Signal J p H k i) : red H ≠ 0 := by
  intro h
  apply a.full.1
  change LocalTwo.downP H.norm=0
  rw [←redNorm,h];simp [QuadraticAlgebra.norm_def]

theorem Signal.clash (a : Signal J p H k i) (b : Signal J p G n j) (hne : i ≠ j)
    {g : Fiber} (he : J.map red = Ideal.span {g}) (hd : g.norm.natDegree=p.natDegree)
    (hs : ∀ t : Integral, 2*t ∈ J → t ∈ J) : False := by
  have htop := compare he hs (b.near.weaken (min_le_right k n))
    (b.degree.trans hd.symm).le b.red_ne (a.near.weaken (min_le_left k n))
    (a.degree.trans hd.symm).le (lt_min a.depth b.depth)
  dsimp at htop
  rw [hd,←a.degree,coeff_natDegree,a.degree,←b.degree,coeff_natDegree,b.degree] at htop
  have hA := (PerturbFlip a.error).mul_left
    (full_unit (q:=C G.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact b.unit))
  have hB := (PerturbFlip b.error).mul_left
    (full_unit (q:=C H.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact a.unit))
  rw [zero_add,mul_left_comm (C G.norm.leadingCoeff) (C H.norm.leadingCoeff)] at hA
  rw [zero_add] at hB
  exact hA.separate_min hB a.gap.2 b.gap.2 hne (by decide) htop

theorem Signal.distinguish (a : Signal J p H k i) (b : Signal J p G n j)
    (ha : Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm allBits)
    {w : K[X]} (hw : w ≠ allBits)
    (hb : Window n p.natDegree (C G.norm.leadingCoeff*p) G.norm w)
    {g : Fiber} (he : J.map red = Ideal.span {g}) (hd : g.norm.natDegree=p.natDegree)
    (hs : ∀ t : Integral, 2*t ∈ J → t ∈ J) : False := by
  have htop := compare he hs (b.near.weaken (min_le_right k n))
    (b.degree.trans hd.symm).le b.red_ne (a.near.weaken (min_le_left k n))
    (a.degree.trans hd.symm).le (lt_min a.depth b.depth)
  dsimp at htop
  rw [hd,←a.degree,coeff_natDegree,a.degree,←b.degree,coeff_natDegree,b.degree] at htop
  have h1 := full_unit (q:=C G.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact b.unit)
  have h2 := full_unit (q:=C H.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact a.unit)
  have hA := (PerturbFlip a.error).mul_left h1
  have hB := (PerturbFlip b.error).mul_left h2
  have hA' := (ha.flip a.depth).mul_left h1
  have hB' := (hb.flip b.depth).mul_left h2
  rw [zero_add,mul_left_comm (C G.norm.leadingCoeff) (C H.norm.leadingCoeff)] at hA hA'
  rw [zero_add] at hB hB'
  rcases lt_trichotomy k n with hkn|rfl|hkn
  · rw [min_eq_left hkn.le] at htop
    exact hA.no_top a.gap.2 (by decide) (htop.trans (top_of_perturb hkn hB))
  · rw [min_self] at htop
    have hf := h2.mul (b.full.left b.error b.depth (by decide))
    rw [zero_add] at hf
    exact hw (hB'.agree hA' hf htop.symm)
  · rw [min_eq_right hkn.le] at htop
    exact hB.no_top b.gap.2 (by decide) (htop.symm.trans (top_of_perturb hkn hA))

end
end F513Half.COverlap

end

section
namespace F513Half.COverlap
open Polynomial GoodTwo CLocalTwo F513Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

def Frontier (L : Ideal Rational) : Prop :=
  ∃ (q : B[X]) (G : Integral) (j : ℕ), q.Monic ∧ Pinned L q ∧ (j=1 ∨ j=2 ∨ j=4) ∧
    Signal ((L.comap inc)^exponent) (q^exponent) G 1 j ∧
    (j=1 → ∃ t : GoodTwo.K[X], Choice t ∧ Window 1 (q^exponent).natDegree
      (C G.norm.leadingCoeff*q^exponent) G.norm t)

theorem exact_escape {x y : ℚ} (hy : 5*y^2=4*x^13+1) (hn : x ≠ 1) :
    ∃ L : Ideal Rational, Good L ∧ ¬HasHalf L ∧ ¬Frontier L := by
  obtain ⟨I,p,H,k,d,i,ho,n,L,u,_,hstop,hL,hu,⟨r,hr,hru⟩,he⟩ := maximal_obstruction hy hn
  refine ⟨L,hL,hstop,?_⟩
  rintro ⟨q,G,j,hq,hpin,hj,hG,hbits⟩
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
  by_cases hij : i=j
  · have hi' : i=1 := by omega
    subst hi'
    obtain ⟨w,hw,hb⟩ := hG.riseBits n (hbits (by omega))
    have ha := (ho.signal.scale (normUnit hr hru) hlink hp).oddBits
      (scaleBits (normUnit hr hru) hlink hp ho.bits)
    rw [←pow_mul q,mul_comm (2^n:ℕ) exponent,pow_mul q] at ha
    exact hA.distinguish hB ha hw hb hg' hd hs
  exact hA.clash hB hij hg' hd hs

theorem c13_of_frontier (h : ∀ L : Ideal Rational, Good L → ¬HasHalf L → Frontier L)
    {x y : ℚ} (hy : 5*y^2=4*x^13+1) : x=1 := by
  by_contra hn
  obtain ⟨L,hL,hl,hf⟩ := exact_escape hy hn
  exact hf (h L hL hl)

end
end F513Half.COverlap

end
