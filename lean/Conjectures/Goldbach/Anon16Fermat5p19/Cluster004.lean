import Conjectures.Goldbach.Anon16Fermat5p19.Cluster003
import Mathlib.RingTheory.Multiplicity
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster002
import Mathlib.Algebra.Polynomial.Lifts

section
namespace F519Half.COverlap
open Polynomial GoodTwo CLocalTwo CInfinity
open LocalTwo (B)

noncomputable section
local instance : Algebra Integral Rational := chartAlgebra

theorem dividePrincipal {D : Type*} [CommRing D] [IsDomain D] (I : Ideal D) {a s : D}
    (ha : a ≠ 0) (hs : s ≠ 0) (h : Ideal.span {a}*I=Ideal.span {s}) :
    ∃ t : D, t ≠ 0 ∧ I=Ideal.span {t} := by
  have hh : s ∈ Ideal.span {a}*I := by rw [h];exact Ideal.subset_span (by simp)
  obtain ⟨t,_,ht⟩ := Ideal.mem_span_singleton_mul.mp hh
  refine ⟨t,fun e => hs (by rw [←ht,e,mul_zero]),?_⟩
  apply (Ideal.span_singleton_mul_left_inj ha).mp
  rw [mul_comm I,h,Ideal.span_singleton_mul_span_singleton,mul_comm t,ht]

def HasHalf (I : Ideal Rational) : Prop :=
  ∃ (J : Ideal Rational) (s : Rational), s ≠ 0 ∧ I * J^2 = Ideal.span {s}

def Good (I : Ideal Rational) : Prop :=
  ∃ p : B[X], p.Monic ∧ inc (affine p) ∈ I

theorem Good.nonzero {I : Ideal Rational} (hi : Good I) : I ≠ ⊥ := by
  obtain ⟨p,hp,hm⟩ := hi
  rintro he
  rw [he,Submodule.mem_bot] at hm
  exact affineNe hp hm

theorem Good.mul {I J : Ideal Rational} (hi : Good I) (hj : Good J) : Good (I*J) := by
  obtain ⟨p,hp,hm⟩ := hi
  obtain ⟨q,hq,hn⟩ := hj
  refine ⟨p*q,hp.mul hq,?_⟩
  rw [map_mul,map_mul]
  exact Ideal.mul_mem_mul hm hn

theorem normalizedHalf (I : Ideal Rational) (hi : Good I) (h : HasHalf I) :
    ∃ (L : Ideal Rational) (s : Rational), Good L ∧ s ≠ 0 ∧ Good (Ideal.span {s}) ∧
      L^2=Ideal.span {s}*I := by
  let _ := rationalDomain
  obtain ⟨J,s,hs,he⟩ := h
  have hj : J ≠ ⊥ := by
    intro e
    rw [e,sq,Ideal.bot_mul,Ideal.mul_bot] at he
    exact hs (Ideal.span_singleton_eq_bot.mp he.symm)
  obtain ⟨K,p,a,hp,hm,ha,hk⟩ := normalizeIdeal J hj
  have hg : Good K := ⟨p,hp,hm⟩
  let t := inc (affine p)
  have hr : Ideal.span {a^2}*(I*K^2) = Ideal.span {t^2*s} := by
    calc
      _ = I*(Ideal.span {a}*K)^2 := by rw [←Ideal.span_singleton_pow];ring
      _ = I*(Ideal.span {t}*J)^2 := by rw [hk]
      _ = Ideal.span {t}^2*(I*J^2) := by ring
      _ = _ := by rw [he,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]
  obtain ⟨r,hr0,hr⟩ := dividePrincipal _ (pow_ne_zero 2 ha) (mul_ne_zero (pow_ne_zero 2 (affineNe hp)) hs) hr
  refine ⟨I*K,r,hi.mul hg,hr0,?_,?_⟩
  · rw [←hr,sq]
    exact hi.mul (hg.mul hg)
  · rw [←hr];ring

theorem redZero {x : Integral} : CLocalTwo.red x=0 ↔ 2 ∣ x := by
  rw [←RingHom.mem_ker,redKer,Ideal.mem_span_singleton]

theorem primitiveGenerator {s : Rational} (hs : s ≠ 0) :
    ∃ u : Integral, CLocalTwo.red u ≠ 0 ∧ Ideal.span {s}=Ideal.span {inc u} := by
  let _ := integralDomain
  let _ := integralNoetherian
  let _ := rationalDomain
  let _ := awayChart
  obtain ⟨n,x,hx⟩ := denomChart s
  have hu : IsUnit (2:Rational) := by
    have he := IsLocalization.Away.algebraMap_isUnit (2:Integral) (S:=Rational)
    rwa [map_ofNat] at he
  have hn : x ≠ 0 := by
    intro e
    rw [e,map_zero] at hx
    exact mul_ne_zero hs (hu.pow n).ne_zero hx
  have hd : FiniteMultiplicity (2:Integral) x := by
    by_contra h
    unfold FiniteMultiplicity at h
    push Not at h
    have he : x ∈ ⨅ k : ℕ, RingHom.ker CLocalTwo.red^k := by
      rw [Submodule.mem_iInf]
      intro k
      rw [redKer,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      cases k with
      | zero => simp
      | succ k => exact h k
    rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_ne_top CLocalTwo.red),Submodule.mem_bot] at he
    exact hn he
  obtain ⟨u,he,ho⟩ := hd.exists_eq_pow_mul_and_not_dvd
  refine ⟨u,mt redZero.mp ho,?_⟩
  rw [he,map_mul,map_pow,map_ofNat] at hx
  rw [←Ideal.span_singleton_mul_right_unit (x:=s) (hu.pow n),hx,
      Ideal.span_singleton_mul_left_unit (hu.pow _)]

theorem contractPrimitive {u : Integral} (hu : CLocalTwo.red u ≠ 0) :
    (Ideal.span {inc u}).comap inc=Ideal.span {u} := by
  let _ := integralDomain
  let _ := ASDomain chartNineteen
  apply Ideal.ext
  intro t
  rw [Ideal.mem_comap,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  refine ⟨?_,map_dvd inc⟩
  rintro ⟨x,hx⟩
  obtain ⟨n,b,hb⟩ := denomChart x
  have e : t*2^n=u*b := by apply incInj;rw [map_mul,map_mul,map_pow,map_ofNat,hx,mul_assoc,hb]
  clear x hx hb
  induction n generalizing b with
  | zero => exact ⟨b,by simpa using e⟩
  | succ n ih =>
    have hd : 2 ∣ u*b := by rw [←e,pow_succ (2:Integral) n,←mul_assoc];exact dvd_mul_left _ _
    rw [← redZero,map_mul] at hd
    obtain ⟨d,rfl⟩ := redZero.mp ((mul_eq_zero.mp hd).resolve_left hu)
    apply ih d
    apply mul_right_cancel₀ twoNe
    rw [pow_succ (2:Integral) n,←mul_assoc, mul_comm (2:Integral) d,←mul_assoc] at e
    exact e

theorem integralHalf (I : Ideal Rational) (hi : Good I) (h : HasHalf I) :
    ∃ (L : Ideal Rational) (u : Integral), Good L ∧ CLocalTwo.red u ≠ 0 ∧
      (∃ p : B[X], p.Monic ∧ u ∣ affine p) ∧
      (L.comap inc)^2=Ideal.span {u}*(I.comap inc) := by
  obtain ⟨L,s,hL,hs,⟨p,hp,hp'⟩,he⟩ := normalizedHalf I hi h
  obtain ⟨u,hu,hg⟩ := primitiveGenerator hs
  refine ⟨L,u,hL,hu,⟨p,hp,?_⟩,?_⟩
  · rw [←Ideal.mem_span_singleton,←contractPrimitive hu,Ideal.mem_comap,←hg]
    exact hp'
  · rw [←contractPow,he,contractMul,hg,contractPrimitive hu]

end
end F519Half.COverlap
end

section
namespace F519BoundedPole

open Polynomial
noncomputable section
variable {R : Type*} [CommRing R]

def Weight (i n : ℕ) (A : R[X]) : Prop := A = 0 ∨ 2*A.natDegree+i ≤ n

def Bounded (n : ℕ) (A B : R[X]) : Prop := Weight 0 n A ∧ Weight 19 n B

theorem add_weight {i n : ℕ} {a b : R[X]} (ha : Weight i n a) (hb : Weight i n b) :
    Weight i n (a+b) := by
  rcases ha with (rfl|ha)
  · simpa using hb
  rcases hb with (rfl|hb)
  · simpa [Weight] using (Or.inr ha : Weight i n a)
  right
  have hh := natDegree_add_le a b
  rcases le_total a.natDegree b.natDegree with h | h
  · rw [max_eq_right h] at hh; omega
  · rw [max_eq_left h] at hh; omega

theorem neg_weight {i n : ℕ} {a : R[X]} (ha : Weight i n a) : Weight i n (-a) := by
  rcases ha with (rfl|ha)
  · left; exact neg_zero
  · right; rwa [natDegree_neg]

theorem mul_weight {i j m n : ℕ} {a b : R[X]} (ha : Weight i m a) (hb : Weight j n b) :
    Weight (i+j) (m+n) (a*b) := by
  rcases ha with (rfl|ha)
  · left; exact zero_mul _
  rcases hb with (rfl|hb)
  · left; exact mul_zero _
  right
  have hh := natDegree_mul_le (p := a) (q := b)
  omega

theorem weaker_weight {i j m n : ℕ} {a : R[X]}
    (h : Weight i m a) (hk : j + m ≤ i + n) : Weight j n a := by
  rcases h with h|h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem multiply_bounded {m n : ℕ} {a b c d f h : R[X]}
    (hf : f.natDegree ≤ 19) (hh : h.natDegree ≤ 9)
    (hu : Bounded m a b) (hv : Bounded n c d) :
    Bounded (m+n) (a*c+b*d*f) (a*d+b*c-b*d*h) := by
  have hac := mul_weight hu.1 hv.1
  have had := mul_weight hu.1 hv.2
  have hbc := mul_weight hu.2 hv.1
  have hbd := mul_weight hu.2 hv.2
  have hbdF : Weight 0 38 f := Or.inr (by omega)
  have hbdH : Weight 0 19 h := Or.inr (by omega)
  refine ⟨add_weight hac (weaker_weight (mul_weight hbd hbdF) (by omega)), ?_⟩
  rw [sub_eq_add_neg]
  exact add_weight (add_weight had hbc) (neg_weight (weaker_weight (mul_weight hbd hbdH) (by omega)))

section Division
variable [Nontrivial R]

theorem monic_div_bound {i n : ℕ} {a b : R[X]} (hb : b.Monic)
    (ha : Weight i n a) : Weight i (n-2*b.natDegree) (a /ₘ b) := by
  by_cases h : a /ₘ b = 0
  · exact Or.inl h
  have hd : b.degree ≤ a.degree :=
    le_of_not_gt (fun hlt => h ((divByMonic_eq_zero_iff hb).2 hlt))
  have hD : b.natDegree ≤ a.natDegree := natDegree_le_natDegree hd
  rcases ha with hz|ha
  · simp [hz] at h
  · right
    rw [natDegree_divByMonic a hb]
    omega

theorem monic_div_leading {a b : R[X]} (hb : b.Monic) (h : a /ₘ b ≠ 0) :
    (a /ₘ b).leadingCoeff = a.leadingCoeff :=
  leadingCoeff_divByMonic_of_monic hb
    (le_of_not_gt (fun hlt => h ((divByMonic_eq_zero_iff hb).2 hlt)))

omit [Nontrivial R] in
theorem monic_div_congr {S : Type*} [CommRing S] (φ : R →+* S)
    {a b : R[X]} (hb : b.Monic) (q : S[X])
    (h : a.map φ = b.map φ * q) : (a /ₘ b).map φ = q := by
  rw [map_divByMonic φ hb,h,mul_divByMonic_cancel_left q (hb.map φ)]

theorem pair_division {S : Type*} [CommRing S] (φ : R →+* S)
    {a b d : R[X]} {n : ℕ} (hd : d.Monic) (h : Bounded n a b)
    {x y : S[X]} (hx : a.map φ = d.map φ*x) (hy : b.map φ = d.map φ*y) :
    ∃ A B : R[X], Bounded (n-2*d.natDegree) A B ∧ A.map φ=x ∧ B.map φ=y := by
  exact ⟨a /ₘ d, b /ₘ d, ⟨monic_div_bound hd h.1,monic_div_bound hd h.2⟩,
    monic_div_congr φ hd x hx,monic_div_congr φ hd y hy⟩

end Division

theorem square_lift {A : Type*} [CommRing A] (I : Ideal A) {s r e : A} {n : ℕ}
    (hn : 0 < n) (hr : r ∈ I) (hs : s = r + (2:A)^n * e) :
    ∃ q ∈ I^2, ∃ c : A, s^2 = q+(2:A)^(n+1)*c := by
  have h : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  obtain ⟨k,rfl⟩ := h
  refine ⟨r^2,Ideal.pow_mem_pow hr 2,r*e+(2:A)^k*e^2,?_⟩
  rw [hs, pow_succ (2:A) k, pow_succ (2:A) (k+1),pow_succ (2:A) k]
  ring

section Domain
variable [IsDomain R]

def normPoly (f h a b : R[X]) : R[X] := a^2 - h*a*b - f*b^2

theorem norm_even {f h a b : R[X]} (hf : f.natDegree = 19) (hh : h.natDegree ≤ 9)
    (ha : a ≠ 0) (hab : b=0 ∨ 2*b.natDegree+19 < 2*a.natDegree) :
    (normPoly f h a b).natDegree = 2*a.natDegree ∧
      (normPoly f h a b).leadingCoeff = a.leadingCoeff^2 := by
  rcases hab with (rfl|hab)
  · simp [normPoly,natDegree_pow]
  have hcross : (h*a*b).natDegree ≤ h.natDegree+a.natDegree+b.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
  have hfbb : (f*b^2).natDegree ≤ f.natDegree + 2*b.natDegree := by
    rw [← natDegree_pow]
    exact natDegree_mul_le
  have hs := natDegree_add_le (h*a*b) (f*b^2)
  have ht : (h*a*b+f*b^2).natDegree < (a^2).natDegree := by
    rw [natDegree_pow]
    omega
  have hd : (h*a*b+f*b^2).degree < (a^2).degree := by
    rw [degree_eq_natDegree (pow_ne_zero _ ha)]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ht)
  have he : normPoly f h a b=a^2-(h*a*b+f*b^2) := by unfold normPoly; ring
  rw [he,natDegree_sub_eq_left_of_natDegree_lt ht,leadingCoeff_sub_of_degree_lt hd,
    natDegree_pow,leadingCoeff_pow]
  exact ⟨rfl,rfl⟩

theorem norm_odd {f h a b : R[X]} (hf : f.natDegree = 19) (hm : f.Monic)
    (hh : h.natDegree ≤ 9) (hb : b ≠ 0) (hab : a=0 ∨ 2*a.natDegree < 2*b.natDegree+19) :
    (normPoly f h a b).natDegree = 2*b.natDegree+19 ∧
      (normPoly f h a b).leadingCoeff = -(b.leadingCoeff^2) := by
  have hdF : (f*b^2).natDegree = 2*b.natDegree+19 := by
    rw [natDegree_mul hm.ne_zero (pow_ne_zero _ hb),hf,natDegree_pow,add_comm]
  have hLc : (f*b^2).leadingCoeff=b.leadingCoeff^2 := by rw [leadingCoeff_mul,hm.leadingCoeff,
    leadingCoeff_pow,one_mul]
  have ht : (a^2-h*a*b).natDegree < (f*b^2).natDegree := by
    rw [hdF]
    rcases hab with (rfl|hab)
    · simp
    have hcross : (h*a*b).natDegree ≤ h.natDegree+a.natDegree+b.natDegree :=
      natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
    have hs := natDegree_sub_le (a^2) (h*a*b)
    rw [natDegree_pow] at hs
    omega
  have hd : (a^2-h*a*b).degree < (f*b^2).degree := by
    rw [degree_eq_natDegree (mul_ne_zero hm.ne_zero (pow_ne_zero _ hb))]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ht)
  unfold normPoly
  rw [natDegree_sub_eq_right_of_natDegree_lt ht,leadingCoeff_sub_of_degree_lt' hd,hdF,hLc]
  exact ⟨rfl,rfl⟩

end Domain
end
end F519BoundedPole
end

section
namespace F519Half.Overlap
open Polynomial GoodTwo LocalTwo F519BoundedPole
noncomputable section

theorem qaBounds {D : Type*} [CommRing D] [IsDomain D] {f h : D[X]}
    (hf : f.natDegree=19) (hm : f.Monic) (hh : h.natDegree ≤ 9)
    (z : QuadraticAlgebra D[X] f h) (n : ℕ) :
    z.norm.natDegree ≤ n ↔ Bounded n z.re z.im := by
  have he : z.norm=normPoly f (-h) z.re z.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  have hh' : (-h).natDegree ≤ 9 := by rwa [natDegree_neg]
  rw [he]
  by_cases hb : z.im=0
  · simp [hb,normPoly,Bounded,Weight,natDegree_pow]
    rintro e; rw [e,natDegree_zero];omega
  by_cases ha : z.re=0
  · rw [(norm_odd hf hm hh' hb (Or.inl ha)).1]
    simp [ha,hb,Bounded,Weight]
  by_cases hl : 2*z.re.natDegree < 2*z.im.natDegree+19
  · rw [(norm_odd hf hm hh' hb (Or.inr hl)).1]
    simp [ha,hb,Bounded,Weight]
    omega
  · have hl' : 2*z.im.natDegree+19<2*z.re.natDegree := by omega
    rw [(norm_even hf hh' ha (Or.inr hl')).1]
    simp [ha,hb,Bounded,Weight]
    omega

theorem fiberBounds (z : Fiber) (n : ℕ) :
    z.norm.natDegree ≤ n ↔ Bounded n z.re z.im := by
  apply qaBounds CLocalTwo.chartNineteen
  · rw [←map_one (C : K →+* K[X])]
    exact monic_X_pow_add_C _ (by decide)
  · rw [natDegree_one];decide

end
end F519Half.Overlap
end
