import Conjectures.Goldbach.Anon16Fermat5p19.Cluster011
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster013
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster007

section
namespace F519Half.COverlap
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
    (((I.map (Ideals.conjugate c19f)).comap inc).map red) =
      ((I.comap inc).map red).map barFiber := by
  apply Ideal.ext
  intro y
  rw [Ideal.mem_map_iff_of_surjective _ redSurj,
    Ideal.mem_map_iff_of_surjective _ barFiber.surjective]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [Ideal.mem_comap,Ideal.mem_map_iff_of_surjective _
      (Ideals.conjugate c19f).surjective] at hx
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
    exact Ideal.mem_map_of_mem (Ideals.conjugate c19f) (show inc x ∈ I from hx)

theorem affineRed (p : B[X]) :
    red (affine p) = algebraMap K[X] Fiber (p.map down) := by
  apply QuadraticAlgebra.ext
  · change downP p - 0*downP 0 = downP p
    rw [zero_mul,sub_zero]
  · exact map_zero downP

theorem pin_fiber {I : Ideal Rational} {p : B[X]} (hi : Pinned I p) (hp : p.Monic)
    {g : Fiber} (hg : ((I.comap inc).map CLocalTwo.red)^exponent=Ideal.span {g}) :
    g.norm=(p.map down)^exponent := by
  let _ := ASDomain chartNineteen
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
end F519Half.COverlap
end

section
section
namespace F519Half.COverlap
open Polynomial GoodTwo CLocalTwo F519Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero
abbrev barIntegral : Integral ≃ₐ[B[X]] Integral := QuadraticAlgebra.starAlgEquiv

variable {I L : Ideal Rational} {p q : B[X]} {H u : Integral} {k n d i : ℕ}

theorem Pinned.integral (hi : Pinned I p) (hp : p.Monic) :
    I.comap inc * (I.comap inc).map barIntegral = Ideal.span {affine p} := by
  have hf : (I.comap inc).map barIntegral = (I.map (Ideals.conjugate c19f)).comap inc := by
    apply Ideal.ext
    intro a
    rw [Ideal.mem_map_iff_of_surjective _ barIntegral.surjective,Ideal.mem_comap,
      Ideal.mem_map_iff_of_surjective _ (Ideals.conjugate c19f).surjective]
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
  change q = p*z.re+(X^19+5^18)*0*z.im at hh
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
end F519Half.COverlap

end

section
namespace F519Half.COverlap
open Polynomial GoodTwo CLocalTwo F519Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

structure Signal (I : Ideal Integral) (p : B[X]) (H : Integral) (k i : ℕ) : Prop where
  depth : 0 < k
  gap : 0 < i ∧ i ≤ 9
  near : Near I k H
  degree : H.norm.natDegree = p.natDegree
  unit : IsUnit H.norm.leadingCoeff
  error : Perturb down k p.natDegree i (C H.norm.leadingCoeff * p) H.norm

variable {I L : Ideal Rational} {J : Ideal Integral} {p q : B[X]} {H G u : Integral} {k n d i j : ℕ}

theorem Origin.signal (ho : Origin I p H k d i) : Signal (I.comap inc) p H k i := by
  obtain ⟨hk,hi,_,hd,_,hn,hD,hu,he⟩ := ho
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

end
end F519Half.COverlap

end

section
namespace F519Half.COverlap
open Polynomial GoodTwo CLocalTwo F519Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero


end
end F519Half.COverlap
end
end

section
namespace F519Profile
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R] {φ : R →+* ZMod 2}
variable {k n m a d : ℕ} {f g h t : R[X]} {A B U V : (ZMod 2)[X]}

/-- First four leading coefficients vanish. -/
def Low (n : ℕ) (P : (ZMod 2)[X]) : Prop := P = 0 ∨ P.natDegree + 4 ≤ n

theorem Low.mul (hp : Low n A) (hd : B.natDegree ≤ m) : Low (n+m) (A*B) := by
  rcases hp with rfl|hp
  · exact Or.inl (zero_mul _)
  · exact Or.inr (by have := natDegree_mul_le (p:=A) (q:=B); omega)

theorem Low.sub (hp : Low n A) (hq : Low n B) : Low n (A-B) := by
  rcases hp with rfl|hp
  · rw [zero_sub]
    rcases hq with rfl|hq
    · exact Or.inl neg_zero
    · exact Or.inr (by rwa [natDegree_neg])
  rcases hq with rfl|hq
  · rw [sub_zero];exact Or.inr hp
  exact Or.inr (by have := natDegree_sub_le A B;omega)

theorem Low.add (hp : Low n A) (hq : Low n B) : Low n (A+B) := by
  rw [←sub_neg_eq_add]
  simpa only [zero_sub] using hp.sub ((show Low n 0 from Or.inl rfl).sub hq)

theorem Low.absurd (hp : Low n A) (hne : A ≠ 0) (hd : n ≤ A.natDegree+3) : False :=
  (hp.resolve_left hne).not_gt (by omega)

def Jet (φ : R →+* ZMod 2) (k n a : ℕ) (f g : R[X]) (A B : (ZMod 2)[X]) : Prop :=
  ∃ E : R[X], f = g + 2^k * E ∧ Low (n+a) (E.map φ*A - g.map φ*B)

theorem Jet.scale (he : Jet φ k n a f g A B) (ht : Full φ m t) :
    Jet φ k (m+n) a (t*f) (t*g) A B := by
  obtain ⟨E,he,hj⟩ := he
  refine ⟨t*E, by rw [he]; ring, ?_⟩
  rw [Polynomial.map_mul,Polynomial.map_mul,show m+n+a=n+a+m by omega]
  rw [show t.map φ*E.map φ*A - t.map φ*g.map φ*B =
      (E.map φ*A-g.map φ*B)*t.map φ by ring]
  exact hj.mul ht.2.le

theorem Jet.odd (he : Jet φ k n a f g A B) (hf : Full φ n g)
    (hk : 0 < k) {r : ℕ} (hr : Odd r) :
    Jet φ k (n*r) a (f^r) (g^r) A B := by
  obtain ⟨E,he,hj⟩ := he
  have hfg : f.map φ=g.map φ := by
    rw [he,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,
      two_poly (by decide : (2:ZMod 2)=0),zero_pow hk.ne',zero_mul,add_zero]
  let T := ∑ j ∈ Finset.range r, f^j*g^(r-1-j)
  have hm : T.map φ = (g.map φ)^(r-1) := by
    change mapRingHom φ (∑ j ∈ Finset.range r, f^j*g^(r-1-j)) = _
    rw [map_sum]
    simp only [map_mul,map_pow,show mapRingHom φ f = f.map φ from rfl,show mapRingHom φ g = g.map φ from rfl,hfg]
    rw [geom_sum₂_self]
    obtain ⟨s,rfl⟩ := hr
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,two_poly (by decide : (2:ZMod 2)=0),zero_mul,zero_add,Nat.cast_one,one_mul]
  refine ⟨E*T,?_,?_⟩
  · rw [← sub_eq_iff_eq_add',← mul_assoc,← sub_eq_iff_eq_add'.mpr he]
    exact (Commute.all f g).mul_geom_sum₂ r |>.symm
  · rw [Polynomial.map_mul,hm,Polynomial.map_pow]
    obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hr.pos.ne'
    rw [hs,Nat.succ_sub_one,pow_succ (g.map φ) s,show n*s.succ+a=n+a+s*n by rw [Nat.succ_eq_add_one];ring]
    rw [show E.map φ*g.map φ^s*A - g.map φ^s*g.map φ*B =
      (E.map φ*A-g.map φ*B)*g.map φ^s by ring]
    exact hj.mul (by rw [natDegree_pow,hf.2])

theorem Jet.square_hi (he : Jet φ (k+1) n a f g A B) (hf : Full φ n g) (hk : 0<k) :
    Jet φ (k+1+1) (n*2) a (f^2) (g^2) A B := by
  obtain ⟨E,he,hj⟩ := he
  refine ⟨g*E+2^k*E^2,?_,?_⟩
  · rw [he,pow_succ (2:R[X]) (k+1),pow_succ (2:R[X]) k];ring
  · rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,
      two_poly (by decide : (2:ZMod 2)=0),zero_pow hk.ne',zero_mul,add_zero,Polynomial.map_pow,
      show n*2+a=n+a+n by omega]
    rw [show g.map φ*E.map φ*A - g.map φ^2*B =
      (E.map φ*A-g.map φ*B)*g.map φ by ring]
    exact hj.mul hf.2.le

theorem Jet.square_one (he : Jet φ 1 n 1 f g X 1) (hf : Full φ n g)
    (hh : Perturb φ 1 n 1 f g) [IsDomain R] [CharZero R] :
    Jet φ 2 (n*2) 2 (f^2) (g^2) (X^2) (X+1) := by
  obtain ⟨E,he,hj⟩ := he
  obtain ⟨F,hF,hne,hd⟩ := hh
  have heq : E=F := by
    rw [hF] at he
    exact (mul_left_cancel₀ (pow_ne_zero 1 (by norm_num : (2:R[X]) ≠ 0)) (add_left_cancel he)).symm
  subst F
  rw [pow_one] at he
  rw [mul_one] at hj
  refine ⟨g*E+E^2,by rw [he];ring,?_⟩
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow]
  have hg : (g.map φ*X).natDegree ≤ n+1 :=
    natDegree_mul_le.trans (by rw [natDegree_X,hf.2])
  rw [show n*2+2=n+1+(n+1) by omega]
  rw [show (g.map φ*E.map φ+E.map φ^2)*X^2 - g.map φ^2*(X+1) =
      (E.map φ*X-g.map φ)*(g.map φ*X) + (E.map φ*X-g.map φ)*(E.map φ*X+g.map φ) by ring]
  exact (hj.mul hg).add (hj.mul (natDegree_add_le _ _ |>.trans (max_le
    (natDegree_mul_le.trans (by rw [natDegree_X,hd];omega)) (hf.2.le.trans (by omega)))))

theorem Jet.rise (he : Jet φ 1 n 1 f g X 1) (hf : Full φ n g)
    (hh : Perturb φ 1 n 1 f g) [IsDomain R] [CharZero R] (s : ℕ) :
    Jet φ (s+1+1) (n*2^(s+1)) 2 (f^(2^(s+1))) (g^(2^(s+1))) (X^2) (X+1) := by
  induction s with
  | zero => simpa using he.square_one hf hh
  | succ s ih =>
    rw [pow_succ (2:ℕ) (s+1),pow_mul,pow_mul,←mul_assoc]
    exact ih.square_hi (hf.pow _) (Nat.succ_pos _)

theorem Jet.reject [IsDomain R] [CharZero R]
    (he : Jet φ k n a f g A B) (he' : Jet φ k n d f h U V)
    (hg : Full φ n g) (hk : 0<k) (ht : TopAgree k n g h)
    (ha : A.natDegree ≤ a) (hd : U.natDegree ≤ d)
    (hs : a+d ≤ 3) (hne : B*U-V*A ≠ 0) : False := by
  obtain ⟨E,he,hj⟩ := he
  obtain ⟨F,hf,hi⟩ := he'
  have hm : h.map φ = g.map φ := by
    have good (q t : R[X]) (hq : f=q+2^k*t) : f.map φ=q.map φ := by
      rw [hq,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,
        two_poly (by decide : (2:ZMod 2)=0),zero_pow hk.ne',zero_mul,add_zero]
    exact (good _ _ hf).symm.trans (good _ _ he)
  rw [hm] at hi
  have hh : Low n (E.map φ-F.map φ) := by
    have hr : TopAgree k n (f+2^k*(-E)) (f+2^k*(-F)) := by
      rwa [show f+2^k*(-E)=g by rw [he];ring,show f+2^k*(-F)=h by rw [hf];ring]
    by_cases hh : E.map φ-F.map φ=0
    · exact Or.inl hh
    right
    by_contra! hc
    let j := (E.map φ-F.map φ).natDegree
    have hEq := TopAgree.eq_residual (φ:=φ) hr (by decide) j (by unfold j;omega)
    rw [Polynomial.map_neg,Polynomial.map_neg,coeff_neg,coeff_neg,neg_inj] at hEq
    apply (leadingCoeff_ne_zero.mpr hh)
    rw [←coeff_natDegree,coeff_sub,hEq,sub_self]
  have hm' := (hh.mul ha).mul hd
  have h1 := hj.mul hd
  have h2 := hi.mul ha
  rw [show n+d+a=n+a+d by omega] at h2
  have hh' := (hm'.sub h1).add h2
  rw [show (E.map φ-F.map φ)*A*U-(E.map φ*A-g.map φ*B)*U+
        (F.map φ*U-g.map φ*V)*A=g.map φ*(B*U-V*A) by ring] at hh'
  exact hh'.absurd (mul_ne_zero hg.1 hne) (by rw [natDegree_mul hg.1 hne,hg.2];omega)

end
end F519Profile
end
