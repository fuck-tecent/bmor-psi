import Conjectures.Goldbach.Anon16Fermat5p37.Part9Local
import Conjectures.Goldbach.Anon16Fermat5p37.Part9Layers

noncomputable section
namespace F537Curve.Local
open Polynomial F537Half F537Half.COverlap F537Half.CLocalTwo
open F537Half.LocalTwo (B up down upP upInj)
open F513Half.Ideals F537BoundedPole
local instance : Fact (Irreducible f) := ⟨irr⟩
local instance : CharZero B := baseZero
local instance : IsDomain A := rationalDomain

theorem rationalSign (G : A) :
    ∃ a : ℚ, G.norm.leadingCoeff=(-1)^G.norm.natDegree*a^2 := by
  have hN : G.norm=normPoly f 0 G.re G.im := by
    rw [QuadraticAlgebra.norm_def,normPoly];ring
  have hh : (0:ℚ[X]).natDegree ≤ 18 := by simp
  rw [hN]
  by_cases him : G.im=0
  · refine ⟨G.re.leadingCoeff,?_⟩
    simp [normPoly,him,leadingCoeff_pow,natDegree_pow,pow_mul]
  by_cases hv : G.re=0 ∨ 2*G.re.natDegree < 2*G.im.natDegree+37
  · obtain ⟨hd,hl⟩ := norm_odd degree monic hh him hv
    refine ⟨G.im.leadingCoeff,?_⟩
    rw [hl,hd,pow_add,pow_mul];ring
  push Not at hv
  obtain ⟨hd,hl⟩ := norm_even degree hh hv.1 (b:=G.im) (Or.inr (by omega))
  exact ⟨G.re.leadingCoeff,by rw [hl,hd,pow_mul];ring⟩

def signed (q : B[X]) : D := (-1)^q.natDegree * ev q

theorem evaluated (q : B[X]) :
    loc (AdjoinRoot.mk f ((-1)^(upP q).natDegree*upP q)) = signed q := by
  rw [map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  change loc ((-1:T)^(q.map up).natDegree*eval₂ (algebraMap ℚ T) θ (q.map up)) = _
  rw [natDegree_map_eq_of_injective upInj,eval₂_map,map_mul,map_pow,map_neg,map_one,
    Polynomial.hom_eval₂]
  rfl

theorem signedNe {q : B[X]} (hq : q.Monic) : signed q ≠ 0 := by
  have hw := unitW (p:=q) rfl (by rw [hq.leadingCoeff];exact isUnit_one)
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  intro h
  rw [W,h,mul_zero,norm_zero] at hw
  exact zero_ne_one hw

theorem normSigned {s : A} (hs : s ≠ 0) {q : ℚ[X]} (hq : q.Monic)
    (hh : Ideal.span {embed f s.norm}=Ideal.span {embed f q}) :
    IsSquare (AdjoinRoot.mk f ((-1)^q.natDegree*q)) := by
  have h1 := reflectDvd f _ _ (Ideal.span_singleton_le_span_singleton.mp hh.le)
  have h2 := reflectDvd f _ _ (Ideal.span_singleton_le_span_singleton.mp hh.ge)
  have he := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hq h1
    (natDegree_le_of_dvd h2 hq.ne_zero)
  have hs' := curveNormNe degree hs
  have hd := le_antisymm (natDegree_le_of_dvd h2 hq.ne_zero) (natDegree_le_of_dvd h1 hs')
  obtain ⟨a,ha⟩ := rationalSign s
  have ha0 : a ≠ 0 := by
    intro hz
    exact (leadingCoeff_ne_zero.mpr hs') (by rw [ha,hz];simp)
  rw [ha,hd,map_mul,map_pow,map_neg,map_one,map_pow] at he
  have hv : AdjoinRoot.mk f s.norm = (AdjoinRoot.mk f s.re)^2 := by
    rw [QuadraticAlgebra.norm_def,map_sub,map_add,map_mul,map_mul,map_mul,map_mul,
      map_mul,map_zero,AdjoinRoot.mk_self]
    ring
  have hc : AdjoinRoot.mk f (C a) ≠ 0 := by
    rw [AdjoinRoot.mk_C]
    exact (map_ne_zero_iff _ (algebraMap ℚ T).injective).mpr ha0
  rw [he,map_mul,map_mul,map_pow,map_pow,map_neg,map_one] at hv
  refine ⟨AdjoinRoot.mk f s.re/AdjoinRoot.mk f (C a),?_⟩
  rw [←sq,div_pow,eq_div_iff (pow_ne_zero _ hc),map_mul,map_pow,map_neg,map_one,←hv]
  ring

theorem productSigned {L J : Ideal A} {q : B[X]} {P : Pair} (hq : q.Monic)
    (hpin : Pinned L q) (hJ : J * bar J = Ideal.span {embed f P.u})
    (h : Same (L*J) 1) : IsSquare (signed q * loc P.value) := by
  obtain ⟨s,hs,he⟩ := principalOfSame h
  have hp : L * bar L = Ideal.span {embed f (upP q)} := by
    unfold Pinned at hpin
    rw [inc_affine] at hpin
    exact hpin
  have hh : Ideal.span {embed f s.norm}=Ideal.span {embed f (upP q * P.u)} := by
    change Ideal.span {algebraMap ℚ[X] A s.norm}=_
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    change Ideal.span {s * conjugate f s}=_
    rw [←Ideal.span_singleton_mul_span_singleton]
    have hb : Ideal.span {conjugate f s}=bar (L*J) := by
      unfold bar;rw [he,Ideal.map_span,Set.image_singleton]
    rw [hb,←he,show bar (L*J)=bar L*bar J from Ideal.map_mul _ _ _,
      mul_mul_mul_comm,hp,hJ,Ideal.span_singleton_mul_span_singleton,map_mul]
  have hm : (upP q).Monic := hq.map up
  have hn := normSigned hs (hm.mul P.mu) hh
  rw [natDegree_mul hm.ne_zero P.mu.ne_zero,pow_add,mul_mul_mul_comm,map_mul] at hn
  rw [←evaluated,Pair.value,←map_mul]
  obtain ⟨z,hz⟩ := hn
  exact ⟨loc z,by rw [hz,map_mul]⟩

theorem sameSigned {L : Ideal A} {q : B[X]} {P : Pair} (hq : q.Monic)
    (hpin : Pinned L q) (h : Same L P.ideal ∨ Same L (bar P.ideal)) :
    IsSquare (signed q * loc P.value) := by
  have hp : P.ideal * bar P.ideal = Ideal.span {embed f P.u} :=
    F537Half.Ideals.pair_conj sep11 P.div
  rcases h with h|h
  · apply productSigned (J:=bar P.ideal) hq hpin
    · rw [show bar (bar P.ideal) = P.ideal from doubleBar _,mul_comm,hp]
    exact (h.mul (Same.refl _)).trans P.cancel
  · apply productSigned hq hpin hp
    apply (h.mul (Same.refl _)).trans
    rw [mul_comm];exact P.cancel

theorem imageSigned {L : Ideal Rational} {q E : B[X]} {G : Integral} (a : Ready L q G E)
    {z : D} (h : IsSquare (W (q^exponent).natDegree (G.norm+2*E)/(W (q^exponent).natDegree G.norm*z)))
    (hq : q.Monic) : IsSquare (signed q / z) := by
  have hG := unitW a.degree a.unit
  have hG' : W (q^exponent).natDegree G.norm ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hG];exact one_ne_zero)
  have h' := (WnormSquare (q^exponent).natDegree G).mul h
  rw [←a.error,←div_div,←mul_div_assoc,mul_div_cancel₀ _ hG'] at h'
  obtain ⟨v,hv⟩ := leading_sign G
  have hv0 : ι v ≠ 0 := by
    have hu := (a.unit.map ι).ne_zero
    rw [hv,map_mul,map_pow,map_pow] at hu
    exact fun hz => hu (by rw [hz];simp)
  obtain ⟨m,hm⟩ := exponent_odd
  let n := (q^exponent).natDegree
  have he : W n (C G.norm.leadingCoeff*q^exponent) =
      (b^n * ι v * (signed q)^m)^2 * signed q := by
    have hn : (-1:D)^n=((-1:D)^q.natDegree)^exponent := by
      unfold n;rw [natDegree_pow,mul_comm,pow_mul]
    rw [W,map_mul,show ev (C _) = ι G.norm.leadingCoeff from eval₂_C _ _,hv,
      a.degree,map_mul,map_pow,map_pow,map_neg,map_one,map_pow]
    rw [hn]
    unfold signed
    rw [hm]
    ring
  rw [he,mul_div_assoc] at h'
  let y := b^n * ι v * (signed q)^m
  have hy : y ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ bne) hv0)
    (pow_ne_zero _ (signedNe hq))
  have hh := h'.div (IsSquare.sq y)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hy)] at hh
  exact hh

end F537Curve.Local
