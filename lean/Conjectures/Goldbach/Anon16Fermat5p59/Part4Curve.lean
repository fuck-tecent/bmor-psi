import Conjectures.Goldbach.Anon16Fermat5p37.Part7Curve
import Conjectures.Goldbach.Anon16Fermat5p13.A029
import Conjectures.Goldbach.Anon16Fermat5p13.A028

/- Degree 59 interpolation using the generic ideal operations in the
   verified exponent-37 construction. The sign in β changes since 29 is odd. -/
noncomputable section
namespace F559Curve
open F537Curve.Ideals
open Polynomial F513Half.Ideals F513Half.CInterp NumberField IsDedekindDomain

theorem irreducible_twisted :
    Irreducible (X^59 - C (-(5^59/4)) : ℚ[X]) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 59)
  intro b hb
  have hval := congrArg (padicValRat 2) hb
  have htwo : padicValRat 2 (2:ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by decide)
  have hfour : padicValRat 2 (4:ℚ) = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 from by norm_num, padicValRat.pow, htwo]
    norm_num
  have hfive : padicValRat 2 (5:ℚ) = 0 := by
    rw [show (5 : ℚ) = ↑(5 : ℕ) from by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
    rfl
  rw [padicValRat.pow, padicValRat.neg,
    padicValRat.div (by norm_num : (5:ℚ)^59 ≠ 0) (by norm_num : (4:ℚ) ≠ 0),
    padicValRat.pow, hfive, hfour] at hval
  norm_num at hval
  omega


def f : ℚ[X] := X^59 - C (-(5^59/4))
theorem monic : f.Monic := monic_X_pow_sub_C _ (by decide)
theorem degree : f.natDegree = 59 := natDegree_X_pow_sub_C _
theorem irr : Irreducible f := irreducible_twisted
local instance : Fact (Irreducible f) := ⟨irr⟩
abbrev T := AdjoinRoot f
abbrev θ : T := AdjoinRoot.root f
def β : T := (-2) * θ^29 / 5^29
theorem root_pow {F : ℚ[X]} [Fact (Irreducible F)] (hf : F = X^59-C (-(5^59/4))) :
    (AdjoinRoot.root F)^59 = -(5^59/4) := by
  have h := (congrArg (AdjoinRoot.mk F) hf.symm).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

theorem theta_pow : θ^59 = -(5^59/4) := root_pow (F:=f) rfl

theorem beta_pow : β^59 = 2 := by
  rw [β,div_pow,mul_pow,←pow_mul,mul_comm 29 59,pow_mul,theta_pow]
  norm_num

theorem beta_theta : β^2 * θ = -5 := by
  unfold β
  rw [div_pow,mul_pow,←pow_mul,div_mul_eq_mul_div,mul_assoc,←pow_succ,theta_pow]
  norm_num

theorem dim : Module.finrank ℚ T = 59 :=
  (AdjoinRoot.powerBasis monic.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim monic.ne_zero).trans degree)

abbrev A := Curve f
def HasHalf (I : Ideal A) : Prop :=
  ∃ (J : Ideal A) (s : A), s ≠ 0 ∧ I * J^2 = Ideal.span {s}

structure Pair where
  u : ℚ[X]
  v : ℚ[X]
  mu : u.Monic
  cop : IsCoprime f u
  div : u ∣ f - v^2

def Pair.ideal (P : Pair) := pairIdeal f P.u P.v
def Pair.value (P : Pair) : T := AdjoinRoot.mk f ((-1)^P.u.natDegree*P.u)

theorem Pair.norm (P : Pair) : IsSquare (Algebra.norm ℚ P.value) :=
  F513Norm.signed_norm_square monic P.mu P.div

theorem Pair.ne (P : Pair) : P.value ≠ 0 := by
  rw [Pair.value,map_mul,map_pow,map_neg,map_one]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (fun h => irr.not_isUnit (P.cop.isUnit_of_dvd' dvd_rfl (AdjoinRoot.mk_eq_zero.mp h)))

variable {K : Type*} [Field K]

structure HalfData (f u v w : K[X]) where
  r : K[X]
  q : K[X]
  m : K[X]
  hq : q ≠ 0
  hrdeg : r.natDegree < (58 + u.natDegree)/2 + 1
  hqdeg : q.natDegree < 30
  hmdeg : m.natDegree < (u.natDegree-1)/2 + 1
  hpoint : u ∣ r - v*m
  hnorm : r^2 - w*q^2 = f*m^2

theorem halfFromSquare {f u v w : K[X]}
    (hf : f.Monic) (hd : f.natDegree = 59) (hu : u.Monic)
    (lo : 1 ≤ u.natDegree)
    (hw : u ∣ w) (hwdeg : w.natDegree = u.natDegree)
    (hcop : IsCoprime f u) (hp : u ∣ f-v^2)
    (hsq : IsSquare (AdjoinRoot.mk f w)) :
    Nonempty (HalfData f u v w) := by
  obtain ⟨z,hz⟩ := hsq
  obtain ⟨s,rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨r,q,m,hr,hq,hm,hs,hv,hne⟩ :=
    interpolate hf hu s v ((58+u.natDegree)/2 + 1) 30 ((u.natDegree-1)/2 + 1)
      (by omega) (by decide) (by omega) (by omega)
  have hdv : f*u ∣ r^2 - w*q^2 - f*m^2 := by
    apply hcop.mul_dvd
    · rw [← AdjoinRoot.mk_eq_zero]
      have hh := AdjoinRoot.mk_eq_mk.mpr hs
      simp only [map_sub, map_pow, hh, map_mul, hz, AdjoinRoot.mk_self]
      ring
    · rw [← AdjoinRoot.mk_eq_zero]
      have hh := AdjoinRoot.mk_eq_mk.mpr hv
      have hh' := AdjoinRoot.mk_eq_mk.mpr hp
      simp only [map_sub, map_pow, hh, map_mul, AdjoinRoot.mk_eq_zero.mpr hw, hh']
      ring
  have hn : r^2 - w*q^2 = f*m^2 := by
    by_contra hz'
    have hbig := natDegree_le_of_dvd hdv (sub_ne_zero.mpr hz')
    rw [natDegree_mul hf.ne_zero hu.ne_zero, hd] at hbig
    have hh1 := natDegree_sub_le (r^2 - w*q^2) (f*m^2)
    have hh2 := natDegree_sub_le (r^2) (w*q^2)
    have hh3 := natDegree_mul_le (p := w) (q := q^2)
    have hh4 := natDegree_mul_le (p := f) (q := m^2)
    rw [natDegree_pow] at hh2
    rw [natDegree_pow, hwdeg] at hh3
    rw [natDegree_pow, hd] at hh4
    omega
  have hq0 : q ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hn
    by_cases hm0 : m = 0
    · rw [hm0, zero_pow (by decide : 2 ≠ 0), mul_zero] at hn
      exact hne ⟨by by_contra hh; exact pow_ne_zero 2 hh hn, he, hm0⟩
    have ht := congrArg natDegree hn
    rw [natDegree_pow, natDegree_mul hf.ne_zero (pow_ne_zero _ hm0), hd, natDegree_pow] at ht
    omega
  exact ⟨⟨r,q,m,hq0,hr,hq,hm,hv,hn⟩⟩

theorem halveSmall {f u v : ℚ[X]} (hf : f.Monic) (hd : f.natDegree = 59)
    (hsep : IsCoprime f (derivative f)) (hu : u.Monic)
    (lo : 1 ≤ u.natDegree)
    (hcop : IsCoprime f u) (hp : u ∣ f-v^2)
    (hsq : IsSquare (AdjoinRoot.mk f ((-1)^u.natDegree*u))) :
    ∃ (J : Ideal (Curve f)) (s : Curve f), s ≠ 0 ∧ pairIdeal f u v * J^2 = Ideal.span {s} := by
  rcases Nat.even_or_odd u.natDegree with he|ho
  · rw [he.neg_one_pow,one_mul] at hsq
    obtain ⟨D⟩ := halfFromSquare hf hd hu lo (dvd_refl u) rfl hcop hp hsq
    obtain ⟨g,m,w,q,hform,hq,hprim,hn⟩ := primitiveForm hu.ne_zero hp D.hq D.hpoint D.hnorm
    exact halvePrimitive hu.ne_zero hcop hsep hform hq hprim hn
  · rw [ho.neg_one_pow,neg_one_mul] at hsq
    obtain ⟨D⟩ := halfFromSquare hf hd hu lo (dvd_neg.mpr (dvd_refl u))
      (natDegree_neg _) hcop hp hsq
    have hu' := neg_ne_zero.mpr hu.ne_zero
    obtain ⟨g,m,w,q,hform,hq,hprim,hn⟩ := primitiveForm hu' (neg_dvd.mpr hp)
      D.hq (neg_dvd.mpr D.hpoint) D.hnorm
    have hc : IsCoprime f (-u) := by
      obtain ⟨a,b,h⟩ := hcop
      exact ⟨a,-b, by rw [neg_mul_neg,h]⟩
    have hh := halvePrimitive hu' hc hsep hform hq hprim hn
    unfold pairIdeal at hh ⊢
    rw [map_neg,Ideal.span_insert_neg] at hh
    exact hh


theorem Pair.half (P : Pair) (h : IsSquare P.value) : HasHalf P.ideal := by
  by_cases hd : P.u.natDegree = 0
  · have he : P.ideal = ⊤ := by
      rw [Pair.ideal,eq_one_of_monic_natDegree_zero P.mu hd,pairIdeal,map_one,Ideal.span_insert,
          Ideal.span_singleton_one,top_sup_eq]
    exact ⟨1,1,one_ne_zero,by rw [he,one_pow,mul_one,Ideal.span_singleton_one]⟩
  exact halveSmall monic degree irr.separable P.mu (by omega) P.cop P.div h

end F559Curve

end

/- The resultant construction is adapted from kkkkkkyle's Anon16Fermat5p13
A009, A029, A063, A071 (01d27d29b) and bangbangcow's exponent 11 proof.
The pole order of the correcting rational function changes to 29. -/
namespace F559Support
open F513Good (slope signed_prod resultant_prod product_parity extend_unit common_exponent restrict_eq)

open Finset

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation E Γ) {x t y c q : E}

def pick (x y q : E) : E := (y*(1-q)^2+q^2)/(1+q*(q-1)*x^29)

theorem near_case (hx : v x ≤ 1) (hy : v y < 1) (hq : v q ≤ v y ^ 2) :
    v (pick x y q) = v y := by
  have hq1 : v q ≤ v y := hq.trans (by rw [pow_two];exact mul_le_of_le_one_right zero_le hy.le)
  have hq2 := hq1.trans_lt hy
  have he : v (q-1) = 1 := by rw [v.map_sub_eq_of_lt_right (by rwa [v.map_one]),v.map_one]
  have hden : v (1+q*(q-1)*x^29) = 1 := by
    rw [v.map_add_eq_of_lt_left,v.map_one]
    rw [v.map_mul,v.map_mul,he,mul_one,v.map_pow,v.map_one]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans_lt hq2
  have hn : v (y*(1-q)^2)=v y := by
    rw [v.map_mul,v.map_pow,v.map_sub_swap,he,one_pow,mul_one]
  rw [pick,v.map_div,hden,div_one]
  by_cases h0 : v y = 0
  · have hh := le_antisymm (hq1.trans_eq h0) zero_le
    have hz : q = 0 := v.zero_iff.mp hh
    rw [hz,zero_pow (by decide : 2 ≠ 0),add_zero]
    simp
  · rw [v.map_add_eq_of_lt_left,hn]
    rw [hn,v.map_pow,pow_two]
    exact (mul_le_of_le_one_right zero_le hq2.le).trans_lt
      (hq.trans_lt (by rw [pow_two];exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr h0) hy))

theorem unit_case (hx : v x ≤ 1) (hy : v y ≤ 1) (hq : v q = 1) (hu : v (q-1) < 1) :
    v (pick x y q) = 1 := by
  have hden : v (1+q*(q-1)*x^29)=1 := by
    rw [v.map_add_eq_of_lt_left,v.map_one]
    rw [v.map_mul,v.map_mul,hq,one_mul,v.map_pow,v.map_one]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans_lt hu
  rw [pick,v.map_div,hden,div_one,v.map_add_eq_of_lt_right,v.map_pow,hq,one_pow]
  rw [v.map_mul,v.map_pow,v.map_pow,hq,one_pow,v.map_sub_swap]
  exact (mul_le_of_le_one_left zero_le hy).trans_lt (pow_lt_one₀ zero_le hu (by decide))

theorem far_case (hx : 1 < v x) (hy : 1 < v y) (hq : 1 < v q) :
    v (pick x y q) = v y / v x^29 := by
  have he : v (q-1) = v q := by rw [v.map_sub_eq_of_lt_left (by rwa [v.map_one])]
  have hden : v (1+q*(q-1)*x^29) = v q ^ 2 * v x ^ 29 := by
    rw [v.map_add_eq_of_lt_right,v.map_mul,v.map_mul,he,pow_two,v.map_pow]
    rw [v.map_one,v.map_mul,v.map_mul,he,v.map_pow]
    exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hq hq.le)
      (one_le_pow₀ hx.le)
  have hn : v (y*(1-q)^2)=v y * v q ^ 2 := by rw [v.map_mul,v.map_pow,v.map_sub_swap,he]
  rw [pick,v.map_div,hden,v.map_add_eq_of_lt_left,hn,mul_comm (v q^2),mul_div_mul_right]
  · exact (pow_pos (zero_lt_one.trans hq) _).ne'
  · rw [hn,v.map_pow]
    exact lt_mul_of_one_lt_left (pow_pos (zero_lt_one.trans hq) _) hy

theorem pick_parity (h11 : v (59:E) = 1) (ht : v t = 1) (hc : v c = 1)
    (he : y ^ 2 = c * (x^59 - t^59)) {n : ℕ} (hn : 0 < n)
    (hunit : v (x-t) = 1 → v ((x-t)^n-1) < 1) :
    v (x-t) = v (pick x y ((x-t)^n)) ^ 2 := by
  have hv := congrArg v he
  rw [v.map_pow,v.map_mul,hc,one_mul] at hv
  rcases lt_trichotomy (v (x-t)) 1 with h|h|h
  · have hx : v x = 1 := (v.map_eq_of_sub_lt (ht ▸ h : v (x-t) < v t)).trans ht
    rw [← geom_sum₂_mul,v.map_mul,slope v (n:=59) (by simpa using h11) ht h,one_mul] at hv
    have hy : v y < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [hv,one_pow];exact h)
    rw [near_case v hx.le hy,hv]
    rw [v.map_pow,hv]
    exact (pow_le_pow_of_le_one zero_le h.le hn).trans_eq (pow_one _)
  · have hx : v x ≤ 1 := by
      simpa only [sub_add_cancel] using v.map_add_le h.le ht.le
    have hy : v y ≤ 1 := by
      by_contra! hg
      have h1 : v (x^59-t^59) ≤ 1 := v.map_sub_le (by rw [v.map_pow];exact pow_le_one₀ zero_le hx)
        (by rw [v.map_pow,ht,one_pow])
      exact (one_lt_pow₀ hg (by decide : 2 ≠ 0)).not_ge (hv.trans_le h1)
    rw [unit_case v hx hy (by rw [v.map_pow,h,one_pow]) (hunit h),h,one_pow]
  · have hx : 1 < v x := by
      by_contra! hw
      exact h.not_ge (v.map_sub_le hw ht.le)
    have hgt : v (t^59) < v (x^59) := by
      rw [v.map_pow,v.map_pow,ht,one_pow]
      exact one_lt_pow₀ hx (by decide)
    rw [v.map_sub_eq_of_lt_left hgt,v.map_pow] at hv
    have hy : 1 < v y := lt_of_pow_lt_pow_left₀ 2 zero_le
      (by rw [hv,one_pow]; exact one_lt_pow₀ hx (by decide))
    rw [far_case v hx hy (by rw [v.map_pow];exact one_lt_pow₀ h hn.ne'),
      v.map_sub_eq_of_lt_left (ht.trans_lt hx),div_pow,hv,← pow_mul]
    rw [show v x ^ 59 = v x * v x ^ (29*2) by rw [mul_comm,←pow_succ],
      mul_div_cancel_right₀ _ (pow_pos (zero_lt_one.trans hx) _).ne']

end F559Support
section
/- Reworked from the verified (5,5,7) Part053. -/
noncomputable section
namespace F559Support
open F513Good (slope signed_prod resultant_prod product_parity extend_unit common_exponent restrict_eq)
open NumberField IsDedekindDomain Polynomial
open scoped NumberField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {A B : K[X]}

def top (B : K[X]) (t : K) (n : ℕ) :=
  B * (1 - (X-C t)^n)^2 + ((X-C t)^n)^2

def bot (t : K) (n : ℕ) :=
  1 + (X-C t)^n * ((X-C t)^n - 1) * X^29

theorem pick_prod (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (t : K) (B : K[X]) (n : ℕ) :
    algebraMap K L (A.resultant (top B t n) / A.resultant (bot t n)) =
      ((A.map (algebraMap K L)).roots.map (fun x =>
        pick x (aeval x B) ((x-algebraMap K L t)^n))).prod := by
  rw [map_div₀,resultant_prod hm hs,resultant_prod hm hs,← Multiset.prod_map_div]
  simp only [pick,top,bot,map_add,map_one,map_mul,map_pow,map_sub,aeval_X,aeval_C]

theorem root_eq {x : L} {t c : K}
    (hdiv : A ∣ C c * (X^59-C (t^59)) - B^2)
    (hx : x ∈ (A.map (algebraMap K L)).roots) :
    aeval x B ^ 2 = algebraMap K L c * (x^59-(algebraMap K L t)^59) := by
  have ha : aeval x A = 0 := by rw [←eval_map_algebraMap]; exact isRoot_of_mem_roots hx
  obtain ⟨g,hg⟩ := hdiv
  have h := congrArg (aeval x) hg
  rw [map_sub,map_mul,aeval_C,map_sub,map_pow,aeval_X,aeval_C,map_pow,map_pow,map_mul,
    ha,zero_mul] at h
  exact (sub_eq_zero.mp h).symm

variable [NumberField K] [NumberField L] (v : HeightOneSpectrum (𝓞 K))
  (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

include w in
theorem parity_splits {t c : K} (h11 : v.valuation K (59:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (hdiv : A ∣ C c * (X^59-C (t^59)) - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  obtain ⟨n,hn,hpow⟩ := common_exponent w
  refine ⟨A.resultant (top B t n) / A.resultant (bot t n), ?_⟩
  rw [←map_pow]
  apply restrict_eq v w
  rw [signed_prod hm hs,map_pow,pick_prod hm hs,map_pow]
  apply product_parity
  intro x hx
  exact pick_parity (w.valuation L) (by simpa only [map_ofNat] using extend_unit v w h11)
    (extend_unit v w ht) (extend_unit v w hc) (root_eq hdiv hx) hn (hpow _)

theorem parity {t c : K} (h11 : v.valuation K (59:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hdiv : A ∣ C c * (X^59-C (t^59)) - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  let M := A.SplittingField
  let _ : NumberField M := NumberField.of_module_finite K M
  obtain ⟨P,hP,hL⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral v.asIdeal (S:=𝓞 M)
  let u : HeightOneSpectrum (𝓞 M) := ⟨P,hP.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  let _ : u.asIdeal.LiesOver v.asIdeal := hL
  exact parity_splits v u h11 ht hc hm (SplittingField.splits A) hdiv

end F559Support

end
end

section
/- Adapted from the verified (5,5,7) Part101 to the monic twisted degree thirty-seven model. -/
namespace F559Support
open F513Good (slope signed_prod resultant_prod product_parity extend_unit common_exponent restrict_eq)
open NumberField Polynomial IsDedekindDomain
open scoped NumberField
noncomputable section

variable {F : ℚ[X]} [Fact (Irreducible F)]

theorem twist_equality (hf : F = X^59-C (-(5^59/4))) :
    (AdjoinRoot.root F)^59 = -(5^59/4) := by
  have h := (congrArg (AdjoinRoot.mk F) hf.symm).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

theorem c59_good (hf : F = X^59-C (-(5^59/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (590:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  let t : K := AdjoinRoot.root F
  have hu (a : 𝓞 K) (h : a ∣ 590) :
      v.valuation K (algebraMap (𝓞 K) K a) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr (fun h' => hv (v.asIdeal.mem_of_dvd h h'))
  have h2 : v.valuation K 2 = 1 := by simpa only [map_ofNat] using hu 2 ⟨295,by ring⟩
  have h5 : v.valuation K 5 = 1 := by simpa only [map_ofNat] using hu 5 ⟨118,by ring⟩
  have h11 : v.valuation K 59 = 1 := by simpa only [map_ofNat] using hu 59 ⟨10,by ring⟩
  have heq : t^59 = -(5^59/4:K) := twist_equality hf
  have ht : v.valuation K t = 1 := by
    have he : (v.valuation K t)^59 = 1 := by
      rw [←map_pow,heq,(v.valuation K).map_neg,(v.valuation K).map_div,
        show (4:K) = 2^2 by ring,map_pow,map_pow,h5,h2,one_pow,one_pow,div_one]
    rcases lt_trichotomy (v.valuation K t) 1 with h|h|h
    · exact False.elim ((pow_lt_one₀ zero_le h (by decide : 59 ≠ 0)).ne he)
    · exact h
    · exact False.elim ((one_lt_pow₀ h (by decide : 59 ≠ 0)).ne he.symm)
  let ι := algebraMap ℚ K
  have h : A.map ι ∣ C (1:K) * (X^59-C (t^59)) - (V.map ι)^2 := by
    rw [hf] at hp
    have h' := Polynomial.map_dvd ι hp
    rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_pow,map_X,map_C,map_neg,map_div₀,map_pow,map_ofNat,map_ofNat] at h'
    rw [heq,C_1,one_mul]
    exact h'
  obtain ⟨z,hz⟩ := parity v h11 ht (map_one _) (ha.map ι) h
  rw [natDegree_map_eq_of_injective ι.injective,eval_map_algebraMap] at hz
  refine ⟨z,?_⟩
  rw [map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  exact hz
end
end F559Support

end

namespace F559Curve
open Polynomial IsDedekindDomain NumberField F513SinglePrime
open scoped NumberField
noncomputable section
local instance : Fact (Irreducible f) := ⟨irr⟩

/- The two field-independent statements from QClass, same attribution as above. -/
section
variable {K : Type*} [Field K] [NumberField K]
def EvenOutside (z : K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ v.asIdeal → IsSquare (v.valuation K z)

theorem integral_norm_square (t : 𝓞 K) (x : K) (hx : x ≠ 0)
    (hn : IsSquare (Algebra.norm ℚ ((t:K)*x^2))) :
    IsSquare (Algebra.norm ℤ t) := by
  rw [map_mul,map_pow] at hn
  apply Rat.isSquare_intCast_iff.mp
  rw [Algebra.coe_norm_int]
  have hh := hn.div (IsSquare.sq (Algebra.norm ℚ x))
  rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ (Algebra.norm_ne_zero_iff.mpr hx))] at hh

end

def betaInt : 𝓞 T := ⟨β, IsIntegral.of_pow (n:=59) (by decide)
  (by rw [beta_pow]; exact isIntegral_natCast 2)⟩

theorem betaInt_pow : betaInt^59 = 2 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
  exact beta_pow

def twoWitness : Witness T 2 where
  prime := by decide
  t := betaInt
  norm := by
    apply Nat.pow_left_injective (by decide : 59 ≠ 0)
    dsimp only
    rw [← Int.natAbs_pow,←map_pow,betaInt_pow]
    simpa only [Nat.cast_ofNat,Int.natAbs_pow,Int.natAbs_natCast,show (2:ℤ).natAbs = 2 by decide,RingOfIntegers.rank,dim]
      using congrArg Int.natAbs (Algebra.norm_natCast (R:=ℤ) (S:=𝓞 T) 2)
  support := by
    intro P hm hP
    apply hm.isPrime.mem_of_pow_mem 59
    simpa only [betaInt_pow,Nat.cast_ofNat] using hP

/- At 59 use the Eisenstein translate (X+2)^59 - 2.
The sole prime has odd residue degree, so norm parity suffices.
No principality assumption on this prime is needed. -/
open WithZero

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem translate59 {R : Type*} [CommRing R] (d : R) (h : (d+2)^59 = 2) :
    ∃ a : R, d^59 = 59*(-9770521225481754-d*a) := by
  refine ⟨288230376151711744*d^0 + 4179340454199820288*d^1 + 39703734314898292736*d^2 + 277926140204288049152*d^3 + 1528593771123584270336*d^4 + 6878671970056129216512*d^5 + 26040686743783917748224*d^6 + 84632231917297732681728*d^7 + 239791323765676909264896*d^8 + 599478309414192273162240*d^9 + 1335201689149791881134080*d^10 + 2670403378299583762268160*d^11 + 4827267645387709108715520*d^12 + 7930511131708379250032640*d^13 + 11895766697562568875048960*d^14 + 16356679209148532203192320*d^15 + 20686388411570202492272640*d^16 + 24134119813498569574318080*d^17 + 26039445061932667172290560*d^18 + 26039445061932667172290560*d^19 + 24179484700366048088555520*d^20 + 20882282241225223349207040*d^21 + 16796618324463766606970880*d^22 + 12597463743347824955228160*d^23 + 8818224620343477468659712*d^24 + 5765762251763042960277504*d^25 + 3523521376077415142391808*d^26 + 2013440786329951509938176*d^27 + 1076149385797043048415232*d^28 + 538074692898521524207616*d^29 + 251680098291243938742272*d^30 + 110110043002419223199744*d^31 + 45045017591898773127168*d^32 + 17223094961608354430976*d^33 + 6151105343431555153920*d^34 + 2050368447810518384640*d^35 + 637276679724890849280*d^36 + 184474828341415772160*d^37 + 49666299938073477120*d^38 + 12416574984518369280*d^39 + 2877011276900597760*d^40 + 616502416478699520*d^41 + 121866756745789440*d^42 + 22157592135598080*d^43 + 3692932022599680*d^44 + 561967916482560*d^45 + 77718967173120*d^46 + 9714870896640*d^47 + 1090444692480*d^48 + 109044469248*d^49 + 9621570816*d^50 + 740120832*d^51 + 48875904*d^52 + 2715328*d^53 + 123424*d^54 + 4408*d^55 + 116*d^56 + 2*d^57,?_⟩
  linear_combination h

set_option maxRecDepth 3000 in
theorem ram59 (w : HeightOneSpectrum (𝓞 T)) (hw : (59:𝓞 T) ∈ w.asIdeal) :
    w.asIdeal.absNorm = 59 ∧ Ideal.span {(59:𝓞 T)} = w.asIdeal^59 := by
  let d := betaInt-2
  obtain ⟨a,ha⟩ := translate59 d (by rw [show d+2 = betaInt by unfold d;ring,betaInt_pow])
  have hd : d ∈ w.asIdeal := w.isPrime.mem_of_pow_mem 59
    (by rw [ha];exact Ideal.mul_mem_right _ _ hw)
  have hu : -9770521225481754-d*a ∉ w.asIdeal := by
    intro he
    have hm := w.asIdeal.add_mem he (Ideal.mul_mem_right a _ hd)
    rw [sub_add_cancel] at hm
    have h1 := w.asIdeal.add_mem (Ideal.mul_mem_left _ (-48) hm)
      (Ideal.mul_mem_left _ (-7948898624120749) hw)
    norm_num at h1
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hdv : w.asIdeal ^ 59 ∣ Ideal.span {(59:𝓞 T)} := by
    apply (w.intValuation_le_pow_iff_dvd _ _).mp
    have hc := (w.intValuation_le_pow_iff_mem (d^59) 59).mpr (Ideal.pow_mem_pow hd 59)
    rw [ha,map_mul,HeightOneSpectrum.intValuation_eq_one_iff.mpr hu,mul_one] at hc
    exact hc
  have hn : Ideal.absNorm (Ideal.span {(59:𝓞 T)}) = 59^59 := by
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,dim] using Ideal.absNorm_span_natCast (S:=𝓞 T) 59
  have hnd := map_dvd Ideal.absNorm hdv
  rw [map_pow,hn] at hnd
  have hle := (Nat.pow_le_pow_iff_left (by decide : 59 ≠ 0)).mp (Nat.le_of_dvd (by decide) hnd)
  have hd1 := map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hw)
  rw [hn] at hd1
  obtain ⟨k,hk,heq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 59)).mp hd1
  have hk0 : k ≠ 0 := by
    intro he
    rw [he,pow_zero] at heq
    exact w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp heq)
  have hwN := le_antisymm hle (Nat.le_of_dvd (by rw [heq];positivity)
    (heq.symm ▸ dvd_pow_self 59 hk0))
  refine ⟨hwN,?_⟩
  obtain ⟨J,hJ⟩ := hdv
  rw [hJ,map_mul,map_pow,hwN] at hn
  have he : Ideal.absNorm J = 1 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 59^59)
    (by rw [hn,mul_one])
  rw [hJ,Ideal.absNorm_eq_one_iff.mp he,Ideal.mul_top]

theorem parity59int (w : HeightOneSpectrum (𝓞 T)) (hw : (59:𝓞 T) ∈ w.asIdeal)
    (t : 𝓞 T) (ht : t ≠ 0) (hn : IsSquare (Algebra.norm ℤ t)) :
    IsSquare (w.valuation T (t:T)) := by
  let _ : Fact (Nat.Prime 59) := ⟨by decide⟩
  obtain ⟨hnw,hspan⟩ := ram59 w hw
  have hs : Ideal.span {t} ≠ 0 := Submodule.span_singleton_eq_bot.mp.mt ht
  obtain ⟨J,hJ,hnd⟩ := (FiniteMultiplicity.of_prime_left w.prime hs).exists_eq_pow_mul_and_not_dvd
  have hnot : ¬ 59 ∣ Ideal.absNorm J := by
    intro hd
    obtain ⟨P,hm,he,hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' (by decide : Nat.Prime 59) _ hd
    have hmem : (59 : 𝓞 T) ∈ P := by
      have hi : ((59:ℕ) : ℤ) ∈ P.under ℤ := he ▸ Ideal.subset_span (Set.mem_singleton _)
      simpa using (Ideal.mem_under ℤ P).mp hi
    have hp : Prime P := (show HeightOneSpectrum (𝓞 T) from
      ⟨P,hm.isPrime,Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩).prime
    have hwp : P ∣ w.asIdeal := hp.dvd_of_dvd_pow (n:=59) (by
      rw [←hspan];exact Ideal.dvd_span_singleton.mpr hmem)
    have heq := (w.isPrime.isMaximal w.ne_bot).eq_of_le hm.ne_top (Ideal.le_of_dvd hwp)
    exact hnd (by rw [heq];exact hdiv)
  have hsq : IsSquare (Ideal.absNorm (Ideal.span {t})) := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨x.natAbs,by rw [Ideal.absNorm_span_singleton,hx,Int.natAbs_mul]⟩
  obtain ⟨u,hu⟩ := hsq
  have hu0 : u ≠ 0 := by
    intro hh
    rw [hh,zero_mul] at hu
    exact hs (Ideal.absNorm_eq_zero_iff.mp hu)
  have hj0 : Ideal.absNorm J ≠ 0 := by
    intro h
    exact hnot (h ▸ dvd_zero _)
  rw [hJ,map_mul,map_pow,hnw] at hu
  have h := congrArg (multiplicity (59:ℕ)) hu
  rw [Nat.multiplicity_mul (by positivity) hj0,Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd hnot,add_zero,Nat.multiplicity_mul hu0 hu0] at h
  rw [RingOfIntegers.coe_eq_algebraMap,w.valuation_of_algebraMap,
    w.intValuation_eq_exp_neg_multiplicity ht,h,Nat.cast_add,neg_add,exp_add]
  exact ⟨_,rfl⟩

theorem parity59 (w : HeightOneSpectrum (𝓞 T)) (hw : (59:𝓞 T) ∈ w.asIdeal)
    (x : T) (hn : IsSquare (Algebra.norm ℚ x)) : IsSquare (w.valuation T x) := by
  by_cases hx : x = 0
  · rw [hx,map_zero]
    exact ⟨0,by simp⟩
  obtain ⟨a,d,hd,h⟩ := IsFractionRing.div_surjective (𝓞 T) x
  have hd0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hd' : (d:T) ≠ 0 := int_ne hd0
  change (a:T)/(d:T) = x at h
  have he : x = ((a*d:𝓞 T):T)*((d:T)⁻¹)^2 := by
    rw [←h,RingOfIntegers.coe_eq_algebraMap (x := a*d),map_mul]
    change (a:T)/(d:T)=(a:T)*(d:T)*((d:T)⁻¹)^2
    field_simp
  rw [he] at hn ⊢
  have ht : a*d ≠ 0 := by intro hz;rw [hz] at he; simp [he] at hx
  rw [map_mul,map_pow]
  exact (parity59int w hw _ ht (integral_norm_square _ _ (inv_ne_zero hd') hn)).mul (IsSquare.sq _)
theorem Pair.support (P : Pair) : EvenOutside P.value := by
  intro w hw
  by_cases h : (590:𝓞 T) ∈ w.asIdeal
  · rw [show (590:𝓞 T) = 2*(5*59) by ring] at h
    rcases w.isPrime.mem_or_mem h with h2|hrest
    · obtain ⟨z,hz⟩ := twoWitness.parity w h2 P.value P.norm
      rw [hz]
      exact IsSquare.sq _
    rcases w.isPrime.mem_or_mem hrest with h5|h59
    · exact (hw h5).elim
    exact parity59 w h59 P.value P.norm
  obtain ⟨z,hz⟩ := F559Support.c59_good (F:=f) rfl P.mu P.div w h
  rw [Pair.value,hz]
  exact IsSquare.sq _

def dyadic : HeightOneSpectrum (𝓞 T) :=
  ⟨Ideal.span {twoWitness.t},
    (Ideal.span_singleton_prime twoWitness.isPrime.ne_zero).mpr twoWitness.isPrime,
    by simpa using twoWitness.isPrime.ne_zero⟩

abbrev D := dyadic.adicCompletion T
abbrev loc : T →+* D := algebraMap T D

def zInf : T := 1 + β^117
def zOne : T := 1 + 2 * ∑ j ∈ Finset.range 29, β^(2*(j+1))
def zTwo : T := 1 + 2 * ∑ j ∈ Finset.range 29,
  if Even (padicValNat 2 (j+1)) then β^(2*(j+1)) else 0

/-- The projective point at infinity and the two finite points
give three centers for the reduction disks. -/
inductive Disk where
  | pole
  | pos
  | neg

def lastClass (k : ℕ) : Disk → T
  | .pole => zInf
  | _ => if k = 1 then zOne else zTwo

end
end F559Curve
