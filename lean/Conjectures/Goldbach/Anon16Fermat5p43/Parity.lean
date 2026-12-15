import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p11.Part029
import Conjectures.Goldbach.Anon16Fermat5p11.Part028
import Conjectures.Goldbach.Anon16Fermat5p11.Part010

import Conjectures.Goldbach.Anon16Fermat5p43.Fields

/- Adapted from Anon16Fermat5p29 Part1Parity. -/
/- The valuation selector and resultant argument adapt Anon16Fermat5p11 Parts 009, 029.
   At the exponent prime we use total ramification of ideals. -/
namespace F543Good
open F511Good

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation E Γ) {x t y c q : E}

def pick (x y q : E) : E := (y*(1-q)^2+q^2)/(1+q*(q-1)*x^21)

theorem near_case (hx : v x ≤ 1) (hy : v y < 1) (hq : v q ≤ v y ^ 2) :
    v (pick x y q) = v y := by
  have hq1 : v q ≤ v y := hq.trans (by rw [pow_two];exact mul_le_of_le_one_right zero_le hy.le)
  have hq2 := hq1.trans_lt hy
  have he : v (q-1) = 1 := by rw [v.map_sub_eq_of_lt_right (by rwa [v.map_one]),v.map_one]
  have hden : v (1+q*(q-1)*x^21) = 1 := by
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
  have hden : v (1+q*(q-1)*x^21)=1 := by
    rw [v.map_add_eq_of_lt_left,v.map_one]
    rw [v.map_mul,v.map_mul,hq,one_mul,v.map_pow,v.map_one]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans_lt hu
  rw [pick,v.map_div,hden,div_one,v.map_add_eq_of_lt_right,v.map_pow,hq,one_pow]
  rw [v.map_mul,v.map_pow,v.map_pow,hq,one_pow,v.map_sub_swap]
  exact (mul_le_of_le_one_left zero_le hy).trans_lt (pow_lt_one₀ zero_le hu (by decide))

theorem far_case (hx : 1 < v x) (hy : 1 < v y) (hq : 1 < v q) :
    v (pick x y q) = v y / v x^21 := by
  have he : v (q-1) = v q := by rw [v.map_sub_eq_of_lt_left (by rwa [v.map_one])]
  have hden : v (1+q*(q-1)*x^21) = v q ^ 2 * v x ^ 21 := by
    rw [v.map_add_eq_of_lt_right,v.map_mul,v.map_mul,he,pow_two,v.map_pow]
    rw [v.map_one,v.map_mul,v.map_mul,he,v.map_pow]
    exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hq hq.le)
      (one_le_pow₀ hx.le)
  have hn : v (y*(1-q)^2)=v y * v q ^ 2 := by rw [v.map_mul,v.map_pow,v.map_sub_swap,he]
  rw [pick,v.map_div,hden,v.map_add_eq_of_lt_left,hn,mul_comm (v q^2),mul_div_mul_right]
  · exact (pow_pos (zero_lt_one.trans hq) _).ne'
  · rw [hn,v.map_pow]
    exact lt_mul_of_one_lt_left (pow_pos (zero_lt_one.trans hq) _) hy

theorem pick_parity (h29 : v (43:E) = 1) (ht : v t = 1) (hc : v c = 1)
    (he : y ^ 2 = c * (x^43 - t^43)) {n : ℕ} (hn : 0 < n)
    (hunit : v (x-t) = 1 → v ((x-t)^n-1) < 1) :
    v (x-t) = v (pick x y ((x-t)^n)) ^ 2 := by
  have hv := congrArg v he
  rw [v.map_pow,v.map_mul,hc,one_mul] at hv
  rcases lt_trichotomy (v (x-t)) 1 with h|h|h
  · have hx : v x = 1 := (v.map_eq_of_sub_lt (ht ▸ h : v (x-t) < v t)).trans ht
    rw [← geom_sum₂_mul,v.map_mul,slope v (n:=43) (by simpa using h29) ht h,one_mul] at hv
    have hy : v y < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [hv,one_pow];exact h)
    rw [near_case v hx.le hy,hv]
    rw [v.map_pow,hv]
    exact (pow_le_pow_of_le_one zero_le h.le hn).trans_eq (pow_one _)
  · have hx : v x ≤ 1 := by
      simpa only [sub_add_cancel] using v.map_add_le h.le ht.le
    have hy : v y ≤ 1 := by
      by_contra! hg
      have h1 : v (x^43-t^43) ≤ 1 := v.map_sub_le (by rw [v.map_pow];exact pow_le_one₀ zero_le hx)
        (by rw [v.map_pow,ht,one_pow])
      exact (one_lt_pow₀ hg (by decide : 2 ≠ 0)).not_ge (hv.trans_le h1)
    rw [unit_case v hx hy (by rw [v.map_pow,h,one_pow]) (hunit h),h,one_pow]
  · have hx : 1 < v x := by
      by_contra! hw
      exact h.not_ge (v.map_sub_le hw ht.le)
    have hgt : v (t^43) < v (x^43) := by
      rw [v.map_pow,v.map_pow,ht,one_pow]
      exact one_lt_pow₀ hx (by decide)
    rw [v.map_sub_eq_of_lt_left hgt,v.map_pow] at hv
    have hy : 1 < v y := lt_of_pow_lt_pow_left₀ 2 zero_le
      (by rw [hv,one_pow]; exact one_lt_pow₀ hx (by decide))
    rw [far_case v hx hy (by rw [v.map_pow];exact one_lt_pow₀ h hn.ne'),
      v.map_sub_eq_of_lt_left (ht.trans_lt hx),div_pow,hv,← pow_mul]
    rw [show v x ^ 43 = v x * v x ^ (21*2) by rw [mul_comm,←pow_succ],
      mul_div_cancel_right₀ _ (pow_pos (zero_lt_one.trans hx) _).ne']

noncomputable section
open NumberField IsDedekindDomain Polynomial
open scoped NumberField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {A B : K[X]}

def top (B : K[X]) (t : K) (n : ℕ) :=
  B * (1 - (X-C t)^n)^2 + ((X-C t)^n)^2

def bot (t : K) (n : ℕ) :=
  1 + (X-C t)^n * ((X-C t)^n - 1) * X^21

theorem pick_prod (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (t : K) (B : K[X]) (n : ℕ) :
    algebraMap K L (A.resultant (top B t n) / A.resultant (bot t n)) =
      ((A.map (algebraMap K L)).roots.map (fun x =>
        pick x (aeval x B) ((x-algebraMap K L t)^n))).prod := by
  rw [map_div₀,resultant_prod hm hs,resultant_prod hm hs,← Multiset.prod_map_div]
  simp only [pick,top,bot,map_add,map_one,map_mul,map_pow,map_sub,aeval_X,aeval_C]

theorem root_eq {x : L} {t c : K}
    (hdiv : A ∣ C c * (X^43-C (t^43)) - B^2)
    (hx : x ∈ (A.map (algebraMap K L)).roots) :
    aeval x B ^ 2 = algebraMap K L c * (x^43-(algebraMap K L t)^43) := by
  have ha : aeval x A = 0 := by rw [←eval_map_algebraMap]; exact isRoot_of_mem_roots hx
  obtain ⟨g,hg⟩ := hdiv
  have h := congrArg (aeval x) hg
  rw [map_sub,map_mul,aeval_C,map_sub,map_pow,aeval_X,aeval_C,map_pow,map_pow,map_mul,
    ha,zero_mul] at h
  exact (sub_eq_zero.mp h).symm

variable [NumberField K] [NumberField L] (v : HeightOneSpectrum (𝓞 K))
  (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

include w in
theorem parity_splits {t c : K} (h29 : v.valuation K (43:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (hdiv : A ∣ C c * (X^43-C (t^43)) - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  obtain ⟨n,hn,hpow⟩ := common_exponent w
  refine ⟨A.resultant (top B t n) / A.resultant (bot t n), ?_⟩
  rw [←map_pow]
  apply restrict_eq v w
  rw [signed_prod hm hs,map_pow,pick_prod hm hs,map_pow]
  apply product_parity
  intro x hx
  exact pick_parity (w.valuation L) (by simpa only [map_ofNat] using extend_unit v w h29)
    (extend_unit v w ht) (extend_unit v w hc) (root_eq hdiv hx) hn (hpow _)

theorem parity {t c : K} (h29 : v.valuation K (43:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hdiv : A ∣ C c * (X^43-C (t^43)) - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  let M := A.SplittingField
  let _ : NumberField M := NumberField.of_module_finite K M
  obtain ⟨P,hP,hL⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral v.asIdeal (S:=𝓞 M)
  let u : HeightOneSpectrum (𝓞 M) := ⟨P,hP.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  let _ : u.asIdeal.LiesOver v.asIdeal := hL
  exact parity_splits v u h29 ht hc hm (SplittingField.splits A) hdiv

variable {F : ℚ[X]} [Fact (Irreducible F)]

theorem twist_equality (hf : F = X^43-C (-(5^43/4))) :
    (AdjoinRoot.root F)^43 = -(5^43/4) := by
  have h := (congrArg (AdjoinRoot.mk F) hf.symm).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

theorem c43_good (hf : F = X^43-C (-(5^43/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (430:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  let t : K := AdjoinRoot.root F
  have hu (a : 𝓞 K) (h : a ∣ 430) :
      v.valuation K (algebraMap (𝓞 K) K a) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr (fun h' => hv (v.asIdeal.mem_of_dvd h h'))
  have h2 : v.valuation K 2 = 1 := by simpa only [map_ofNat] using hu 2 ⟨215,by ring⟩
  have h5 : v.valuation K 5 = 1 := by simpa only [map_ofNat] using hu 5 ⟨86,by ring⟩
  have h29 : v.valuation K 43 = 1 := by simpa only [map_ofNat] using hu 43 ⟨10,by ring⟩
  have heq : t^43 = -(5^43/4:K) := twist_equality hf
  have ht : v.valuation K t = 1 := by
    have he : (v.valuation K t)^43 = 1 := by
      rw [←map_pow,heq,(v.valuation K).map_neg,(v.valuation K).map_div,
        show (4:K) = 2^2 by ring,map_pow,map_pow,h5,h2,one_pow,one_pow,div_one]
    rcases lt_trichotomy (v.valuation K t) 1 with h|h|h
    · exact False.elim ((pow_lt_one₀ zero_le h (by decide : 43 ≠ 0)).ne he)
    · exact h
    · exact False.elim ((one_lt_pow₀ h (by decide : 43 ≠ 0)).ne he.symm)
  let ι := algebraMap ℚ K
  have h : A.map ι ∣ C (1:K) * (X^43-C (t^43)) - (V.map ι)^2 := by
    rw [hf] at hp
    have h' := Polynomial.map_dvd ι hp
    rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_pow,map_X,map_C,map_neg,map_div₀,map_pow,map_ofNat,map_ofNat] at h'
    rw [heq,C_1,one_mul]
    exact h'
  obtain ⟨z,hz⟩ := parity v h29 ht (map_one _) (ha.map ι) h
  rw [natDegree_map_eq_of_injective ι.injective,eval_map_algebraMap] at hz
  refine ⟨z,?_⟩
  rw [map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  exact hz
end
end F543Good

noncomputable section
namespace F543Good
open NumberField IsDedekindDomain Polynomial F511SinglePrime
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} (v : HeightOneSpectrum (𝓞 K))

theorem total (hd : Module.finrank ℚ K = 43) (hp : p.Prime)
    (hr : (p : 𝓞 K) ∈ v.asIdeal^43) :
    Ideal.absNorm v.asIdeal = p ∧ Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 43 := by
  have hs : (Ideal.span {(p : 𝓞 K)}).absNorm = p ^ 43 := by
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,hd]
  obtain ⟨J,hJ⟩ := Ideal.dvd_span_singleton.mpr hr
  rw [hJ,map_mul,map_pow] at hs
  have hnp : v.asIdeal.absNorm ∣ p := by
    apply (Nat.pow_dvd_pow_iff (by decide : 43 ≠ 0)).mp
    exact ⟨J.absNorm,hs.symm⟩
  have hv : v.asIdeal.absNorm = p :=
    ((Nat.dvd_prime hp).mp hnp).resolve_left (mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top)
  rw [hv] at hs
  have h1 : J.absNorm = 1 :=
    mul_left_cancel₀ (pow_ne_zero 43 hp.ne_zero) (hs.trans (mul_one _).symm)
  exact ⟨hv,by rw [hJ, Ideal.absNorm_eq_one_iff.mp h1, ← Ideal.one_eq_top, mul_one]⟩

set_option maxRecDepth 4096 in
theorem ideal_norm_value (hp : p.Prime) (hn : v.asIdeal.absNorm = p)
    (ht : Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 43) (a : 𝓞 K) (ha : a ≠ 0) :
    multiplicity p (Algebra.norm ℤ a).natAbs =
      multiplicity v.asIdeal (Ideal.span {a}) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hne : Ideal.span {a} ≠ (0 : Ideal (𝓞 K)) := by simpa using ha
  obtain ⟨J,hJ,hnd⟩ :=
    (FiniteMultiplicity.of_prime_left v.prime hne).exists_eq_pow_mul_and_not_dvd
  have hJ0 : J ≠ ⊥ := by
    intro he
    apply hne
    change J = 0 at he
    rw [hJ, he,mul_zero]
  have hu : ¬ p ∣ J.absNorm := by
    intro hh
    obtain ⟨P,hm,he,hd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp _ hh
    have hmem : (p : 𝓞 K) ∈ P := by
      have hi : (p : ℤ) ∈ P.under ℤ := he ▸ Ideal.subset_span (Set.mem_singleton _)
      simpa using (Ideal.mem_under ℤ P).mp hi
    have hle : v.asIdeal^43 ≤ P :=
      ht ▸ (Ideal.span_singleton_le_iff_mem _).mpr hmem
    have hEq : v.asIdeal = P :=
      v.isMaximal.eq_of_le hm.ne_top (by
        intro x hx
        have hx29 := Ideal.pow_mem_pow (I:=v.asIdeal) (x:=x) hx 43
        exact hm.isPrime.mem_of_pow_mem 43 (hle hx29))
    exact hnd (hEq ▸ hd)
  have hJnorm := congrArg Ideal.absNorm hJ
  rw [Ideal.absNorm_span_singleton, map_mul, map_pow, hn] at hJnorm
  rw [hJnorm,
    Nat.multiplicity_mul (pow_ne_zero _ hp.ne_zero) (mt Ideal.absNorm_eq_zero_iff.mp hJ0),
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hu, add_zero]

theorem total_int_value (hp : p.Prime) (hn : v.asIdeal.absNorm = p)
    (ht : Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 43)
    (a : 𝓞 K) (ha : a ≠ 0) :
    v.valuation K (a:K) =
    WithZero.exp (-1 : ℤ) ^ padicValRat p (Algebra.norm ℚ (a:K)) := by
  rw [← Algebra.coe_norm_int, padicValRat.of_int]
  change v.valuation K (algebraMap (𝓞 K) K a) =
    WithZero.exp (-1 : ℤ) ^ ((multiplicity p (Algebra.norm ℤ a).natAbs : ℕ) : ℤ)
  rw [v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity ha,
    ideal_norm_value v hp hn ht a ha, zpow_natCast, ← WithZero.exp_nsmul]
  simp

theorem total_field_value (hp : p.Prime) (hn : v.asIdeal.absNorm = p)
    (ht : Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 43)
    (x : K) (hx : x ≠ 0) :
    v.valuation K x =
    WithZero.exp (-1 : ℤ) ^ padicValRat p (Algebra.norm ℚ x) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective (𝓞 K) x
  change (a : K) / (b : K) = x at hab
  have hb0 : b ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b,hb⟩
  have ha0 : a ≠ 0 := by
    intro he
    apply hx
    rw [← hab, he]
    simp
  have norm_div : Algebra.norm ℚ ((a:K)/(b:K)) =
      Algebra.norm ℚ (a:K) / Algebra.norm ℚ (b:K) := by
    apply (eq_div_iff (norm_ne hb0)).mpr
    rw [← map_mul, div_mul_cancel₀ _ (int_ne hb0)]
  rw [← hab, Valuation.map_div, total_int_value v hp hn ht a ha0, total_int_value v hp hn ht b hb0,
    norm_div, padicValRat.div (norm_ne ha0) (norm_ne hb0), zpow_sub₀ WithZero.exp_ne_zero]


theorem total_parity (hd : Module.finrank ℚ K = 43) (hp : p.Prime)
    (hr : (p : 𝓞 K) ∈ v.asIdeal^43) (x : K) (h : IsSquare (Algebra.norm ℚ x)) :
    ∃ z : K, v.valuation K x = v.valuation K z ^ 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨hn,ht⟩ := total v hd hp hr
  obtain ⟨π,hπ⟩ := v.valuation_exists_uniformizer K
  obtain ⟨y,he⟩ := h
  refine ⟨π ^ padicValRat p y, ?_⟩
  rw [total_field_value v hp hn ht x hx, he, ← pow_two, padicValRat.pow, mul_comm,
    zpow_mul, zpow_natCast, map_zpow₀, hπ]

set_option maxHeartbeats 3000000 in
theorem shifted_identity {R : Type*} [CommRing R] {t : R} (ht : (t+2)^43 = 2) :
    ∃ g : R, t^43 = -43 * (204560302842 + t*g) := by
  refine ⟨4398046511104*t^0 + 46179488366592*t^1 + 315559837171712*t^2 + 1577799185858560*t^3 + 6153416824848384*t^4 + 19485819945353216*t^5 + 51498238427004928*t^6 + 115871036460761088*t^7 + 225304793118146560*t^8 + 383018148300849152*t^9 + 574527222451273728*t^10 + 766036296601698304*t^11 + 913350969025101824*t^12 + 978590323955466240*t^13 + 945970646490284032*t^14 + 827724315678998528*t^15 + 657310485980381184*t^16 + 474724239874719744*t^17 + 312318578864947200*t^18 + 187391147318968320*t^19 + 102618961627054080*t^20 + 51309480813527040*t^21 + 23423893414871040*t^22 + 9759955589529600*t^23 + 3708783124021248*t^24 + 1283809542930432*t^25 + 404162263515136*t^26 + 115474932432896*t^27 + 29864206663680*t^28 + 6968314888192*t^29 + 1461098283008*t^30 + 273955928064*t^31 + 45659321344*t^32 + 6714606080*t^33 + 863306496*t^34 + 95922944*t^35 + 9073792*t^36 + 716352*t^37 + 45920*t^38 + 2296*t^39 + 84*t^40 + 2*t^41,?_⟩
  linear_combination ht

set_option maxRecDepth 4096 in
theorem prime_mem_power {R : Type*} [CommRing R] {P : Ideal R} (hP : P.IsPrime)
    {b : R} (hb : b^43 = 2) (h29 : (43:R) ∈ P) : (43:R) ∈ P^43 := by
  let t := b-2
  obtain ⟨g,hg⟩ := shifted_identity (t:=t) (by rw [show t+2=b by simp [t],hb])
  have ht : t ∈ P := by
    apply hP.mem_of_pow_mem 43
    rw [hg]
    exact P.mul_mem_right _ (P.neg_mem h29)
  let c := 28543298071*43 + 6*t*g
  have hc : c ∈ P :=
    P.add_mem (P.mul_mem_left _ h29) (P.mul_mem_right _ (P.mul_mem_left _ ht))
  have hr : (43:R) = 43*c + 6*t^43 := by
    unfold c
    rw [hg]
    ring
  have aux (n : ℕ) (hn : n ≤ 43) : (43:R) ∈ P^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hmul : (43:R)*c ∈ P^(n+1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih (by omega)) hc
      have hpow := Ideal.pow_mem_pow (I:=P) ht 43
      rw [hr]
      exact (P^(n+1)).add_mem hmul ((P^(n+1)).mul_mem_left _ (Ideal.pow_le_pow_right hn hpow))
  exact aux 43 le_rfl

theorem twist_to_pure {x : K} (hx : x^43 = -(5^43/4)) :
    (-2 * x^21 / 5^21)^43 = 2 := by
  rw [div_pow,mul_pow,←pow_mul,mul_comm 21 43,pow_mul,hx]
  norm_num

theorem integral_generator {R : Type*} [CommRing R] {x : R} (hx : x^43=2) :
    IsIntegral ℤ x := by
  refine IsIntegral.of_pow (n:=43) (by decide) ?_
  rw [hx]
  exact isIntegral_natCast 2

variable {F : ℚ[X]} [Fact (Irreducible F)]

set_option maxRecDepth 4096 in
theorem c43_parity_except_five (hf : F = X^43-C (-(5^43/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (5:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  by_cases h : (430:𝓞 K) ∈ v.asIdeal
  · have hm : F.Monic := by rw [hf]; monicity!
    have hd : Module.finrank ℚ K = 43 := by
      have hdeg : F.natDegree = 43 := by rw [hf,natDegree_X_pow_sub_C]
      exact (AdjoinRoot.powerBasis hm.ne_zero).finrank.trans
        ((AdjoinRoot.powerBasis_dim hm.ne_zero).trans hdeg)
    have hn := F511Norm.signed_norm_square hm ha hp
    have hβ := twist_to_pure (twist_equality hf)
    let b : 𝓞 K := ⟨_,integral_generator hβ⟩
    have hb : b^43 = 2 := by
      apply RingOfIntegers.ext
      rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
      exact hβ
    rw [show (430:𝓞 K) = 2*(5*43) by ring] at h
    rcases v.isPrime.mem_or_mem h with h2|hrest
    · have hbm := v.isPrime.mem_of_pow_mem 43 (hb.symm ▸ h2 : b^43 ∈ v.asIdeal)
      have hmem : (2:𝓞 K) ∈ v.asIdeal^43 := by
        rw [← hb]
        exact Ideal.pow_mem_pow hbm 43
      exact total_parity v hd (by decide : Nat.Prime 2) hmem _ hn
    rcases v.isPrime.mem_or_mem hrest with h5|h29
    · exact (hv h5).elim
    · exact total_parity v hd (by decide : Nat.Prime 43)
        (prime_mem_power v.isPrime hb h29) _ hn
  · exact c43_good hf ha hp v h

end F543Good
end

/- At 2 use a root of X^43−2*5^24. At 5 and 43 use a root of X^43−2560,
   shifting by twenty-three at 43. Each of these local generators gives total
   ramification, so the signed norm controls parity at the bad primes. -/
noncomputable section
namespace Fermat543.D43
open NumberField IsDedekindDomain Polynomial
open scoped NumberField

section
variable {R : Type*} [CommRing R] {P : Ideal R}

set_option maxRecDepth 4096 in
theorem ramify {p t c k : R} (ht : t ∈ P) (hc : c ∈ P)
    (hr : p = p*c + k*t^43) : p ∈ P^43 := by
  have aux (n : ℕ) (hn : n ≤ 43) : p ∈ P^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hmul : p*c ∈ P^(n+1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih (by omega)) hc
      have hpow := Ideal.pow_mem_pow (I:=P) ht 43
      rw [hr]
      exact (P^(n+1)).add_mem hmul ((P^(n+1)).mul_mem_left _ (Ideal.pow_le_pow_right hn hpow))
  exact aux 43 le_rfl

set_option maxRecDepth 4096 in
theorem ramify_two {b : R} (hb : b^43 = 2*5^24) (hP : P.IsPrime)
    (h : (2:R) ∈ P) : (2:R) ∈ P^43 := by
  have ht : b ∈ P := hP.mem_of_pow_mem 43 (by rw [hb];exact P.mul_mem_right _ h)
  apply ramify (k:=1) ht (P.mul_mem_left (-29802322387695312) h)
  rw [hb]
  ring

set_option maxRecDepth 4096 in
theorem ramify_five {b : R} (hb : b^43 = 2560) (hP : P.IsPrime)
    (h : (5:R) ∈ P) : (5:R) ∈ P^43 := by
  have ht : b ∈ P := hP.mem_of_pow_mem 43 (by
    rw [hb,show (2560:R) = 5*512 by ring];exact P.mul_mem_right _ h)
  apply ramify (k:=3) ht (P.mul_mem_left (-307) h)
  rw [hb]
  ring

set_option maxHeartbeats 3000000 in
theorem shifted_2560 {t : R} (ht : (t+23)^43 = 2560) :
    ∃ g : R, t^43 = 43 * (-833352021370563273896325480866805628265674132841486360149 - t*g) := by
  refine ⟨1558005952997140033806173725098810522409738596181909282129*t^0 + 1422527174475649596083897749003261781330630892166091083683*t^1 + 845269770340603383180287068248314971515302414185648325087*t^2 + 367508595800262340513168290542745639789261919211151445690*t^3 + 124633349880088967652291855053626782189401868254216577234*t^4 + 34319328227850585295558626753897229878241094156958187934*t^5 + 7887050586524668670407883167044705003074040272095981078*t^6 + 1543118593015696044210238010943529239731877444540518037*t^7 + 260913771765938944673228649193350354544037249076899185*t^8 + 38569861913225757038651191619886574149988115080932923*t^9 + 5030851553899011787650155428680857497824536749686903*t^10 + 583287136683943395669583238107925506994149188369496*t^11 + 60474586077599482494170837395804985674978678392824*t^12 + 5634278205987529424922748825696116677793044570760*t^13 + 473605994126487980645680336073006909147821137832*t^14 + 36035238683537128962171329918598351782986390922*t^15 + 2488366865615095861837917922767661120564277634*t^16 + 156274247599015682144410304328403838489544006*t^17 + 8940174347769775866385028851739350028005950*t^18 + 466443879014075262594001505308140001461180*t^19 + 22211613286384536314000071681340000069580*t^20 + 965722316799327665826090073101739133460*t^21 + 38336802746287109607462932958670173540*t^22 + 1389014592256779333603729455024281650*t^23 + 45897873483267491023427581992106698*t^24 + 1381541342305710432143305143575118*t^25 + 37819972333650688158512379131686*t^26 + 939626641829830761702170910104*t^27 + 21131033924209087594501594680*t^28 + 428745615853517719308728008*t^29 + 7817241242771010309976808*t^30 + 127455020262570820271361*t^31 + 1847174206703924931469*t^32 + 23621153538413362295*t^33 + 264087430864248771*t^34 + 2551569380330906*t^35 + 20988232270642*t^36 + 144083974398*t^37 + 803143670*t^38 + 3491929*t^39 + 11109*t^40 + 23*t^41,?_⟩
  linear_combination ht

set_option maxRecDepth 4096 in
theorem ramify_forty_three {b : R} (hb : b^43 = 2560) (hP : P.IsPrime)
    (h : (43:R) ∈ P) : (43:R) ∈ P^43 := by
  let t := b-23
  obtain ⟨g,hg⟩ := shifted_2560 (t:=t) (by rw [show t+23=b by simp [t],hb])
  have ht : t ∈ P := hP.mem_of_pow_mem 43 (by rw [hg];exact P.mul_mem_right _ h)
  have hc : 523267548302446706865134604265203534027283757830700737768*43 + 27*t*g ∈ P :=
    P.add_mem (P.mul_mem_left _ h) (P.mul_mem_right _ (P.mul_mem_left _ ht))
  apply ramify (k:=27) ht hc
  rw [hg]
  ring

end

variable {F : ℚ[X]} [Fact (Irreducible F)]

theorem twist_equality (hf : F = X^43-C (-(5^81/4))) :
    (AdjoinRoot.root F)^43 = -(5^81/4) := by
  have h := (congrArg (AdjoinRoot.mk F) hf.symm).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

theorem d43_good (hf : F = X^43-C (-(5^81/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (430:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  let t : K := AdjoinRoot.root F
  have hu (a : 𝓞 K) (h : a ∣ 430) :
      v.valuation K (algebraMap (𝓞 K) K a) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr (fun h' => hv (v.asIdeal.mem_of_dvd h h'))
  have h2 : v.valuation K 2 = 1 := by simpa only [map_ofNat] using hu 2 ⟨215,by ring⟩
  have h5 : v.valuation K 5 = 1 := by simpa only [map_ofNat] using hu 5 ⟨86,by ring⟩
  have h29 : v.valuation K 43 = 1 := by simpa only [map_ofNat] using hu 43 ⟨10,by ring⟩
  have heq : t^43 = -(5^81/4:K) := twist_equality hf
  have ht : v.valuation K t = 1 := by
    have he : (v.valuation K t)^43 = 1 := by
      rw [←map_pow,heq,(v.valuation K).map_neg,(v.valuation K).map_div,
        show (4:K) = 2^2 by ring,map_pow,map_pow,h5,h2,one_pow,one_pow,div_one]
    rcases lt_trichotomy (v.valuation K t) 1 with h|h|h
    · exact False.elim ((pow_lt_one₀ zero_le h (by decide : 43 ≠ 0)).ne he)
    · exact h
    · exact False.elim ((one_lt_pow₀ h (by decide : 43 ≠ 0)).ne he.symm)
  let ι := algebraMap ℚ K
  have h : A.map ι ∣ C (1:K) * (X^43-C (t^43)) - (V.map ι)^2 := by
    rw [hf] at hp
    have h' := Polynomial.map_dvd ι hp
    rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_pow,map_X,map_C,map_neg,map_div₀,map_pow,map_ofNat,map_ofNat] at h'
    rw [heq,C_1,one_mul]
    exact h'
  obtain ⟨z,hz⟩ := F543Good.parity v h29 ht (map_one _) (ha.map ι) h
  rw [natDegree_map_eq_of_injective ι.injective,eval_map_algebraMap] at hz
  refine ⟨z,?_⟩
  rw [map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  exact hz

theorem norm_square {A V : ℚ[X]} (ha : A.Monic) (hp : A ∣ f-V^2) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.mk f ((-1)^A.natDegree*A))) :=
  F511Norm.signed_norm_square monic_f ha hp

theorem generator_2560 : ∃ b : 𝓞 K, b^43 = 2560 := by
  let x := beta^9 / 5^5
  have hx : x^43 = 2560 := by
    rw [show x=beta^9/5^5 from rfl,div_pow,←pow_mul,mul_comm 9 43,pow_mul,beta_pow]
    norm_num
  have hxint : IsIntegral ℤ x := by
    apply IsIntegral.of_pow (n:=43) (by decide)
    rw [hx]
    exact isIntegral_natCast 2560
  let b : 𝓞 K := ⟨x,hxint⟩
  refine ⟨b,?_⟩
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
  exact hx

set_option maxRecDepth 4096 in
theorem parity {A V : ℚ[X]} (ha : A.Monic) (hp : A ∣ f - V^2)
    (v : HeightOneSpectrum (𝓞 K)) :
    IsSquare (v.valuation K (AdjoinRoot.mk f ((-1)^A.natDegree*A))) := by
  suffices ∃ z : K, v.valuation K (AdjoinRoot.mk f ((-1)^A.natDegree*A)) =
      v.valuation K z ^ 2 by
    obtain ⟨z,hz⟩ := this
    exact ⟨_,hz.trans (sq _)⟩
  by_cases h : (430:𝓞 K) ∈ v.asIdeal
  · have hn := norm_square ha hp
    rw [show (430:𝓞 K) = 2*(5*43) by ring] at h
    rcases v.isPrime.mem_or_mem h with h2|hrest
    · exact F543Good.total_parity v field_degree (by decide : Nat.Prime 2)
        (ramify_two lambda_pow v.isPrime h2) _ hn
    obtain ⟨b,hb⟩ := generator_2560
    rcases v.isPrime.mem_or_mem hrest with h5|h29
    · exact F543Good.total_parity v field_degree (by decide : Nat.Prime 5)
        (ramify_five hb v.isPrime h5) _ hn
    · exact F543Good.total_parity v field_degree (by decide : Nat.Prime 43)
        (ramify_forty_three hb v.isPrime h29) _ hn
  · exact d43_good (F:=f) rfl ha hp v h

end Fermat543.D43
end

noncomputable section
namespace Fermat543.D43
open NumberField IsDedekindDomain
open scoped NumberField

variable (v : HeightOneSpectrum (𝓞 K)) (hv2 : (2 : 𝓞 K) ∈ v.asIdeal)

include hv2 in
theorem five_unit : IsUnit (5 : Localization.AtPrime v.asIdeal) := by
  let D := Localization.AtPrime v.asIdeal
  suffices IsUnit (algebraMap (𝓞 K) D 5) by simpa only [map_ofNat] using this
  apply (IsLocalization.AtPrime.isUnit_to_map_iff D v.asIdeal 5).mpr
  intro h5
  apply v.isPrime.ne_top
  apply (Ideal.eq_top_iff_one _).mpr
  simpa only [show (5:𝓞 K) - 2*2 = 1 by ring] using
    v.asIdeal.sub_mem h5 (v.asIdeal.mul_mem_left 2 hv2)

include hv2 in
set_option maxRecDepth 4096 in
theorem local_span :
    Ideal.span {algebraMap (𝓞 K) (Localization.AtPrime v.asIdeal) lambda} =
    IsLocalRing.maximalIdeal (Localization.AtPrime v.asIdeal) := by
  let D := Localization.AtPrime v.asIdeal
  let φ := algebraMap (𝓞 K) D
  have ht : Ideal.span {(2 : 𝓞 K)} = v.asIdeal^43 :=
    (F543Good.total v field_degree (by decide : Nat.Prime 2)
      (ramify_two lambda_pow v.isPrime hv2)).2
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal D]
  apply le_antisymm
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply Ideal.mem_map_of_mem
    apply v.isPrime.mem_of_pow_mem 43
    rw [lambda_pow]
    exact v.asIdeal.mul_mem_right _ hv2
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change φ x ∈ Ideal.span {φ lambda}
    rw [Ideal.mem_span_singleton]
    have hx29 : x^43 ∈ v.asIdeal^43 := Ideal.pow_mem_pow hx 43
    rw [←ht,Ideal.mem_span_singleton] at hx29
    have h := map_dvd φ hx29
    rw [map_pow,map_ofNat] at h
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 43 ≠ 0)).mp
    rw [←map_pow,lambda_pow,map_mul,map_ofNat,map_pow,map_ofNat]
    simpa only [mul_one] using mul_dvd_mul h (show (5:D)^24 ∣ 1 from ((five_unit v hv2).pow 24).dvd)

include hv2 in
theorem local_prime :
    Prime (algebraMap (𝓞 K) (Localization.AtPrime v.asIdeal) lambda) := by
  have hne : lambda ≠ 0 := by
    intro h
    have he := lambda_pow
    rw [h] at he
    norm_num at he
  have hi := (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime v.asIdeal)
    v.asIdeal.primeCompl_le_nonZeroDivisors)).mpr hne
  rw [←Ideal.span_singleton_prime hi,local_span v hv2]
  infer_instance

end Fermat543.D43
end

