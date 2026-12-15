import Conjectures.Goldbach.Anon16Fermat5p53.CurveField
import Conjectures.Goldbach.Anon16Fermat5p11.Part029
import Conjectures.Goldbach.Anon16Fermat5p11.Part028
import Conjectures.Goldbach.Anon16Fermat5p11.Part010

/- Adapted from quietsmile, Anon16Fermat5p43 (77218fb19). -/
/- Adapted from Anon16Fermat5p29 Part1Parity. -/
/- The valuation selector and resultant argument adapt Anon16Fermat5p11 Parts 009, 029.
   At the exponent prime we use total ramification of ideals. -/
namespace F553Good
open F511Good

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation E Γ) {x t y c q : E}

def pick (x y q : E) : E := (y*(1-q)^2+q^2)/(1+q*(q-1)*x^26)

theorem near_case (hx : v x ≤ 1) (hy : v y < 1) (hq : v q ≤ v y ^ 2) :
    v (pick x y q) = v y := by
  have hq1 : v q ≤ v y := hq.trans (by rw [pow_two];exact mul_le_of_le_one_right zero_le hy.le)
  have hq2 := hq1.trans_lt hy
  have he : v (q-1) = 1 := by rw [v.map_sub_eq_of_lt_right (by rwa [v.map_one]),v.map_one]
  have hden : v (1+q*(q-1)*x^26) = 1 := by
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
  have hden : v (1+q*(q-1)*x^26)=1 := by
    rw [v.map_add_eq_of_lt_left,v.map_one]
    rw [v.map_mul,v.map_mul,hq,one_mul,v.map_pow,v.map_one]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans_lt hu
  rw [pick,v.map_div,hden,div_one,v.map_add_eq_of_lt_right,v.map_pow,hq,one_pow]
  rw [v.map_mul,v.map_pow,v.map_pow,hq,one_pow,v.map_sub_swap]
  exact (mul_le_of_le_one_left zero_le hy).trans_lt (pow_lt_one₀ zero_le hu (by decide))

theorem far_case (hx : 1 < v x) (hy : 1 < v y) (hq : 1 < v q) :
    v (pick x y q) = v y / v x^26 := by
  have he : v (q-1) = v q := by rw [v.map_sub_eq_of_lt_left (by rwa [v.map_one])]
  have hden : v (1+q*(q-1)*x^26) = v q ^ 2 * v x ^ 26 := by
    rw [v.map_add_eq_of_lt_right,v.map_mul,v.map_mul,he,pow_two,v.map_pow]
    rw [v.map_one,v.map_mul,v.map_mul,he,v.map_pow]
    exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hq hq.le)
      (one_le_pow₀ hx.le)
  have hn : v (y*(1-q)^2)=v y * v q ^ 2 := by rw [v.map_mul,v.map_pow,v.map_sub_swap,he]
  rw [pick,v.map_div,hden,v.map_add_eq_of_lt_left,hn,mul_comm (v q^2),mul_div_mul_right]
  · exact (pow_pos (zero_lt_one.trans hq) _).ne'
  · rw [hn,v.map_pow]
    exact lt_mul_of_one_lt_left (pow_pos (zero_lt_one.trans hq) _) hy

theorem pick_parity (h29 : v (53:E) = 1) (ht : v t = 1) (hc : v c = 1)
    (he : y ^ 2 = c * (x^53 - t^53)) {n : ℕ} (hn : 0 < n)
    (hunit : v (x-t) = 1 → v ((x-t)^n-1) < 1) :
    v (x-t) = v (pick x y ((x-t)^n)) ^ 2 := by
  have hv := congrArg v he
  rw [v.map_pow,v.map_mul,hc,one_mul] at hv
  rcases lt_trichotomy (v (x-t)) 1 with h|h|h
  · have hx : v x = 1 := (v.map_eq_of_sub_lt (ht ▸ h : v (x-t) < v t)).trans ht
    rw [← geom_sum₂_mul,v.map_mul,slope v (n:=53) (by simpa using h29) ht h,one_mul] at hv
    have hy : v y < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [hv,one_pow];exact h)
    rw [near_case v hx.le hy,hv]
    rw [v.map_pow,hv]
    exact (pow_le_pow_of_le_one zero_le h.le hn).trans_eq (pow_one _)
  · have hx : v x ≤ 1 := by
      simpa only [sub_add_cancel] using v.map_add_le h.le ht.le
    have hy : v y ≤ 1 := by
      by_contra! hg
      have h1 : v (x^53-t^53) ≤ 1 := v.map_sub_le (by rw [v.map_pow];exact pow_le_one₀ zero_le hx)
        (by rw [v.map_pow,ht,one_pow])
      exact (one_lt_pow₀ hg (by decide : 2 ≠ 0)).not_ge (hv.trans_le h1)
    rw [unit_case v hx hy (by rw [v.map_pow,h,one_pow]) (hunit h),h,one_pow]
  · have hx : 1 < v x := by
      by_contra! hw
      exact h.not_ge (v.map_sub_le hw ht.le)
    have hgt : v (t^53) < v (x^53) := by
      rw [v.map_pow,v.map_pow,ht,one_pow]
      exact one_lt_pow₀ hx (by decide)
    rw [v.map_sub_eq_of_lt_left hgt,v.map_pow] at hv
    have hy : 1 < v y := lt_of_pow_lt_pow_left₀ 2 zero_le
      (by rw [hv,one_pow]; exact one_lt_pow₀ hx (by decide))
    rw [far_case v hx hy (by rw [v.map_pow];exact one_lt_pow₀ h hn.ne'),
      v.map_sub_eq_of_lt_left (ht.trans_lt hx),div_pow,hv,← pow_mul]
    rw [show v x ^ 53 = v x * v x ^ (26*2) by rw [mul_comm,←pow_succ],
      mul_div_cancel_right₀ _ (pow_pos (zero_lt_one.trans hx) _).ne']

noncomputable section
open NumberField IsDedekindDomain Polynomial
open scoped NumberField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {A B : K[X]}

def top (B : K[X]) (t : K) (n : ℕ) :=
  B * (1 - (X-C t)^n)^2 + ((X-C t)^n)^2

def bot (t : K) (n : ℕ) :=
  1 + (X-C t)^n * ((X-C t)^n - 1) * X^26

theorem pick_prod (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (t : K) (B : K[X]) (n : ℕ) :
    algebraMap K L (A.resultant (top B t n) / A.resultant (bot t n)) =
      ((A.map (algebraMap K L)).roots.map (fun x =>
        pick x (aeval x B) ((x-algebraMap K L t)^n))).prod := by
  rw [map_div₀,resultant_prod hm hs,resultant_prod hm hs,← Multiset.prod_map_div]
  simp only [pick,top,bot,map_add,map_one,map_mul,map_pow,map_sub,aeval_X,aeval_C]

theorem root_eq {x : L} {t c : K}
    (hdiv : A ∣ C c * (X^53-C (t^53)) - B^2)
    (hx : x ∈ (A.map (algebraMap K L)).roots) :
    aeval x B ^ 2 = algebraMap K L c * (x^53-(algebraMap K L t)^53) := by
  have ha : aeval x A = 0 := by rw [←eval_map_algebraMap]; exact isRoot_of_mem_roots hx
  obtain ⟨g,hg⟩ := hdiv
  have h := congrArg (aeval x) hg
  rw [map_sub,map_mul,aeval_C,map_sub,map_pow,aeval_X,aeval_C,map_pow,map_pow,map_mul,
    ha,zero_mul] at h
  exact (sub_eq_zero.mp h).symm

variable [NumberField K] [NumberField L] (v : HeightOneSpectrum (𝓞 K))
  (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

include w in
theorem parity_splits {t c : K} (h29 : v.valuation K (53:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (hdiv : A ∣ C c * (X^53-C (t^53)) - B^2) :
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

theorem parity {t c : K} (h29 : v.valuation K (53:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hdiv : A ∣ C c * (X^53-C (t^53)) - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  let M := A.SplittingField
  let _ : NumberField M := NumberField.of_module_finite K M
  obtain ⟨P,hP,hL⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral v.asIdeal (S:=𝓞 M)
  let u : HeightOneSpectrum (𝓞 M) := ⟨P,hP.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  let _ : u.asIdeal.LiesOver v.asIdeal := hL
  exact parity_splits v u h29 ht hc hm (SplittingField.splits A) hdiv

variable {F : ℚ[X]} [Fact (Irreducible F)]

theorem twist_equality (hf : F = X^53-C (-(5^53/4))) :
    (AdjoinRoot.root F)^53 = -(5^53/4) := by
  have h := (congrArg (AdjoinRoot.mk F) hf.symm).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

theorem c53_good (hf : F = X^53-C (-(5^53/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (530:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  let t : K := AdjoinRoot.root F
  have hu (a : 𝓞 K) (h : a ∣ 530) :
      v.valuation K (algebraMap (𝓞 K) K a) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr (fun h' => hv (v.asIdeal.mem_of_dvd h h'))
  have h2 : v.valuation K 2 = 1 := by simpa only [map_ofNat] using hu 2 ⟨265,by ring⟩
  have h5 : v.valuation K 5 = 1 := by simpa only [map_ofNat] using hu 5 ⟨106,by ring⟩
  have h29 : v.valuation K 53 = 1 := by simpa only [map_ofNat] using hu 53 ⟨10,by ring⟩
  have heq : t^53 = -(5^53/4:K) := twist_equality hf
  have ht : v.valuation K t = 1 := by
    have he : (v.valuation K t)^53 = 1 := by
      rw [←map_pow,heq,(v.valuation K).map_neg,(v.valuation K).map_div,
        show (4:K) = 2^2 by ring,map_pow,map_pow,h5,h2,one_pow,one_pow,div_one]
    rcases lt_trichotomy (v.valuation K t) 1 with h|h|h
    · exact False.elim ((pow_lt_one₀ zero_le h (by decide : 53 ≠ 0)).ne he)
    · exact h
    · exact False.elim ((one_lt_pow₀ h (by decide : 53 ≠ 0)).ne he.symm)
  let ι := algebraMap ℚ K
  have h : A.map ι ∣ C (1:K) * (X^53-C (t^53)) - (V.map ι)^2 := by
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
end F553Good

noncomputable section
namespace F553Good
open NumberField IsDedekindDomain Polynomial F511SinglePrime
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} (v : HeightOneSpectrum (𝓞 K))

theorem total (hd : Module.finrank ℚ K = 53) (hp : p.Prime)
    (hr : (p : 𝓞 K) ∈ v.asIdeal^53) :
    Ideal.absNorm v.asIdeal = p ∧ Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 53 := by
  have hs : (Ideal.span {(p : 𝓞 K)}).absNorm = p ^ 53 := by
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,hd]
  obtain ⟨J,hJ⟩ := Ideal.dvd_span_singleton.mpr hr
  rw [hJ,map_mul,map_pow] at hs
  have hnp : v.asIdeal.absNorm ∣ p := by
    apply (Nat.pow_dvd_pow_iff (by decide : 53 ≠ 0)).mp
    exact ⟨J.absNorm,hs.symm⟩
  have hv : v.asIdeal.absNorm = p :=
    ((Nat.dvd_prime hp).mp hnp).resolve_left (mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top)
  rw [hv] at hs
  have h1 : J.absNorm = 1 :=
    mul_left_cancel₀ (pow_ne_zero 53 hp.ne_zero) (hs.trans (mul_one _).symm)
  exact ⟨hv,by rw [hJ, Ideal.absNorm_eq_one_iff.mp h1, ← Ideal.one_eq_top, mul_one]⟩

set_option maxRecDepth 4096 in
theorem ideal_norm_value (hp : p.Prime) (hn : v.asIdeal.absNorm = p)
    (ht : Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 53) (a : 𝓞 K) (ha : a ≠ 0) :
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
    have hle : v.asIdeal^53 ≤ P :=
      ht ▸ (Ideal.span_singleton_le_iff_mem _).mpr hmem
    have hEq : v.asIdeal = P :=
      v.isMaximal.eq_of_le hm.ne_top (by
        intro x hx
        have hx29 := Ideal.pow_mem_pow (I:=v.asIdeal) (x:=x) hx 53
        exact hm.isPrime.mem_of_pow_mem 53 (hle hx29))
    exact hnd (hEq ▸ hd)
  have hJnorm := congrArg Ideal.absNorm hJ
  rw [Ideal.absNorm_span_singleton, map_mul, map_pow, hn] at hJnorm
  rw [hJnorm,
    Nat.multiplicity_mul (pow_ne_zero _ hp.ne_zero) (mt Ideal.absNorm_eq_zero_iff.mp hJ0),
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hu, add_zero]

theorem total_int_value (hp : p.Prime) (hn : v.asIdeal.absNorm = p)
    (ht : Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 53)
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
    (ht : Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 53)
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


theorem total_parity (hd : Module.finrank ℚ K = 53) (hp : p.Prime)
    (hr : (p : 𝓞 K) ∈ v.asIdeal^53) (x : K) (h : IsSquare (Algebra.norm ℚ x)) :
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
theorem shifted_identity {R : Type*} [CommRing R] {t : R} (ht : (t+2)^53 = 2) :
    ∃ g : R, t^53 = -53 * (169947155749830 + t*g) := by
  refine ⟨4503599627370496*t^0 + 58546795155816448*t^1 + 497647758824439808*t^2 + 3110298492652748800*t^3 + 15240462613998469120*t^4 + 60961850455993876480*t^5 + 204657640816550871040*t^6 + 588390717347583754240*t^7 + 1470976793368959385600*t^8 + 3236148945411710648320*t^9 + 6325200211486525358080*t^10 + 11069100370101419376640*t^11 + 17455119814390699786240*t^12 + 24935885449129571123200*t^13 + 32416651083868442460160*t^14 + 38494773162093775421440*t^15 + 41891370794043226193920*t^16 + 41891370794043226193920*t^17 + 38584157310302971494400*t^18 + 32796533713757525770240*t^19 + 25768705060809484533760*t^20 + 18740876407861443297280*t^21 + 12629721057471842222080*t^22 + 7893575660919901388800*t^23 + 4578273883333542805504*t^24 + 2465224398718061510656*t^25 + 1232612199359030755328*t^26 + 572284235416692850688*t^27 + 246674239403746918400*t^28 + 98669695761498767360*t^29 + 36603274234104381440*t^30 + 12582375517973381120*t^31 + 4003483119355166720*t^32 + 1177495035104460800*t^33 + 319605795242639360*t^34 + 79901448810659840*t^35 + 18355738240286720*t^36 + 3864365945323520*t^37 + 743147297177600*t^38 + 130050777006080*t^39 + 20617806110720*t^40 + 2945400872960*t^41 + 376737320960*t^42 + 42811059200*t^43 + 4281105920*t^44 + 372270080*t^45 + 27722240*t^46 + 1732640*t^47 + 88400*t^48 + 3536*t^49 + 104*t^50 + 2*t^51,?_⟩
  linear_combination ht

set_option maxRecDepth 4096 in
theorem prime_mem_power {R : Type*} [CommRing R] {P : Ideal R} (hP : P.IsPrime)
    {b : R} (hb : b^53 = 2) (h29 : (53:R) ∈ P) : (53:R) ∈ P^53 := by
  let t := b-2
  obtain ⟨g,hg⟩ := shifted_identity (t:=t) (by rw [show t+2=b by simp [t],hb])
  have ht : t ∈ P := by
    apply hP.mem_of_pow_mem 53
    rw [hg]
    exact P.mul_mem_right _ (P.neg_mem h29)
  let c := 125055454231007*53 + 39*t*g
  have hc : c ∈ P :=
    P.add_mem (P.mul_mem_left _ h29) (P.mul_mem_right _ (P.mul_mem_left _ ht))
  have hr : (53:R) = 53*c + 39*t^53 := by
    unfold c
    rw [hg]
    ring
  have aux (n : ℕ) (hn : n ≤ 53) : (53:R) ∈ P^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hmul : (53:R)*c ∈ P^(n+1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih (by omega)) hc
      have hpow := Ideal.pow_mem_pow (I:=P) ht 53
      rw [hr]
      exact (P^(n+1)).add_mem hmul ((P^(n+1)).mul_mem_left _ (Ideal.pow_le_pow_right hn hpow))
  exact aux 53 le_rfl

theorem twist_to_pure {x : K} (hx : x^53 = -(5^53/4)) :
    (2 * x^26 / 5^26)^53 = 2 := by
  rw [div_pow,mul_pow,←pow_mul,mul_comm 26 53,pow_mul,hx]
  norm_num

theorem integral_generator {R : Type*} [CommRing R] {x : R} (hx : x^53=2) :
    IsIntegral ℤ x := by
  refine IsIntegral.of_pow (n:=53) (by decide) ?_
  rw [hx]
  exact isIntegral_natCast 2

variable {F : ℚ[X]} [Fact (Irreducible F)]

set_option maxRecDepth 4096 in
theorem c53_parity_except_five (hf : F = X^53-C (-(5^53/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (5:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  by_cases h : (530:𝓞 K) ∈ v.asIdeal
  · have hm : F.Monic := by rw [hf]; monicity!
    have hd : Module.finrank ℚ K = 53 := by
      have hdeg : F.natDegree = 53 := by rw [hf,natDegree_X_pow_sub_C]
      exact (AdjoinRoot.powerBasis hm.ne_zero).finrank.trans
        ((AdjoinRoot.powerBasis_dim hm.ne_zero).trans hdeg)
    have hn := F511Norm.signed_norm_square hm ha hp
    have hβ := twist_to_pure (twist_equality hf)
    let b : 𝓞 K := ⟨_,integral_generator hβ⟩
    have hb : b^53 = 2 := by
      apply RingOfIntegers.ext
      rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
      exact hβ
    rw [show (530:𝓞 K) = 2*(5*53) by ring] at h
    rcases v.isPrime.mem_or_mem h with h2|hrest
    · have hbm := v.isPrime.mem_of_pow_mem 53 (hb.symm ▸ h2 : b^53 ∈ v.asIdeal)
      have hmem : (2:𝓞 K) ∈ v.asIdeal^53 := by
        rw [← hb]
        exact Ideal.pow_mem_pow hbm 53
      exact total_parity v hd (by decide : Nat.Prime 2) hmem _ hn
    rcases v.isPrime.mem_or_mem hrest with h5|h29
    · exact (hv h5).elim
    · exact total_parity v hd (by decide : Nat.Prime 53)
        (prime_mem_power v.isPrime hb h29) _ hn
  · exact c53_good hf ha hp v h

end F553Good
end

