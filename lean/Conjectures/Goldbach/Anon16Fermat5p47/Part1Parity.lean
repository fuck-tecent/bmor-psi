import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p11.Part029
import Conjectures.Goldbach.Anon16Fermat5p11.Part028
import Conjectures.Goldbach.Anon16Fermat5p11.Part010

/- The field of the ramified curve and the local square test.
   Adapted from bangbangcow's Anon16Fermat5p11 Parts 001 and 002. -/
noncomputable section
namespace Fermat547.D47
open Polynomial NumberField

abbrev f : ℚ[X] := X^47 - C (-(5^89/4))

theorem irreducible_twisted :
    Irreducible (X^47 - C (-(5^89/4)) : ℚ[X]) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 47)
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
    padicValRat.div (by norm_num : (5:ℚ)^89 ≠ 0) (by norm_num : (4:ℚ) ≠ 0),
    padicValRat.pow, hfive, hfour] at hval
  norm_num at hval
  omega


instance fieldFact : Fact (Irreducible f) := ⟨irreducible_twisted⟩
abbrev K := AdjoinRoot f
abbrev θ : K := AdjoinRoot.root f

theorem monic_f : f.Monic := monic_X_pow_sub_C _ (by decide)
theorem deg_f : f.natDegree = 47 := natDegree_X_pow_sub_C _
theorem field_degree : Module.finrank ℚ K = 47 :=
  (AdjoinRoot.powerBasis monic_f.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim monic_f.ne_zero).trans deg_f)

theorem theta_eq : θ^47 = -(5^89/4) := by
  have h := AdjoinRoot.mk_self (f := f)
  change AdjoinRoot.mk f (X^47 - C (-(5^89/4))) = 0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

def beta : K := 2*5^26*(-θ/125)^23

theorem beta_pow : beta^47 = 2*5^26 := by
  rw [beta,mul_pow,←pow_mul,mul_comm 23 47,pow_mul,div_pow,
    Odd.neg_pow (by decide : Odd 47),theta_eq]
  norm_num

def lambda : 𝓞 K :=
  ⟨beta, by
    apply IsIntegral.of_pow (n:=47) (by decide)
    rw [beta_pow]
    exact (isIntegral_natCast 2).mul ((isIntegral_natCast 5).pow _)⟩

theorem lambda_pow : lambda^47 = 2*5^26 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,
    map_pow,map_mul,map_ofNat,map_pow,map_ofNat]
  exact beta_pow

theorem lambda_theta : (lambda:K)^2*θ = -125 := by
  change beta^2*θ = -125
  rw [beta,mul_pow,←pow_mul,div_pow,Even.neg_pow (by decide : Even (23*2))]
  linear_combination ((2*5^26:K)^2/125^(23*2))*theta_eq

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

theorem Gap.no_square [IsDomain R] (h : Gap b r z) (hb : Prime b) (he : b^47 ∣ 2)
    (hr : r < 47) (x : R) : z ≠ x^2 := by
  obtain ⟨y,u,hu,hn⟩ := h
  intro hx
  apply hn
  apply cancelProduct hb r (x:=x+y) (y:=x-y)
  · rw [hx] at hu
    linear_combination hu
  · rw [show x+y-(x-y)=2*y by ring]
    exact dvd_mul_of_dvd_left ((pow_dvd_pow b hr).trans he) _

theorem Gap.shift (h : Gap b r z) (hd : b^(2*r+2) ∣ w-z) : Gap b r w := by
  obtain ⟨x,u,hu,hn⟩ := h
  obtain ⟨a,ha⟩ := hd
  refine ⟨x,u+b*a,?_,fun ht => hn ?_⟩
  · rw [pow_succ b (2*r+1)] at ha
    linear_combination ha+hu
  · simpa only [add_sub_cancel_right] using dvd_sub ht (dvd_mul_right b a)

theorem Gap.unique [IsDomain R] (h : Gap b r z) (h' : Gap b s z) (hb : Prime b) (he : b^47 ∣ 2)
    (hr : r < 47) (hs : s < 47) : r = s := by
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


end Fermat547.D47
end

/- The valuation selector and resultant argument adapt Anon16Fermat5p11 Parts 009, 029.
   At the exponent prime we use total ramification of ideals. -/
namespace F547Good
open F511Good

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation E Γ) {x t y c q : E}

def pick (x y q : E) : E := (y*(1-q)^2+q^2)/(1+q*(q-1)*x^23)

theorem near_case (hx : v x ≤ 1) (hy : v y < 1) (hq : v q ≤ v y ^ 2) :
    v (pick x y q) = v y := by
  have hq1 : v q ≤ v y := hq.trans (by rw [pow_two];exact mul_le_of_le_one_right zero_le hy.le)
  have hq2 := hq1.trans_lt hy
  have he : v (q-1) = 1 := by rw [v.map_sub_eq_of_lt_right (by rwa [v.map_one]),v.map_one]
  have hden : v (1+q*(q-1)*x^23) = 1 := by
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
  have hden : v (1+q*(q-1)*x^23)=1 := by
    rw [v.map_add_eq_of_lt_left,v.map_one]
    rw [v.map_mul,v.map_mul,hq,one_mul,v.map_pow,v.map_one]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans_lt hu
  rw [pick,v.map_div,hden,div_one,v.map_add_eq_of_lt_right,v.map_pow,hq,one_pow]
  rw [v.map_mul,v.map_pow,v.map_pow,hq,one_pow,v.map_sub_swap]
  exact (mul_le_of_le_one_left zero_le hy).trans_lt (pow_lt_one₀ zero_le hu (by decide))

theorem far_case (hx : 1 < v x) (hy : 1 < v y) (hq : 1 < v q) :
    v (pick x y q) = v y / v x^23 := by
  have he : v (q-1) = v q := by rw [v.map_sub_eq_of_lt_left (by rwa [v.map_one])]
  have hden : v (1+q*(q-1)*x^23) = v q ^ 2 * v x ^ 23 := by
    rw [v.map_add_eq_of_lt_right,v.map_mul,v.map_mul,he,pow_two,v.map_pow]
    rw [v.map_one,v.map_mul,v.map_mul,he,v.map_pow]
    exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hq hq.le)
      (one_le_pow₀ hx.le)
  have hn : v (y*(1-q)^2)=v y * v q ^ 2 := by rw [v.map_mul,v.map_pow,v.map_sub_swap,he]
  rw [pick,v.map_div,hden,v.map_add_eq_of_lt_left,hn,mul_comm (v q^2),mul_div_mul_right]
  · exact (pow_pos (zero_lt_one.trans hq) _).ne'
  · rw [hn,v.map_pow]
    exact lt_mul_of_one_lt_left (pow_pos (zero_lt_one.trans hq) _) hy

theorem pick_parity (h47 : v (47:E) = 1) (ht : v t = 1) (hc : v c = 1)
    (he : y ^ 2 = c * (x^47 - t^47)) {n : ℕ} (hn : 0 < n)
    (hunit : v (x-t) = 1 → v ((x-t)^n-1) < 1) :
    v (x-t) = v (pick x y ((x-t)^n)) ^ 2 := by
  have hv := congrArg v he
  rw [v.map_pow,v.map_mul,hc,one_mul] at hv
  rcases lt_trichotomy (v (x-t)) 1 with h|h|h
  · have hx : v x = 1 := (v.map_eq_of_sub_lt (ht ▸ h : v (x-t) < v t)).trans ht
    rw [← geom_sum₂_mul,v.map_mul,slope v (n:=47) (by simpa using h47) ht h,one_mul] at hv
    have hy : v y < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [hv,one_pow];exact h)
    rw [near_case v hx.le hy,hv]
    rw [v.map_pow,hv]
    exact (pow_le_pow_of_le_one zero_le h.le hn).trans_eq (pow_one _)
  · have hx : v x ≤ 1 := by
      simpa only [sub_add_cancel] using v.map_add_le h.le ht.le
    have hy : v y ≤ 1 := by
      by_contra! hg
      have h1 : v (x^47-t^47) ≤ 1 := v.map_sub_le (by rw [v.map_pow];exact pow_le_one₀ zero_le hx)
        (by rw [v.map_pow,ht,one_pow])
      exact (one_lt_pow₀ hg (by decide : 2 ≠ 0)).not_ge (hv.trans_le h1)
    rw [unit_case v hx hy (by rw [v.map_pow,h,one_pow]) (hunit h),h,one_pow]
  · have hx : 1 < v x := by
      by_contra! hw
      exact h.not_ge (v.map_sub_le hw ht.le)
    have hgt : v (t^47) < v (x^47) := by
      rw [v.map_pow,v.map_pow,ht,one_pow]
      exact one_lt_pow₀ hx (by decide)
    rw [v.map_sub_eq_of_lt_left hgt,v.map_pow] at hv
    have hy : 1 < v y := lt_of_pow_lt_pow_left₀ 2 zero_le
      (by rw [hv,one_pow]; exact one_lt_pow₀ hx (by decide))
    rw [far_case v hx hy (by rw [v.map_pow];exact one_lt_pow₀ h hn.ne'),
      v.map_sub_eq_of_lt_left (ht.trans_lt hx),div_pow,hv,← pow_mul]
    rw [show v x ^ 47 = v x * v x ^ (23*2) by rw [mul_comm,←pow_succ],
      mul_div_cancel_right₀ _ (pow_pos (zero_lt_one.trans hx) _).ne']

noncomputable section
open NumberField IsDedekindDomain Polynomial
open scoped NumberField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {A B : K[X]}

def top (B : K[X]) (t : K) (n : ℕ) :=
  B * (1 - (X-C t)^n)^2 + ((X-C t)^n)^2

def bot (t : K) (n : ℕ) :=
  1 + (X-C t)^n * ((X-C t)^n - 1) * X^23

theorem pick_prod (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (t : K) (B : K[X]) (n : ℕ) :
    algebraMap K L (A.resultant (top B t n) / A.resultant (bot t n)) =
      ((A.map (algebraMap K L)).roots.map (fun x =>
        pick x (aeval x B) ((x-algebraMap K L t)^n))).prod := by
  rw [map_div₀,resultant_prod hm hs,resultant_prod hm hs,← Multiset.prod_map_div]
  simp only [pick,top,bot,map_add,map_one,map_mul,map_pow,map_sub,aeval_X,aeval_C]

theorem root_eq {x : L} {t c : K}
    (hdiv : A ∣ C c * (X^47-C (t^47)) - B^2)
    (hx : x ∈ (A.map (algebraMap K L)).roots) :
    aeval x B ^ 2 = algebraMap K L c * (x^47-(algebraMap K L t)^47) := by
  have ha : aeval x A = 0 := by rw [←eval_map_algebraMap]; exact isRoot_of_mem_roots hx
  obtain ⟨g,hg⟩ := hdiv
  have h := congrArg (aeval x) hg
  rw [map_sub,map_mul,aeval_C,map_sub,map_pow,aeval_X,aeval_C,map_pow,map_pow,map_mul,
    ha,zero_mul] at h
  exact (sub_eq_zero.mp h).symm

variable [NumberField K] [NumberField L] (v : HeightOneSpectrum (𝓞 K))
  (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

include w in
theorem parity_splits {t c : K} (h47 : v.valuation K (47:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (hdiv : A ∣ C c * (X^47-C (t^47)) - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  obtain ⟨n,hn,hpow⟩ := common_exponent w
  refine ⟨A.resultant (top B t n) / A.resultant (bot t n), ?_⟩
  rw [←map_pow]
  apply restrict_eq v w
  rw [signed_prod hm hs,map_pow,pick_prod hm hs,map_pow]
  apply product_parity
  intro x hx
  exact pick_parity (w.valuation L) (by simpa only [map_ofNat] using extend_unit v w h47)
    (extend_unit v w ht) (extend_unit v w hc) (root_eq hdiv hx) hn (hpow _)

theorem parity {t c : K} (h47 : v.valuation K (47:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hdiv : A ∣ C c * (X^47-C (t^47)) - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  let M := A.SplittingField
  let _ : NumberField M := NumberField.of_module_finite K M
  obtain ⟨P,hP,hL⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral v.asIdeal (S:=𝓞 M)
  let u : HeightOneSpectrum (𝓞 M) := ⟨P,hP.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  let _ : u.asIdeal.LiesOver v.asIdeal := hL
  exact parity_splits v u h47 ht hc hm (SplittingField.splits A) hdiv

variable {F : ℚ[X]} [Fact (Irreducible F)]

theorem twist_equality (hf : F = X^47-C (-(5^47/4))) :
    (AdjoinRoot.root F)^47 = -(5^47/4) := by
  have h := (congrArg (AdjoinRoot.mk F) hf.symm).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

theorem c47_good (hf : F = X^47-C (-(5^47/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (470:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  let t : K := AdjoinRoot.root F
  have hu (a : 𝓞 K) (h : a ∣ 470) :
      v.valuation K (algebraMap (𝓞 K) K a) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr (fun h' => hv (v.asIdeal.mem_of_dvd h h'))
  have h2 : v.valuation K 2 = 1 := by simpa only [map_ofNat] using hu 2 ⟨235,by ring⟩
  have h5 : v.valuation K 5 = 1 := by simpa only [map_ofNat] using hu 5 ⟨94,by ring⟩
  have h47 : v.valuation K 47 = 1 := by simpa only [map_ofNat] using hu 47 ⟨10,by ring⟩
  have heq : t^47 = -(5^47/4:K) := twist_equality hf
  have ht : v.valuation K t = 1 := by
    have he : (v.valuation K t)^47 = 1 := by
      rw [←map_pow,heq,(v.valuation K).map_neg,(v.valuation K).map_div,
        show (4:K) = 2^2 by ring,map_pow,map_pow,h5,h2,one_pow,one_pow,div_one]
    rcases lt_trichotomy (v.valuation K t) 1 with h|h|h
    · exact False.elim ((pow_lt_one₀ zero_le h (by decide : 47 ≠ 0)).ne he)
    · exact h
    · exact False.elim ((one_lt_pow₀ h (by decide : 47 ≠ 0)).ne he.symm)
  let ι := algebraMap ℚ K
  have h : A.map ι ∣ C (1:K) * (X^47-C (t^47)) - (V.map ι)^2 := by
    rw [hf] at hp
    have h' := Polynomial.map_dvd ι hp
    rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_pow,map_X,map_C,map_neg,map_div₀,map_pow,map_ofNat,map_ofNat] at h'
    rw [heq,C_1,one_mul]
    exact h'
  obtain ⟨z,hz⟩ := parity v h47 ht (map_one _) (ha.map ι) h
  rw [natDegree_map_eq_of_injective ι.injective,eval_map_algebraMap] at hz
  refine ⟨z,?_⟩
  rw [map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  exact hz
end
end F547Good

noncomputable section
namespace F547Good
open NumberField IsDedekindDomain Polynomial F511SinglePrime
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} (v : HeightOneSpectrum (𝓞 K))

theorem total (hd : Module.finrank ℚ K = 47) (hp : p.Prime)
    (hr : (p : 𝓞 K) ∈ v.asIdeal^47) :
    Ideal.absNorm v.asIdeal = p ∧ Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 47 := by
  have hs : (Ideal.span {(p : 𝓞 K)}).absNorm = p ^ 47 := by
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,hd]
  obtain ⟨J,hJ⟩ := Ideal.dvd_span_singleton.mpr hr
  rw [hJ,map_mul,map_pow] at hs
  have hnp : v.asIdeal.absNorm ∣ p := by
    apply (Nat.pow_dvd_pow_iff (by decide : 47 ≠ 0)).mp
    exact ⟨J.absNorm,hs.symm⟩
  have hv : v.asIdeal.absNorm = p :=
    ((Nat.dvd_prime hp).mp hnp).resolve_left (mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top)
  rw [hv] at hs
  have h1 : J.absNorm = 1 :=
    mul_left_cancel₀ (pow_ne_zero 47 hp.ne_zero) (hs.trans (mul_one _).symm)
  exact ⟨hv,by rw [hJ, Ideal.absNorm_eq_one_iff.mp h1, ← Ideal.one_eq_top, mul_one]⟩

set_option maxRecDepth 4096 in
theorem ideal_norm_value (hp : p.Prime) (hn : v.asIdeal.absNorm = p)
    (ht : Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 47) (a : 𝓞 K) (ha : a ≠ 0) :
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
    have hle : v.asIdeal^47 ≤ P :=
      ht ▸ (Ideal.span_singleton_le_iff_mem _).mpr hmem
    have hEq : v.asIdeal = P :=
      v.isMaximal.eq_of_le hm.ne_top (by
        intro x hx
        have hx47 := Ideal.pow_mem_pow (I:=v.asIdeal) (x:=x) hx 47
        exact hm.isPrime.mem_of_pow_mem 47 (hle hx47))
    exact hnd (hEq ▸ hd)
  have hJnorm := congrArg Ideal.absNorm hJ
  rw [Ideal.absNorm_span_singleton, map_mul, map_pow, hn] at hJnorm
  rw [hJnorm,
    Nat.multiplicity_mul (pow_ne_zero _ hp.ne_zero) (mt Ideal.absNorm_eq_zero_iff.mp hJ0),
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hu, add_zero]

theorem total_int_value (hp : p.Prime) (hn : v.asIdeal.absNorm = p)
    (ht : Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 47)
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
    (ht : Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 47)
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


theorem total_parity (hd : Module.finrank ℚ K = 47) (hp : p.Prime)
    (hr : (p : 𝓞 K) ∈ v.asIdeal^47) (x : K) (h : IsSquare (Algebra.norm ℚ x)) :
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

set_option maxHeartbeats 10000000 in
theorem shifted_identity {R : Type*} [CommRing R] {t : R} (ht : (t+2)^47 = 2) :
    ∃ g : R, t^47 = -47 * (2994414645858 + t*g) := by
  refine ⟨70368744177664 +
    809240558043136*t^1 +
    6069304185323520*t^2 +
    33381173019279360*t^3 +
    143539043982901248*t^4 +
    502386653940154368*t^5 +
    1471275200824737792*t^6 +
    3678188002061844480*t^7 +
    7969407337800663040*t^8 +
    15141873941821259776*t^9 +
    25465878902153936896*t^10 +
    38198818353230905344*t^11 +
    51421486244733911040*t^12 +
    62440376154319749120*t^13 +
    68684413769751724032*t^14 +
    68684413769751724032*t^15 +
    62624024319479513088*t^16 +
    52186686932899594240*t^17 +
    39826682133002321920*t^18 +
    27878677493101625344*t^19 +
    17922006959851044864*t^20 +
    10590276839911981056*t^21 +
    5755585239082598400*t^22 +
    2877792619541299200*t^23 +
    1323784604988997632*t^24 +
    560062717495345152*t^25 +
    217802167914856448*t^26 +
    77786488541020160*t^27 +
    25481780728954880*t^28 +
    7644534218686464*t^29 +
    2096081963188224*t^30 +
    524020490797056*t^31 +
    119095566090240*t^32 +
    24519675371520*t^33 +
    4553653997568*t^34 +
    758942332928*t^35 +
    112815752192*t^36 +
    14844177920*t^37 +
    1712789760*t^38 +
    171278976*t^39 +
    14621376*t^40 +
    1044384*t^41 +
    60720*t^42 +
    2760*t^43 +
    92*t^44 +
    2*t^45, ?_⟩
  linear_combination ht

set_option maxRecDepth 4096 in
theorem prime_mem_power {R : Type*} [CommRing R] {P : Ideal R} (hP : P.IsPrime)
    {b : R} (hb : b^47 = 2) (h47 : (47:R) ∈ P) : (47:R) ∈ P^47 := by
  let t := b-2
  obtain ⟨g,hg⟩ := shifted_identity (t:=t) (by rw [show t+2=b by simp [t],hb])
  have ht : t ∈ P := by
    apply hP.mem_of_pow_mem 47
    rw [hg]
    exact P.mul_mem_right _ (P.neg_mem h47)
  let c := 509687599295*47 + 8*t*g
  have hc : c ∈ P :=
    P.add_mem (P.mul_mem_left _ h47) (P.mul_mem_right _ (P.mul_mem_left _ ht))
  have hr : (47:R) = 47*c + 8*t^47 := by
    unfold c
    rw [hg]
    ring
  have aux (n : ℕ) (hn : n ≤ 47) : (47:R) ∈ P^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hmul : (47:R)*c ∈ P^(n+1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih (by omega)) hc
      have hpow := Ideal.pow_mem_pow (I:=P) ht 47
      rw [hr]
      exact (P^(n+1)).add_mem hmul ((P^(n+1)).mul_mem_left _ (Ideal.pow_le_pow_right hn hpow))
  exact aux 47 le_rfl

theorem twist_to_pure {x : K} (hx : x^47 = -(5^47/4)) :
    (-2 * x^23 / 5^23)^47 = 2 := by
  rw [div_pow,mul_pow,←pow_mul,mul_comm 23 47,pow_mul,hx]
  norm_num

theorem integral_generator {R : Type*} [CommRing R] {x : R} (hx : x^47=2) :
    IsIntegral ℤ x := by
  refine IsIntegral.of_pow (n:=47) (by decide) ?_
  rw [hx]
  exact isIntegral_natCast 2

variable {F : ℚ[X]} [Fact (Irreducible F)]

set_option maxRecDepth 4096 in
theorem c47_parity_except_five (hf : F = X^47-C (-(5^47/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (5:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  by_cases h : (470:𝓞 K) ∈ v.asIdeal
  · have hm : F.Monic := by rw [hf]; monicity!
    have hd : Module.finrank ℚ K = 47 := by
      have hdeg : F.natDegree = 47 := by rw [hf,natDegree_X_pow_sub_C]
      exact (AdjoinRoot.powerBasis hm.ne_zero).finrank.trans
        ((AdjoinRoot.powerBasis_dim hm.ne_zero).trans hdeg)
    have hn := F511Norm.signed_norm_square hm ha hp
    have hβ := twist_to_pure (twist_equality hf)
    let b : 𝓞 K := ⟨_,integral_generator hβ⟩
    have hb : b^47 = 2 := by
      apply RingOfIntegers.ext
      rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
      exact hβ
    rw [show (470:𝓞 K) = 2*(5*47) by ring] at h
    rcases v.isPrime.mem_or_mem h with h2|hrest
    · have hbm := v.isPrime.mem_of_pow_mem 47 (hb.symm ▸ h2 : b^47 ∈ v.asIdeal)
      have hmem : (2:𝓞 K) ∈ v.asIdeal^47 := by
        rw [← hb]
        exact Ideal.pow_mem_pow hbm 47
      exact total_parity v hd (by decide : Nat.Prime 2) hmem _ hn
    rcases v.isPrime.mem_or_mem hrest with h5|h47
    · exact (hv h5).elim
    · exact total_parity v hd (by decide : Nat.Prime 47)
        (prime_mem_power v.isPrime hb h47) _ hn
  · exact c47_good hf ha hp v h

end F547Good
end

/- At 2 use a root of X^47−2*5^26. At 5 and 47 use a root of X^47−1374389534720,
   shifting by forty-five at 47. Each of these local generators gives total
   ramification, so the signed norm controls parity at the bad primes. -/
noncomputable section
namespace Fermat547.D47
open NumberField IsDedekindDomain Polynomial
open scoped NumberField

section
variable {R : Type*} [CommRing R] {P : Ideal R}

set_option maxRecDepth 4096 in
theorem ramify {p t c k : R} (ht : t ∈ P) (hc : c ∈ P)
    (hr : p = p*c + k*t^47) : p ∈ P^47 := by
  have aux (n : ℕ) (hn : n ≤ 47) : p ∈ P^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hmul : p*c ∈ P^(n+1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih (by omega)) hc
      have hpow := Ideal.pow_mem_pow (I:=P) ht 47
      rw [hr]
      exact (P^(n+1)).add_mem hmul ((P^(n+1)).mul_mem_left _ (Ideal.pow_le_pow_right hn hpow))
  exact aux 47 le_rfl

set_option maxRecDepth 4096 in
theorem ramify_two {b : R} (hb : b^47 = 2*5^26) (hP : P.IsPrime)
    (h : (2:R) ∈ P) : (2:R) ∈ P^47 := by
  have ht : b ∈ P := hP.mem_of_pow_mem 47 (by rw [hb];exact P.mul_mem_right _ h)
  apply ramify (k:=1) ht (P.mul_mem_left (-745058059692382812) h)
  rw [hb]
  ring

set_option maxRecDepth 4096 in
theorem ramify_five {b : R} (hb : b^47 = 1374389534720) (hP : P.IsPrime)
    (h : (5:R) ∈ P) : (5:R) ∈ P^47 := by
  have ht : b ∈ P := hP.mem_of_pow_mem 47 (by
    rw [hb,show (1374389534720:R) = 5*274877906944 by ring];exact P.mul_mem_right _ h)
  apply ramify (k:=4) ht (P.mul_mem_left (-219902325555) h)
  rw [hb]
  ring

set_option maxHeartbeats 10000000 in
theorem shifted_1374389534720 {t : R} (ht : (t+45)^47 = 1374389534720) :
    ∃ g : R, t^47 = 47 * (-10687848510935442970780097752142780781546264415374993250031579048046332179115 - t*g) := by
  refine ⟨11162864000310351547259213207793571038503876167169437394477427005767822265625 +
    5705463822380846346376931195094491864124203374331045779399573802947998046875*t^1 +
    1901821274126948782125643731698163954708067791443681926466524600982666015625*t^2 +
    464889644786587480075157356637328966706416571241788915358483791351318359375*t^3 +
    88845576559214496192141183712911758081670722503986326046288013458251953125*t^4 +
    13820423020322254963221961910897384590482112389508984051644802093505859375*t^5 +
    1798848710581626836482858534434262756221481295142439194023609161376953125*t^6 +
    199872078953514092942539837159362528469053477238048799335956573486328125*t^7 +
    19246940936264320061133465800531206445168112622923217713832855224609375*t^8 +
    1625297234617875916273492667600412988703085065935738384723663330078125*t^9 +
    121486864001740220004281270103465213296998277655802667140960693359375*t^10 +
    8099124266782681333618751340231014219799885177053511142730712890625*t^11 +
    484562990320331361840438114372795722552129882387816905975341796875*t^12 +
    26151018525224232226309358553452467566305422224104404449462890625*t^13 +
    1278494239010962464397346418168787303241598419845104217529296875*t^14 +
    56821966178264998417659840807501657921848818659782409667968750*t^15 +
    2302589479119235229996673287624250190297141671180725097656250*t^16 +
    85281091819230934444321232874972229270264506340026855468750*t^17 +
    2892575044161049238462357606285607776418328285217285156250*t^18 +
    89991223596121531863273347751107797488570213317871093750*t^19 +
    2571177817032043767522095650031651356816291809082031250*t^20 +
    67525882063467816116741905960427207350730895996093750*t^21 +
    1631059953223860292674925264744618535041809082031250*t^22 +
    36245776738308006503887228105435967445373535156250*t^23 +
    741024768872074799635027774600024223327636718750*t^24 +
    13933799072808244095701376958291053771972656250*t^25 +
    240831095085574589308418861007499694824218750*t^26 +
    3822715795009120465212997793769836425781250*t^27 +
    55656398548025508688924872093200683593750*t^28 +
    742085313973673449185664961242675781250*t^29 +
    9043333575306414792943587341308593750*t^30 +
    100481484170071275477150970458984375*t^31 +
    1014964486566376519971221923828125*t^32 +
    9287256739823053123919677734375*t^33 +
    76656722296952184514892578125*t^34 +
    567827572570016181591796875*t^35 +
    3751413392354461259765625*t^36 +
    21938090013768779296875*t^37 +
    112503025711634765625*t^38 +
    500013447607265625*t^39 +
    1897069990921875*t^40 +
    6022444415625*t^41 +
    15561871875*t^42 +
    31438125*t^43 +
    46575*t^44 +
    45*t^45, ?_⟩
  linear_combination ht

set_option maxRecDepth 4096 in
theorem ramify_forty_seven {b : R} (hb : b^47 = 1374389534720) (hP : P.IsPrime)
    (h : (47:R) ∈ P) : (47:R) ∈ P^47 := by
  let t := b-45
  obtain ⟨g,hg⟩ := shifted_1374389534720 (t:=t) (by rw [show t+45=b by simp [t],hb])
  have ht : t ∈ P := hP.mem_of_pow_mem 47 (by rw [hg];exact P.mul_mem_right _ h)
  have hc : 4320619610803689711591954410440698613816574976428188760651063870486815136238*47 + 19*t*g ∈ P :=
    P.add_mem (P.mul_mem_left _ h) (P.mul_mem_right _ (P.mul_mem_left _ ht))
  apply ramify (k:=19) ht hc
  rw [hg]
  ring

end

variable {F : ℚ[X]} [Fact (Irreducible F)]

theorem twist_equality (hf : F = X^47-C (-(5^89/4))) :
    (AdjoinRoot.root F)^47 = -(5^89/4) := by
  have h := (congrArg (AdjoinRoot.mk F) hf.symm).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

theorem d47_good (hf : F = X^47-C (-(5^89/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (470:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  let t : K := AdjoinRoot.root F
  have hu (a : 𝓞 K) (h : a ∣ 470) :
      v.valuation K (algebraMap (𝓞 K) K a) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr (fun h' => hv (v.asIdeal.mem_of_dvd h h'))
  have h2 : v.valuation K 2 = 1 := by simpa only [map_ofNat] using hu 2 ⟨235,by ring⟩
  have h5 : v.valuation K 5 = 1 := by simpa only [map_ofNat] using hu 5 ⟨94,by ring⟩
  have h47 : v.valuation K 47 = 1 := by simpa only [map_ofNat] using hu 47 ⟨10,by ring⟩
  have heq : t^47 = -(5^89/4:K) := twist_equality hf
  have ht : v.valuation K t = 1 := by
    have he : (v.valuation K t)^47 = 1 := by
      rw [←map_pow,heq,(v.valuation K).map_neg,(v.valuation K).map_div,
        show (4:K) = 2^2 by ring,map_pow,map_pow,h5,h2,one_pow,one_pow,div_one]
    rcases lt_trichotomy (v.valuation K t) 1 with h|h|h
    · exact False.elim ((pow_lt_one₀ zero_le h (by decide : 47 ≠ 0)).ne he)
    · exact h
    · exact False.elim ((one_lt_pow₀ h (by decide : 47 ≠ 0)).ne he.symm)
  let ι := algebraMap ℚ K
  have h : A.map ι ∣ C (1:K) * (X^47-C (t^47)) - (V.map ι)^2 := by
    rw [hf] at hp
    have h' := Polynomial.map_dvd ι hp
    rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_pow,map_X,map_C,map_neg,map_div₀,map_pow,map_ofNat,map_ofNat] at h'
    rw [heq,C_1,one_mul]
    exact h'
  obtain ⟨z,hz⟩ := F547Good.parity v h47 ht (map_one _) (ha.map ι) h
  rw [natDegree_map_eq_of_injective ι.injective,eval_map_algebraMap] at hz
  refine ⟨z,?_⟩
  rw [map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  exact hz

theorem norm_square {A V : ℚ[X]} (ha : A.Monic) (hp : A ∣ f-V^2) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.mk f ((-1)^A.natDegree*A))) :=
  F511Norm.signed_norm_square monic_f ha hp

theorem generator_1374389534720 : ∃ b : 𝓞 K, b^47 = 1374389534720 := by
  let x := beta^38 / 5^21
  have hx : x^47 = 1374389534720 := by
    rw [show x=beta^38/5^21 from rfl,div_pow,←pow_mul,mul_comm 38 47,pow_mul,beta_pow]
    norm_num
  have hxint : IsIntegral ℤ x := by
    apply IsIntegral.of_pow (n:=47) (by decide)
    rw [hx]
    exact isIntegral_natCast 1374389534720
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
  by_cases h : (470:𝓞 K) ∈ v.asIdeal
  · have hn := norm_square ha hp
    rw [show (470:𝓞 K) = 2*(5*47) by ring] at h
    rcases v.isPrime.mem_or_mem h with h2|hrest
    · exact F547Good.total_parity v field_degree (by decide : Nat.Prime 2)
        (ramify_two lambda_pow v.isPrime h2) _ hn
    obtain ⟨b,hb⟩ := generator_1374389534720
    rcases v.isPrime.mem_or_mem hrest with h5|h47
    · exact F547Good.total_parity v field_degree (by decide : Nat.Prime 5)
        (ramify_five hb v.isPrime h5) _ hn
    · exact F547Good.total_parity v field_degree (by decide : Nat.Prime 47)
        (ramify_forty_seven hb v.isPrime h47) _ hn
  · exact d47_good (F:=f) rfl ha hp v h

end Fermat547.D47
end

noncomputable section
namespace Fermat547.D47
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
  have ht : Ideal.span {(2 : 𝓞 K)} = v.asIdeal^47 :=
    (F547Good.total v field_degree (by decide : Nat.Prime 2)
      (ramify_two lambda_pow v.isPrime hv2)).2
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal D]
  apply le_antisymm
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply Ideal.mem_map_of_mem
    apply v.isPrime.mem_of_pow_mem 47
    rw [lambda_pow]
    exact v.asIdeal.mul_mem_right _ hv2
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change φ x ∈ Ideal.span {φ lambda}
    rw [Ideal.mem_span_singleton]
    have hx47 : x^47 ∈ v.asIdeal^47 := Ideal.pow_mem_pow hx 47
    rw [←ht,Ideal.mem_span_singleton] at hx47
    have h := map_dvd φ hx47
    rw [map_pow,map_ofNat] at h
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 47 ≠ 0)).mp
    rw [←map_pow,lambda_pow,map_mul,map_ofNat,map_pow,map_ofNat]
    simpa only [mul_one] using mul_dvd_mul h (show (5:D)^26 ∣ 1 from ((five_unit v hv2).pow 26).dvd)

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

end Fermat547.D47
end

/- Adapted from the team’s exponent 26 ClassBound, ClassCheck and
   ClassDegree drafts. Minimality is taken modulo squares, so that a
   principal relation can have a square ideal and a smaller cofactor. -/
namespace Fermat547.Certificate
open NumberField Ideal
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- A smallest integral ideal whose class is outside the image of squaring. -/
structure Obstruction (P : (Ideal (𝓞 K))⁰) : Prop where
  bad : ¬IsSquare (ClassGroup.mk0 P)
  least : ∀ J : (Ideal (𝓞 K))⁰, absNorm (J:Ideal (𝓞 K)) < absNorm (P:Ideal (𝓞 K)) →
    IsSquare (ClassGroup.mk0 J)

variable {P : (Ideal (𝓞 K))⁰}

theorem Obstruction.prime (h : Obstruction P) : Prime (P:Ideal (𝓞 K)) := by
  have hunit : ¬ IsUnit (P:Ideal (𝓞 K)) := by
    intro hu
    have he : P = 1 := Subtype.ext ((Ideal.isUnit_iff.mp hu).trans Ideal.one_eq_top.symm)
    apply h.bad
    rw [he, map_one]
    exact ⟨1,(one_mul 1).symm⟩
  refine UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_iff.mpr ⟨hunit,?_⟩)
  intro I J he
  by_contra! hne
  have hp := absNorm_pos_of_nonZeroDivisors P
  rw [he,map_mul] at hp
  have hi := Nat.pos_of_mul_pos_right hp
  have hj := Nat.pos_of_mul_pos_left hp
  have hi' : 1 < absNorm I := lt_of_le_of_ne hi
    (Ne.symm fun hx => hne.1 (Ideal.isUnit_iff.mpr (absNorm_eq_one_iff.mp hx)))
  have hj' : 1 < absNorm J := lt_of_le_of_ne hj
    (Ne.symm fun hx => hne.2 (Ideal.isUnit_iff.mpr (absNorm_eq_one_iff.mp hx)))
  let i : (Ideal (𝓞 K))⁰ := ⟨I,absNorm_pos_iff_mem_nonZeroDivisors.mp hi⟩
  let j : (Ideal (𝓞 K))⁰ := ⟨J,absNorm_pos_iff_mem_nonZeroDivisors.mp hj⟩
  have si := h.least i (by
    rw [he,map_mul]
    exact (mul_one (absNorm I)).symm.trans_lt (Nat.mul_lt_mul_of_pos_left hj' hi))
  have sj := h.least j (by
    rw [he,map_mul]
    exact (one_mul (absNorm J)).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hi' hj))
  apply h.bad
  rw [show P = i*j from Subtype.ext he, map_mul]
  exact si.mul sj

/-- A certificate may use an arbitrary square multiplier. The residual ideal
    need only have smaller norm, and need not be principal. -/
theorem Obstruction.norm_lower (h : Obstruction P) (J : (Ideal (𝓞 K))⁰)
    (a : 𝓞 K) (ha : a ≠ 0) (hm : a ∈ (P:Ideal (𝓞 K)) * (J:Ideal (𝓞 K))^2) :
    absNorm (P:Ideal (𝓞 K))^2 * absNorm (J:Ideal (𝓞 K))^2 ≤
      (Algebra.norm ℤ a).natAbs := by
  obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  have hn : (Algebra.norm ℤ a).natAbs =
      absNorm (P:Ideal (𝓞 K)) * absNorm (J:Ideal (𝓞 K))^2 * absNorm I := by
    rw [← Ideal.absNorm_span_singleton, hI, map_mul, map_mul, map_pow]
  have hi : I ≠ 0 := by
    intro hz
    rw [hz,mul_zero,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot] at hI
    exact ha hI
  let A : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩
  have hcl : ClassGroup.mk0 P = (ClassGroup.mk0 (J^2*A))⁻¹ := by
    apply ClassGroup.mk0_eq_mk0_inv_iff.mpr
    exact ⟨a,ha,(mul_assoc _ _ _).symm.trans hI.symm⟩
  rw [hn, sq (absNorm (P:Ideal (𝓞 K))), mul_right_comm (absNorm (P:Ideal (𝓞 K))) _ _]
  apply Nat.mul_le_mul_left
  by_contra! hlt
  apply h.bad
  rw [hcl, map_mul, map_pow]
  exact (IsSquare.mul ⟨_,sq _⟩ (h.least A hlt)).inv


theorem Obstruction.norm_power (h : Obstruction P) (hd : Module.finrank ℚ K = 47) :
    ∃ p f : ℕ, Nat.Prime p ∧ (p:𝓞 K) ∈ (P:Ideal (𝓞 K)) ∧
      1 ≤ f ∧ f ≤ 23 ∧ absNorm (P:Ideal (𝓞 K)) = p^f := by
  have : (P:Ideal (𝓞 K)).IsMaximal :=
    (Ideal.isPrime_of_prime h.prime).isMaximal (nonZeroDivisors.coe_ne_zero P)
  obtain ⟨p,f,hf,hm,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow (P:Ideal (𝓞 K))
  refine ⟨p,f,hp,hm,hf,?_,he⟩
  have hl := h.norm_lower 1 (p:𝓞 K) (by exact_mod_cast hp.ne_zero) (by simpa only [OneMemClass.coe_one,one_pow,mul_one] using hm)
  simp only [OneMemClass.coe_one,map_one,one_pow,mul_one,he,←pow_mul,
    ← Ideal.absNorm_span_singleton,Ideal.absNorm_span_natCast, RingOfIntegers.rank,hd] at hl
  have := (pow_le_pow_iff_right₀ hp.one_lt).mp hl
  omega


end Fermat547.Certificate
namespace Fermat547.Certificate

open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]
variable {F : Type*} [Field F]

def radicand (v : ℕ) : ℤ := 2*5^v

theorem pureBasis (hd : Module.finrank ℚ K = 47) {v : ℕ} {x : 𝓞 K}
    (hx : x^47 = (radicand v : 𝓞 K)) :
    ∃ pb : PowerBasis ℚ K, pb.dim = 47 ∧ pb.gen = (x:K) := by
  have hi : Irreducible (X^47 - C (radicand v : ℚ)) := by
    apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 47)
    intro b hb
    have hval := congrArg (padicValRat 2) hb
    have htwo : padicValRat 2 (2:ℚ) = 1 := by
      simpa using padicValRat.self (p := 2) (by decide)
    have hfive : padicValRat 2 (5:ℚ) = 0 := by
      rw [show (5 : ℚ) = ↑(5 : ℕ) from by norm_num, padicValRat.of_nat,
        multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
      rfl
    simp only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at hval
    rw [padicValRat.pow, padicValRat.mul (by norm_num : (2:ℚ) ≠ 0)
      (by positivity : (5:ℚ)^v ≠ 0),padicValRat.pow,htwo,hfive] at hval
    simp only [mul_zero,add_zero] at hval
    omega
  let f := X^47 - C (radicand v : ℚ)
  let : Fact (Irreducible f) := ⟨hi⟩
  let pb := AdjoinRoot.powerBasis hi.ne_zero
  have hpd : pb.dim = 47 := (AdjoinRoot.powerBasis_dim hi.ne_zero).trans (natDegree_X_pow_sub_C _)
  have hmon : f.Monic := monic_X_pow_sub_C _ (by decide)
  have he : minpoly ℚ pb.gen = f := by
    rw [show pb.gen = AdjoinRoot.root f from AdjoinRoot.powerBasis_gen _]
    have h := AdjoinRoot.minpoly_root hi.ne_zero
    rw [hmon.leadingCoeff,inv_one,C_1,mul_one] at h
    exact h
  have hh : aeval (x:K) (minpoly ℚ pb.gen) = 0 := by
    rw [he, show f = X^47 - C (radicand v : ℚ) from rfl,map_sub,map_pow,aeval_X,aeval_C,
      map_intCast, RingOfIntegers.coe_eq_algebraMap, ← map_pow,hx,map_intCast,sub_self]
  let j := pb.lift (x:K) hh
  have hfd : Module.finrank ℚ (AdjoinRoot f) = Module.finrank ℚ K := by
    rw [pb.finrank,hpd,hd]
  have hinj : Function.Injective j := j.toRingHom.injective
  have hs : Function.Surjective j :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfd (f:=j.toLinearMap)).mp hinj
  let e := AlgEquiv.ofBijective j ⟨hinj,hs⟩
  refine ⟨pb.map e, (pb.map_dim e).trans hpd, ?_⟩
  rw [PowerBasis.map_gen]
  exact pb.lift_gen (x:K) hh

theorem inj47 [Fintype F] (hc : (Fintype.card F - 1).Coprime 47) :
    Function.Injective (fun x : F => x^47) := by
  intro a b h
  change a^47 = b^47 at h
  by_cases ha : a = 0
  · rw [ha,zero_pow (by decide : 47 ≠ 0)] at h
    exact ha.trans (eq_zero_of_pow_eq_zero h.symm).symm
  by_cases hb : b = 0
  · rw [hb,zero_pow (by decide : 47 ≠ 0)] at h
    exact (eq_zero_of_pow_eq_zero h).trans hb.symm
  have hU : (Nat.card Fˣ).Coprime 47 := by rwa [Nat.card_units,Nat.card_eq_fintype_card]
  exact congrArg Units.val (hU.pow_left_bijective.injective
    (show Units.mk0 a ha ^ 47 = Units.mk0 b hb ^ 47 from Units.ext h))

theorem pure_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 47) {a : ℤ}
    (hx : pb.gen^47 = a) :
    Algebra.discr ℚ pb.basis = -(47^47 * (a:ℚ)^46) := by
  have hm : minpoly ℚ pb.gen = X^47 - C (a:ℚ) := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
    · apply minpoly.dvd
      rw [map_sub, map_pow, aeval_X, hx, aeval_C, map_intCast, sub_self]
    · rw [natDegree_X_pow_sub_C, pb.natDegree_minpoly, hd]
  have hg : Algebra.norm ℚ pb.gen = a := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm, hd,
      coeff_sub, coeff_X_pow, coeff_C_zero]
    norm_num
  rw [Algebra.discr_powerBasis_eq_norm, hm, derivative_sub, derivative_C,
    sub_zero, derivative_X_pow, map_mul, aeval_C, map_natCast, map_pow, aeval_X,
    map_mul, Algebra.norm_natCast, map_pow, hg, pb.finrank, hd]
  norm_num

omit [NumberField K] in
theorem fixed (j : 𝓞 K →+* F) (σ : F →+* F) (b : 𝓞 K)
    (hs : σ (j b) = j b) {z : K} (hz : z ∈ Algebra.adjoin ℤ ({(b:K)} : Set K)) :
    ∃ t : 𝓞 K, (t:K) = z ∧ σ (j t) = j t := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact ⟨b,hx.symm,hs⟩
  | algebraMap r =>
    refine ⟨r, ?_, by rw [map_intCast,map_intCast]⟩
    rw [RingOfIntegers.coe_eq_algebraMap,map_intCast,eq_intCast]
  | add _ _ _ _ ih ik =>
    obtain ⟨u,rfl,hu⟩ := ih
    obtain ⟨v,rfl,hv⟩ := ik
    refine ⟨u+v, ?_, by rw [map_add,map_add,hu,hv]⟩
    rw [RingOfIntegers.coe_eq_algebraMap,map_add]
  | mul _ _ _ _ ih ik =>
    obtain ⟨u,rfl,hu⟩ := ih
    obtain ⟨v,rfl,hv⟩ := ik
    refine ⟨u*v, ?_, by rw [map_mul,map_mul,hu,hv]⟩
    rw [RingOfIntegers.coe_eq_algebraMap,map_mul]

theorem fixes_quotient (hd : Module.finrank ℚ K = 47) {v : ℕ} {b : 𝓞 K}
    (hb : b^47 = radicand v) (j : 𝓞 K →+* F) (hj : Function.Surjective j)
    (h47 : (47:F) ≠ 0) (hr : (radicand v:F) ≠ 0)
    (σ : F →+* F) (hs : σ (j b) = j b) (x : F) : σ x = x := by
  obtain ⟨y,rfl⟩ := hj x
  obtain ⟨pb,hpd,hpg⟩ := pureBasis hd hb
  have hint : IsIntegral ℤ pb.gen := hpg.symm ▸ b.prop
  have hx : pb.gen^47 = radicand v := by
    rw [hpg,RingOfIntegers.coe_eq_algebraMap,←map_pow,hb,map_intCast]
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=pb) hint y.prop
  rw [pure_discr pb hpd hx, hpg, Algebra.smul_def,map_neg,map_mul,map_pow,map_pow,map_ofNat,
    map_intCast] at h
  obtain ⟨t,ht,hs'⟩ := fixed j σ b hs h
  have ht' : t = -(47^47 * (radicand v:𝓞 K)^46) * y := by
    apply RingOfIntegers.ext
    rw [ht,RingOfIntegers.coe_eq_algebraMap,map_mul,map_neg,map_mul,map_pow,map_pow,
      map_ofNat,map_intCast]
    rfl
  simp only [ht',map_mul,map_neg,map_pow,map_ofNat,map_intCast] at hs'
  exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h47) (pow_ne_zero _ hr))) hs'

variable {p f : ℕ} [Fintype F] [CharP F p]

omit [CharP F p] in
theorem degree_dvd (hp : Nat.Prime p) (hc : Fintype.card F = p^f)
    (k : ℕ) (hs : ∀ x : F, x ^ (p^k) = x) : f ∣ k := by
  rw [← Nat.pow_sub_one_dvd_pow_sub_one_iff hp.one_lt, ← hc,
    ← FiniteField.forall_pow_eq_one_iff]
  intro u
  apply Units.ext
  apply mul_right_cancel₀ u.ne_zero
  change (u:F)^(p^k-1) * (u:F) = 1 * (u:F)
  rw [one_mul,←pow_succ,Nat.sub_add_cancel
    (Nat.one_le_pow _ _ hp.pos),hs]

theorem fermat (hp : Nat.Prime p) (h47 : p ≠ 47) : 47 ∣ p^46 - 1 := by
  have hn : (p:ZMod 47) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => h47 ((hp.eq_one_or_self_of_dvd 47 h).resolve_left (by decide)).symm
  have : Fact (Nat.Prime 47) := ⟨by decide⟩
  have hf := ZMod.pow_card_sub_one_eq_one hn
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos),
    Nat.cast_pow,Nat.cast_one,sub_eq_zero]
  exact hf

omit [Fintype F] in
theorem orbit (hp : Nat.Prime p) {d : ℕ} (hd : 47 ∣ p^d - 1) {x : F} (hx : x ≠ 0)
    {m : ℤ} (hm : x^47 = m) :
    x ^ (p^(d*47)) = x := by
  have : Fact p.Prime := ⟨hp⟩
  let σ := iterateFrobenius F p d
  let a := σ x / x
  have ha : a^47 = 1 := by
    rw [show a = σ x / x from rfl,div_pow,← map_pow,hm,map_intCast]
    rw [← hm,div_self (pow_ne_zero _ hx)]
  have hσ : σ a = a := by
    change a ^ (p^d) = a
    have he : a^(p^d-1) = 1 := by
      obtain ⟨k,hk⟩ := hd
      rw [hk,pow_mul,ha,one_pow]
    calc
      _ = a^(p^d-1)*a := by rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)]
      _ = a := by rw [he,one_mul]
  have hi (i : ℕ) : x ^ (p^(d*i)) = a^i * x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,pow_add,pow_mul]
      change σ (x^(p^(d*i))) = _
      rw [ih,map_mul,map_pow,hσ,pow_succ,mul_assoc,show a*x=σ x from div_mul_cancel₀ _ hx]
  have he := hi 47
  rw [ha,one_mul] at he
  exact he


open scoped nonZeroDivisors
open Ideal

def possible (v p q : ℕ) : Prop :=
  ∀ k : ℕ, q-1 = 47*k → (radicand v ^ k - 1) % (p:ℤ) = 0

theorem Obstruction.degree {P : (Ideal (𝓞 K))⁰} (h : Obstruction P)
    (hd : Module.finrank ℚ K = 47) {v : ℕ} {b : 𝓞 K} (hb : b^47 = radicand v)
    (hm : (p:𝓞 K) ∈ (P:Ideal (𝓞 K))) (hp : Nat.Prime p)
    (h47 : (47:𝓞 K) ∉ (P:Ideal (𝓞 K))) (hr : (radicand v:𝓞 K) ∉ (P:Ideal (𝓞 K)))
    (hn : absNorm (P:Ideal (𝓞 K)) = p^f) :
    (∀ d : ℕ, 47 ∣ p^d-1 → f ∣ d*47) ∧ ((p^f-1).Coprime 47 → f ∣ 1) ∧ possible v p (p^f) := by
  let I := (P:Ideal (𝓞 K))
  have : I.IsMaximal :=
    (Ideal.isPrime_of_prime h.prime).isMaximal (nonZeroDivisors.coe_ne_zero P)
  let : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  have : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient (nonZeroDivisors.coe_ne_zero P)
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  have : CharP (𝓞 K ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [←map_natCast (Ideal.Quotient.mk I),Ideal.Quotient.eq_zero_iff_mem]
    exact hm)
  have : Fact p.Prime := ⟨hp⟩
  have hc : Fintype.card (𝓞 K ⧸ I) = p^f := by
    rw [← hn,Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  let j := Ideal.Quotient.mk I
  have h47' : (47:𝓞 K ⧸ I) ≠ 0 := by
    rw [← map_ofNat j 47]
    exact fun e => h47 (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have hr' : (radicand v:𝓞 K ⧸ I) ≠ 0 := by
    rw [← map_intCast j]
    exact fun e => hr (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have hx : (j b)^47 = radicand v := by rw [← map_pow,hb,map_intCast]
  have hne : j b ≠ 0 := fun hz => hr' (by rw [← hx,hz,zero_pow (by decide : 47 ≠ 0)])
  have hfix := fixes_quotient hd hb j Ideal.Quotient.mk_surjective h47' hr'
  refine ⟨?_,?_,?_⟩
  · intro d hd'
    apply degree_dvd hp hc
    apply hfix (iterateFrobenius _ p (d*47))
    exact orbit hp hd' hne hx
  · intro hcop
    apply degree_dvd hp hc
    apply hfix (iterateFrobenius _ p 1)
    apply inj47 (by rwa [hc])
    dsimp only
    rw [←map_pow,hx,map_intCast]
  · intro k hk
    apply Int.emod_eq_zero_of_dvd
    apply (CharP.intCast_eq_zero_iff (𝓞 K ⧸ I) p _).mp
    rw [Int.cast_sub,Int.cast_one,Int.cast_pow,← hx,←pow_mul,← hk,← hc,
      FiniteField.pow_card_sub_one_eq_one _ hne, sub_self]

end Fermat547.Certificate

namespace Fermat547.Certificate
open NumberField Ideal IsDedekindDomain
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]
variable {P : (Ideal (𝓞 K))⁰} {n v p f : ℕ}

/-- In a finite group a nontrivial kernel of squaring gives a class outside
    its image. Minimize among all integral representatives of all such classes. -/
theorem obstruction_exists (hb : ∀ c : ClassGroup (𝓞 K),
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = c ∧ absNorm (I : Ideal (𝓞 K)) ≤ n)
    {c : ClassGroup (𝓞 K)} (hc : c^2 = 1) (hne : c ≠ 1) :
    ∃ P : (Ideal (𝓞 K))⁰, Obstruction P ∧ absNorm (P : Ideal (𝓞 K)) ≤ n := by
  classical
  have nall : ¬ ∀ g : ClassGroup (𝓞 K), IsSquare g := by
    intro hall
    have hs : Function.Surjective (fun a : ClassGroup (𝓞 K) => a^2) := by
      intro g
      obtain ⟨a,ha⟩ := (hall g).exists_sq
      exact ⟨a,ha.symm⟩
    exact hne (Finite.injective_iff_surjective.mpr hs (hc.trans (one_pow 2).symm))
  obtain ⟨g,hg⟩ := not_forall.mp nall
  obtain ⟨I,rfl,hi⟩ := hb g
  let S := fun k : ℕ => ∃ J : (Ideal (𝓞 K))⁰,
    absNorm (J : Ideal (𝓞 K)) = k ∧ ¬ IsSquare (ClassGroup.mk0 J)
  have he : ∃ k, S k := ⟨_,I,rfl,hg⟩
  obtain ⟨P,hp,hbad⟩ := Nat.find_spec he
  refine ⟨P,⟨hbad,?_⟩,hp.le.trans ((Nat.find_min' he ⟨I,rfl,hg⟩).trans hi)⟩
  intro J hj
  by_contra hn
  exact Nat.find_min he (hj.trans_eq hp) ⟨J,rfl,hn⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem Obstruction.not_total (h : Obstruction P) (hd : Module.finrank ℚ K = 47)
    (hp : Nat.Prime p) (hm : (p : 𝓞 K) ∈ (P : Ideal (𝓞 K))^47) : False := by
  let w : HeightOneSpectrum (𝓞 K) :=
    ⟨P,Ideal.isPrime_of_prime h.prime,nonZeroDivisors.coe_ne_zero P⟩
  have ht : span {(p : 𝓞 K)} = (P : Ideal (𝓞 K))^47 := (F547Good.total w hd hp (by change (p : 𝓞 K) ∈ (P : Ideal (𝓞 K))^47; exact hm)).2
  have he : ClassGroup.mk0 P ^ 47 = 1 := by
    rw [← map_pow, SubmonoidClass.mk_pow]
    exact (ClassGroup.mk0_eq_one_iff (pow_mem P.prop 47)).mpr ⟨_,ht.symm⟩
  apply h.bad
  refine (isSquare_iff_exists_sq _).mpr ⟨ClassGroup.mk0 P ^ 24,?_⟩
  rw [← pow_mul,show 24*2=47+1 by decide,pow_succ,he,one_mul]

/-- Necessary conditions on a prime of least norm in a nonsquare class. -/
def Candidate (v : ℕ) (P : (Ideal (𝓞 K))⁰) : Prop :=
  Prime (P : Ideal (𝓞 K)) ∧ (47:𝓞 K) ∉ (P:Ideal (𝓞 K)) ∧
  (radicand v:𝓞 K) ∉ (P:Ideal (𝓞 K)) ∧
  ∃ p f : ℕ, p.Prime ∧ (p:𝓞 K) ∈ (P:Ideal (𝓞 K)) ∧
    absNorm (P:Ideal (𝓞 K)) = p^f ∧ (f=1 ∨ f=2 ∨ f=23) ∧
    (∀ d : ℕ, 47 ∣ p^d-1 → f ∣ d*47) ∧
    ((p^f-1).Coprime 47 → f ∣ 1) ∧ possible v p (p^f)

theorem Obstruction.candidate (h : Obstruction P)
    (hd : Module.finrank ℚ K = 47) {b : 𝓞 K} (hx : b^47 = radicand v)
    (h47 : (47:𝓞 K) ∉ (P:Ideal (𝓞 K))) (hr : (radicand v:𝓞 K) ∉ (P:Ideal (𝓞 K))) :
    Candidate v P := by
  obtain ⟨p,f,hp,hm,hlo,hhi,he⟩ := h.norm_power hd
  obtain ⟨hdeg,hcop,hpos⟩ := h.degree hd hx hm hp h47 hr he
  refine ⟨h.prime,h47,hr,p,f,hp,hm,he,?_,hdeg,hcop,hpos⟩
  have hn : p ≠ 47 := by rintro rfl;exact h47 (by simpa using hm)
  have hf := hdeg 46 (fermat hp hn)
  clear hdeg hcop hpos
  interval_cases f <;> omega

/-- A relation can use any square multiplier and a strictly smaller cofactor. -/
def Relation (P : (Ideal (𝓞 K))⁰) : Prop :=
  IsSquare (ClassGroup.mk0 P) ∨
    ∃ (J : (Ideal (𝓞 K))⁰) (a : 𝓞 K), a ≠ 0 ∧
      a ∈ (P:Ideal (𝓞 K)) * (J:Ideal (𝓞 K))^2 ∧
      (Algebra.norm ℤ a).natAbs < absNorm (P:Ideal (𝓞 K))^2 * absNorm (J:Ideal (𝓞 K))^2

theorem Obstruction.excludes (h : Obstruction P) (hr : Relation P) : False := by
  rcases hr with hs | ⟨J,a,ha,hm,hlt⟩
  · exact h.bad hs
  · exact hlt.not_ge (h.norm_lower J a ha hm)

end Fermat547.Certificate

namespace Fermat547.Certificate
open NumberField Ideal
open scoped nonZeroDivisors

/-- The finite set of possible nonlinear prime norms below the analytic cutoff. -/
def highNorm (q : ℕ) : Prop :=
  q = 281^2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem small_form {K : Type*} [Field K] [NumberField K] {v : ℕ}
    {P : (Ideal (𝓞 K))⁰} (hc : Candidate v P)
    (hle : absNorm (P:Ideal (𝓞 K)) ≤ 300000) :
    (absNorm (P:Ideal (𝓞 K))).Prime ∨ highNorm (absNorm (P:Ideal (𝓞 K))) := by
  obtain ⟨_,_,hr,p,f,hp,hm,hn,hf,hdeg,hcop,_⟩ := hc
  rw [hn] at hle ⊢
  rcases hf with rfl|hf
  · left
    rwa [pow_one]
  right
  have h1 : ¬ 47 ∣ p-1 := by
    intro he
    have hh := hdeg 1 (by simpa using he)
    rcases hf with rfl|rfl <;> revert hh <;> decide
  have hh : 47 ∣ p^f-1 := by
    by_contra h
    have hh := hcop (((by decide : Nat.Prime 47).coprime_iff_not_dvd.mpr h).symm)
    rcases hf with rfl|rfl <;> revert hh <;> decide
  rcases hf with rfl|rfl
  · have hl : p < 548 := by
      by_contra! h
      exact (show 300000 < 548^2 by decide).not_ge ((Nat.pow_le_pow_left h 2).trans hle)
    have test : ∀ i : Fin 548, let t := i.val
        47 ∣ t^2-1 → ¬47 ∣ t-1 → t.Prime → highNorm (t^2) := by
      unfold highNorm
      decide +kernel
    exact test ⟨p,hl⟩ hh h1 hp
  · exact False.elim ((show 300000 < 2^23 by decide).not_ge ((Nat.pow_le_pow_left hp.two_le 23).trans hle))

end Fermat547.Certificate
