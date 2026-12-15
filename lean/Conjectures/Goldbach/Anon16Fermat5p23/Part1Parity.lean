import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p11.Part029
import Conjectures.Goldbach.Anon16Fermat5p11.Part028
import Conjectures.Goldbach.Anon16Fermat5p11.Part010

/- The field of the ramified curve and the local square test.
   Adapted from bangbangcow's Anon16Fermat5p11 Parts 001 and 002. -/
noncomputable section
namespace Fermat523.D23
open Polynomial NumberField

abbrev f : ℚ[X] := X^23 - C (-(5^41/4))

theorem irreducible_twisted :
    Irreducible (X^23 - C (-(5^41/4)) : ℚ[X]) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 23)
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
    padicValRat.div (by norm_num : (5:ℚ)^41 ≠ 0) (by norm_num : (4:ℚ) ≠ 0),
    padicValRat.pow, hfive, hfour] at hval
  norm_num at hval
  omega


instance fieldFact : Fact (Irreducible f) := ⟨irreducible_twisted⟩
abbrev K := AdjoinRoot f
abbrev θ : K := AdjoinRoot.root f

theorem monic_f : f.Monic := monic_X_pow_sub_C _ (by decide)
theorem deg_f : f.natDegree = 23 := natDegree_X_pow_sub_C _
theorem field_degree : Module.finrank ℚ K = 23 :=
  (AdjoinRoot.powerBasis monic_f.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim monic_f.ne_zero).trans deg_f)

theorem theta_eq : θ^23 = -(5^41/4) := by
  have h := AdjoinRoot.mk_self (f := f)
  change AdjoinRoot.mk f (X^23 - C (-(5^41/4))) = 0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

def beta : K := 2*5^14*(-θ/125)^11

theorem beta_pow : beta^23 = 2*5^14 := by
  rw [beta,mul_pow,←pow_mul,mul_comm 11 23,pow_mul,div_pow,
    Odd.neg_pow (by decide : Odd 23),theta_eq]
  norm_num

def lambda : 𝓞 K :=
  ⟨beta, by
    apply IsIntegral.of_pow (n:=23) (by decide)
    rw [beta_pow]
    exact (isIntegral_natCast 2).mul ((isIntegral_natCast 5).pow _)⟩

theorem lambda_pow : lambda^23 = 2*5^14 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,
    map_pow,map_mul,map_ofNat,map_pow,map_ofNat]
  exact beta_pow

theorem lambda_theta : (lambda:K)^2*θ = -125 := by
  change beta^2*θ = -125
  rw [beta,mul_pow,←pow_mul,div_pow,Even.neg_pow (by decide : Even (11*2))]
  linear_combination ((2*5^14:K)^2/125^(11*2))*theta_eq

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

theorem Gap.no_square [IsDomain R] (h : Gap b r z) (hb : Prime b) (he : b^23 ∣ 2)
    (hr : r < 23) (x : R) : z ≠ x^2 := by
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

theorem Gap.unique [IsDomain R] (h : Gap b r z) (h' : Gap b s z) (hb : Prime b) (he : b^23 ∣ 2)
    (hr : r < 23) (hs : s < 23) : r = s := by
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


end Fermat523.D23
end

/- The valuation selector and resultant argument adapt Anon16Fermat5p11 Parts 009, 029.
   At the exponent prime we use total ramification of ideals. -/
namespace F523Good
open F511Good

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation E Γ) {x t y c q : E}

def pick (x y q : E) : E := (y*(1-q)^2+q^2)/(1+q*(q-1)*x^11)

theorem near_case (hx : v x ≤ 1) (hy : v y < 1) (hq : v q ≤ v y ^ 2) :
    v (pick x y q) = v y := by
  have hq1 : v q ≤ v y := hq.trans (by rw [pow_two];exact mul_le_of_le_one_right zero_le hy.le)
  have hq2 := hq1.trans_lt hy
  have he : v (q-1) = 1 := by rw [v.map_sub_eq_of_lt_right (by rwa [v.map_one]),v.map_one]
  have hden : v (1+q*(q-1)*x^11) = 1 := by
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
  have hden : v (1+q*(q-1)*x^11)=1 := by
    rw [v.map_add_eq_of_lt_left,v.map_one]
    rw [v.map_mul,v.map_mul,hq,one_mul,v.map_pow,v.map_one]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans_lt hu
  rw [pick,v.map_div,hden,div_one,v.map_add_eq_of_lt_right,v.map_pow,hq,one_pow]
  rw [v.map_mul,v.map_pow,v.map_pow,hq,one_pow,v.map_sub_swap]
  exact (mul_le_of_le_one_left zero_le hy).trans_lt (pow_lt_one₀ zero_le hu (by decide))

theorem far_case (hx : 1 < v x) (hy : 1 < v y) (hq : 1 < v q) :
    v (pick x y q) = v y / v x^11 := by
  have he : v (q-1) = v q := by rw [v.map_sub_eq_of_lt_left (by rwa [v.map_one])]
  have hden : v (1+q*(q-1)*x^11) = v q ^ 2 * v x ^ 11 := by
    rw [v.map_add_eq_of_lt_right,v.map_mul,v.map_mul,he,pow_two,v.map_pow]
    rw [v.map_one,v.map_mul,v.map_mul,he,v.map_pow]
    exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hq hq.le)
      (one_le_pow₀ hx.le)
  have hn : v (y*(1-q)^2)=v y * v q ^ 2 := by rw [v.map_mul,v.map_pow,v.map_sub_swap,he]
  rw [pick,v.map_div,hden,v.map_add_eq_of_lt_left,hn,mul_comm (v q^2),mul_div_mul_right]
  · exact (pow_pos (zero_lt_one.trans hq) _).ne'
  · rw [hn,v.map_pow]
    exact lt_mul_of_one_lt_left (pow_pos (zero_lt_one.trans hq) _) hy

theorem pick_parity (h23 : v (23:E) = 1) (ht : v t = 1) (hc : v c = 1)
    (he : y ^ 2 = c * (x^23 - t^23)) {n : ℕ} (hn : 0 < n)
    (hunit : v (x-t) = 1 → v ((x-t)^n-1) < 1) :
    v (x-t) = v (pick x y ((x-t)^n)) ^ 2 := by
  have hv := congrArg v he
  rw [v.map_pow,v.map_mul,hc,one_mul] at hv
  rcases lt_trichotomy (v (x-t)) 1 with h|h|h
  · have hx : v x = 1 := (v.map_eq_of_sub_lt (ht ▸ h : v (x-t) < v t)).trans ht
    rw [← geom_sum₂_mul,v.map_mul,slope v (n:=23) (by simpa using h23) ht h,one_mul] at hv
    have hy : v y < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [hv,one_pow];exact h)
    rw [near_case v hx.le hy,hv]
    rw [v.map_pow,hv]
    exact (pow_le_pow_of_le_one zero_le h.le hn).trans_eq (pow_one _)
  · have hx : v x ≤ 1 := by
      simpa only [sub_add_cancel] using v.map_add_le h.le ht.le
    have hy : v y ≤ 1 := by
      by_contra! hg
      have h1 : v (x^23-t^23) ≤ 1 := v.map_sub_le (by rw [v.map_pow];exact pow_le_one₀ zero_le hx)
        (by rw [v.map_pow,ht,one_pow])
      exact (one_lt_pow₀ hg (by decide : 2 ≠ 0)).not_ge (hv.trans_le h1)
    rw [unit_case v hx hy (by rw [v.map_pow,h,one_pow]) (hunit h),h,one_pow]
  · have hx : 1 < v x := by
      by_contra! hw
      exact h.not_ge (v.map_sub_le hw ht.le)
    have hgt : v (t^23) < v (x^23) := by
      rw [v.map_pow,v.map_pow,ht,one_pow]
      exact one_lt_pow₀ hx (by decide)
    rw [v.map_sub_eq_of_lt_left hgt,v.map_pow] at hv
    have hy : 1 < v y := lt_of_pow_lt_pow_left₀ 2 zero_le
      (by rw [hv,one_pow]; exact one_lt_pow₀ hx (by decide))
    rw [far_case v hx hy (by rw [v.map_pow];exact one_lt_pow₀ h hn.ne'),
      v.map_sub_eq_of_lt_left (ht.trans_lt hx),div_pow,hv,← pow_mul]
    rw [show v x ^ 23 = v x * v x ^ (11*2) by rw [mul_comm,←pow_succ],
      mul_div_cancel_right₀ _ (pow_pos (zero_lt_one.trans hx) _).ne']

noncomputable section
open NumberField IsDedekindDomain Polynomial
open scoped NumberField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {A B : K[X]}

def top (B : K[X]) (t : K) (n : ℕ) :=
  B * (1 - (X-C t)^n)^2 + ((X-C t)^n)^2

def bot (t : K) (n : ℕ) :=
  1 + (X-C t)^n * ((X-C t)^n - 1) * X^11

theorem pick_prod (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (t : K) (B : K[X]) (n : ℕ) :
    algebraMap K L (A.resultant (top B t n) / A.resultant (bot t n)) =
      ((A.map (algebraMap K L)).roots.map (fun x =>
        pick x (aeval x B) ((x-algebraMap K L t)^n))).prod := by
  rw [map_div₀,resultant_prod hm hs,resultant_prod hm hs,← Multiset.prod_map_div]
  simp only [pick,top,bot,map_add,map_one,map_mul,map_pow,map_sub,aeval_X,aeval_C]

theorem root_eq {x : L} {t c : K}
    (hdiv : A ∣ C c * (X^23-C (t^23)) - B^2)
    (hx : x ∈ (A.map (algebraMap K L)).roots) :
    aeval x B ^ 2 = algebraMap K L c * (x^23-(algebraMap K L t)^23) := by
  have ha : aeval x A = 0 := by rw [←eval_map_algebraMap]; exact isRoot_of_mem_roots hx
  obtain ⟨g,hg⟩ := hdiv
  have h := congrArg (aeval x) hg
  rw [map_sub,map_mul,aeval_C,map_sub,map_pow,aeval_X,aeval_C,map_pow,map_pow,map_mul,
    ha,zero_mul] at h
  exact (sub_eq_zero.mp h).symm

variable [NumberField K] [NumberField L] (v : HeightOneSpectrum (𝓞 K))
  (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

include w in
theorem parity_splits {t c : K} (h23 : v.valuation K (23:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (hdiv : A ∣ C c * (X^23-C (t^23)) - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  obtain ⟨n,hn,hpow⟩ := common_exponent w
  refine ⟨A.resultant (top B t n) / A.resultant (bot t n), ?_⟩
  rw [←map_pow]
  apply restrict_eq v w
  rw [signed_prod hm hs,map_pow,pick_prod hm hs,map_pow]
  apply product_parity
  intro x hx
  exact pick_parity (w.valuation L) (by simpa only [map_ofNat] using extend_unit v w h23)
    (extend_unit v w ht) (extend_unit v w hc) (root_eq hdiv hx) hn (hpow _)

theorem parity {t c : K} (h23 : v.valuation K (23:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hdiv : A ∣ C c * (X^23-C (t^23)) - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  let M := A.SplittingField
  let _ : NumberField M := NumberField.of_module_finite K M
  obtain ⟨P,hP,hL⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral v.asIdeal (S:=𝓞 M)
  let u : HeightOneSpectrum (𝓞 M) := ⟨P,hP.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  let _ : u.asIdeal.LiesOver v.asIdeal := hL
  exact parity_splits v u h23 ht hc hm (SplittingField.splits A) hdiv

variable {F : ℚ[X]} [Fact (Irreducible F)]

theorem twist_equality (hf : F = X^23-C (-(5^23/4))) :
    (AdjoinRoot.root F)^23 = -(5^23/4) := by
  have h := (congrArg (AdjoinRoot.mk F) hf.symm).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

theorem c23_good (hf : F = X^23-C (-(5^23/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (230:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  let t : K := AdjoinRoot.root F
  have hu (a : 𝓞 K) (h : a ∣ 230) :
      v.valuation K (algebraMap (𝓞 K) K a) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr (fun h' => hv (v.asIdeal.mem_of_dvd h h'))
  have h2 : v.valuation K 2 = 1 := by simpa only [map_ofNat] using hu 2 ⟨115,by ring⟩
  have h5 : v.valuation K 5 = 1 := by simpa only [map_ofNat] using hu 5 ⟨46,by ring⟩
  have h23 : v.valuation K 23 = 1 := by simpa only [map_ofNat] using hu 23 ⟨10,by ring⟩
  have heq : t^23 = -(5^23/4:K) := twist_equality hf
  have ht : v.valuation K t = 1 := by
    have he : (v.valuation K t)^23 = 1 := by
      rw [←map_pow,heq,(v.valuation K).map_neg,(v.valuation K).map_div,
        show (4:K) = 2^2 by ring,map_pow,map_pow,h5,h2,one_pow,one_pow,div_one]
    rcases lt_trichotomy (v.valuation K t) 1 with h|h|h
    · exact False.elim ((pow_lt_one₀ zero_le h (by decide : 23 ≠ 0)).ne he)
    · exact h
    · exact False.elim ((one_lt_pow₀ h (by decide : 23 ≠ 0)).ne he.symm)
  let ι := algebraMap ℚ K
  have h : A.map ι ∣ C (1:K) * (X^23-C (t^23)) - (V.map ι)^2 := by
    rw [hf] at hp
    have h' := Polynomial.map_dvd ι hp
    rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_pow,map_X,map_C,map_neg,map_div₀,map_pow,map_ofNat,map_ofNat] at h'
    rw [heq,C_1,one_mul]
    exact h'
  obtain ⟨z,hz⟩ := parity v h23 ht (map_one _) (ha.map ι) h
  rw [natDegree_map_eq_of_injective ι.injective,eval_map_algebraMap] at hz
  refine ⟨z,?_⟩
  rw [map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  exact hz
end
end F523Good

noncomputable section
namespace F523Good
open NumberField IsDedekindDomain Polynomial F511SinglePrime
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} (v : HeightOneSpectrum (𝓞 K))

theorem total (hd : Module.finrank ℚ K = 23) (hp : p.Prime)
    (hr : (p : 𝓞 K) ∈ v.asIdeal^23) :
    Ideal.absNorm v.asIdeal = p ∧ Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 23 := by
  have hs : (Ideal.span {(p : 𝓞 K)}).absNorm = p ^ 23 := by
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,hd]
  obtain ⟨J,hJ⟩ := Ideal.dvd_span_singleton.mpr hr
  rw [hJ,map_mul,map_pow] at hs
  have hnp : v.asIdeal.absNorm ∣ p := by
    apply (Nat.pow_dvd_pow_iff (by decide : 23 ≠ 0)).mp
    exact ⟨J.absNorm,hs.symm⟩
  have hv : v.asIdeal.absNorm = p :=
    ((Nat.dvd_prime hp).mp hnp).resolve_left (mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top)
  rw [hv] at hs
  have h1 : J.absNorm = 1 :=
    mul_left_cancel₀ (pow_ne_zero 23 hp.ne_zero) (hs.trans (mul_one _).symm)
  exact ⟨hv,by rw [hJ, Ideal.absNorm_eq_one_iff.mp h1, ← Ideal.one_eq_top, mul_one]⟩

set_option maxRecDepth 4096 in
theorem ideal_norm_value (hp : p.Prime) (hn : v.asIdeal.absNorm = p)
    (ht : Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 23) (a : 𝓞 K) (ha : a ≠ 0) :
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
    have hle : v.asIdeal^23 ≤ P :=
      ht ▸ (Ideal.span_singleton_le_iff_mem _).mpr hmem
    have hEq : v.asIdeal = P :=
      v.isMaximal.eq_of_le hm.ne_top (by
        intro x hx
        have hx23 := Ideal.pow_mem_pow (I:=v.asIdeal) (x:=x) hx 23
        exact hm.isPrime.mem_of_pow_mem 23 (hle hx23))
    exact hnd (hEq ▸ hd)
  have hJnorm := congrArg Ideal.absNorm hJ
  rw [Ideal.absNorm_span_singleton, map_mul, map_pow, hn] at hJnorm
  rw [hJnorm,
    Nat.multiplicity_mul (pow_ne_zero _ hp.ne_zero) (mt Ideal.absNorm_eq_zero_iff.mp hJ0),
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hu, add_zero]

theorem total_int_value (hp : p.Prime) (hn : v.asIdeal.absNorm = p)
    (ht : Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 23)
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
    (ht : Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 23)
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


theorem total_parity (hd : Module.finrank ℚ K = 23) (hp : p.Prime)
    (hr : (p : 𝓞 K) ∈ v.asIdeal^23) (x : K) (h : IsSquare (Algebra.norm ℚ x)) :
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

set_option maxHeartbeats 1200000 in
theorem shifted_identity {R : Type*} [CommRing R] {t : R} (ht : (t+2)^23 = 2) :
    ∃ g : R, t^23 = -23 * (364722 + t*g) := by
  refine ⟨4194304 + 23068672*t + 80740352*t^2 + 201850880*t^3 + 383516672*t^4 +
    575275008*t^5 + 698548224*t^6 + 698548224*t^7 + 582123520*t^8 + 407486464*t^9 +
    240787456*t^10 + 120393728*t^11 + 50935808*t^12 + 18191360*t^13 + 5457408*t^14 +
    1364352*t^15 + 280896*t^16 + 46816*t^17 + 6160*t^18 + 616*t^19 + 44*t^20 + 2*t^21,
    ?_⟩
  linear_combination ht

set_option maxRecDepth 4096 in
theorem prime_mem_power {R : Type*} [CommRing R] {P : Ideal R} (hP : P.IsPrime)
    {b : R} (hb : b^23 = 2) (h23 : (23:R) ∈ P) : (23:R) ∈ P^23 := by
  let t := b-2
  obtain ⟨g,hg⟩ := shifted_identity (t:=t) (by rw [show t+2=b by simp [t],hb])
  have ht : t ∈ P := by
    apply hP.mem_of_pow_mem 23
    rw [hg]
    exact P.mul_mem_right _ (P.neg_mem h23)
  let c := 31715*23 + 2*t*g
  have hc : c ∈ P :=
    P.add_mem (P.mul_mem_left _ h23) (P.mul_mem_right _ (P.mul_mem_left _ ht))
  have hr : (23:R) = 23*c + 2*t^23 := by
    unfold c
    rw [hg]
    ring
  have aux (n : ℕ) (hn : n ≤ 23) : (23:R) ∈ P^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hmul : (23:R)*c ∈ P^(n+1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih (by omega)) hc
      have hpow := Ideal.pow_mem_pow (I:=P) ht 23
      rw [hr]
      exact (P^(n+1)).add_mem hmul ((P^(n+1)).mul_mem_left _ (Ideal.pow_le_pow_right hn hpow))
  exact aux 23 le_rfl

theorem twist_to_pure {x : K} (hx : x^23 = -(5^23/4)) :
    (-2 * x^11 / 5^11)^23 = 2 := by
  rw [div_pow,mul_pow,←pow_mul,mul_comm 11 23,pow_mul,hx]
  norm_num

theorem integral_generator {R : Type*} [CommRing R] {x : R} (hx : x^23=2) :
    IsIntegral ℤ x := by
  refine IsIntegral.of_pow (n:=23) (by decide) ?_
  rw [hx]
  exact isIntegral_natCast 2

variable {F : ℚ[X]} [Fact (Irreducible F)]

set_option maxRecDepth 4096 in
theorem c23_parity_except_five (hf : F = X^23-C (-(5^23/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (5:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  by_cases h : (230:𝓞 K) ∈ v.asIdeal
  · have hm : F.Monic := by rw [hf]; monicity!
    have hd : Module.finrank ℚ K = 23 := by
      have hdeg : F.natDegree = 23 := by rw [hf,natDegree_X_pow_sub_C]
      exact (AdjoinRoot.powerBasis hm.ne_zero).finrank.trans
        ((AdjoinRoot.powerBasis_dim hm.ne_zero).trans hdeg)
    have hn := F511Norm.signed_norm_square hm ha hp
    have hβ := twist_to_pure (twist_equality hf)
    let b : 𝓞 K := ⟨_,integral_generator hβ⟩
    have hb : b^23 = 2 := by
      apply RingOfIntegers.ext
      rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
      exact hβ
    rw [show (230:𝓞 K) = 2*(5*23) by ring] at h
    rcases v.isPrime.mem_or_mem h with h2|hrest
    · have hbm := v.isPrime.mem_of_pow_mem 23 (hb.symm ▸ h2 : b^23 ∈ v.asIdeal)
      have hmem : (2:𝓞 K) ∈ v.asIdeal^23 := by
        rw [← hb]
        exact Ideal.pow_mem_pow hbm 23
      exact total_parity v hd (by decide : Nat.Prime 2) hmem _ hn
    rcases v.isPrime.mem_or_mem hrest with h5|h23
    · exact (hv h5).elim
    · exact total_parity v hd (by decide : Nat.Prime 23)
        (prime_mem_power v.isPrime hb h23) _ hn
  · exact c23_good hf ha hp v h

end F523Good
end

/- At 2 use a root of X^23−2*5^14. At 5 and 23 use a root of X^23−160,
   shifting by one at 23. Each of these local generators gives total
   ramification, so the signed norm controls parity at the bad primes. -/
noncomputable section
namespace Fermat523.D23
open NumberField IsDedekindDomain Polynomial
open scoped NumberField

section
variable {R : Type*} [CommRing R] {P : Ideal R}

set_option maxRecDepth 4096 in
theorem ramify {p t c k : R} (ht : t ∈ P) (hc : c ∈ P)
    (hr : p = p*c + k*t^23) : p ∈ P^23 := by
  have aux (n : ℕ) (hn : n ≤ 23) : p ∈ P^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hmul : p*c ∈ P^(n+1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih (by omega)) hc
      have hpow := Ideal.pow_mem_pow (I:=P) ht 23
      rw [hr]
      exact (P^(n+1)).add_mem hmul ((P^(n+1)).mul_mem_left _ (Ideal.pow_le_pow_right hn hpow))
  exact aux 23 le_rfl

set_option maxRecDepth 4096 in
theorem ramify_two {b : R} (hb : b^23 = 2*5^14) (hP : P.IsPrime)
    (h : (2:R) ∈ P) : (2:R) ∈ P^23 := by
  have ht : b ∈ P := hP.mem_of_pow_mem 23 (by rw [hb];exact P.mul_mem_right _ h)
  apply ramify (k:=1) ht (P.mul_mem_left (-3051757812) h)
  rw [hb]
  ring

set_option maxRecDepth 4096 in
theorem ramify_five {b : R} (hb : b^23 = 160) (hP : P.IsPrime)
    (h : (5:R) ∈ P) : (5:R) ∈ P^23 := by
  have ht : b ∈ P := hP.mem_of_pow_mem 23 (by
    rw [hb,show (160:R) = 5*32 by ring];exact P.mul_mem_right _ h)
  apply ramify (k:=3) ht (P.mul_mem_left (-19) h)
  rw [hb]
  ring

set_option maxHeartbeats 1200000 in
theorem shifted_160 {t : R} (ht : (t-1)^23 = 160) :
    ∃ g : R, t^23 = 23 * (7 - t*g) := by
  refine ⟨1 - 11*t + 77*t^2 - 385*t^3 + 1463*t^4 - 4389*t^5 + 10659*t^6 -
    21318*t^7 + 35530*t^8 - 49742*t^9 + 58786*t^10 - 58786*t^11 +
    49742*t^12 - 35530*t^13 + 21318*t^14 - 10659*t^15 + 4389*t^16 -
    1463*t^17 + 385*t^18 - 77*t^19 + 11*t^20 - t^21, ?_⟩
  linear_combination ht

set_option maxRecDepth 4096 in
theorem ramify_twenty_three {b : R} (hb : b^23 = 160) (hP : P.IsPrime)
    (h : (23:R) ∈ P) : (23:R) ∈ P^23 := by
  let t := b+1
  obtain ⟨g,hg⟩ := shifted_160 (t:=t) (by rw [show t-1=b by simp [t],hb])
  have ht : t ∈ P := hP.mem_of_pow_mem 23 (by rw [hg];exact P.mul_mem_right _ h)
  have hc : -3*23 + 10*t*g ∈ P :=
    P.add_mem (P.mul_mem_left _ h) (P.mul_mem_right _ (P.mul_mem_left _ ht))
  apply ramify (k:=10) ht hc
  rw [hg]
  ring

end

variable {F : ℚ[X]} [Fact (Irreducible F)]

theorem twist_equality (hf : F = X^23-C (-(5^41/4))) :
    (AdjoinRoot.root F)^23 = -(5^41/4) := by
  have h := (congrArg (AdjoinRoot.mk F) hf.symm).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

theorem d23_good (hf : F = X^23-C (-(5^41/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (230:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  let t : K := AdjoinRoot.root F
  have hu (a : 𝓞 K) (h : a ∣ 230) :
      v.valuation K (algebraMap (𝓞 K) K a) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr (fun h' => hv (v.asIdeal.mem_of_dvd h h'))
  have h2 : v.valuation K 2 = 1 := by simpa only [map_ofNat] using hu 2 ⟨115,by ring⟩
  have h5 : v.valuation K 5 = 1 := by simpa only [map_ofNat] using hu 5 ⟨46,by ring⟩
  have h23 : v.valuation K 23 = 1 := by simpa only [map_ofNat] using hu 23 ⟨10,by ring⟩
  have heq : t^23 = -(5^41/4:K) := twist_equality hf
  have ht : v.valuation K t = 1 := by
    have he : (v.valuation K t)^23 = 1 := by
      rw [←map_pow,heq,(v.valuation K).map_neg,(v.valuation K).map_div,
        show (4:K) = 2^2 by ring,map_pow,map_pow,h5,h2,one_pow,one_pow,div_one]
    rcases lt_trichotomy (v.valuation K t) 1 with h|h|h
    · exact False.elim ((pow_lt_one₀ zero_le h (by decide : 23 ≠ 0)).ne he)
    · exact h
    · exact False.elim ((one_lt_pow₀ h (by decide : 23 ≠ 0)).ne he.symm)
  let ι := algebraMap ℚ K
  have h : A.map ι ∣ C (1:K) * (X^23-C (t^23)) - (V.map ι)^2 := by
    rw [hf] at hp
    have h' := Polynomial.map_dvd ι hp
    rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_pow,map_X,map_C,map_neg,map_div₀,map_pow,map_ofNat,map_ofNat] at h'
    rw [heq,C_1,one_mul]
    exact h'
  obtain ⟨z,hz⟩ := F523Good.parity v h23 ht (map_one _) (ha.map ι) h
  rw [natDegree_map_eq_of_injective ι.injective,eval_map_algebraMap] at hz
  refine ⟨z,?_⟩
  rw [map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  exact hz

theorem norm_square {A V : ℚ[X]} (ha : A.Monic) (hp : A ∣ f-V^2) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.mk f ((-1)^A.natDegree*A))) :=
  F511Norm.signed_norm_square monic_f ha hp

theorem generator_160 : ∃ b : 𝓞 K, b^23 = 160 := by
  let x := beta^5 / 5^3
  have hx : x^23 = 160 := by
    rw [show x=beta^5/5^3 from rfl,div_pow,←pow_mul,mul_comm 5 23,pow_mul,beta_pow]
    norm_num
  have hxint : IsIntegral ℤ x := by
    apply IsIntegral.of_pow (n:=23) (by decide)
    rw [hx]
    exact isIntegral_natCast 160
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
  by_cases h : (230:𝓞 K) ∈ v.asIdeal
  · have hn := norm_square ha hp
    rw [show (230:𝓞 K) = 2*(5*23) by ring] at h
    rcases v.isPrime.mem_or_mem h with h2|hrest
    · exact F523Good.total_parity v field_degree (by decide : Nat.Prime 2)
        (ramify_two lambda_pow v.isPrime h2) _ hn
    obtain ⟨b,hb⟩ := generator_160
    rcases v.isPrime.mem_or_mem hrest with h5|h23
    · exact F523Good.total_parity v field_degree (by decide : Nat.Prime 5)
        (ramify_five hb v.isPrime h5) _ hn
    · exact F523Good.total_parity v field_degree (by decide : Nat.Prime 23)
        (ramify_twenty_three hb v.isPrime h23) _ hn
  · exact d23_good (F:=f) rfl ha hp v h

end Fermat523.D23
end

noncomputable section
namespace Fermat523.D23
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
  have ht : Ideal.span {(2 : 𝓞 K)} = v.asIdeal^23 :=
    (F523Good.total v field_degree (by decide : Nat.Prime 2)
      (ramify_two lambda_pow v.isPrime hv2)).2
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal D]
  apply le_antisymm
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply Ideal.mem_map_of_mem
    apply v.isPrime.mem_of_pow_mem 23
    rw [lambda_pow]
    exact v.asIdeal.mul_mem_right _ hv2
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change φ x ∈ Ideal.span {φ lambda}
    rw [Ideal.mem_span_singleton]
    have hx23 : x^23 ∈ v.asIdeal^23 := Ideal.pow_mem_pow hx 23
    rw [←ht,Ideal.mem_span_singleton] at hx23
    have h := map_dvd φ hx23
    rw [map_pow,map_ofNat] at h
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 23 ≠ 0)).mp
    rw [←map_pow,lambda_pow,map_mul,map_ofNat,map_pow,map_ofNat]
    simpa only [mul_one] using mul_dvd_mul h (show (5:D)^14 ∣ 1 from ((five_unit v hv2).pow 14).dvd)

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

end Fermat523.D23
end
