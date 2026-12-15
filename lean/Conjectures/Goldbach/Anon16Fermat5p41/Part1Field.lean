import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p11.Part029
import Conjectures.Goldbach.Anon16Fermat5p11.Part028
import Conjectures.Goldbach.Anon16Fermat5p11.Part010

/- The field of the ramified curve and the local square test.
   Adapted from bangbangcow's Anon16Fermat5p11 Parts 001 and 002. -/
noncomputable section
namespace Fermat541.D41
open Polynomial NumberField

abbrev f : ℚ[X] := X^41 - C (-(5^77/4))

theorem irreducible_twisted :
    Irreducible (X^41 - C (-(5^77/4)) : ℚ[X]) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 41)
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
    padicValRat.div (by norm_num : (5:ℚ)^77 ≠ 0) (by norm_num : (4:ℚ) ≠ 0),
    padicValRat.pow, hfive, hfour] at hval
  norm_num at hval
  omega


instance fieldFact : Fact (Irreducible f) := ⟨irreducible_twisted⟩
abbrev K := AdjoinRoot f
abbrev θ : K := AdjoinRoot.root f

theorem monic_f : f.Monic := monic_X_pow_sub_C _ (by decide)
theorem deg_f : f.natDegree = 41 := natDegree_X_pow_sub_C _
theorem field_degree : Module.finrank ℚ K = 41 :=
  (AdjoinRoot.powerBasis monic_f.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim monic_f.ne_zero).trans deg_f)

theorem theta_eq : θ^41 = -(5^77/4) := by
  have h := AdjoinRoot.mk_self (f := f)
  change AdjoinRoot.mk f (X^41 - C (-(5^77/4))) = 0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

def beta : K := 2*5^23*(-θ/125)^20

theorem beta_pow : beta^41 = 2*5^23 := by
  rw [beta,mul_pow,←pow_mul,mul_comm 20 41,pow_mul,div_pow,
    Odd.neg_pow (by decide : Odd 41),theta_eq]
  norm_num

def lambda : 𝓞 K :=
  ⟨beta, by
    apply IsIntegral.of_pow (n:=41) (by decide)
    rw [beta_pow]
    exact (isIntegral_natCast 2).mul ((isIntegral_natCast 5).pow _)⟩

theorem lambda_pow : lambda^41 = 2*5^23 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,
    map_pow,map_mul,map_ofNat,map_pow,map_ofNat]
  exact beta_pow

theorem lambda_theta : (lambda:K)^2*θ = -125 := by
  change beta^2*θ = -125
  rw [beta,mul_pow,←pow_mul,div_pow,Even.neg_pow (by decide : Even (20*2))]
  linear_combination ((2*5^23:K)^2/125^(20*2))*theta_eq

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

theorem Gap.no_square [IsDomain R] (h : Gap b r z) (hb : Prime b) (he : b^41 ∣ 2)
    (hr : r < 41) (x : R) : z ≠ x^2 := by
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

theorem Gap.unique [IsDomain R] (h : Gap b r z) (h' : Gap b s z) (hb : Prime b) (he : b^41 ∣ 2)
    (hr : r < 41) (hs : s < 41) : r = s := by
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


end Fermat541.D41
end

/- The valuation selector and resultant argument adapt Anon16Fermat5p11 Parts 009, 029.
   At the exponent prime we use total ramification of ideals. -/
namespace F541Good
open F511Good

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation E Γ) {x t y c q : E}

def pick (x y q : E) : E := (y*(1-q)^2+q^2)/(1+q*(q-1)*x^20)

theorem near_case (hx : v x ≤ 1) (hy : v y < 1) (hq : v q ≤ v y ^ 2) :
    v (pick x y q) = v y := by
  have hq1 : v q ≤ v y := hq.trans (by rw [pow_two];exact mul_le_of_le_one_right zero_le hy.le)
  have hq2 := hq1.trans_lt hy
  have he : v (q-1) = 1 := by rw [v.map_sub_eq_of_lt_right (by rwa [v.map_one]),v.map_one]
  have hden : v (1+q*(q-1)*x^20) = 1 := by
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
  have hden : v (1+q*(q-1)*x^20)=1 := by
    rw [v.map_add_eq_of_lt_left,v.map_one]
    rw [v.map_mul,v.map_mul,hq,one_mul,v.map_pow,v.map_one]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans_lt hu
  rw [pick,v.map_div,hden,div_one,v.map_add_eq_of_lt_right,v.map_pow,hq,one_pow]
  rw [v.map_mul,v.map_pow,v.map_pow,hq,one_pow,v.map_sub_swap]
  exact (mul_le_of_le_one_left zero_le hy).trans_lt (pow_lt_one₀ zero_le hu (by decide))

theorem far_case (hx : 1 < v x) (hy : 1 < v y) (hq : 1 < v q) :
    v (pick x y q) = v y / v x^20 := by
  have he : v (q-1) = v q := by rw [v.map_sub_eq_of_lt_left (by rwa [v.map_one])]
  have hden : v (1+q*(q-1)*x^20) = v q ^ 2 * v x ^ 20 := by
    rw [v.map_add_eq_of_lt_right,v.map_mul,v.map_mul,he,pow_two,v.map_pow]
    rw [v.map_one,v.map_mul,v.map_mul,he,v.map_pow]
    exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hq hq.le)
      (one_le_pow₀ hx.le)
  have hn : v (y*(1-q)^2)=v y * v q ^ 2 := by rw [v.map_mul,v.map_pow,v.map_sub_swap,he]
  rw [pick,v.map_div,hden,v.map_add_eq_of_lt_left,hn,mul_comm (v q^2),mul_div_mul_right]
  · exact (pow_pos (zero_lt_one.trans hq) _).ne'
  · rw [hn,v.map_pow]
    exact lt_mul_of_one_lt_left (pow_pos (zero_lt_one.trans hq) _) hy

theorem pick_parity (h41 : v (41:E) = 1) (ht : v t = 1) (hc : v c = 1)
    (he : y ^ 2 = c * (x^41 - t^41)) {n : ℕ} (hn : 0 < n)
    (hunit : v (x-t) = 1 → v ((x-t)^n-1) < 1) :
    v (x-t) = v (pick x y ((x-t)^n)) ^ 2 := by
  have hv := congrArg v he
  rw [v.map_pow,v.map_mul,hc,one_mul] at hv
  rcases lt_trichotomy (v (x-t)) 1 with h|h|h
  · have hx : v x = 1 := (v.map_eq_of_sub_lt (ht ▸ h : v (x-t) < v t)).trans ht
    rw [← geom_sum₂_mul,v.map_mul,slope v (n:=41) (by simpa using h41) ht h,one_mul] at hv
    have hy : v y < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [hv,one_pow];exact h)
    rw [near_case v hx.le hy,hv]
    rw [v.map_pow,hv]
    exact (pow_le_pow_of_le_one zero_le h.le hn).trans_eq (pow_one _)
  · have hx : v x ≤ 1 := by
      simpa only [sub_add_cancel] using v.map_add_le h.le ht.le
    have hy : v y ≤ 1 := by
      by_contra! hg
      have h1 : v (x^41-t^41) ≤ 1 := v.map_sub_le (by rw [v.map_pow];exact pow_le_one₀ zero_le hx)
        (by rw [v.map_pow,ht,one_pow])
      exact (one_lt_pow₀ hg (by decide : 2 ≠ 0)).not_ge (hv.trans_le h1)
    rw [unit_case v hx hy (by rw [v.map_pow,h,one_pow]) (hunit h),h,one_pow]
  · have hx : 1 < v x := by
      by_contra! hw
      exact h.not_ge (v.map_sub_le hw ht.le)
    have hgt : v (t^41) < v (x^41) := by
      rw [v.map_pow,v.map_pow,ht,one_pow]
      exact one_lt_pow₀ hx (by decide)
    rw [v.map_sub_eq_of_lt_left hgt,v.map_pow] at hv
    have hy : 1 < v y := lt_of_pow_lt_pow_left₀ 2 zero_le
      (by rw [hv,one_pow]; exact one_lt_pow₀ hx (by decide))
    rw [far_case v hx hy (by rw [v.map_pow];exact one_lt_pow₀ h hn.ne'),
      v.map_sub_eq_of_lt_left (ht.trans_lt hx),div_pow,hv,← pow_mul]
    rw [show v x ^ 41 = v x * v x ^ (20*2) by rw [mul_comm,←pow_succ],
      mul_div_cancel_right₀ _ (pow_pos (zero_lt_one.trans hx) _).ne']

noncomputable section
open NumberField IsDedekindDomain Polynomial
open scoped NumberField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {A B : K[X]}

def top (B : K[X]) (t : K) (n : ℕ) :=
  B * (1 - (X-C t)^n)^2 + ((X-C t)^n)^2

def bot (t : K) (n : ℕ) :=
  1 + (X-C t)^n * ((X-C t)^n - 1) * X^20

theorem pick_prod (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (t : K) (B : K[X]) (n : ℕ) :
    algebraMap K L (A.resultant (top B t n) / A.resultant (bot t n)) =
      ((A.map (algebraMap K L)).roots.map (fun x =>
        pick x (aeval x B) ((x-algebraMap K L t)^n))).prod := by
  rw [map_div₀,resultant_prod hm hs,resultant_prod hm hs,← Multiset.prod_map_div]
  simp only [pick,top,bot,map_add,map_one,map_mul,map_pow,map_sub,aeval_X,aeval_C]

theorem root_eq {x : L} {t c : K}
    (hdiv : A ∣ C c * (X^41-C (t^41)) - B^2)
    (hx : x ∈ (A.map (algebraMap K L)).roots) :
    aeval x B ^ 2 = algebraMap K L c * (x^41-(algebraMap K L t)^41) := by
  have ha : aeval x A = 0 := by rw [←eval_map_algebraMap]; exact isRoot_of_mem_roots hx
  obtain ⟨g,hg⟩ := hdiv
  have h := congrArg (aeval x) hg
  rw [map_sub,map_mul,aeval_C,map_sub,map_pow,aeval_X,aeval_C,map_pow,map_pow,map_mul,
    ha,zero_mul] at h
  exact (sub_eq_zero.mp h).symm

variable [NumberField K] [NumberField L] (v : HeightOneSpectrum (𝓞 K))
  (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

include w in
theorem parity_splits {t c : K} (h41 : v.valuation K (41:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (hdiv : A ∣ C c * (X^41-C (t^41)) - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  obtain ⟨n,hn,hpow⟩ := common_exponent w
  refine ⟨A.resultant (top B t n) / A.resultant (bot t n), ?_⟩
  rw [←map_pow]
  apply restrict_eq v w
  rw [signed_prod hm hs,map_pow,pick_prod hm hs,map_pow]
  apply product_parity
  intro x hx
  exact pick_parity (w.valuation L) (by simpa only [map_ofNat] using extend_unit v w h41)
    (extend_unit v w ht) (extend_unit v w hc) (root_eq hdiv hx) hn (hpow _)

theorem parity {t c : K} (h41 : v.valuation K (41:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hdiv : A ∣ C c * (X^41-C (t^41)) - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  let M := A.SplittingField
  let _ : NumberField M := NumberField.of_module_finite K M
  obtain ⟨P,hP,hL⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral v.asIdeal (S:=𝓞 M)
  let u : HeightOneSpectrum (𝓞 M) := ⟨P,hP.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  let _ : u.asIdeal.LiesOver v.asIdeal := hL
  exact parity_splits v u h41 ht hc hm (SplittingField.splits A) hdiv

variable {F : ℚ[X]} [Fact (Irreducible F)]

theorem twist_equality (hf : F = X^41-C (-(5^41/4))) :
    (AdjoinRoot.root F)^41 = -(5^41/4) := by
  have h := (congrArg (AdjoinRoot.mk F) hf.symm).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

theorem c41_good (hf : F = X^41-C (-(5^41/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (410:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  let t : K := AdjoinRoot.root F
  have hu (a : 𝓞 K) (h : a ∣ 410) :
      v.valuation K (algebraMap (𝓞 K) K a) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr (fun h' => hv (v.asIdeal.mem_of_dvd h h'))
  have h2 : v.valuation K 2 = 1 := by simpa only [map_ofNat] using hu 2 ⟨205,by ring⟩
  have h5 : v.valuation K 5 = 1 := by simpa only [map_ofNat] using hu 5 ⟨82,by ring⟩
  have h41 : v.valuation K 41 = 1 := by simpa only [map_ofNat] using hu 41 ⟨10,by ring⟩
  have heq : t^41 = -(5^41/4:K) := twist_equality hf
  have ht : v.valuation K t = 1 := by
    have he : (v.valuation K t)^41 = 1 := by
      rw [←map_pow,heq,(v.valuation K).map_neg,(v.valuation K).map_div,
        show (4:K) = 2^2 by ring,map_pow,map_pow,h5,h2,one_pow,one_pow,div_one]
    rcases lt_trichotomy (v.valuation K t) 1 with h|h|h
    · exact False.elim ((pow_lt_one₀ zero_le h (by decide : 41 ≠ 0)).ne he)
    · exact h
    · exact False.elim ((one_lt_pow₀ h (by decide : 41 ≠ 0)).ne he.symm)
  let ι := algebraMap ℚ K
  have h : A.map ι ∣ C (1:K) * (X^41-C (t^41)) - (V.map ι)^2 := by
    rw [hf] at hp
    have h' := Polynomial.map_dvd ι hp
    rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_pow,map_X,map_C,map_neg,map_div₀,map_pow,map_ofNat,map_ofNat] at h'
    rw [heq,C_1,one_mul]
    exact h'
  obtain ⟨z,hz⟩ := parity v h41 ht (map_one _) (ha.map ι) h
  rw [natDegree_map_eq_of_injective ι.injective,eval_map_algebraMap] at hz
  refine ⟨z,?_⟩
  rw [map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  exact hz
end
end F541Good

noncomputable section
namespace F541Good
open NumberField IsDedekindDomain Polynomial F511SinglePrime
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} (v : HeightOneSpectrum (𝓞 K))

theorem total (hd : Module.finrank ℚ K = 41) (hp : p.Prime)
    (hr : (p : 𝓞 K) ∈ v.asIdeal^41) :
    Ideal.absNorm v.asIdeal = p ∧ Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 41 := by
  have hs : (Ideal.span {(p : 𝓞 K)}).absNorm = p ^ 41 := by
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,hd]
  obtain ⟨J,hJ⟩ := Ideal.dvd_span_singleton.mpr hr
  rw [hJ,map_mul,map_pow] at hs
  have hnp : v.asIdeal.absNorm ∣ p := by
    apply (Nat.pow_dvd_pow_iff (by decide : 41 ≠ 0)).mp
    exact ⟨J.absNorm,hs.symm⟩
  have hv : v.asIdeal.absNorm = p :=
    ((Nat.dvd_prime hp).mp hnp).resolve_left (mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top)
  rw [hv] at hs
  have h1 : J.absNorm = 1 :=
    mul_left_cancel₀ (pow_ne_zero 41 hp.ne_zero) (hs.trans (mul_one _).symm)
  exact ⟨hv,by rw [hJ, Ideal.absNorm_eq_one_iff.mp h1, ← Ideal.one_eq_top, mul_one]⟩

set_option maxRecDepth 4096 in
theorem ideal_norm_value (hp : p.Prime) (hn : v.asIdeal.absNorm = p)
    (ht : Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 41) (a : 𝓞 K) (ha : a ≠ 0) :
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
    have hle : v.asIdeal^41 ≤ P :=
      ht ▸ (Ideal.span_singleton_le_iff_mem _).mpr hmem
    have hEq : v.asIdeal = P :=
      v.isMaximal.eq_of_le hm.ne_top (by
        intro x hx
        have hx41 := Ideal.pow_mem_pow (I:=v.asIdeal) (x:=x) hx 41
        exact hm.isPrime.mem_of_pow_mem 41 (hle hx41))
    exact hnd (hEq ▸ hd)
  have hJnorm := congrArg Ideal.absNorm hJ
  rw [Ideal.absNorm_span_singleton, map_mul, map_pow, hn] at hJnorm
  rw [hJnorm,
    Nat.multiplicity_mul (pow_ne_zero _ hp.ne_zero) (mt Ideal.absNorm_eq_zero_iff.mp hJ0),
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hu, add_zero]

theorem total_int_value (hp : p.Prime) (hn : v.asIdeal.absNorm = p)
    (ht : Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 41)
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
    (ht : Ideal.span {(p : 𝓞 K)} = v.asIdeal ^ 41)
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


theorem total_parity (hd : Module.finrank ℚ K = 41) (hp : p.Prime)
    (hr : (p : 𝓞 K) ∈ v.asIdeal^41) (x : K) (h : IsSquare (Algebra.norm ℚ x)) :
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

set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 1500000 in
theorem shifted_identity {R : Type*} [CommRing R] {t : R} (ht : (t+2)^41 = 2) :
    ∃ g : R, t^41 = -41 * (53634713550 + t*g) := by
  refine ⟨1099511627776 +
    10995116277760*t^1 +
    71468255805440*t^2 +
    339474215075840*t^3 +
    1256054595780608*t^4 +
    3768163787341824*t^5 +
    9420409468354560*t^6 +
    20018370120253440*t^7 +
    36700345220464640*t^8 +
    58720552352743424*t^9 +
    82742596497047552*t^10 +
    103428245621309440*t^11 +
    115362273962229760*t^12 +
    115362273962229760*t^13 +
    103826046566006784*t^14 +
    84358662834880512*t^15 +
    62028428555059200*t^16 +
    41352285703372800*t^17 +
    25029015030988800*t^18 +
    13765958267043840*t^19 +
    6882979133521920*t^20 +
    3128626878873600*t^21 +
    1292258928230400*t^22 +
    484597098086400*t^23 +
    164763013349376*t^24 +
    50696311799808*t^25 +
    14082308833280*t^26 +
    3520577208320*t^27 +
    789094891520*t^28 +
    157818978304*t^29 +
    28000141312*t^30 +
    4375022080*t^31 +
    596593920*t^32 +
    70187520*t^33 +
    7018752*t^34 +
    584896*t^35 +
    39520*t^36 +
    2080*t^37 +
    80*t^38 +
    2*t^39, ?_⟩
  linear_combination ht

set_option maxRecDepth 4096 in
theorem prime_mem_power {R : Type*} [CommRing R] {P : Ideal R} (hP : P.IsPrime)
    {b : R} (hb : b^41 = 2) (h41 : (41:R) ∈ P) : (41:R) ∈ P^41 := by
  let t := b-2
  obtain ⟨g,hg⟩ := shifted_identity (t:=t) (by rw [show t+2=b by simp [t],hb])
  have ht : t ∈ P := by
    apply hP.mem_of_pow_mem 41
    rw [hg]
    exact P.mul_mem_right _ (P.neg_mem h41)
  let c := 10465309961*41 + 8*t*g
  have hc : c ∈ P :=
    P.add_mem (P.mul_mem_left _ h41) (P.mul_mem_right _ (P.mul_mem_left _ ht))
  have hr : (41:R) = 41*c + 8*t^41 := by
    unfold c
    rw [hg]
    ring
  have aux (n : ℕ) (hn : n ≤ 41) : (41:R) ∈ P^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hmul : (41:R)*c ∈ P^(n+1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih (by omega)) hc
      have hpow := Ideal.pow_mem_pow (I:=P) ht 41
      rw [hr]
      exact (P^(n+1)).add_mem hmul ((P^(n+1)).mul_mem_left _ (Ideal.pow_le_pow_right hn hpow))
  exact aux 41 le_rfl

theorem twist_to_pure {x : K} (hx : x^41 = -(5^41/4)) :
    (2 * x^20 / 5^20)^41 = 2 := by
  rw [div_pow,mul_pow,←pow_mul,mul_comm 20 41,pow_mul,hx]
  norm_num

theorem integral_generator {R : Type*} [CommRing R] {x : R} (hx : x^41=2) :
    IsIntegral ℤ x := by
  refine IsIntegral.of_pow (n:=41) (by decide) ?_
  rw [hx]
  exact isIntegral_natCast 2

variable {F : ℚ[X]} [Fact (Irreducible F)]

set_option maxRecDepth 4096 in
theorem c41_parity_except_five (hf : F = X^41-C (-(5^41/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (5:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  by_cases h : (410:𝓞 K) ∈ v.asIdeal
  · have hm : F.Monic := by rw [hf]; monicity!
    have hd : Module.finrank ℚ K = 41 := by
      have hdeg : F.natDegree = 41 := by rw [hf,natDegree_X_pow_sub_C]
      exact (AdjoinRoot.powerBasis hm.ne_zero).finrank.trans
        ((AdjoinRoot.powerBasis_dim hm.ne_zero).trans hdeg)
    have hn := F511Norm.signed_norm_square hm ha hp
    have hβ := twist_to_pure (twist_equality hf)
    let b : 𝓞 K := ⟨_,integral_generator hβ⟩
    have hb : b^41 = 2 := by
      apply RingOfIntegers.ext
      rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
      exact hβ
    rw [show (410:𝓞 K) = 2*(5*41) by ring] at h
    rcases v.isPrime.mem_or_mem h with h2|hrest
    · have hbm := v.isPrime.mem_of_pow_mem 41 (hb.symm ▸ h2 : b^41 ∈ v.asIdeal)
      have hmem : (2:𝓞 K) ∈ v.asIdeal^41 := by
        rw [← hb]
        exact Ideal.pow_mem_pow hbm 41
      exact total_parity v hd (by decide : Nat.Prime 2) hmem _ hn
    rcases v.isPrime.mem_or_mem hrest with h5|h41
    · exact (hv h5).elim
    · exact total_parity v hd (by decide : Nat.Prime 41)
        (prime_mem_power v.isPrime hb h41) _ hn
  · exact c41_good hf ha hp v h

end F541Good
end

/- At 2 use a root of X^41−2*5^23. At 5 and 41 use a root of X^41−167772160,
   shifting by 37 at 41. Each of these local generators gives total
   ramification, so the signed norm controls parity at the bad primes. -/
noncomputable section
namespace Fermat541.D41
open NumberField IsDedekindDomain Polynomial
open scoped NumberField

section
variable {R : Type*} [CommRing R] {P : Ideal R}

set_option maxRecDepth 4096 in
theorem ramify {p t c k : R} (ht : t ∈ P) (hc : c ∈ P)
    (hr : p = p*c + k*t^41) : p ∈ P^41 := by
  have aux (n : ℕ) (hn : n ≤ 41) : p ∈ P^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hmul : p*c ∈ P^(n+1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih (by omega)) hc
      have hpow := Ideal.pow_mem_pow (I:=P) ht 41
      rw [hr]
      exact (P^(n+1)).add_mem hmul ((P^(n+1)).mul_mem_left _ (Ideal.pow_le_pow_right hn hpow))
  exact aux 41 le_rfl

set_option maxRecDepth 4096 in
theorem ramify_two {b : R} (hb : b^41 = 2*5^23) (hP : P.IsPrime)
    (h : (2:R) ∈ P) : (2:R) ∈ P^41 := by
  have ht : b ∈ P := hP.mem_of_pow_mem 41 (by rw [hb];exact P.mul_mem_right _ h)
  apply ramify (k:=1) ht (P.mul_mem_left (-5960464477539062) h)
  rw [hb]
  ring

set_option maxRecDepth 4096 in
theorem ramify_five {b : R} (hb : b^41 = 167772160) (hP : P.IsPrime)
    (h : (5:R) ∈ P) : (5:R) ∈ P^41 := by
  have ht : b ∈ P := hP.mem_of_pow_mem 41 (by
    rw [hb,show (167772160:R) = 5*33554432 by ring];exact P.mul_mem_right _ h)
  apply ramify (k:=3) ht (P.mul_mem_left (-20132659) h)
  rw [hb]
  ring

set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 1500000 in
theorem shifted_167772160 {t : R} (ht : (t+37)^41 = 167772160) :
    ∃ g : R, t^41 = 41 * (-482488348386718203441767248592683811467001628561101862371203197 - t*g) := by
  refine ⟨534649250915012063273309653845946926220190993810950712361813601 +
    288999595089195709877464677754565906064968104762676060736115460*t^1 +
    101540398274582276443433535427279912941745550322021318637013540*t^2 +
    26071183340771125032773475312409707376934668325924392623016990*t^3 +
    5214236668154225006554695062481941475386933665184878524603398*t^4 +
    845551892133117568630491091213287806819502756516466787773524*t^5 +
    114263769207178049814931228542336190110743615745468484834260*t^6 +
    13124892408932613830093451927160238053261090997790298933665*t^7 +
    1300665013497826595775026767556419987260108116898137732165*t^8 +
    112489947113325543418380693410284971871144485785784884944*t^9 +
    8568030369811036476584278859260034712544174593020470352*t^10 +
    578920970933178140309748571571623967063795580609491240*t^11 +
    34903759162291405548820599949224729822973122323649160*t^12 +
    1886689684448184083720032429687823233674222828305360*t^13 +
    91784903567749495964758334417245454611178407863504*t^14 +
    4031093737772781917371143065622266587653105750762*t^15 +
    160218352057741729625244160000884999509264934450*t^16 +
    5773634308387089355864654414446306288622159800*t^17 +
    188895574812095384331276033474061229926471800*t^18 +
    5615814386305538453091990184363982511327540*t^19 +
    151778767197446985218702437415242770576420*t^20 +
    3729208039249311676135195022487537360600*t^21 +
    83260814037293680195732908845197661400*t^22 +
    1687719203458655679643234638754006650*t^23 +
    31017542117618536815064852820343906*t^24 +
    515884276384507888816047448155408*t^25 +
    7746010155923541874114826548880*t^26 +
    104675812917885701001551710120*t^27 +
    1268206493879323497688883720*t^28 +
    13710340474371064839879824*t^29 +
    131485392517943952256912*t^30 +
    1110518517888040137305*t^31 +
    8185640180992924845*t^32 +
    52054945507109220*t^33 +
    281378083822212*t^34 +
    1267468846046*t^35 +
    4629177670*t^36 +
    13169780*t^37 +
    27380*t^38 +
    37*t^39, ?_⟩
  linear_combination ht

set_option maxRecDepth 4096 in
theorem ramify_forty_one {b : R} (hb : b^41 = 167772160) (hP : P.IsPrime)
    (h : (41:R) ∈ P) : (41:R) ∈ P^41 := by
  let t := b-37
  obtain ⟨g,hg⟩ := shifted_167772160 (t:=t) (by rw [show t+37=b by simp [t],hb])
  have ht : t ∈ P := hP.mem_of_pow_mem 41 (by rw [hg];exact P.mul_mem_right _ h)
  have hc : 152984110464081381579096932480607062172463931007178639288430282*41 + 13*t*g ∈ P :=
    P.add_mem (P.mul_mem_left _ h) (P.mul_mem_right _ (P.mul_mem_left _ ht))
  apply ramify (k:=13) ht hc
  rw [hg]
  ring

end

variable {F : ℚ[X]} [Fact (Irreducible F)]

theorem twist_equality (hf : F = X^41-C (-(5^77/4))) :
    (AdjoinRoot.root F)^41 = -(5^77/4) := by
  have h := (congrArg (AdjoinRoot.mk F) hf.symm).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

theorem d41_good (hf : F = X^41-C (-(5^77/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (410:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  let t : K := AdjoinRoot.root F
  have hu (a : 𝓞 K) (h : a ∣ 410) :
      v.valuation K (algebraMap (𝓞 K) K a) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr (fun h' => hv (v.asIdeal.mem_of_dvd h h'))
  have h2 : v.valuation K 2 = 1 := by simpa only [map_ofNat] using hu 2 ⟨205,by ring⟩
  have h5 : v.valuation K 5 = 1 := by simpa only [map_ofNat] using hu 5 ⟨82,by ring⟩
  have h41 : v.valuation K 41 = 1 := by simpa only [map_ofNat] using hu 41 ⟨10,by ring⟩
  have heq : t^41 = -(5^77/4:K) := twist_equality hf
  have ht : v.valuation K t = 1 := by
    have he : (v.valuation K t)^41 = 1 := by
      rw [←map_pow,heq,(v.valuation K).map_neg,(v.valuation K).map_div,
        show (4:K) = 2^2 by ring,map_pow,map_pow,h5,h2,one_pow,one_pow,div_one]
    rcases lt_trichotomy (v.valuation K t) 1 with h|h|h
    · exact False.elim ((pow_lt_one₀ zero_le h (by decide : 41 ≠ 0)).ne he)
    · exact h
    · exact False.elim ((one_lt_pow₀ h (by decide : 41 ≠ 0)).ne he.symm)
  let ι := algebraMap ℚ K
  have h : A.map ι ∣ C (1:K) * (X^41-C (t^41)) - (V.map ι)^2 := by
    rw [hf] at hp
    have h' := Polynomial.map_dvd ι hp
    rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_pow,map_X,map_C,map_neg,map_div₀,map_pow,map_ofNat,map_ofNat] at h'
    rw [heq,C_1,one_mul]
    exact h'
  obtain ⟨z,hz⟩ := F541Good.parity v h41 ht (map_one _) (ha.map ι) h
  rw [natDegree_map_eq_of_injective ι.injective,eval_map_algebraMap] at hz
  refine ⟨z,?_⟩
  rw [map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  exact hz

theorem norm_square {A V : ℚ[X]} (ha : A.Monic) (hp : A ∣ f-V^2) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.mk f ((-1)^A.natDegree*A))) :=
  F511Norm.signed_norm_square monic_f ha hp

theorem generator_167772160 : ∃ b : 𝓞 K, b^41 = 167772160 := by
  let x := beta^25 / 5^14
  have hx : x^41 = 167772160 := by
    rw [show x=beta^25/5^14 from rfl,div_pow,←pow_mul,mul_comm 25 41,pow_mul,beta_pow]
    norm_num
  have hxint : IsIntegral ℤ x := by
    apply IsIntegral.of_pow (n:=41) (by decide)
    rw [hx]
    exact isIntegral_natCast 167772160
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
  by_cases h : (410:𝓞 K) ∈ v.asIdeal
  · have hn := norm_square ha hp
    rw [show (410:𝓞 K) = 2*(5*41) by ring] at h
    rcases v.isPrime.mem_or_mem h with h2|hrest
    · exact F541Good.total_parity v field_degree (by decide : Nat.Prime 2)
        (ramify_two lambda_pow v.isPrime h2) _ hn
    obtain ⟨b,hb⟩ := generator_167772160
    rcases v.isPrime.mem_or_mem hrest with h5|h41
    · exact F541Good.total_parity v field_degree (by decide : Nat.Prime 5)
        (ramify_five hb v.isPrime h5) _ hn
    · exact F541Good.total_parity v field_degree (by decide : Nat.Prime 41)
        (ramify_forty_one hb v.isPrime h41) _ hn
  · exact d41_good (F:=f) rfl ha hp v h

end Fermat541.D41
end

noncomputable section
namespace Fermat541.D41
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
  have ht : Ideal.span {(2 : 𝓞 K)} = v.asIdeal^41 :=
    (F541Good.total v field_degree (by decide : Nat.Prime 2)
      (ramify_two lambda_pow v.isPrime hv2)).2
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal D]
  apply le_antisymm
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply Ideal.mem_map_of_mem
    apply v.isPrime.mem_of_pow_mem 41
    rw [lambda_pow]
    exact v.asIdeal.mul_mem_right _ hv2
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change φ x ∈ Ideal.span {φ lambda}
    rw [Ideal.mem_span_singleton]
    have hx41 : x^41 ∈ v.asIdeal^41 := Ideal.pow_mem_pow hx 41
    rw [←ht,Ideal.mem_span_singleton] at hx41
    have h := map_dvd φ hx41
    rw [map_pow,map_ofNat] at h
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 41 ≠ 0)).mp
    rw [←map_pow,lambda_pow,map_mul,map_ofNat,map_pow,map_ofNat]
    simpa only [mul_one] using mul_dvd_mul h (show (5:D)^23 ∣ 1 from ((five_unit v hv2).pow 23).dvd)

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

end Fermat541.D41
