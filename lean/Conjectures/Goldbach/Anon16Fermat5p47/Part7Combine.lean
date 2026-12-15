import Conjectures.Goldbach.Anon16Fermat5p47.Part7Count

/- Count the square classes with even valuations away from five.
   A pure unit family, enlarged by the class of 5(1+b²), attains the bound. -/
namespace Fermat547.C47
open NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]
theorem unit_support {c : 𝓞 K} (hu : IsUnit c) : Supported (c:K) := by
  refine ⟨by simpa using hu.ne_zero, fun w _ => ?_,?_⟩
  · have hm : c ∉ w.asIdeal := fun h => w.isPrime.ne_top (w.asIdeal.eq_top_of_isUnit_mem h hu)
    rw [RingOfIntegers.coe_eq_algebraMap,w.valuation_eq_one_iff_notMem.mpr hm]
    exact IsSquare.one
  rw [← Algebra.coe_norm_int]
  rcases Int.isUnit_iff.mp (hu.map (Algebra.norm ℤ)) with h|h
  · rw [h, Int.cast_one]
    exact Or.inl IsSquare.one
  · rw [h,Int.cast_neg,Int.cast_one,neg_neg]
    exact Or.inr IsSquare.one

theorem delta_support {b : 𝓞 K} (hd : Module.finrank ℚ K = 47) (hb : b^47=2) :
    Supported ((5*(1+b^2) : 𝓞 K):K) := by
  have hdvd : 1+b^2 ∣ (5 : 𝓞 K) := by
    refine ⟨∑ i ∈ Finset.range 47, (-(b^2))^i, ?_⟩
    rw [mul_comm, ← sub_neg_eq_add, geom_sum_mul_neg, Odd.neg_pow (by decide : Odd 47),
      ← pow_mul, Nat.mul_comm 2 47, pow_mul, hb]
    norm_num
  have hn : (5*(1+b^2) : 𝓞 K) ≠ 0 :=
    mul_ne_zero (by norm_num) (Cert.prime_linear hd hb).ne_zero
  refine ⟨by rw [RingOfIntegers.coe_eq_algebraMap];exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hn,fun w h => ?_,Or.inl ?_⟩
  · have hm : 5*(1+b^2) ∉ w.asIdeal := by
      intro hh
      exact (w.isPrime.mem_or_mem hh).elim h (fun h' => h (Ideal.mem_of_dvd _ hdvd h'))
    rw [RingOfIntegers.coe_eq_algebraMap,w.valuation_eq_one_iff_notMem.mpr hm]
    exact IsSquare.one
  rw [←Algebra.coe_norm_int,map_mul,Cert.norm_linear hd hb,
      show (5:𝓞 K) = ((5:ℕ):𝓞 K) by norm_num, Algebra.norm_natCast,RingOfIntegers.rank,hd]
  exact ⟨5^24,by norm_num⟩

def Rows (b : 𝓞 K) (ok : ℕ → Prop) (I : Type*) [Fintype I] : Prop :=
  Fintype.card I = 2 ^ 25 ∧ ∃ f : I → 𝓞 K, (∃ i, f i = 1) ∧
    (∀ i, Supported (f i:K) ∧ ¬ b ∣ f i) ∧
    ∀ i j, i ≠ j → ∃ n, ok n ∧ Gap b n (f i*f j)

theorem augment {b : 𝓞 K} (hp : Prime b) (hb : b^47=2)
    (hd : Module.finrank ℚ K = 47) {ok : ℕ → Prop} (hok : ok 35)
    (hg : Gap b 35 (5*(1+b^2))) {I : Type*} [Fintype I]
    (hc : Fintype.card I = 2^24) (f : I → (𝓞 K)ˣ) (hf : ∃ i, f i = 1)
    (hs : ∀ i j, i ≠ j → ∃ n, ok n ∧ n ≠ 35 ∧ Gap b n ((f i).val*(f j).val)) :
    Rows b ok (Bool × I) := by
  let d := 5*(1+b^2)
  have hn : ¬ b ∣ d := by
    intro h
    rcases hp.dvd_or_dvd h with h5|h1
    · have h2 : b ∣ (2:𝓞 K) := hb ▸ dvd_pow_self _ (by decide : 47 ≠ 0)
      apply hp.not_isUnit
      apply isUnit_of_dvd_one
      rw [show (1 : 𝓞 K) = 5-2*2 by ring]
      exact dvd_sub h5 (dvd_mul_of_dvd_left h2 _)
    apply hp.not_isUnit
    exact isUnit_of_dvd_one (by simpa using dvd_sub h1 (dvd_pow_self b (by decide : 2 ≠ 0)))
  have hnd (i : I) : ¬ b ∣ (f i).val := fun h => hp.not_isUnit (isUnit_of_dvd_unit h (f i).isUnit)
  have hh (i j : I) : ∃ n, ok n ∧ Gap b n (d*((f i).val*(f j).val)) := by
    by_cases he : i = j
    · rw [he,←sq]
      exact ⟨35,hok,hg.mul_square hp (hnd j)⟩
    obtain ⟨n,hk,hn',hij⟩ := hs i j he
    rcases lt_or_gt_of_ne hn' with hl|hl
    · rw [mul_comm]
      exact ⟨n,hk,hij.mul_of_lt hg hp hn hl⟩
    exact ⟨35,hok,hg.mul_of_lt hij hp (fun h => (hp.dvd_or_dvd h).elim (hnd i) (hnd j)) hl⟩
  obtain ⟨i0,h0⟩ := hf
  refine ⟨?_,fun p => if p.1 then d*(f p.2).val else (f p.2).val,
    ⟨(false,i0),by simp [h0]⟩,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,hc];decide
  · rintro ⟨a,i⟩
    cases a
    · exact ⟨unit_support (f i).isUnit,hnd i⟩
    · change Supported ((d*(f i).val : 𝓞 K):K) ∧ ¬ b ∣ d*(f i).val
      rw [RingOfIntegers.coe_eq_algebraMap,map_mul]
      exact ⟨(delta_support hd hb).mul (unit_support (f i).isUnit),fun h => (hp.dvd_or_dvd h).elim hn (hnd i)⟩
  rintro ⟨a,i⟩ ⟨c,j⟩ hne
  cases a <;> cases c
  · obtain ⟨n,hk,_,hij⟩ := hs i j (by intro he;exact hne (by rw [he]))
    exact ⟨n,hk,hij⟩
  · simpa only [Bool.false_eq_true,↓reduceIte,mul_left_comm] using hh i j
  · simpa only [Bool.false_eq_true,↓reduceIte,mul_assoc] using hh i j
  · obtain ⟨n,hk,_,hij⟩ := hs i j (by intro he;exact hne (by rw [he]))
    refine ⟨n,hk,?_⟩
    change Gap _ n (d*(f i).val*(d*(f j).val))
    rw [show d*(f i).val*(d*(f j).val) = (f i).val*(f j).val*d^2 by ring]
    exact hij.mul_square hp hn

def Count (K : Type*) [Field K] [NumberField K] :=
  ∃ label : K → Fin (2^25), ∀ x y : K, Supported x → Supported y →
    label x = label y → ∃ z : K, x = y*z^2

def Profile (b : 𝓞 K) (ok : ℕ → Prop) :=
  ∀ z : K, Supported z → ¬ IsSquare z →
    ∃ (c : 𝓞 K) (r : ℕ), Gap b r c ∧ ¬ b ∣ c ∧ ok r ∧ ∃ x : K, z=(c:K)*x^2

theorem profile {b : 𝓞 K} (hp : Prime b) (hb : b^47 = 2) (h : Count K)
    {ok : ℕ → Prop} (hok : ∀ n, ok n → n < 47) {I : Type*} [Fintype I] (hrows : Rows b ok I) : Profile b ok := by
  obtain ⟨hc,f,⟨i0,h0⟩,hs,hg⟩ := hrows
  obtain ⟨label,hl⟩ := h
  let t : I → Fin (2^25) := fun i => label (f i:K)
  have hi : Function.Injective t := by
    intro i j he
    by_contra hn
    obtain ⟨n,hn',hg'⟩ := hg i j hn
    obtain ⟨z,hz⟩ := hl _ _ (hs i).1 (hs j).1 he
    have he' : algebraMap (𝓞 K) K (f i*f j) = ((f j:K)*z)^2 := by
      rw [map_mul]
      change (f i:K)*(f j:K) = _
      rw [hz]
      ring
    obtain ⟨x,hx⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow
      (R:=𝓞 K) (A:=K) (by decide : 0<2)
      (show IsIntegral (𝓞 K) (((f j:K)*z)^2) by rw [←he'];exact isIntegral_algebraMap)
    exact hg'.no_square hp hb (hok n hn') x
      (IsFractionRing.injective (𝓞 K) K (by rw [map_pow,hx,he']))
  have ht := ((Fintype.bijective_iff_injective_and_card t).mpr
    ⟨hi,by rw [Fintype.card_fin];exact hc⟩).2
  intro z hz hns
  obtain ⟨i,hi'⟩ := ht (label z)
  obtain ⟨x,hx⟩ := hl z _ hz (hs i).1 hi'.symm
  have hne : i ≠ i0 := by
    rintro rfl
    apply hns
    rw [hx,h0,RingOfIntegers.coe_eq_algebraMap,map_one,one_mul]
    exact IsSquare.sq _
  obtain ⟨r,hr,hg'⟩ := hg i i0 hne
  rw [h0,mul_one] at hg'
  exact ⟨_,r,hg',(hs i).2,hr,x,hx⟩

end Fermat547.C47
