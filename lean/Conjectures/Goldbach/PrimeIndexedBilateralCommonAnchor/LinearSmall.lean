import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LinearStop
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.FareySieve

open Finset

namespace BilateralAnchor.Linear

noncomputable def mark (P : Finset ℕ) (k : ℕ) (T : Finset ℕ) : ℝ :=
  if T ∈ P.powersetCard k then 1 else 0

noncomputable def bigCoeff (P Q T : Finset ℕ) :=
  mark P 0 T - (2/3)*mark P 1 T + (2/3)*mark P 2 T - (1/3)*mark Q 1 T

theorem bigCoeff_bound (P Q T : Finset ℕ) : |bigCoeff P Q T| ≤ 1 := by
  unfold bigCoeff mark
  simp only [mem_powersetCard]
  split_ifs <;> first | solve | norm_num | omega

theorem mark_sum (P : Finset ℕ) (k : ℕ) (R : Finset (Finset ℕ))
    (h : P.powersetCard k ⊆ R) (hp : ∀ p ∈ P, p.Prime) (n : ℕ) (hn : 0 < n) :
    ∑ T ∈ R, (if (∏ p ∈ T, p) ∣ n then mark P k T else 0) =
      ((P ∩ n.primeFactors).card.choose k:ℝ) := by
  have hs : R.filter (fun T => (∏ p ∈ T, p) ∣ n ∧ T ∈ P.powersetCard k) =
      (P ∩ n.primeFactors).powersetCard k := by
    ext T
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨_,hd,h₁,h₂⟩
      refine ⟨fun p hm => mem_inter.mpr ⟨h₁ hm,Nat.mem_primeFactors.mpr
        ⟨hp _ (h₁ hm),dvd_trans (dvd_prod_of_mem (fun p => p) hm) hd,hn.ne'⟩⟩,h₂⟩
    · rintro ⟨h₁,h₂⟩
      have h₃ : T ⊆ P := h₁.trans inter_subset_left
      exact ⟨h (mem_powersetCard.mpr ⟨h₃,h₂⟩),prod_primes_dvd n
        (fun p hm => (hp _ (h₃ hm)).prime)
        (fun p hm => Nat.dvd_of_mem_primeFactors (mem_inter.mp (h₁ hm)).2),h₃,h₂⟩
  unfold mark
  simp_rw [← ite_and,← sum_filter,hs,sum_const,nsmul_eq_mul,mul_one,card_powersetCard]

theorem mark_count (V W n : ℕ) :
    (abovePrimes W V ∩ n.primeFactors).card = specCount n V W := by
  unfold specCount
  congr 1
  ext p
  simp only [abovePrimes,primesTo,mem_inter,mem_filter,mem_Icc]
  constructor
  · exact fun ⟨⟨⟨⟨_,hu⟩,_⟩,hl⟩,hp⟩ => ⟨hp,hl,hu⟩
  · rintro ⟨hp,hl,hu⟩
    have h := Nat.prime_of_mem_primeFactors hp
    exact ⟨⟨⟨⟨h.two_le,hu⟩,h⟩,hl⟩,hp⟩

theorem bigCoeff_sum (V L W n : ℕ) (R : Finset (Finset ℕ)) (hn : 0 < n)
    (h₁ : ∀ k ≤ 2, (abovePrimes L V).powersetCard k ⊆ R)
    (h₂ : (abovePrimes W L).powersetCard 1 ⊆ R) :
    ∑ T ∈ R, (if (∏ p ∈ T, p) ∣ n then
        bigCoeff (abovePrimes L V) (abovePrimes W L) T else 0) =
      Cost.signedWeight (specCount n V L) (specCount n L W) := by
  let P := abovePrimes L V
  let Q := abovePrimes W L
  let m (S : Finset ℕ) (k : ℕ) (T : Finset ℕ) :=
    if (∏ p ∈ T, p) ∣ n then mark S k T else 0
  have he (T : Finset ℕ) :
      (if (∏ p ∈ T, p) ∣ n then bigCoeff P Q T else 0) =
      m P 0 T - (2/3)*m P 1 T + (2/3)*m P 2 T - (1/3)*m Q 1 T := by
    unfold m bigCoeff
    split <;> ring
  have hp (V L : ℕ) (p : ℕ) (h : p ∈ abovePrimes L V) : p.Prime :=
    (mem_filter.mp (mem_filter.mp h).1).2
  change (∑ T ∈ R, if (∏ p ∈ T, p) ∣ n then bigCoeff P Q T else 0) = _
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum]
  unfold m P Q
  rw [mark_sum _ _ _ (h₁ 0 (by decide)) (hp V L) n hn,
    mark_sum _ _ _ (h₁ 1 (by decide)) (hp V L) n hn,
    mark_sum _ _ _ (h₁ 2 (by decide)) (hp V L) n hn,
    mark_sum _ _ _ h₂ (hp L W) n hn,mark_count,mark_count,Nat.choose_zero_right,
    Nat.choose_one_right,Nat.choose_one_right,Nat.cast_choose_two,Nat.cast_one,Cost.signedWeight]
  ring

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

def group (V W : ℕ) : Finset (Finset ℕ) :=
  (abovePrimes W V).powerset.filter fun T => (∏ p ∈ T, p) ≤ W

theorem group_support (V L W : ℕ) (hv : V ≤ L) (hl : 1 ≤ L) (hw : L^2 ≤ W) :
    (∀ k ≤ 2, (abovePrimes L V).powersetCard k ⊆ group V W) ∧
    (abovePrimes W L).powersetCard 1 ⊆ group V W := by
  have h₀ (a b k : ℕ) (ha : V ≤ a) (hb : b ≤ W) (hk : b^k ≤ W) :
      (abovePrimes b a).powersetCard k ⊆ group V W := by
    intro T ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    have h₁ (p : ℕ) (hp : p ∈ T) : p ≤ b :=
      (mem_Icc.mp (mem_filter.mp (mem_filter.mp (hs hp)).1).1).2
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
    · intro p hp
      obtain ⟨hp₀,hp₁⟩ := mem_filter.mp (hs hp)
      have hpr := (mem_filter.mp hp₀).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨hpr.two_le,(h₁ p hp).trans hb⟩,hpr⟩,ha.trans_lt hp₁⟩
    · have h₂ := prod_le_pow_card T (fun p => p) b h₁
      rw [hc] at h₂
      exact h₂.trans hk
  exact ⟨fun k hk => h₀ V L k le_rfl ((le_self_pow₀ hl (by decide : 2 ≠ 0)).trans hw)
    ((Nat.pow_le_pow_right hl hk).trans hw),h₀ L W 1 hv le_rfl (by rw [pow_one])⟩

noncomputable def largeCoeff (N : ℕ) :=
  bigCoeff (abovePrimes (specU N) (specV N)) (abovePrimes (specW N) (specU N))

theorem signed_factor_sum (N n : ℕ) (hN : 1 ≤ N) (hn : 0 < n) :
    specSignedFactor N n = ∑ T ∈ group (specV N) (specW N),
      if (∏ p ∈ T, p) ∣ n then largeCoeff N T else 0 := by
  have hr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hu : 1 ≤ specU N := by
    change 1 ≤ ⌊(N:ℝ)^(137/1000:ℝ)⌋₊
    rw [Nat.le_floor_iff (by positivity),Nat.cast_one]
    exact Real.one_le_rpow hr (by norm_num)
  have hv : specV N ≤ specU N :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hr (by norm_num))
  have hw : (specU N)^2 ≤ specW N := by
    change (specU N)^2 ≤ ⌊(N:ℝ)^(274/1000:ℝ)⌋₊
    rw [Nat.le_floor_iff (by positivity), Nat.cast_pow]
    calc
      _ ≤ ((N:ℝ)^(137/1000:ℝ))^2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
      _ = _ := by rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  obtain ⟨h₁,h₂⟩ := group_support _ _ _ hv hu hw
  exact (bigCoeff_sum _ _ _ n _ hn h₁ h₂).symm

def little (U V : ℕ) : Finset (Finset ℕ) :=
  (abovePrimes V 0).powerset.filter fun T => (∏ p ∈ T, p) ≤ U

theorem cut_little (U V n : ℕ) :
    cutState U V 0 n = ∑ T ∈ little U V,
      if (∏ p ∈ T, p) ∣ n then (-1:ℝ)^T.card else 0 := by
  have h : noSmall 0 n = 1 := by simp [noSmall,primesTo]
  unfold cutState little
  rw [h,one_mul,sum_filter]
  simp only [ite_and]

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

abbrev Couple := Finset ℕ × Finset ℕ

def support (U V W : ℕ) : Finset Couple := little U V ×ˢ group V W

def divisor (s : Couple) : ℕ := ∏ p ∈ s.1 ∪ s.2, p

def recover (V d : ℕ) : Couple :=
  (d.primeFactors.filter fun p => p ≤ V,d.primeFactors.filter fun p => V < p)

variable {U V W : ℕ} {s : Couple}

theorem couple_left (h : s ∈ support U V W) {p : ℕ} (hp : p ∈ s.1) :
    p.Prime ∧ p ≤ V := by
  have h₁ := mem_powerset.mp (mem_filter.mp (mem_product.mp h).1).1 hp
  obtain ⟨h₂,h₃⟩ := mem_filter.mp (mem_filter.mp h₁).1
  exact ⟨h₃,(mem_Icc.mp h₂).2⟩

theorem couple_right (h : s ∈ support U V W) {p : ℕ} (hp : p ∈ s.2) :
    p.Prime ∧ V < p := by
  have h₁ := mem_powerset.mp (mem_filter.mp (mem_product.mp h).2).1 hp
  obtain ⟨h₂,h₃⟩ := mem_filter.mp h₁
  exact ⟨(mem_filter.mp h₂).2,h₃⟩

theorem couple_prime (h : s ∈ support U V W) {p : ℕ} (hp : p ∈ s.1 ∪ s.2) :
    p.Prime :=
  (mem_union.mp hp).elim (fun e => (couple_left h e).1) (fun e => (couple_right h e).1)

theorem divisor_mem (h : s ∈ support U V W) : divisor s ∈ Icc 1 (U*W) := by
  have hd : Disjoint s.1 s.2 :=
    disjoint_left.mpr (fun _ hp hq => (couple_right h hq).2.not_ge (couple_left h hp).2)
  rw [mem_Icc]
  constructor
  · exact prod_pos fun p hp => (couple_prime h hp).pos
  · unfold divisor
    rw [prod_union hd]
    exact Nat.mul_le_mul (mem_filter.mp (mem_product.mp h).1).2
      (mem_filter.mp (mem_product.mp h).2).2

theorem divisor_dvd (h : s ∈ support U V W) (n : ℕ) :
    divisor s ∣ n ↔ (∏ p ∈ s.1, p) ∣ n ∧ (∏ p ∈ s.2, p) ∣ n := by
  have hd : Disjoint s.1 s.2 :=
    disjoint_left.mpr (fun _ hp hq => (couple_right h hq).2.not_ge (couple_left h hp).2)
  unfold divisor
  constructor
  · rw [prod_union hd]
    exact fun h => ⟨dvd_trans (dvd_mul_right ..) h,dvd_trans (dvd_mul_left ..) h⟩
  · rintro ⟨hl,hr⟩
    refine prod_primes_dvd n (fun p hp => (couple_prime h hp).prime) ?_
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · exact dvd_trans (dvd_prod_of_mem (fun p => p) hp) hl
    · exact dvd_trans (dvd_prod_of_mem (fun p => p) hp) hr

theorem recover_divisor (h : s ∈ support U V W) : recover V (divisor s) = s := by
  unfold recover divisor
  rw [Nat.primeFactors_prod (fun _ hp => couple_prime h hp)]
  apply Prod.ext
  · change ((s.1 ∪ s.2).filter fun p => p ≤ V) = s.1
    ext p
    rw [mem_filter,mem_union]
    exact ⟨fun hp => hp.1.resolve_right (fun hq => (couple_right h hq).2.not_ge hp.2),
      fun hp => ⟨Or.inl hp,(couple_left h hp).2⟩⟩
  · change ((s.1 ∪ s.2).filter fun p => V < p) = s.2
    ext p
    rw [mem_filter,mem_union]
    exact ⟨fun hp => hp.1.resolve_left (fun hq => hp.2.not_ge (couple_left h hq).2),
      fun hp => ⟨Or.inr hp,(couple_right h hp).2⟩⟩

theorem divisor_inj (U V W : ℕ) : Set.InjOn divisor (↑(support U V W) : Set Couple) := by
  intro s hs t ht he
  exact (recover_divisor hs).symm.trans ((congrArg (recover V) he).trans (recover_divisor ht))

noncomputable def jointCoeff (N : ℕ) (s : Couple) :=
  (-1:ℝ)^s.1.card * largeCoeff N s.2

theorem coeff_bound (N : ℕ) (s : Couple) : |jointCoeff N s| ≤ 1 := by
  rw [jointCoeff,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact bigCoeff_bound _ _ _

theorem signedSmall_sum (N U n : ℕ) (hN : 1 ≤ N) (hn : 0 < n) :
    signedSmall N U n = ∑ s ∈ support U (specV N) (specW N),
      if divisor s ∣ n then jointCoeff N s else 0 := by
  rw [signedSmall,mul_comm,cut_little,signed_factor_sum _ _ hN hn]
  unfold support
  rw [sum_product,sum_mul]
  refine sum_congr rfl ?_
  intro L hL
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro T hT
  have hs : (L,T) ∈ support U (specV N) (specW N) := mem_product.mpr ⟨hL,hT⟩
  simp only [divisor_dvd hs,jointCoeff,ite_and]
  split_ifs <;> ring

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

noncomputable def typeICoeff (N U d : ℕ) : ℂ :=
  if d ∈ (support U (specV N) (specW N)).image divisor then
    (jointCoeff N (recover (specV N) d):ℂ) else 0

theorem typeICoeff_norm (N U d : ℕ) : ‖typeICoeff N U d‖ ≤ 1 := by
  unfold typeICoeff
  split
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact coeff_bound _ _
  · simp

theorem typeI_identity (N U n : ℕ) (hN : 1 ≤ N) (hn : 0 < n) :
    (signedSmall N U n:ℂ) = Farey.divisorSum (U*specW N) (typeICoeff N U) n := by
  have hs : (support U (specV N) (specW N)).image divisor ⊆ Icc 1 (U*specW N) := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    exact divisor_mem hs
  rw [signedSmall_sum N U n hN hn,Complex.ofReal_sum,Farey.divisorSum,← sum_subset hs,
    sum_image (divisor_inj ..)]
  · refine sum_congr rfl ?_
    intro s h
    rw [typeICoeff,ite_eq_left (mem_image_of_mem divisor h),recover_divisor h]
    split <;> simp
  · intro d _ hd
    simp [typeICoeff,hd]

theorem typeI_size (N U : ℕ) (hu : U ≤ threshold N) :
    ((U * specW N : ℕ):ℝ) ≤ (N:ℝ)^(549/2000:ℝ) := by
  by_cases hn : N = 0
  · subst N
    have hz : specW 0 = 0 := by
      simp [specW,Real.zero_rpow (by norm_num : (274:ℝ)/1000 ≠ 0)]
    rw [hz,mul_zero,Nat.cast_zero]
    positivity
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hU : (U:ℝ) ≤ (N:ℝ)^(1/2000:ℝ) :=
    (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))
  have hW : (specW N:ℝ) ≤ (N:ℝ)^(274/1000:ℝ) :=
    Nat.floor_le (show (0:ℝ) ≤ (N:ℝ)^(274/1000:ℝ) by positivity)
  rw [Nat.cast_mul]
  refine (mul_le_mul hU hW (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hp]
  norm_num

theorem typeI_decomposition (N : ℕ) (hn : 1 ≤ N) :
    ∃ (D : ℕ) (a : ℕ → ℂ), (D:ℝ) ≤ (N:ℝ)^(549/2000:ℝ) ∧
      (∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1) ∧
      ∀ n : ℕ, 0 < n →
        (signedSmall N (threshold N) n:ℂ) = Farey.divisorSum D a n :=
  ⟨threshold N * specW N,typeICoeff N (threshold N),typeI_size _ _ le_rfl,
    fun _ _ => typeICoeff_norm ..,fun n => typeI_identity _ _ n hn⟩

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

theorem farey_wave (n : ℕ) (x : ℝ) :
    Farey.phase n (x : Farey.Arc) = wave (n*x) := by
  rw [Farey.phase_pow,wave_pow,AddCircle.toCircle_apply_mk,Circle.coe_exp,
    div_one,wave]
  push_cast
  ring_nf

noncomputable def smallArc (N U : ℕ) (I : Finset ℕ) (θ : ℝ) :=
  ∑ n ∈ I, Farey.divisorSum (U*specW N) (typeICoeff N U) n * Farey.phase n (θ : Farey.Arc)

theorem signed_interval (N U : ℕ) (I : Finset ℕ) (θ : ℝ)
    (hN : 1 ≤ N) (hu : 1 ≤ U) (hi : ∀ n ∈ I, 0 < n) :
    intervalSum I θ (specSigned N) =
      (Real.log N:ℂ) * (smallArc N U I θ - intervalSum I θ (signedStop N U)) := by
  unfold intervalSum smallArc
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro n hn
  rw [signed_cut N U n hu (hi n hn),farey_wave,← typeI_identity N U n hN (hi n hn)]
  push_cast
  ring

theorem signed_interval_le (N U : ℕ) (I : Finset ℕ) (θ : ℝ)
    (hN : 1 ≤ N) (hu : 1 ≤ U) (hi : ∀ n ∈ I, 0 < n) :
    ‖intervalSum I θ (specSigned N)‖ ≤
      Real.log N * (‖smallArc N U I θ‖ + ‖intervalSum I θ (signedStop N U)‖) := by
  rw [signed_interval N U I θ hN hu hi,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (Real.log_natCast_nonneg _)

end BilateralAnchor.Linear
