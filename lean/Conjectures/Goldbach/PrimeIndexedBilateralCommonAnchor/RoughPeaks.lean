import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LocalBilinear

open Filter

namespace BilateralAnchor

noncomputable def roughCut (N : ℕ) := ⌊(N : ℝ) ^ (99 / 1000 : ℝ)⌋₊

theorem rough_parameters : ∀ᶠ N : ℕ in atTop,
    1 ≤ roughCut N ∧ roughCut N < N / 6 ∧ N ≤ (roughCut N)^11 := by
  have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 99 / 1000 - 1 / 11 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_height, ht.eventually_ge_atTop 2] with N hh ht'
  change (2 : ℝ) ≤ (N : ℝ) ^ (99 / 1000 - 1 / 11 : ℝ) at ht'
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hN
  have hH : roughCut N ≤ H N :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (99 / 1000 : ℝ) ≤ 1 / 10))
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 11 : ℝ) :=
    Real.one_le_rpow hN (by norm_num)
  have h2 : 2 * (N : ℝ) ^ (1 / 11 : ℝ) ≤ (N : ℝ) ^ (99 / 1000 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right ht' (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hp, sub_add_cancel]
  have hr : (N : ℝ) ^ (1 / 11 : ℝ) ≤ roughCut N := by
    unfold roughCut
    linarith [Nat.lt_floor_add_one ((N : ℝ) ^ (99 / 1000 : ℝ))]
  refine ⟨by exact_mod_cast h1.trans hr, by omega, ?_⟩
  have hpow := pow_le_pow_left₀ (by positivity) hr 11
  rw [← Real.rpow_mul_natCast hp.le, show (1 / 11 : ℝ) * ((11 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one] at hpow
  exact_mod_cast hpow

theorem peak_pos : ∀ᶠ N : ℕ in atTop, 0 < peakSize N := by
  filter_upwards [eventually_height] with N hh
  have hH : 0 < (H N : ℝ) := Nat.cast_pos.mpr hh.2.2
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N from hh.2.1))
  unfold peakSize
  positivity

end BilateralAnchor

namespace BilateralAnchor

/-- Every prime factor of a rough composite exceeds the cutoff, so eleven
factors counted with multiplicity would already exceed the ambient bound. -/
theorem rough_factor_count {N V n : ℕ} (hn : 1 < n) (hnN : n ≤ N) (hV : N ≤ V ^ 11)
    (hr : ∀ p : ℕ, p.Prime → p ∣ n → V < p) (hc : ¬ n.Prime) :
    n.primeFactorsList.length ∈ Finset.Icc 2 10 := by
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · have hpos : 0 < n.primeFactorsList.length :=
      ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hn
    have hne : n.primeFactorsList.length ≠ 1 :=
      mt ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hc
    omega
  · have hpow := List.pow_length_le_prod n.primeFactorsList (V+1)
      (fun p hp => hr p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))
    rw [Nat.prod_primeFactorsList (by omega : n ≠ 0)] at hpow
    by_contra h
    have hlt : V^11 < (V+1)^11 :=
      pow_lt_pow_left₀ (Nat.lt_succ_self V) (Nat.zero_le _) (by decide)
    have hle : (V+1)^11 ≤ (V+1)^n.primeFactorsList.length :=
      pow_le_pow_right₀ (by omega) (by omega)
    exact hlt.not_ge (hle.trans (hpow.trans (hnN.trans hV)))

end BilateralAnchor

open Finset Filter

namespace BilateralAnchor

noncomputable def smallIE (U V n : ℕ) : ℝ :=
  ∑ T ∈ (primesTo V).powerset,
    if (∏ p ∈ T, p) ≤ U ∧ (∏ p ∈ T, p) ∣ n then (-1 : ℝ)^T.card else 0

/-- Distinct sets of primes have distinct products, so the truncated sum
contains at most U divisors even when the prime cutoff is much larger. -/
private theorem smallIE_geom (U V a b : ℕ) {L : ℕ} [NeZero L] (s : ZMod L)
    (δ : ℝ) (hδ : 0 < δ)
    (hf : ∀ d : ℕ, 0 < d → d ≤ U → δ ≤ ‖1 - ZMod.stdAddChar ((d : ZMod L) * s)‖) :
    ‖arcSum s (smallIE U V) a b‖ ≤ (U : ℝ) * (2 / δ) := by
  let D := fun T : Finset ℕ => ∏ p ∈ T, p
  let S := (primesTo V).powerset.filter (fun T => D T ≤ U)
  let χ := fun n : ℕ => ZMod.stdAddChar ((n : ZMod L) * s)
  have hprime (T : Finset ℕ) (ht : T ∈ S) (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (mem_filter.mp (mem_powerset.mp (mem_filter.mp ht).1 hp)).2
  have hpos (T : Finset ℕ) (ht : T ∈ S) : 0 < D T :=
    prod_pos fun p hp => (hprime T ht p hp).pos
  have hcard : S.card ≤ U := by
    have hD (T : Finset ℕ) (ht : T ∈ S) : (D T).primeFactors = T :=
      Nat.primeFactors_prod (hprime T ht)
    have hle : S.card ≤ (Icc 1 U).card := by
      apply card_le_card_of_injOn D
      · exact fun T ht => mem_Icc.mpr ⟨hpos T ht, (mem_filter.mp ht).2⟩
      · intro T ht T' ht' he
        rw [← hD T ht, ← hD T' ht', he]
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hle
  have hexp : arcSum s (smallIE U V) a b =
      ∑ T ∈ S, (-1 : ℂ)^T.card * ∑ n ∈ (Icc a b).filter (fun n => D T ∣ n), χ n := by
    unfold S
    rw [sum_filter]
    simp only [arcSum, smallIE, Complex.ofReal_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    by_cases ht : D T ≤ U
    · rw [ite_eq_left ht, sum_filter, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      by_cases hn : D T ∣ n <;> unfold D at ht hn ⊢ <;> simp [χ, ht, hn]
    · unfold D at ht ⊢
      simp [ht]
  rw [hexp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _T ∈ S, 2 / δ := by
      refine sum_le_sum fun T ht => ?_
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact far_divisor s δ hδ (D T) (hpos T ht)
        (hf (D T) (hpos T ht) (mem_filter.mp ht).2) a b
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)

/-- The logarithm is handled by Abel summation after the geometric
estimate on each initial segment of the interval. -/
theorem smallIE_bound : ∀ᶠ N : ℕ in atTop, ∀ (V L : ℕ) [NeZero L] (s : ZMod L),
    innerFar N s → ∀ a b : ℕ, Icc a b ⊆ Icc (N/6) N →
      ∀ U : ℕ, U ≤ bilinearCut N →
        ‖arcSum s (fun n => Real.log n * smallIE U V n) a b‖ ≤ peakSize N / 4 := by
  filter_upwards [local_sizes, eventually_height, scale_tendsto.eventually_gt_atTop 0]
    with N hs hh ht
  obtain ⟨hU, _, hsmall, hcut, hpay⟩ := hs
  intro V L _ s hfar a b hsub U hu
  let δ := (arcScale N)^5 / (H N : ℝ)
  have hδ : 0 < δ := div_pos (pow_pos ht _) (Nat.cast_pos.mpr hh.2.2)
  have hlog := Real.log_natCast_nonneg N
  have hU' : (1 : ℝ) ≤ bilinearCut N := by exact_mod_cast hU
  have hf (d : ℕ) (hd : 0 < d) (hdu : d ≤ U) :
      δ ≤ ‖1 - ZMod.stdAddChar ((d : ZMod L) * s)‖ := by
    apply hfar d hd
    exact (Nat.cast_le.mpr (hdu.trans hu)).trans (hcut.trans
      (le_self_pow₀ (hU'.trans hcut) (by decide)))
  refine le_trans ?_ hpay
  by_cases hab : a ≤ b
  · have ha : 1 ≤ a := hU.trans (hsmall.le.trans
      (mem_Icc.mp (hsub (mem_Icc.mpr ⟨le_rfl, hab⟩))).1)
    have hb := (mem_Icc.mp (hsub (mem_Icc.mpr ⟨hab, le_rfl⟩))).2
    let g := fun n : ℕ => (smallIE U V n : ℂ) * ZMod.stdAddChar ((n : ZMod L) * s)
    conv_lhs => simp only [arcSum, Complex.ofReal_mul, mul_assoc]
    refine (MrtTt2018.norm_sum_log_mul_le ha hab g
      (by positivity : 0 ≤ (U : ℝ) * (2 / δ)) (fun t _ =>
        smallIE_geom U V a t s δ hδ hf)).trans ?_
    have hbl : Real.log b ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast (ha.trans hab)) (by exact_mod_cast hb)
    calc
      _ ≤ 2 * Real.log N * ((U : ℝ) * (2 / δ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbl (by norm_num)) (by positivity)
      _ = 4 * (U : ℝ) * Real.log N / δ := by ring
      _ ≤ 8 * (bilinearCut N : ℝ)^2 * Real.log N / δ := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hlog) hδ.le
        exact mul_le_mul (by norm_num) ((Nat.cast_le.mpr hu).trans
          (le_self_pow₀ hU' (by decide))) (by positivity) (by norm_num)
  · rw [arcSum, Icc_eq_empty_of_lt (lt_of_not_ge hab), sum_empty, norm_zero]
    change 0 ≤ 8 * (bilinearCut N : ℝ)^2 * Real.log N / δ
    positivity

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

noncomputable def noSmall (V n : ℕ) : ℝ := if ∀ p ∈ primesTo V, ¬p ∣ n then 1 else 0

def abovePrimes (V t : ℕ) := (primesTo V).filter (t < ·)

noncomputable def cutState (U V t n : ℕ) : ℝ :=
  noSmall t n * ∑ T ∈ (abovePrimes V t).powerset,
    if (∏ p ∈ T, p) ≤ U ∧ (∏ p ∈ T, p) ∣ n then (-1 : ℝ)^T.card else 0

/-- Descending through the primes, stop a branch the first time
the product crosses U. Every product at a stopping point lies in (U,UV]. -/
noncomputable def sieveStop (U V t n : ℕ) : ℝ :=
  if (t+1).Prime then noSmall t n * ∑ T ∈ (abovePrimes V (t+1)).powerset,
    let d := ∏ p ∈ T, p
    if d ≤ U ∧ U < (t+1)*d ∧ (t+1)*d ∣ n then (-1 : ℝ)^T.card else 0
  else 0

noncomputable def stopWeight (U V n : ℕ) := Real.log n * ∑ t ∈ range V, sieveStop U V t n

private theorem noSmall_step (t n : ℕ) :
    noSmall (t+1) n = if (t+1).Prime ∧ t+1 ∣ n then 0 else noSmall t n := by
  have h : (∀ p ∈ primesTo (t+1), ¬p ∣ n) ↔
      (∀ p ∈ primesTo t, ¬p ∣ n) ∧ ¬((t+1).Prime ∧ t+1 ∣ n) := by
    simp only [primesTo, mem_filter, mem_Icc]
    constructor
    · intro h
      exact ⟨fun p hp => h p ⟨⟨hp.1.1,by omega⟩,hp.2⟩, fun ⟨hp,hd⟩ =>
        h _ ⟨⟨hp.two_le,le_rfl⟩,hp⟩ hd⟩
    · rintro ⟨h,h'⟩ p ⟨⟨hl,hu⟩,hp⟩ hd
      rcases eq_or_lt_of_le hu with he | hlt
      · subst p
        exact h' ⟨hp,hd⟩
      exact h p ⟨⟨hl,by omega⟩,hp⟩ hd
  unfold noSmall
  simp only [h]
  split_ifs <;> tauto

private theorem cut_step (U V t n : ℕ) (ht : t < V) :
    cutState U V t n - cutState U V (t+1) n = sieveStop U V t n := by
  have hn : t+1 ∉ abovePrimes V (t+1) := by simp [abovePrimes]
  unfold cutState sieveStop
  rw [noSmall_step]
  by_cases hp : (t+1).Prime
  · have he : abovePrimes V t = insert (t+1) (abovePrimes V (t+1)) := by
      ext p
      simp only [abovePrimes,primesTo,mem_insert,mem_filter,mem_Icc]
      by_cases h : p = t+1
      · subst p
        exact iff_of_true ⟨⟨⟨hp.two_le,ht⟩,hp⟩,by omega⟩ (Or.inl rfl)
      simp only [h, false_or]
      exact and_congr_right fun _ => by omega
    rw [he,sum_powerset_insert hn,ite_eq_left hp,← sum_add_distrib]
    by_cases hd : t+1 ∣ n
    · rw [ite_eq_left ⟨hp,hd⟩,zero_mul,sub_zero]
      congr 1
      refine sum_congr rfl fun T hT => ?_
      have hsub := mem_powerset.mp hT
      have hnot : t+1 ∉ T := fun h => hn (hsub h)
      let d := ∏ p ∈ T, p
      have he' : (t+1)*d ∣ n ↔ d ∣ n := by
        refine ⟨fun h => dvd_trans (dvd_mul_left _ _) h, fun h => ?_⟩
        change (t+1) * (∏ p ∈ T, p) ∣ n
        rw [← prod_insert hnot (f := fun p : ℕ => p)]
        apply prod_primes_dvd
        · intro p h
          rcases mem_insert.mp h with rfl | h
          · exact hp.prime
          · exact (mem_filter.mp (mem_filter.mp (hsub h)).1).2.prime
        · intro p h'
          rcases mem_insert.mp h' with rfl | h'
          · exact hd
          · exact dvd_trans (dvd_prod_of_mem (fun p => p) h') h
      simp only [prod_insert hnot,card_insert_of_notMem hnot, pow_succ, mul_neg_one]
      have hle : d ≤ (t+1)*d := Nat.le_mul_of_pos_left d (by omega)
      dsimp only [d] at *
      simp only [he']
      split_ifs <;> first | solve | ring | omega
    · rw [ite_eq_right (fun h => hd h.2)]
      have hzero (T : Finset ℕ) : ¬ (t+1)*(∏ p ∈ T, p) ∣ n :=
        fun h => hd (dvd_trans (dvd_mul_right _ _) h)
      rw [← mul_sub]
      congr 1
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun T hT => ?_
      have hnot : t+1 ∉ T := fun h => hn (mem_powerset.mp hT h)
      simp [prod_insert hnot,hzero]
  · have he : abovePrimes V t = abovePrimes V (t+1) := by
      ext p
      simp only [abovePrimes,mem_filter,primesTo,mem_Icc]
      exact and_congr_right fun h => by
        have : p ≠ t+1 := fun he => hp (he ▸ h.2)
        omega
    simp [hp,he]

theorem cut_identity (U V n : ℕ) (hu : 1 ≤ U) :
    cutState U V 0 n = noSmall V n + ∑ t ∈ range V, sieveStop U V t n := by
  have hem : abovePrimes V V = ∅ := by
    ext p
    simp only [abovePrimes,mem_filter,primesTo,mem_Icc,notMem_empty,iff_false]
    omega
  have hV : cutState U V V n = noSmall V n := by
    simp [cutState,hem,hu]
  have hsum := sum_congr (s₁ := range V) rfl (fun t ht => cut_step U V t n (mem_range.mp ht))
  rw [sum_range_sub',hV] at hsum
  exact (sub_eq_iff_eq_add'.mp hsum)

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

noncomputable def roughPart (V j n : ℕ) : ℝ :=
  if n.primeFactorsList.length = j then Real.log n * noSmall V n else 0

theorem rough_partition {N V n : ℕ} (hv : 1 ≤ V) (hv' : V < n) (hnN : n ≤ N)
    (hV : N ≤ V^11) :
    w n + ∑ j ∈ Icc 2 10, roughPart V j n = Real.log n * noSmall V n := by
  by_cases hp : n.Prime
  · have hno : noSmall V n = 1 := by
      refine ite_eq_left ?_
      intro p hpm hd
      obtain ⟨hm,hpr⟩ := mem_filter.mp hpm
      have he := (Nat.prime_dvd_prime_iff_eq hpr hp).mp hd
      have := (mem_Icc.mp hm).2
      omega
    have hsum : ∑ j ∈ Icc 2 10, roughPart V j n = 0 := by
      refine sum_eq_zero fun j hj => ite_eq_right ?_
      have : n.primeFactorsList.length = 1 :=
        ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hp
      have := (mem_Icc.mp hj).1
      omega
    simp [w, hp, hsum, hno]
  simp only [w,ite_eq_right hp,zero_add]
  by_cases h : ∀ p ∈ primesTo V, ¬p ∣ n
  · have hr : ∀ p : ℕ, p.Prime → p ∣ n → V < p := by
      intro p hpr hd
      exact lt_of_not_ge fun hle => h p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le,hle⟩,hpr⟩) hd
    have hm := rough_factor_count (hv.trans_lt hv') hnN hV hr hp
    simp [roughPart,hm]
  · have hno : noSmall V n = 0 := ite_eq_right h
    simp [roughPart,hno]

theorem sieve_identity (U V n : ℕ) (hu : 1 ≤ U) :
    Real.log n * smallIE U V n = Real.log n * noSmall V n + stopWeight U V n := by
  have h0 : noSmall 0 n = 1 := by
    refine ite_eq_left ?_
    intro p hp
    have := mem_Icc.mp (mem_filter.mp hp).1
    omega
  have he : abovePrimes V 0 = primesTo V := by
    ext p
    exact mem_filter.trans (and_iff_left_of_imp fun hp => (mem_filter.mp hp).2.pos)
  have h := cut_identity U V n hu
  unfold cutState at h
  rw [he,h0,one_mul] at h
  unfold smallIE stopWeight
  rw [h,mul_add]

noncomputable def branchLimit (N : ℕ) := Nat.sqrt (bilinearCut N)

theorem rough_arc_eq {N V U a b L : ℕ} [NeZero L] (s : ZMod L)
    (hu : 1 ≤ U) (hv : 1 ≤ V) (hv' : V < N/6) (hV : N ≤ V ^ 11) (hsub : Icc a b ⊆ Icc (N/6) N) :
    arcSum s w a b + (∑ j ∈ Icc 2 10, arcSum s (roughPart V j) a b) +
        arcSum s (stopWeight U V) a b =
      arcSum s (fun n => Real.log n * smallIE U V n) a b := by
  unfold arcSum
  rw [sum_comm (s := Icc 2 10), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hl,hr⟩ := mem_Icc.mp (hsub hn)
  rw [← sum_mul, ← Complex.ofReal_sum, ← add_mul, ← Complex.ofReal_add,
    rough_partition hv (hv'.trans_le hl) hr hV, ← add_mul, ← Complex.ofReal_add, ← sieve_identity _ _ _ hu]

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

def shortWitness (N : ℕ) (I : Finset ℕ) {L : ℕ} [NeZero L] (s : ZMod L) : Prop :=
  ∃ a b : ℕ, Icc a b ⊆ I ∧ peakSize N < ‖arcSum s w a b‖ ∧
    peakSize N / 4 < ‖arcSum s (stopWeight (branchLimit N) (roughCut N)) a b‖

def compositeWitness (N : ℕ) (I : Finset ℕ) {L : ℕ} [NeZero L] (s : ZMod L) : Prop :=
  ∃ a b : ℕ, Icc a b ⊆ I ∧ peakSize N < ‖arcSum s w a b‖ ∧
    ‖arcSum s w a b + ∑ j ∈ Icc 2 10, arcSum s (roughPart (roughCut N) j) a b‖ ≤ peakSize N / 2 ∧
      ∃ j ∈ Icc 2 10, peakSize N / 18 < ‖arcSum s (roughPart (roughCut N) j) a b‖

set_option maxRecDepth 8192 in
theorem split_peak :
    ∀ᶠ N : ℕ in atTop, ∀ (L : ℕ) [NeZero L] (s : ZMod L), innerFar N s →
      ∀ I ⊆ Icc (N/6) N, (∃ a b, Icc a b ⊆ I ∧ peakSize N < ‖arcSum s w a b‖) →
        shortWitness N I s ∨ compositeWitness N I s := by
  filter_upwards [rough_parameters, local_sizes, smallIE_bound] with N hv hs hsmall
  rintro L _ s hf I hi ⟨a,b,hab,hz⟩
  let U := branchLimit N
  let V := roughCut N
  have hu : 1 ≤ U := Nat.sqrt_pos.mpr hs.1
  have hu' : U ≤ bilinearCut N := Nat.sqrt_le_self _
  have hsub := hab.trans hi
  have h := hsmall V L s hf a b hsub U hu'
  rw [← rough_arc_eq s hu hv.1 hv.2.1 hv.2.2 hsub] at h
  by_cases he : peakSize N / 4 < ‖arcSum s (stopWeight U V) a b‖
  · exact Or.inl ⟨a,b,hab,hz,he⟩
  let z := arcSum s w a b
  let C := fun j => arcSum s (roughPart V j) a b
  let c := ∑ j ∈ Icc 2 10, C j
  let t := arcSum s (stopWeight U V) a b
  have hclose : ‖z + c‖ ≤ peakSize N / 2 := by
    change ‖z + c + t‖ ≤ peakSize N / 4 at h
    change ¬ peakSize N / 4 < ‖t‖ at he
    have hl := norm_sub_le (z + c + t) t
    rw [add_sub_cancel_right] at hl
    linarith only [hl,he,h]
  refine Or.inr ⟨a,b,hab,hz,hclose,?_⟩
  by_contra! hle
  have hsum : ‖c‖ ≤ peakSize N / 2 := by
    refine (norm_sum_le_of_le _ hle).trans ?_
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
    norm_num
    linarith
  have hl := norm_sub_le (z + c) c
  rw [add_sub_cancel_right] at hl
  change peakSize N < ‖z‖ at hz
  linarith only [hz,hl,hclose,hsum]

def shortBlock (N L t : ℕ) [Fact L.Prime] : Prop :=
  ∃ s : ZMod L, innerFar N s ∧ (shortWitness N (innerWindow N t) s ∨
    shortWitness N (leftWindow N L t) s ∨ shortWitness N (rightWindow N L t) s)

def compositeTriple (N L t : ℕ) [Fact L.Prime] : Prop :=
  ∃ r k : ZMod L, stepArc N r ∧ polyFar N k ∧ innerFar N k ∧
    innerFar N (r / 6 - 2*k) ∧ innerFar N (k - r / 6) ∧
    compositeWitness N (innerWindow N t) (r / 6 - 2*k) ∧
    compositeWitness N (leftWindow N L t) (-k) ∧
    compositeWitness N (rightWindow N L t) (-(k - r / 6))

set_option maxRecDepth 8192 in
theorem minor_to_composite :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (L : ℕ) [Fact L.Prime], 25 * H N < L → L ≤ 50 * H N →
      ∀ t : ℕ, (N / 3 + 2 ≤ t * H N ∧ (t + 1) * H N + 2 ≤ 2 * N / 3) →
        minorTriple N L t → shortBlock N L t ∨ compositeTriple N L t := by
  filter_upwards [split_peak, eventually_height, long_rows] with N hs hh hlong
  rintro he L hprime hL _ t hrow ⟨r,k,hr,hk,hB,hA,hC,h₁,h₂,h₃⟩
  have hNp : ¬ N.Prime := by
    intro hp
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (even_iff_two_dvd.mp he)
    have := hh.1
    omega
  have h₀ : w 0 = 0 := by simp [w]
  have hN : w N = 0 := by simp [w,hNp]
  have hw := local_region (L := L) hlong hrow
  have hb := (inner_neg ..).mpr hB
  have hc := (inner_neg ..).mpr hC
  rcases hs L _ hA _ (subset_union_right.trans hw) (center_peak hL hh.1 _ h₀ hN h₁) with h | ha
  · exact Or.inl ⟨_,hA,Or.inl h⟩
  rcases hs L _ hb (leftWindow N L t) ((filter_subset _ _).trans (subset_union_left.trans hw))
    (left_peak k h₀ hN h₂) with h | hm
  · exact Or.inl ⟨_,hb,Or.inr (Or.inl h)⟩
  rcases hs L _ hc (rightWindow N L t) ((filter_subset _ _).trans (subset_union_left.trans hw))
    (right_peak _ h₀ hN h₃) with h | hn
  · exact Or.inl ⟨_,hc,Or.inr (Or.inr h)⟩
  exact Or.inr ⟨r,k,hr,hk,hB,hA,hC,ha,hm,hn⟩

end BilateralAnchor
