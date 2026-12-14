import Conjectures.Goldbach.Anon03Single.AsAtypicalCRT

open Finset
open scoped Classical
noncomputable section
namespace ASingle.Atypical

-- Adapted from the finite Brun sieve in Goldbach-Proofs,
-- ChowlaReflectedExceptionalPairs.lean (Apache-2.0).
private lemma alt_sum_choose (m k : ℕ) (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ)) =
      (-1 : ℝ) ^ k * ((m - 1).choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : (m.choose (r + 1) : ℝ) =
        ((m - 1).choose r : ℝ) + ((m - 1).choose (r + 1) : ℝ) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, Nat.choose_succ_succ]
      push_cast
      ring
    rw [hpascal, pow_succ]
    ring

private lemma sum_by_size (s : Finset ℕ) (r : ℕ) (f : ℕ → ℝ) :
    (∑ t ∈ s.powerset.filter (fun t => t.card ≤ r), f t.card) =
      ∑ j ∈ range (r + 1), f j * (s.card.choose j : ℝ) := by
  have hmap : ∀ t ∈ s.powerset.filter (fun t => t.card ≤ r), t.card ∈ range (r + 1) :=
    fun _ ht => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ht).2)
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) hmap]
  refine sum_congr rfl fun j hj => ?_
  have hset : (s.powerset.filter (fun t => t.card ≤ r)).filter (fun t => t.card = j) =
      s.powersetCard j := by
    have hjr := Nat.lt_succ_iff.mp (mem_range.mp hj)
    ext t
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hjr⟩, h.2⟩⟩
  rw [hset]
  calc
    _ = ∑ _ ∈ s.powersetCard j, f j := by
      refine sum_congr rfl fun t ht => ?_
      rw [(mem_powersetCard.mp ht).2]
    _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]

private lemma bonferroni_even_upper (s : Finset ℕ) (r : ℕ) :
    (if s = ∅ then (1 : ℝ) else 0) ≤
      ∑ t ∈ s.powerset.filter (fun t => t.card ≤ 2 * r), (-1 : ℝ) ^ t.card := by
  by_cases hs : s = ∅
  · subst s
    simp [Finset.sum_filter]
  · rw [ite_eq_right hs, sum_by_size s (2 * r) (fun j => (-1 : ℝ) ^ j),
      alt_sum_choose s.card (2 * r) (card_pos.mpr (nonempty_iff_ne_empty.mpr hs)), pow_mul]
    norm_num

-- Multiplying each term by 2 ^ D.card bounds the omitted tail using a single product.
private lemma large_subsets (P : Finset ℕ) (r : ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) (hr : 5 * (∑ p ∈ P, f p) ≤ (2 * r : ℝ)) :
    (∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r), ∏ p ∈ D, f p) ≤
      Real.exp (-(∑ p ∈ P, f p)) := by
  let Λ := ∑ p ∈ P, f p
  let tail := P.powerset.filter (fun D => ¬ D.card ≤ 2 * r)
  have hn : ∀ D ∈ P.powerset, 0 ≤ ∏ p ∈ D, f p := by
    intro D hD
    exact prod_nonneg fun p hp => hf p (mem_powerset.mp hD hp)
  have hpow : (2 : ℝ) ^ (2 * r) * (∑ D ∈ tail, ∏ p ∈ D, f p) ≤ Real.exp (2 * Λ) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ D ∈ tail, ∏ p ∈ D, 2 * f p := by
        refine sum_le_sum fun D hD => ?_
        rw [prod_mul_distrib, prod_const]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (le_of_not_ge (mem_filter.mp hD).2))
          (hn D (mem_filter.mp hD).1)
      _ ≤ ∑ D ∈ P.powerset, ∏ p ∈ D, 2 * f p := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun D hD _ => ?_
        rw [prod_mul_distrib, prod_const]
        exact mul_nonneg (by positivity) (hn D hD)
      _ = ∏ p ∈ P, (1 + 2 * f p) := (prod_one_add P).symm
      _ ≤ ∏ p ∈ P, Real.exp (2 * f p) := by
        refine prod_le_prod₀ (fun p hp => add_nonneg zero_le_one
          (mul_nonneg (by norm_num) (hf p hp))) fun p _ => ?_
        rw [add_comm]
        exact Real.add_one_le_exp _
      _ = Real.exp (2 * Λ) := by rw [← Real.exp_sum, ← mul_sum]
  have hlog : 3 * Λ ≤ ((2 * r : ℕ) : ℝ) * Real.log 2 := by
    push_cast
    have h2 : (3 / 5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    change 5 * Λ ≤ _ at hr
    linarith only [hr, mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2 * r)]
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ (2 * r))
  apply hpow.trans
  rw [show (2 : ℝ) ^ (2 * r) = Real.exp (((2 * r : ℕ) : ℝ) * Real.log 2) by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)], ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by change 2 * Λ ≤ _ + -Λ; linarith only [hlog])

private lemma main_sieve (P : Finset ℕ) (r : ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) (hf' : ∀ p ∈ P, f p ≤ 1)
    (hr : 5 * (∑ p ∈ P, f p) ≤ (2 * r : ℝ)) :
    (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
      (-1 : ℝ) ^ D.card * ∏ p ∈ D, f p) ≤ 2 * Real.exp (-(∑ p ∈ P, f p)) := by
  have hfull : (∏ p ∈ P, (1 - f p)) =
      ∑ D ∈ P.powerset, (-1 : ℝ) ^ D.card * ∏ p ∈ D, f p := by
    simpa only [prod_const_one, mul_one] using prod_sub (fun _ => (1 : ℝ)) f P
  have hm : (∏ p ∈ P, (1 - f p)) ≤ Real.exp (-(∑ p ∈ P, f p)) := by
    rw [← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun p hp => sub_nonneg.mpr (hf' p hp)) fun p _ => ?_
    linarith [Real.add_one_le_exp (-f p)]
  have hsplit := sum_filter_add_sum_filter_not P.powerset
    (fun D => D.card ≤ 2 * r) (fun D => (-1 : ℝ) ^ D.card * ∏ p ∈ D, f p)
  have ht : -(∑ D ∈ P.powerset.filter (fun D => ¬ D.card ≤ 2 * r),
      (-1 : ℝ) ^ D.card * ∏ p ∈ D, f p) ≤ Real.exp (-(∑ p ∈ P, f p)) := by
    rw [← sum_neg_distrib]
    refine le_trans (sum_le_sum ?_) (large_subsets P r f hf hr)
    intro D hD
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (prod_nonneg fun p hp => hf p (mem_powerset.mp (mem_filter.mp hD).1 hp))]
  linarith only [hfull, hm, hsplit, ht]

private lemma sift (S P : Finset ℕ) (r : ℕ) :
    ((S.filter fun n => ∀ p ∈ P, ¬ p ∣ n).card : ℝ) ≤
      ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * ((S.filter fun n => ∀ p ∈ D, p ∣ n).card : ℝ) := by
  let badP := fun n => P.filter (fun p => p ∣ n)
  have h1 : ((S.filter (fun n => ∀ p ∈ P, ¬ (p ∣ n))).card : ℝ) =
      ∑ n ∈ S, if badP n = ∅ then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    congr 2
    apply Finset.filter_congr
    intro n _
    simp [badP, Finset.filter_eq_empty_iff]
  have h2 : (∑ n ∈ S, if badP n = ∅ then (1 : ℝ) else 0) ≤
      ∑ n ∈ S,
        ∑ D ∈ (badP n).powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card :=
    Finset.sum_le_sum (fun n _ => bonferroni_even_upper (badP n) r)
  have hswap :
      (∑ n ∈ S,
        ∑ D ∈ (badP n).powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card) =
      ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card *
          ((S.filter (fun n => ∀ p ∈ D, p ∣ n)).card : ℝ) := by
    trans (∑ n ∈ S, ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        if ∀ p ∈ D, p ∣ n then (-1 : ℝ) ^ D.card else 0)
    · apply Finset.sum_congr rfl
      intro n _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext D
      simp only [badP, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨fun p hp => (Finset.mem_filter.mp (hsub hp)).1, hcard⟩,
          fun p hp => (Finset.mem_filter.mp (hsub hp)).2⟩
      · rintro ⟨⟨hsub, hcard⟩, hdiv⟩
        exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hsub hp, hdiv p hp⟩, hcard⟩
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro D _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, ← hswap]
  exact h2

private lemma count_hits {q : ℕ} (hq : 0 < q) (a T b : ℕ) (D : Finset ℕ)
    (hD : ∀ p ∈ D, Nat.Prime p ∧ q.Coprime p) :
    let S := (Ico a (a + T)).filter fun n => n % q = b % q
    |((S.filter fun n => ∀ p ∈ D, p ∣ n).card : ℝ) -
      (T : ℝ) / q * ∏ p ∈ D, (1 : ℝ) / p| ≤ 1 := by
  intro S
  have hd : 0 < ∏ p ∈ D, p := prod_pos fun p hp => (hD p hp).1.pos
  have hc : q.Coprime (∏ p ∈ D, p) := Nat.Coprime.prod_right fun p hp => (hD p hp).2
  have he : (S.filter fun n => ∀ p ∈ D, p ∣ n) =
      (Ico a (a + T)).filter fun n => n % q = b % q ∧ (∏ p ∈ D, p) ∣ n := by
    unfold S
    rw [filter_filter]
    refine filter_congr fun n _ => and_congr_right fun _ => ?_
    constructor
    · intro hall
      by_cases hn : n = 0
      · simp [hn]
      have hsub : D ⊆ n.primeFactors := fun p hp =>
        Nat.mem_primeFactors.mpr ⟨(hD p hp).1, hall p hp, hn⟩
      exact (prod_dvd_prod_of_subset D n.primeFactors (fun p => p) hsub).trans
        (Nat.prod_primeFactors_dvd n)
    · exact fun h p hp => (dvd_prod_of_mem (fun p => p) hp).trans h
  rw [he, prod_div_distrib, prod_const_one, ← Nat.cast_prod, one_div, ← div_eq_mul_inv]
  exact count_ap hq hd hc a T b

/-- Brun upper bound for an arithmetic progression sifted by a finite set of primes. -/
theorem brun_pure_sieve {q : ℕ} (hq : 0 < q) (a T b r : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ q.Coprime p)
    (hr : 5 * (∑ p ∈ P, (1 : ℝ) / p) ≤ (2 * r : ℝ)) :
    (((Ico a (a + T)).filter fun n => n % q = b % q ∧ ∀ p ∈ P, ¬ p ∣ n).card : ℝ) ≤
      2 * ((T : ℝ) / q) * Real.exp (-(∑ p ∈ P, (1 : ℝ) / p)) +
        ∑ m ∈ range (2 * r + 1), (P.card : ℝ) ^ m := by
  let S := (Ico a (a + T)).filter fun n => n % q = b % q
  let E := P.powerset.filter (fun D => D.card ≤ 2 * r)
  let f := fun p : ℕ => (1 : ℝ) / p
  have hmain := main_sieve P r f (fun _ _ => by unfold f; positivity)
    (fun p hp => by
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1.one_lt.le
      exact (div_le_one (by linarith : (0 : ℝ) < p)).mpr hp1) hr
  have herr : (∑ _D ∈ E, (1 : ℝ)) ≤ ∑ m ∈ range (2 * r + 1), (P.card : ℝ) ^ m := by
    rw [sum_by_size P (2 * r) (fun _ => (1 : ℝ))]
    refine sum_le_sum fun m _ => ?_
    rw [one_mul]
    exact_mod_cast Nat.choose_le_pow P.card m
  rw [← filter_filter]
  refine (sift S P r).trans ?_
  calc
    _ ≤ (T : ℝ) / q * (∑ D ∈ E, (-1 : ℝ) ^ D.card * ∏ p ∈ D, f p) +
        (∑ _D ∈ E, (1 : ℝ)) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun D hD => ?_
      have hsub := mem_powerset.mp (mem_filter.mp hD).1
      have h := count_hits hq a T b D (fun p hp => hP p (hsub hp))
      let c := ((S.filter fun n => ∀ p ∈ D, p ∣ n).card : ℝ)
      let z := (T : ℝ) / q * ∏ p ∈ D, f p
      have hs : |(-1 : ℝ) ^ D.card * (c - z)| ≤ 1 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact h
      change (-1 : ℝ) ^ D.card * c ≤ (T : ℝ) / q * ((-1 : ℝ) ^ D.card * ∏ p ∈ D, f p) + 1
      rw [mul_left_comm]
      change (-1 : ℝ) ^ D.card * c ≤ (-1 : ℝ) ^ D.card * z + 1
      linarith only [(abs_le.mp hs).2]
    _ ≤ (T : ℝ) / q * (2 * Real.exp (-(∑ p ∈ P, f p))) +
        ∑ m ∈ range (2 * r + 1), (P.card : ℝ) ^ m := by
      have hmul := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ (T : ℝ) / q)
      linarith only [hmul, herr]
    _ = _ := by rw [mul_left_comm, ← mul_assoc]

end ASingle.Atypical
end
