import Mathlib

/-!
SPDX-License-Identifier: Apache-2.0

The single progression estimate is from the Goldbach-Proofs contributors,
Anon03Single.AsAtypicalCRT. We split into the two disjoint residue classes
at each new prime before recursing on the remaining primes.

Adapted from Anon03Single.AsAtypicalBrun by the Goldbach-Proofs contributors.
Here a prime removes two classes in the progression.

From Anon03Single.AsAtypicalError by Goldbach-Proofs contributors,
with larger truncation and doubled counts for a pair of translates.
-/

section
namespace ADouble
open Finset
open scoped Classical

private lemma count_class {m : ℕ} (hm : 0 < m) (a T r : ℕ) :
    |(((Ico a (a+T)).filter fun n => n ≡ r [MOD m]).card:ℝ) - (T:ℝ)/m| ≤ 1 := by
  let S := (Ico a (a+T)).filter fun n => n ≡ r [MOD m]
  let x : ℚ := ((a:ℚ) - r) / m
  let y : ℚ := (((a+T:ℕ):ℚ) - r) / m
  have he : y - x = (T:ℚ) / m := by
    unfold x y
    push_cast
    ring
  have hxy : x ≤ y := sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ (T:ℚ)/m))
  have hcard : (S.card:ℤ) = ⌈y⌉ - ⌈x⌉ := by
    rw [show (S.card:ℤ) = max (⌈y⌉ - ⌈x⌉) 0 from Nat.Ico_filter_modEq_card a (a+T) hm r]
    exact max_eq_left (sub_nonneg.mpr (Int.ceil_mono hxy))
  have hc : (S.card:ℚ) = (⌈y⌉:ℚ) - ⌈x⌉ := by exact_mod_cast hcard
  have hbound : |(S.card:ℚ) - (T:ℚ)/m| ≤ 1 := by
    rw [hc, ← he, abs_le]
    constructor
    · linarith only [Int.le_ceil y, Int.ceil_lt_add_one x]
    · linarith only [Int.le_ceil x, Int.ceil_lt_add_one y]
  change |(S.card:ℝ) - (T:ℝ)/m| ≤ 1
  simpa using (Rat.cast_le (K := ℝ)).mpr hbound

def block (a T q b h : ℕ) (D : Finset ℕ) :=
  ((Ico a (a+T)).filter (fun n => n % q = b % q)).filter fun n =>
    ∀ p ∈ D, p ∣ n ∨ p ∣ n+h

lemma two_classes {q p h : ℕ} (hp : 0 < p) (hqp : q.Coprime p) (hh : ¬ p ∣ h)
    (a T b : ℕ) (D : Finset ℕ) :
    ∃ r s : ℕ, (block a T q b h (insert p D)).card =
      (block a T (q*p) r h D).card + (block a T (q*p) s h D).card := by
  obtain ⟨r,hrq,hrp⟩ := Nat.chineseRemainder hqp b 0
  obtain ⟨s,hsq,hsp⟩ := Nat.chineseRemainder hqp b (p*h-h)
  have he : p ∣ s+h := by
    rw [← Nat.modEq_zero_iff_dvd]
    refine (hsp.add_right h).trans ?_
    rw [Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp), Nat.modEq_zero_iff_dvd]
    exact dvd_mul_right _ _
  have hr (n : ℕ) : n % (q*p) = r % (q*p) ↔ n % q = b % q ∧ p ∣ n := by
    change n ≡ r [MOD q*p] ↔ n ≡ b [MOD q] ∧ p ∣ n
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hqp, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₁.trans hrq,h₂.trans hrp⟩,
      fun ⟨h₁,h₂⟩ => ⟨h₁.trans hrq.symm,h₂.trans hrp.symm⟩⟩
  have hs (n : ℕ) : n % (q*p) = s % (q*p) ↔ n % q = b % q ∧ p ∣ n+h := by
    change n ≡ s [MOD q*p] ↔ n ≡ b [MOD q] ∧ p ∣ n+h
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hqp, ← Nat.modEq_zero_iff_dvd]
    have hh' := Nat.modEq_zero_iff_dvd.mpr he
    exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₁.trans hsq,(h₂.add_right h).trans hh'⟩,
      fun ⟨h₁,h₂⟩ => ⟨h₁.trans hsq.symm,Nat.ModEq.add_right_cancel
        (Nat.ModEq.refl h) (h₂.trans hh'.symm)⟩⟩
  refine ⟨r,s,?_⟩
  have hu : block a T q b h (insert p D) =
      block a T (q*p) r h D ∪ block a T (q*p) s h D := by
    ext n
    simp only [block,mem_filter,mem_union,hr,hs,forall_mem_insert]
    tauto
  rw [hu]
  apply card_union_of_disjoint
  refine disjoint_left.mpr fun n hn hm => ?_
  have h₁ := ((hr n).mp (mem_filter.mp (mem_filter.mp hn).1).2).2
  have h₂ := ((hs n).mp (mem_filter.mp (mem_filter.mp hm).1).2).2
  exact hh ((Nat.dvd_add_iff_right h₁).mpr h₂)

theorem count_hits {q : ℕ} (hq : 0 < q) (a T b h : ℕ) (D : Finset ℕ)
    (hD : ∀ p ∈ D, Nat.Prime p ∧ q.Coprime p ∧ ¬p ∣ h) :
    |((block a T q b h D).card : ℝ) -
      (T : ℝ) / q * ∏ p ∈ D, (2:ℝ) / p| ≤ 2^D.card := by
  induction D using Finset.induction_on generalizing q b with
  | empty =>
    simp only [block, notMem_empty, false_implies, implies_true, filter_true_of_mem, prod_empty,
      mul_one, card_empty, pow_zero]
    exact count_class hq a T b
  | @insert p D hp ih =>
    obtain ⟨hpr,hc,hh⟩ := hD p (mem_insert_self ..)
    obtain ⟨r,s,he⟩ := two_classes hpr.pos hc hh a T b D
    have hD' : ∀ l ∈ D, l.Prime ∧ (q*p).Coprime l ∧ ¬l ∣ h := by
      intro l hl
      obtain ⟨hl',hql,hh'⟩ := hD l (mem_insert_of_mem hl)
      have hpl : p ≠ l := by rintro rfl; exact hp hl
      exact ⟨hl',hql.mul_left ((Nat.coprime_primes hpr hl').mpr hpl),hh'⟩
    have hr := ih (Nat.mul_pos hq hpr.pos) r hD'
    have hs := ih (Nat.mul_pos hq hpr.pos) s hD'
    rw [he, Nat.cast_add, prod_insert hp, card_insert_of_notMem hp, pow_succ]
    have hm : (T:ℝ)/q*(2/p * ∏ l ∈ D, (2:ℝ)/l) =
        2*((T:ℝ)/((q*p:ℕ):ℝ)*∏ l ∈ D, (2:ℝ)/l) := by
      rw [Nat.cast_mul, ← div_div]
      ring
    rw [hm, abs_le]
    constructor <;> linarith only [(abs_le.mp hr).1,(abs_le.mp hr).2,(abs_le.mp hs).1,(abs_le.mp hs).2]

end ADouble
end

section
open Finset
open scoped Classical
noncomputable section
namespace ADouble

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

private lemma sift (S P : Finset ℕ) (r h : ℕ) :
    ((S.filter fun n => ∀ p ∈ P, ¬ (p ∣ n ∨ p ∣ n+h)).card : ℝ) ≤
      ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * ((S.filter fun n => ∀ p ∈ D, p ∣ n ∨ p ∣ n+h).card : ℝ) := by
  let badP := fun n => P.filter (fun p => p ∣ n ∨ p ∣ n+h)
  have h1 : ((S.filter (fun n => ∀ p ∈ P, ¬ (p ∣ n ∨ p ∣ n+h))).card : ℝ) =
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
          ((S.filter (fun n => ∀ p ∈ D, p ∣ n ∨ p ∣ n+h)).card : ℝ) := by
    trans (∑ n ∈ S, ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2 * r),
        if ∀ p ∈ D, p ∣ n ∨ p ∣ n+h then (-1 : ℝ) ^ D.card else 0)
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

/-- Brun upper bound for an arithmetic progression sifted by a finite set of primes. -/
theorem brun_pure_sieve {q : ℕ} (hq : 0 < q) (a T b r h : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ q.Coprime p ∧ ¬ p ∣ h)
    (hr : 5 * (∑ p ∈ P, (2 : ℝ) / p) ≤ (2 * r : ℝ)) :
    (((Ico a (a + T)).filter fun n => n % q = b % q ∧ ∀ p ∈ P, ¬ (p ∣ n ∨ p ∣ n+h)).card : ℝ) ≤
      2 * ((T : ℝ) / q) * Real.exp (-(∑ p ∈ P, (2 : ℝ) / p)) +
        ∑ m ∈ range (2 * r + 1), ((2*P.card:ℕ) : ℝ) ^ m := by
  let S := (Ico a (a + T)).filter fun n => n % q = b % q
  let E := P.powerset.filter (fun D => D.card ≤ 2 * r)
  let f := fun p : ℕ => (2 : ℝ) / p
  have hmain := main_sieve P r f (fun _ _ => by unfold f; positivity)
    (fun p hp => by
      have hp1 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
      exact (div_le_one (by linarith : (0 : ℝ) < p)).mpr hp1) hr
  have herr : (∑ D ∈ E, (2 : ℝ)^D.card) ≤ ∑ m ∈ range (2 * r + 1), ((2*P.card:ℕ) : ℝ) ^ m := by
    rw [sum_by_size P (2 * r) (fun d => (2 : ℝ)^d)]
    refine sum_le_sum fun m _ => ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_pow P.card m) (by positivity)
  rw [← filter_filter]
  refine (sift S P r h).trans ?_
  calc
    _ ≤ (T : ℝ) / q * (∑ D ∈ E, (-1 : ℝ) ^ D.card * ∏ p ∈ D, f p) +
        (∑ D ∈ E, (2 : ℝ)^D.card) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun D hD => ?_
      have hsub := mem_powerset.mp (mem_filter.mp hD).1
      have hc := count_hits hq a T b h D (fun p hp => hP p (hsub hp))
      let c := ((S.filter fun n => ∀ p ∈ D, p ∣ n ∨ p ∣ n+h).card : ℝ)
      let z := (T : ℝ) / q * ∏ p ∈ D, f p
      have hs : |(-1 : ℝ) ^ D.card * (c - z)| ≤ (2:ℝ)^D.card := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hc
      change (-1 : ℝ) ^ D.card * c ≤ (T : ℝ) / q * ((-1 : ℝ) ^ D.card * ∏ p ∈ D, f p) + 2^D.card
      rw [mul_left_comm]
      change (-1 : ℝ) ^ D.card * c ≤ (-1 : ℝ) ^ D.card * z + 2^D.card
      linarith only [(abs_le.mp hs).2]
    _ ≤ (T : ℝ) / q * (2 * Real.exp (-(∑ p ∈ P, f p))) +
        ∑ m ∈ range (2 * r + 1), ((2*P.card:ℕ) : ℝ) ^ m := by
      have hmul := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ (T : ℝ) / q)
      linarith only [hmul, herr]
    _ = _ := by rw [mul_left_comm, ← mul_assoc]

end ADouble
end
end

section
namespace ADouble
open Finset Filter

private lemma error_sum_exp {r M : ℕ} {x : ℝ} (hx : 0 ≤ x) (hM : (M:ℝ) ≤ Real.exp x) :
    (∑ m ∈ range (2*r+1), (M:ℝ)^m) ≤ Real.exp (((2*r:ℕ):ℝ) * (1+x)) := by
  calc
    _ ≤ ∑ _m ∈ range (2*r+1), Real.exp x ^ (2*r) := by
      refine sum_le_sum fun m hm => ?_
      exact (pow_le_pow_left₀ (by positivity) hM m).trans
        (pow_le_pow_right₀ (Real.one_le_exp hx) (Nat.lt_succ_iff.mp (mem_range.mp hm)))
    _ = (((2*r:ℕ):ℝ)+1) * Real.exp x ^ (2*r) := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ Real.exp ((2*r:ℕ):ℝ) * Real.exp x ^ (2*r) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, mul_add, mul_one]

/- The logarithm of the error with the extra factor L^C is at most
   (126+C) * log L * L^α. Since α < 1, this is eventually at most L. -/
private lemma error_growth {α C : ℝ} (hα : 0 < α) (hα1 : α < 1) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ r : ℕ, (r:ℝ) ≤ 20*Real.log L + 1 →
      Real.exp (((2*r:ℕ):ℝ)*(1+(1+L^α))) * L^C ≤ Real.exp L := by
  have hsmall := (isLittleO_log_rpow_atTop (sub_pos.mpr hα1)).bound
    (show (0:ℝ) < 1/(126+C) by positivity)
  filter_upwards [hsmall, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with L hl hlog hL
  intro r hr
  have hpos := zero_lt_one.trans_le hL
  have hx := Real.one_le_rpow hL hα.le
  have hlog0 := zero_le_one.trans hlog
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog0,
    abs_of_nonneg (Real.rpow_nonneg hpos.le (1-α))] at hl
  have hl' : (126+C)*Real.log L ≤ L^(1-α) := by
    rw [mul_comm, ← le_div_iff₀ (by positivity : (0:ℝ) < 126+C)]
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hl
  have hr' : ((2*r:ℕ):ℝ) ≤ 42*Real.log L := by
    push_cast
    linarith only [hr,hlog]
  have h1 : ((2*r:ℕ):ℝ)*(1+(1+L^α)) ≤ 42*Real.log L * (3*L^α) :=
    mul_le_mul hr' (by linarith only [hx]) (by positivity) (by positivity)
  have h2 : Real.log L * C ≤ Real.log L * C * L^α :=
    le_mul_of_one_le_right (by positivity) hx
  rw [Real.rpow_def_of_pos hpos C, ← Real.exp_add, Real.exp_le_exp]
  calc
    _ ≤ (126+C)*Real.log L * L^α := by linarith only [h1,h2]
    _ ≤ L^(1-α) * L^α := mul_le_mul_of_nonneg_right hl' (by positivity)
    _ = L := by rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]

theorem ap_error {ε B D : ℝ} (he : 0 < ε) (he1 : ε < 1) (hB : 0 < B) (hD : 0 < D) :
    ∀ᶠ H : ℕ in atTop, ∀ q T r M : ℕ, 1 ≤ q → (q:ℝ) ≤ (Real.log H)^B →
      (H:ℝ)/(Real.log H)^D ≤ T → (r:ℝ) ≤ 20*Real.log (Real.log H)+1 →
      (M:ℝ) ≤ Real.exp ((Real.log H)^((1:ℝ)/2-ε/8)) →
      (∑ m ∈ range (2*r+1), ((2*M:ℕ):ℝ)^m) ≤ (T:ℝ)/q/(Real.log H) := by
  let α : ℝ := 1/2 - ε/8
  have hlim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg := error_growth (show 0 < α by unfold α; linarith only [he1])
    (show α < 1 by unfold α; linarith only [he]) (show 0 < D+B+1 by positivity)
  filter_upwards [hlim.eventually hg, eventually_gt_atTop 1] with H hH h1
  intro q T r M hq hq' hT hr hM
  have hpos : 1 < (H:ℝ) := by exact_mod_cast h1
  have hL := Real.log_pos hpos
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have hM' : ((2*M:ℕ):ℝ) ≤ Real.exp (1+Real.log H ^ α) := by
    rw [Nat.cast_mul, Nat.cast_ofNat,Real.exp_add]
    exact mul_le_mul (by linarith only [Real.add_one_le_exp 1]) hM (by positivity) (Real.exp_pos _).le
  have hs := (mul_le_mul_of_nonneg_right
    (error_sum_exp (by positivity) hM')
    (Real.rpow_nonneg hL.le (D+B+1))).trans (hH r hr)
  dsimp only [Function.comp_apply] at hs
  rw [Real.exp_log (by linarith only [hpos]), Real.rpow_add hL,
    Real.rpow_add hL, Real.rpow_one] at hs
  rw [le_div_iff₀ hL, le_div_iff₀ hq0]
  refine le_trans ?_ hT
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
  calc
    _ ≤ (∑ m ∈ range (2*r+1), ((2*M:ℕ):ℝ)^m) * Real.log H * (Real.log H)^B * (Real.log H)^D := by
      gcongr
    _ ≤ _ := by linarith only [hs]

end ADouble
end
