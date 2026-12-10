import Mathlib
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Defs
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Brun

/-!
The integers `n` of an interval and of a residue class that are prime to `N` and for which
`N - a n` has no prime factor up to `z`: Brun's pure sieve for integers.
-/

namespace KcThm12

open Finset

/-! ### Counting a residue class in an interval -/

/-- The number of integers of an interval lying in a fixed residue class modulo `M` differs
from the length of the interval divided by `M` by at most one. -/
theorem sieveM_count_class (M r n₁ m : ℕ) (hM : 0 < M) (h : n₁ ≤ m + 1) :
    |(((Finset.Icc n₁ m).filter (fun n => n % M = r % M)).card : ℝ) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (M : ℝ)| ≤ 1 := by
  have hset : (Finset.Icc n₁ m).filter (fun n => n % M = r % M) =
      (Finset.Ico n₁ (m + 1)).filter (fun x => Nat.ModEq M x r) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Nat.lt_add_one_iff]
    exact Iff.rfl
  rw [hset]
  have hcard : (((Finset.Ico n₁ (m + 1)).filter (fun x => Nat.ModEq M x r)).card : ℤ) =
      max (⌈(((m + 1 : ℕ) : ℚ) - (r : ℚ)) / (M : ℚ)⌉ - ⌈((n₁ : ℚ) - (r : ℚ)) / (M : ℚ)⌉) 0 :=
    Nat.Ico_filter_modEq_card n₁ (m + 1) hM r
  obtain ⟨c, hc⟩ : ∃ c : ℕ,
      c = ((Finset.Ico n₁ (m + 1)).filter (fun x => Nat.ModEq M x r)).card := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = m + 1 - n₁ := ⟨_, rfl⟩
  rw [← hc] at hcard ⊢
  rw [← hk]
  have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  obtain ⟨x, hx⟩ : ∃ x : ℚ, x = (((m + 1 : ℕ) : ℚ) - (r : ℚ)) / (M : ℚ) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℚ, y = ((n₁ : ℚ) - (r : ℚ)) / (M : ℚ) := ⟨_, rfl⟩
  rw [← hx, ← hy] at hcard
  have hxy : x - y = (k : ℚ) / (M : ℚ) := by
    rw [hx, hy, hk, Nat.cast_sub h]
    ring
  have hyx : y ≤ x := by
    have h0 : (0 : ℚ) ≤ (k : ℚ) / (M : ℚ) := by positivity
    linarith
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono hyx))] at hcard
  have h1 := Int.le_ceil x
  have h2 := Int.ceil_lt_add_one x
  have h3 := Int.le_ceil y
  have h4 := Int.ceil_lt_add_one y
  have hcq : (c : ℚ) = (⌈x⌉ : ℚ) - (⌈y⌉ : ℚ) := by
    have h5 : (((c : ℕ) : ℤ) : ℚ) = ((⌈x⌉ - ⌈y⌉ : ℤ) : ℚ) := by rw [hcard]
    push_cast at h5
    exact h5
  have hq : |(c : ℚ) - (k : ℚ) / (M : ℚ)| ≤ 1 := by
    rw [hcq, ← hxy, abs_le]
    constructor <;> linarith
  have hr : ((|(c : ℚ) - (k : ℚ) / (M : ℚ)| : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr hq
  push_cast at hr
  exact hr

/-! ### The residue class cut out by the divisibility conditions -/

/-- For `Q` prime to `a` and to `e`, the conditions `Q ∣ N - a n` and `e ∣ n` describe one
residue class modulo `Q e` (among the `n` with `a n ≤ N`). -/
theorem sieveM_class (N a Q e : ℕ) (hQ : Q ≠ 0) (haQ : Nat.Coprime a Q)
    (hQe : Nat.Coprime Q e) :
    ∃ r : ℕ, ∀ n : ℕ, a * n ≤ N →
      ((Q ∣ N - a * n ∧ e ∣ n) ↔ n % (Q * e) = r % (Q * e)) := by
  obtain ⟨r₁, -, hr₁⟩ := Nat.exists_mul_mod_eq_of_coprime N haQ hQ
  have hr₁' : Nat.ModEq Q (a * r₁) N := hr₁
  obtain ⟨r, hc1, hc2⟩ : ∃ r : ℕ, Nat.ModEq Q r r₁ ∧ Nat.ModEq e r 0 :=
    ⟨(Nat.chineseRemainder hQe r₁ 0 : ℕ), (Nat.chineseRemainder hQe r₁ 0).prop⟩
  refine ⟨r, fun n hn => ?_⟩
  have h1 : Q ∣ N - a * n ↔ Nat.ModEq Q n r := by
    rw [← Nat.modEq_iff_dvd' hn]
    constructor
    · intro h
      have h2 : Nat.ModEq Q (a * n) (a * r) :=
        h.trans (hr₁'.symm.trans (hc1.symm.mul_left a))
      exact Nat.ModEq.cancel_left_of_coprime haQ.symm h2
    · intro h
      exact (h.mul_left a).trans ((hc1.mul_left a).trans hr₁')
  have h2 : e ∣ n ↔ Nat.ModEq e n r := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => h.trans hc2.symm, fun h => h.trans hc2⟩
  rw [h1, h2, Nat.modEq_and_modEq_iff_modEq_mul hQe]
  exact Iff.rfl

/-- Divisibility by a product of distinct primes. -/
theorem sieveM_prod_dvd_iff (T : Finset ℕ) (hT : ∀ l ∈ T, Nat.Prime l) (x : ℕ) :
    (∏ l ∈ T, l) ∣ x ↔ ∀ l ∈ T, l ∣ x := by
  constructor
  · intro h l hl
    exact (Finset.dvd_prod_of_mem (fun i => i) hl).trans h
  · intro h
    exact Finset.prod_primes_dvd x (fun l hl => (hT l hl).prime) h

/-! ### The sifting primes -/

theorem sieveM_zz_pos (N : ℕ) : 0 < zz N := Real.exp_pos _

theorem sieveM_mem_PA {N a l : ℕ} (hl : l ∈ PA N a) :
    l.Prime ∧ ¬ l ∣ a ∧ ¬ l ∣ N ∧ (l : ℝ) ≤ zz N := by
  unfold PA at hl
  rw [Finset.mem_filter, Finset.mem_range] at hl
  obtain ⟨hlt, hp, h1, h2⟩ := hl
  refine ⟨hp, h1, h2, ?_⟩
  have h3 : l ≤ Nat.floor (zz N) := Nat.lt_add_one_iff.mp hlt
  exact le_trans (Nat.cast_le.mpr h3) (Nat.floor_le (sieveM_zz_pos N).le)

/-- A `z`-smooth number and a `z`-rough number are coprime. -/
theorem sieveM_coprime_smooth_rough {N a h : ℕ} (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hap : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz N)
    (hhp : ∀ p ∈ h.primeFactors, zz N < (p : ℝ)) : Nat.Coprime a h := by
  apply Nat.coprime_of_dvd
  intro k hk hka hkh
  have h1 := hap k (Nat.mem_primeFactors.mpr ⟨hk, hka, by omega⟩)
  have h2 := hhp k (Nat.mem_primeFactors.mpr ⟨hk, hkh, by omega⟩)
  linarith

theorem sieveM_coprime_rough_PA {N a h l : ℕ} (hh : 1 ≤ h)
    (hhp : ∀ p ∈ h.primeFactors, zz N < (p : ℝ)) (hl : l ∈ PA N a) : Nat.Coprime h l := by
  obtain ⟨hp, -, -, hlz⟩ := sieveM_mem_PA hl
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hlh
  have h1 := hhp l (Nat.mem_primeFactors.mpr ⟨hp, hlh, by omega⟩)
  linarith

/-- Coprimality to `N` in terms of the prime factors of `N`. -/
theorem sieveM_coprime_iff {N : ℕ} (hN : N ≠ 0) (n : ℕ) :
    Nat.Coprime n N ↔ ∀ l ∈ N.primeFactors, ¬ l ∣ n := by
  constructor
  · intro hc l hl hln
    have hp := Nat.prime_of_mem_primeFactors hl
    have h1 : l ∣ Nat.gcd n N := Nat.dvd_gcd hln (Nat.dvd_of_mem_primeFactors hl)
    have h2 : Nat.gcd n N = 1 := hc
    rw [h2] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  · intro hall
    apply Nat.coprime_of_dvd
    intro k hk hkn hkN
    exact hall k (Nat.mem_primeFactors.mpr ⟨hk, hkN, hN⟩) hkn

/-! ### The level of distribution -/

/-- Level of distribution for a pair of sets of sifting primes: `T₁` among the primes of
`PA N a` (conditions on `N - a n`) and `T₂` among the prime factors of `N` (conditions on `n`). -/
theorem sieveM_level_pair (N a h n₁ m : ℕ)
    (ha : 1 ≤ a) (hap : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz N)
    (hh : 1 ≤ h) (hhN : Nat.Coprime h N) (hhp : ∀ p ∈ h.primeFactors, zz N < (p : ℝ))
    (hnm : n₁ ≤ m + 1) (ham : a * m ≤ N)
    (T₁ T₂ : Finset ℕ) (hT₁ : ∀ l ∈ T₁, l ∈ PA N a) (hT₂ : ∀ l ∈ T₂, l ∈ N.primeFactors) :
    |(((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n ∧
          (∀ l ∈ T₁, l ∣ N - a * n) ∧ ∀ l ∈ T₂, l ∣ n)).card : ℝ) -
        ((m + 1 - n₁ : ℕ) : ℝ) /
          ((h : ℝ) * ((∏ l ∈ T₁, (l : ℝ)) * ∏ l ∈ T₂, (l : ℝ)))| ≤ 1 := by
  have hprime1 : ∀ l ∈ T₁, Nat.Prime l := fun l hl => (sieveM_mem_PA (hT₁ l hl)).1
  have hprime2 : ∀ l ∈ T₂, Nat.Prime l := fun l hl => Nat.prime_of_mem_primeFactors (hT₂ l hl)
  have hQ1 : Nat.Coprime h (∏ l ∈ T₁, l) :=
    Nat.Coprime.prod_right (fun l hl => sieveM_coprime_rough_PA hh hhp (hT₁ l hl))
  have haQ : Nat.Coprime a (h * ∏ l ∈ T₁, l) := by
    apply Nat.Coprime.mul_right (sieveM_coprime_smooth_rough ha hh hap hhp)
    apply Nat.Coprime.prod_right
    intro l hl
    obtain ⟨hp, hla, -, -⟩ := sieveM_mem_PA (hT₁ l hl)
    exact ((hp.coprime_iff_not_dvd).mpr hla).symm
  have hQe : Nat.Coprime (h * ∏ l ∈ T₁, l) (∏ l ∈ T₂, l) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.prod_right
      intro l hl
      exact Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (hT₂ l hl)) hhN
    · apply Nat.Coprime.prod_left
      intro l₁ h₁
      apply Nat.Coprime.prod_right
      intro l₂ h₂
      obtain ⟨hp, -, hlN, -⟩ := sieveM_mem_PA (hT₁ l₁ h₁)
      exact (hp.coprime_iff_not_dvd).mpr
        (fun hd => hlN (hd.trans (Nat.dvd_of_mem_primeFactors (hT₂ l₂ h₂))))
  have he1 : ∏ l ∈ T₁, l ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun l hl => (hprime1 l hl).ne_zero)
  have he2 : ∏ l ∈ T₂, l ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun l hl => (hprime2 l hl).ne_zero)
  have hQ0 : h * ∏ l ∈ T₁, l ≠ 0 := Nat.mul_ne_zero (by omega) he1
  obtain ⟨r, hr⟩ := sieveM_class N a (h * ∏ l ∈ T₁, l) (∏ l ∈ T₂, l) hQ0 haQ hQe
  have hset : (Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n ∧
        (∀ l ∈ T₁, l ∣ N - a * n) ∧ ∀ l ∈ T₂, l ∣ n) =
      (Finset.Icc n₁ m).filter (fun n => n % (h * (∏ l ∈ T₁, l) * ∏ l ∈ T₂, l) =
        r % (h * (∏ l ∈ T₁, l) * ∏ l ∈ T₂, l)) := by
    apply Finset.filter_congr
    intro n hn
    have hn2 : a * n ≤ N := le_trans (Nat.mul_le_mul_left a (Finset.mem_Icc.mp hn).2) ham
    refine Iff.trans ?_ (hr n hn2)
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd hQ1 h1
        ((sieveM_prod_dvd_iff T₁ hprime1 _).mpr h2), (sieveM_prod_dvd_iff T₂ hprime2 _).mpr h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨(Nat.dvd_mul_right _ _).trans h1,
        (sieveM_prod_dvd_iff T₁ hprime1 _).mp ((Nat.dvd_mul_left _ _).trans h1),
        (sieveM_prod_dvd_iff T₂ hprime2 _).mp h3⟩
  rw [hset]
  have hM0 : 0 < h * (∏ l ∈ T₁, l) * ∏ l ∈ T₂, l :=
    Nat.pos_of_ne_zero (Nat.mul_ne_zero hQ0 he2)
  have key := sieveM_count_class (h * (∏ l ∈ T₁, l) * ∏ l ∈ T₂, l) r n₁ m hM0 hnm
  have hcast : ((h * (∏ l ∈ T₁, l) * ∏ l ∈ T₂, l : ℕ) : ℝ) =
      (h : ℝ) * ((∏ l ∈ T₁, (l : ℝ)) * ∏ l ∈ T₂, (l : ℝ)) := by
    push_cast
    ring
  rw [hcast] at key
  exact key

/-- Level of distribution in the form needed by the pure sieve: the sifting set is
`PA N a ∪ N.primeFactors`, with remainder at most one for every subset. -/
theorem sieveM_level (N a h n₁ m : ℕ)
    (ha : 1 ≤ a) (hap : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz N)
    (hh : 1 ≤ h) (hhN : Nat.Coprime h N) (hhp : ∀ p ∈ h.primeFactors, zz N < (p : ℝ))
    (hnm : n₁ ≤ m + 1) (ham : a * m ≤ N)
    (T : Finset ℕ) (hT : T ⊆ PA N a ∪ N.primeFactors) :
    |(∑ _n ∈ ((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n)).filter
          (fun n => T ⊆ (PA N a).filter (fun l => l ∣ N - a * n) ∪
            N.primeFactors.filter (fun l => l ∣ n)), (1 : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) * ∏ l ∈ T, (1 : ℝ) / (l : ℝ)| ≤ 1 := by
  have hT1 : ∀ l ∈ T.filter (fun l => ¬ l ∣ N), l ∈ PA N a := by
    intro l hl
    rw [Finset.mem_filter] at hl
    rcases Finset.mem_union.mp (hT hl.1) with h1 | h1
    · exact h1
    · exact absurd (Nat.dvd_of_mem_primeFactors h1) hl.2
  have hT2 : ∀ l ∈ T.filter (fun l => l ∣ N), l ∈ N.primeFactors := by
    intro l hl
    rw [Finset.mem_filter] at hl
    rcases Finset.mem_union.mp (hT hl.1) with h1 | h1
    · exact absurd hl.2 (sieveM_mem_PA h1).2.2.1
    · exact h1
  have key := sieveM_level_pair N a h n₁ m ha hap hh hhN hhp hnm ham
    (T.filter (fun l => ¬ l ∣ N)) (T.filter (fun l => l ∣ N)) hT1 hT2
  have hset : ((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n)).filter
        (fun n => T ⊆ (PA N a).filter (fun l => l ∣ N - a * n) ∪
          N.primeFactors.filter (fun l => l ∣ n)) =
      (Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n ∧
        (∀ l ∈ T.filter (fun l => ¬ l ∣ N), l ∣ N - a * n) ∧
          ∀ l ∈ T.filter (fun l => l ∣ N), l ∣ n) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro n _
    apply and_congr_right
    intro _
    constructor
    · intro hsub
      constructor
      · intro l hl
        have hl' := Finset.mem_filter.mp hl
        rcases Finset.mem_union.mp (hsub hl'.1) with h1 | h1
        · exact (Finset.mem_filter.mp h1).2
        · exact absurd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1) hl'.2
      · intro l hl
        have hl' := Finset.mem_filter.mp hl
        rcases Finset.mem_union.mp (hsub hl'.1) with h1 | h1
        · exact absurd hl'.2 (sieveM_mem_PA (Finset.mem_filter.mp h1).1).2.2.1
        · exact (Finset.mem_filter.mp h1).2
    · rintro ⟨h1, h2⟩ l hl
      by_cases hlN : l ∣ N
      · have hl2 : l ∈ T.filter (fun l => l ∣ N) := Finset.mem_filter.mpr ⟨hl, hlN⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT2 l hl2, h2 l hl2⟩)
      · have hl1 : l ∈ T.filter (fun l => ¬ l ∣ N) := Finset.mem_filter.mpr ⟨hl, hlN⟩
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT1 l hl1, h1 l hl1⟩)
  have hprod : ∏ l ∈ T, (1 : ℝ) / (l : ℝ) =
      1 / ((∏ l ∈ T.filter (fun l => ¬ l ∣ N), (l : ℝ)) *
        ∏ l ∈ T.filter (fun l => l ∣ N), (l : ℝ)) := by
    have h1 := Finset.prod_filter_mul_prod_filter_not T (fun l => l ∣ N) (fun l => (l : ℝ))
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← h1, mul_comm]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hset, hprod, div_mul_div_comm, mul_one]
  exact key

/-! ### The sum of the densities and the number of sifting primes -/

theorem sieveM_sum_inv_le_range (S : Finset ℕ) :
    (∀ l ∈ S, 1 ≤ l) →
      ∑ l ∈ S, (1 : ℝ) / (l : ℝ) ≤ ∑ j ∈ Finset.range S.card, (1 : ℝ) / ((j : ℝ) + 1) := by
  refine Finset.induction_on_max S ?_ ?_
  · intro _
    simp
  · intro a s hmax ih hS
    have has : a ∉ s := fun h => lt_irrefl a (hmax a h)
    have hs : ∀ l ∈ s, 1 ≤ l := fun l hl => hS l (Finset.mem_insert_of_mem hl)
    have hcard : s.card + 1 ≤ a := by
      have hsub : s ⊆ Finset.Ico 1 a := fun l hl => Finset.mem_Ico.mpr ⟨hs l hl, hmax l hl⟩
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Ico] at h1
      have h2 : 1 ≤ a := hS a (Finset.mem_insert_self a s)
      omega
    rw [Finset.sum_insert has, Finset.card_insert_of_notMem has, Finset.sum_range_succ]
    have h1 : (1 : ℝ) / (a : ℝ) ≤ 1 / ((s.card : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hcard
    linarith [ih hs]

/-- The sum of the reciprocals of the elements of a finite set of positive integers is at
most `1 + log` of its number of elements. -/
theorem sieveM_sum_inv_le (S : Finset ℕ) (hS : ∀ l ∈ S, 1 ≤ l) :
    ∑ l ∈ S, (1 : ℝ) / (l : ℝ) ≤ 1 + Real.log (S.card : ℝ) := by
  refine le_trans (sieveM_sum_inv_le_range S hS) ?_
  have h := harmonic_le_one_add_log S.card
  have h2 : ((harmonic S.card : ℚ) : ℝ) =
      ∑ j ∈ Finset.range S.card, (1 : ℝ) / ((j : ℝ) + 1) := by
    simp [harmonic]
  rw [← h2]
  exact h

/-- The number of prime factors of `N` is at most `2 log N`. -/
theorem sieveM_card_primeFactors_le (N : ℕ) (hN : N ≠ 0) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have h1 : 2 ^ N.primeFactors.card ≤ N := by
    calc 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _
            (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)
  have h3 : (2 : ℝ) ^ N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast h1
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h4
  have h5 : (1 / 2 : ℝ) < Real.log 2 := by
    have h6 := Real.log_two_gt_d9
    linarith
  have h7 : (0 : ℝ) ≤ (N.primeFactors.card : ℝ) := Nat.cast_nonneg _
  have h8 := mul_le_mul_of_nonneg_left h5.le h7
  linarith

theorem sieveM_card_P_le (N a : ℕ) (hN : N ≠ 0) :
    ((PA N a ∪ N.primeFactors).card : ℝ) ≤ zz N + 1 + 2 * Real.log (N : ℝ) := by
  have h1 : (PA N a ∪ N.primeFactors).card ≤ (PA N a).card + N.primeFactors.card :=
    Finset.card_union_le _ _
  have h2 : (PA N a).card ≤ Nat.floor (zz N) + 1 := by
    unfold PA
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [Finset.card_range]
  have h3 : ((Nat.floor (zz N) : ℕ) : ℝ) ≤ zz N := Nat.floor_le (sieveM_zz_pos N).le
  have h4 := sieveM_card_primeFactors_le N hN
  have h5 : ((PA N a ∪ N.primeFactors).card : ℝ) ≤
      ((PA N a).card : ℝ) + (N.primeFactors.card : ℝ) := by exact_mod_cast h1
  have h6 : ((PA N a).card : ℝ) ≤ ((Nat.floor (zz N) : ℕ) : ℝ) + 1 := by exact_mod_cast h2
  linarith

theorem sieveM_log_card_le (c : ℕ) (s : ℝ) (hc : (c : ℝ) ≤ 2 * Real.exp s) (hs : 0 ≤ s) :
    Real.log (c : ℝ) ≤ 1 + s := by
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    linarith
  · have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast h0
    have h1 := Real.log_le_log hc0 hc
    rw [Real.log_mul (by norm_num) (Real.exp_pos s).ne', Real.log_exp] at h1
    have h2 : Real.log 2 < 1 := by
      have h3 := Real.log_two_lt_d9
      linarith
    linarith

/-! ### The large-`N` numerical facts -/

theorem sieveM_eventually :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (60 : ℝ) ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 8) := by
  have h2 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / 8)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, (60 : ℝ) ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 8) :=
    (h1.comp h2).eventually (Filter.eventually_ge_atTop 60)
  exact Filter.eventually_atTop.mp h3

theorem sieveM_numeric (N : ℕ) (hw : (60 : ℝ) ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 8)) :
    N ≠ 0 ∧ 2 ≤ Real.log (N : ℝ) ^ ((3 : ℝ) / 8) ∧
    2 * Real.log (N : ℝ) + 2 ≤ Real.exp (Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) ∧
    1800 * (Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 ≤ Real.log (N : ℝ) := by
  have hN : N ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, Real.log_zero, Real.zero_rpow (by norm_num)] at hw
    norm_num at hw
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (N : ℝ) := ⟨_, rfl⟩
  rw [← hL] at hw hL0 ⊢
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = L ^ ((1 : ℝ) / 8) := ⟨_, rfl⟩
  rw [← hwdef] at hw
  have hs : L ^ ((3 : ℝ) / 8) = w ^ 3 := by
    rw [hwdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0]
    norm_num
  have hL8 : L = w ^ 8 := by
    rw [hwdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0]
    norm_num
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hw8 : (1 : ℝ) ≤ w ^ 8 := one_le_pow₀ (by linarith)
  rw [hs]
  refine ⟨hN, ?_, ?_, ?_⟩
  · calc (2 : ℝ) ≤ 60 ^ 3 := by norm_num
      _ ≤ w ^ 3 := pow_le_pow_left₀ (by norm_num) hw 3
  · have h1 : (w ^ 3) ^ 3 / 6 ≤ Real.exp (w ^ 3) := by
      have h := Real.pow_div_factorial_le_exp (x := w ^ 3) (by positivity) 3
      have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by
        rw [show Nat.factorial 3 = 6 from rfl]
        norm_num
      rw [h6] at h
      exact h
    have h2 : (w ^ 3) ^ 3 = w * w ^ 8 := by ring
    have h3 : 60 * w ^ 8 ≤ w * w ^ 8 := mul_le_mul_of_nonneg_right hw (by positivity)
    rw [hL8]
    linarith
  · have h1 : (w ^ 3) ^ 2 = w ^ 6 := by ring
    have h2 : w ^ 8 = w ^ 2 * w ^ 6 := by ring
    have h3 : (1800 : ℝ) ≤ w ^ 2 := by nlinarith
    have h4 : 1800 * w ^ 6 ≤ w ^ 2 * w ^ 6 := mul_le_mul_of_nonneg_right h3 (by positivity)
    rw [h1, hL8]
    linarith

/-- The truncation term of the pure sieve is exponentially small. -/
theorem sieveM_tail_le (s : ℝ) (hs : 1 ≤ s) (R : ℕ) (hR : 16 * s ≤ (R : ℝ) + 1) :
    3 * (1 / 2 : ℝ) ^ (R + 1) ≤ Real.exp (-s) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  have h2 : (1 / 2 : ℝ) ^ (R + 1) ≤ Real.exp (-(1 / 2)) ^ (R + 1) :=
    pow_le_pow_left₀ (by norm_num) h1 (R + 1)
  have h3 : Real.exp (-(1 / 2)) ^ (R + 1) = Real.exp (((R + 1 : ℕ) : ℝ) * (-(1 / 2))) :=
    (Real.exp_nat_mul _ _).symm
  have h4 : Real.exp (((R + 1 : ℕ) : ℝ) * (-(1 / 2))) ≤ Real.exp (-(8 * s)) := by
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have h5 : (3 : ℝ) ≤ Real.exp (7 * s) := by
    have h := Real.add_one_le_exp (7 * s)
    linarith
  have h6 : Real.exp (7 * s) * Real.exp (-(8 * s)) = Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h7 : (1 / 2 : ℝ) ^ (R + 1) ≤ Real.exp (-(8 * s)) := by
    rw [h3] at h2
    exact h2.trans h4
  calc 3 * (1 / 2 : ℝ) ^ (R + 1) ≤ Real.exp (7 * s) * Real.exp (-(8 * s)) :=
        mul_le_mul h5 h7 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-s) := h6

/-- The number of subsets of bounded size of the sifting set is a small power of `N`. -/
theorem sieveM_count_le (N : ℕ) (hN : N ≠ 0) (s : ℝ) (hs : 1 ≤ s)
    (hsL : 1800 * s ^ 2 ≤ Real.log (N : ℝ)) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : K ≤ Real.exp (2 * s)) (R : ℕ) (hR : (R : ℝ) + 1 ≤ 16 * s + 2) :
    K ^ (R + 1) ≤ (N : ℝ) ^ ((1 : ℝ) / 50) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [Real.rpow_def_of_pos hNpos]
  have h1 : ((R : ℝ) + 1) * (2 * s) ≤ (16 * s + 2) * (2 * s) :=
    mul_le_mul_of_nonneg_right hR (by linarith)
  have h2 : (16 * s + 2) * (2 * s) = 32 * s ^ 2 + 4 * s := by ring
  have h3 : s ≤ s ^ 2 := by nlinarith
  calc K ^ (R + 1) ≤ Real.exp (2 * s) ^ (R + 1) := pow_le_pow_left₀ hK0 hK (R + 1)
    _ = Real.exp (((R + 1 : ℕ) : ℝ) * (2 * s)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Real.log (N : ℝ) * (1 / 50)) := by
        apply Real.exp_le_exp.mpr
        push_cast
        linarith

/-! ### The pure sieve -/

/-- The pure sieve applied to the integers `n` of the interval with `h ∣ N - a n`, with free
truncation parameter `R` and any bound `G` for the sum of the densities. -/
theorem sieveM_apply (N a h n₁ m : ℕ) (hN : N ≠ 0)
    (ha : 1 ≤ a) (hap : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz N)
    (hh : 1 ≤ h) (hhN : Nat.Coprime h N) (hhp : ∀ p ∈ h.primeFactors, zz N < (p : ℝ))
    (hnm : n₁ ≤ m + 1) (ham : a * m ≤ N) (R : ℕ) (G : ℝ)
    (hG : ∑ l ∈ PA N a ∪ N.primeFactors, (1 : ℝ) / (l : ℝ) ≤ G)
    (hGR : 2 * G ≤ (R : ℝ) + 2) :
    |(((Finset.Icc n₁ m).filter (fun n => Nat.Coprime n N ∧ h ∣ N - a * n ∧
          ∀ l ∈ PA N a, ¬ l ∣ N - a * n)).card : ℝ) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) * V2 N a| ≤
      3 * (((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ)) * (G ^ (R + 1) / ((R + 1).factorial : ℝ)) +
        (((PA N a ∪ N.primeFactors).card : ℝ) + 1) ^ (R + 1) := by
  have hbrun : |(∑ _n ∈ ((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n)).filter
          (fun n => (PA N a).filter (fun l => l ∣ N - a * n) ∪
            N.primeFactors.filter (fun l => l ∣ n) = ∅), (1 : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) *
          ∏ l ∈ PA N a ∪ N.primeFactors, (1 - (1 : ℝ) / (l : ℝ))| ≤
      3 * (((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ)) * (G ^ (R + 1) / ((R + 1).factorial : ℝ)) +
        1 * (((PA N a ∪ N.primeFactors).card : ℝ) + 1) ^ (R + 1) :=
    brun_pure ((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n)) (fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) (PA N a ∪ N.primeFactors)
      (fun n => (PA N a).filter (fun l => l ∣ N - a * n) ∪
        N.primeFactors.filter (fun l => l ∣ n))
      (fun n _ => Finset.union_subset_union (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
      (fun l => (1 : ℝ) / (l : ℝ)) (fun l _ => div_nonneg zero_le_one (Nat.cast_nonneg l))
      (((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      R 1 zero_le_one
      (fun T hT _ => sieveM_level N a h n₁ m ha hap hh hhN hhp hnm ham T hT) G hG hGR
  have hset : ((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n)).filter
        (fun n => (PA N a).filter (fun l => l ∣ N - a * n) ∪
          N.primeFactors.filter (fun l => l ∣ n) = ∅) =
      (Finset.Icc n₁ m).filter (fun n => Nat.Coprime n N ∧ h ∣ N - a * n ∧
        ∀ l ∈ PA N a, ¬ l ∣ N - a * n) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro n _
    rw [Finset.union_eq_empty, Finset.filter_eq_empty_iff, Finset.filter_eq_empty_iff,
      sieveM_coprime_iff hN n]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun l hl => h3 hl, h1, fun l hl => h2 hl⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, fun l hl => h3 l hl, fun l hl => h1 l hl⟩
  have hprod : ∏ l ∈ PA N a ∪ N.primeFactors, (1 - (1 : ℝ) / (l : ℝ)) = V2 N a := by
    unfold V2
    exact Finset.prod_union (Finset.disjoint_left.mpr
      (fun l h1 h2 => (sieveM_mem_PA h1).2.2.1 (Nat.dvd_of_mem_primeFactors h2)))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, hset, hprod] at hbrun
  exact hbrun

/-- The statement for one `N`, under the numerical facts that hold for large `N`. -/
theorem sieveM_main (N a h n₁ m : ℕ) (hN : N ≠ 0)
    (hs2 : 2 ≤ Real.log (N : ℝ) ^ ((3 : ℝ) / 8))
    (hLz : 2 * Real.log (N : ℝ) + 2 ≤ Real.exp (Real.log (N : ℝ) ^ ((3 : ℝ) / 8)))
    (hsL : 1800 * (Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 ≤ Real.log (N : ℝ))
    (ha : 1 ≤ a) (hap : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz N)
    (hh : 1 ≤ h) (hhN : Nat.Coprime h N) (hhp : ∀ p ∈ h.primeFactors, zz N < (p : ℝ))
    (hnm : n₁ ≤ m + 1) (ham : a * m ≤ N) :
    |(((Finset.Icc n₁ m).filter (fun n => Nat.Coprime n N ∧ h ∣ N - a * n ∧
          ∀ l ∈ PA N a, ¬ l ∣ N - a * n)).card : ℝ) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) * V2 N a| ≤
      ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) *
          Real.exp (-(Real.log (N : ℝ)) ^ ((3 : ℝ) / 8)) + (N : ℝ) ^ ((1 : ℝ) / 50) := by
  have hzdef : zz N = Real.exp (Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) := rfl
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.log (N : ℝ) ^ ((3 : ℝ) / 8) := ⟨_, rfl⟩
  rw [← hsdef] at hs2 hLz hsL hzdef ⊢
  have hX : (0 : ℝ) ≤ ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hR1 : 16 * s ≤ ((⌈16 * s⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hR2 : ((⌈16 * s⌉₊ : ℕ) : ℝ) < 16 * s + 1 := Nat.ceil_lt_add_one (by linarith)
  have hcardP := sieveM_card_P_le N a hN
  rw [hzdef] at hcardP
  have hes : 3 ≤ Real.exp s := by
    have h1 := Real.add_one_le_exp s
    linarith
  have hP1 : ∀ l ∈ PA N a ∪ N.primeFactors, 1 ≤ l := by
    intro l hl
    rcases Finset.mem_union.mp hl with h1 | h1
    · exact (sieveM_mem_PA h1).1.one_lt.le
    · exact (Nat.prime_of_mem_primeFactors h1).one_lt.le
  have hG : ∑ l ∈ PA N a ∪ N.primeFactors, (1 : ℝ) / (l : ℝ) ≤ 2 * s := by
    have h1 := sieveM_sum_inv_le _ hP1
    have h2 := sieveM_log_card_le (PA N a ∪ N.primeFactors).card s (by linarith) (by linarith)
    linarith
  have key := sieveM_apply N a h n₁ m hN ha hap hh hhN hhp hnm ham ⌈16 * s⌉₊ (2 * s) hG
    (by linarith)
  have htail := brun_tail (2 * s) ⌈16 * s⌉₊ (by linarith) (by linarith)
  have htail2 := sieveM_tail_le s (by linarith) ⌈16 * s⌉₊ (by linarith)
  have hK : ((PA N a ∪ N.primeFactors).card : ℝ) + 1 ≤ Real.exp (2 * s) := by
    have h1 : Real.exp (2 * s) = Real.exp s * Real.exp s := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : 2 * Real.exp s ≤ Real.exp s * Real.exp s :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [h1]
    linarith
  have hcount := sieveM_count_le N hN s (by linarith) hsL
    (((PA N a ∪ N.primeFactors).card : ℝ) + 1) (by positivity) hK ⌈16 * s⌉₊ (by linarith)
  have h3 : 3 * (((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ)) *
        ((2 * s) ^ (⌈16 * s⌉₊ + 1) / ((⌈16 * s⌉₊ + 1).factorial : ℝ)) ≤
      ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) * Real.exp (-s) := by
    calc 3 * (((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ)) *
          ((2 * s) ^ (⌈16 * s⌉₊ + 1) / ((⌈16 * s⌉₊ + 1).factorial : ℝ))
        ≤ 3 * (((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ)) * (1 / 2 : ℝ) ^ (⌈16 * s⌉₊ + 1) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) * (3 * (1 / 2 : ℝ) ^ (⌈16 * s⌉₊ + 1)) := by ring
      _ ≤ ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) * Real.exp (-s) :=
          mul_le_mul_of_nonneg_left htail2 hX
  linarith

theorem sieveM : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∀ a h n₁ m : ℕ,
    1 ≤ a → Nat.Coprime a N → (∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz N) →
    1 ≤ h → Nat.Coprime h N → (∀ p ∈ h.primeFactors, zz N < (p : ℝ)) →
    n₁ ≤ m + 1 → a * m ≤ N →
    |(((Finset.Icc n₁ m).filter (fun n => Nat.Coprime n N ∧ h ∣ N - a * n ∧
          ∀ l ∈ PA N a, ¬ l ∣ N - a * n)).card : ℝ) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) * V2 N a| ≤
      ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) *
          Real.exp (-(Real.log (N : ℝ)) ^ ((3 : ℝ) / 8)) + (N : ℝ) ^ ((1 : ℝ) / 50) := by
  obtain ⟨N₀, hN₀⟩ := sieveM_eventually
  refine ⟨N₀, fun N hN _ a h n₁ m ha _ hap hh hhN hhp hnm ham => ?_⟩
  obtain ⟨hN0, hs2, hLz, hsL⟩ := sieveM_numeric N (hN₀ N hN)
  exact sieveM_main N a h n₁ m hN0 hs2 hLz hsL ha hap hh hhN hhp hnm ham

end KcThm12
