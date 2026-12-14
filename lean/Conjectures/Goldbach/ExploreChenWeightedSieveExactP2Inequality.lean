import Mathlib

theorem Conjectures.Goldbach.ExploreChenWeightedSieveExactP2Inequality : (letI := Classical.propDecidable;
∀ (N m : ℕ) (z y : ℝ),
  8 ≤ N → 2 ≤ m → m ≤ N →
  2 ≤ z → z < y → (N : ℝ) < y ^ 3 →
  (∀ r : ℕ, Nat.Prime r → r ∣ m → z ≤ (r : ℝ)) →
  let is_p2 : ℝ := if m.primeFactorsList.length ≤ 2 then 1 else 0;
  let mid_cnt : ℕ :=
    (m.primeFactorsList.filter (fun q : ℕ => z ≤ (q : ℝ) ∧ (q : ℝ) < y)).length;
  let is_t3 : ℝ :=
    if m.primeFactorsList.length = 3 ∧
       ∃ q₁ q₂ q₃ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ Nat.Prime q₃ ∧
         m = q₁ * q₂ * q₃ ∧ z ≤ (q₁ : ℝ) ∧ (q₁ : ℝ) < y ∧
         y ≤ (q₂ : ℝ) ∧ q₂ ≤ q₃
    then 1 else 0;
  (1 : ℝ) - ((1 : ℝ) / 2) * (mid_cnt : ℝ) - is_t3 ≤ is_p2) := by
  intro N m z y hN hm2 hmN hz hzy hNy hR is_p2 mid_cnt is_t3
  have hm0 : m ≠ 0 := by omega
  have hmem : ∀ q ∈ m.primeFactorsList, q.Prime ∧ q ∣ m ∧ z ≤ (q : ℝ) := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactorsList hq, Nat.dvd_of_mem_primeFactorsList hq,
      hR q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)⟩
  have hprod := Nat.prod_primeFactorsList hm0
  have hsort := (Nat.primeFactorsList_sorted m).pairwise
  have hmid0 : (0 : ℝ) ≤ mid_cnt := Nat.cast_nonneg _
  have ht3 : 0 ≤ is_t3 := by simp only [is_t3]; split_ifs <;> norm_num
  by_cases hlen : m.primeFactorsList.length ≤ 2
  · have h1 : is_p2 = 1 := by simp only [is_p2]; rw [if_pos hlen]
    rw [h1]; linarith
  · have hp2 : is_p2 = 0 := by simp only [is_p2]; rw [if_neg hlen]
    rw [hp2]
    obtain ⟨a, b, c, rest, hL⟩ : ∃ a b c rest, m.primeFactorsList = a :: b :: c :: rest := by
      match h : m.primeFactorsList with
      | a :: b :: c :: rest => exact ⟨a, b, c, rest, rfl⟩
      | [] => simp [h] at hlen
      | [_] => simp [h] at hlen
      | [_, _] => simp [h] at hlen
    have ha := hmem a (by rw [hL]; simp)
    have hb := hmem b (by rw [hL]; simp)
    have hc := hmem c (by rw [hL]; simp)
    rw [hL] at hsort hprod
    have hab : a ≤ b := (List.pairwise_cons.mp hsort).1 b (by simp)
    have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 c (by simp)
    have hcd : ∀ d ∈ rest, c ≤ d :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).2).1
    simp only [List.prod_cons] at hprod
    have hY : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
    have hY3 : (m : ℝ) < (⌈y⌉₊ : ℝ) ^ 3 := by
      calc (m : ℝ) ≤ N := by exact_mod_cast hmN
        _ < y ^ 3 := hNy
        _ ≤ (⌈y⌉₊ : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hY 3
    have hYle : ∀ q : ℕ, y ≤ (q : ℝ) → ⌈y⌉₊ ≤ q := fun q hq => Nat.ceil_le.mpr hq
    by_cases hby : (b : ℝ) < y
    · have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
      have hmid2 : 2 ≤ mid_cnt := by
        simp only [mid_cnt, hL]
        rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact ⟨ha.2.2, by linarith⟩),
          List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact ⟨hb.2.2, hby⟩)]
        simp only [List.length_cons]; omega
      have h2 : (2 : ℝ) ≤ mid_cnt := by exact_mod_cast hmid2
      linarith
    · push Not at hby
      have hcy : y ≤ (c : ℝ) := hby.trans (by exact_mod_cast hbc)
      have hbY := hYle b hby
      have hcY := hYle c hcy
      have hrest : rest = [] := by
        rcases rest with _ | ⟨d, rest'⟩
        · rfl
        · exfalso
          have hd : c ≤ d := hcd d (by simp)
          have hdY : ⌈y⌉₊ ≤ d := hcY.trans hd
          simp only [List.prod_cons] at hprod
          have hr' : 1 ≤ rest'.prod := by
            rcases Nat.eq_zero_or_pos rest'.prod with h0 | h0
            · rw [h0] at hprod; simp at hprod; omega
            · exact h0
          have ha1 : 1 ≤ a := ha.1.one_lt.le
          have hle : ⌈y⌉₊ ^ 3 ≤ m := by
            rw [← hprod]
            calc ⌈y⌉₊ ^ 3 = 1 * (⌈y⌉₊ * (⌈y⌉₊ * (⌈y⌉₊ * 1))) := by ring
              _ ≤ a * (b * (c * (d * rest'.prod))) := by gcongr
          have hle' : ((⌈y⌉₊ ^ 3 : ℕ) : ℝ) ≤ m := by exact_mod_cast hle
          push_cast at hle'; linarith
      subst hrest
      simp only [List.prod_nil, mul_one] at hprod
      by_cases hay : (a : ℝ) < y
      · have hT : is_t3 = 1 := by
          simp only [is_t3, hL]
          rw [if_pos]
          exact ⟨by rw [hL]; rfl, a, b, c, ha.1, hb.1, hc.1, by rw [← hprod]; ring, ha.2.2, hay, hby, hbc⟩
        rw [hT]; linarith
      · push Not at hay
        exfalso
        have haY := hYle a hay
        have hle : ⌈y⌉₊ ^ 3 ≤ m := by
          rw [← hprod]
          calc ⌈y⌉₊ ^ 3 = ⌈y⌉₊ * (⌈y⌉₊ * ⌈y⌉₊) := by ring
            _ ≤ a * (b * c) := by gcongr
        have hle' : ((⌈y⌉₊ ^ 3 : ℕ) : ℝ) ≤ m := by exact_mod_cast hle
        push_cast at hle'; linarith
