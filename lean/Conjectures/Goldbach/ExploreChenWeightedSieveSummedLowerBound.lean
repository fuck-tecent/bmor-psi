import Mathlib

theorem Conjectures.Goldbach.ExploreChenWeightedSieveSummedLowerBound : (letI := Classical.propDecidable;
∀ (N : ℕ) (z y : ℝ),
  16 ≤ N → 2 ∣ N → 2 ≤ z → z < y → (N : ℝ) < y ^ 3 →
  let A_rough : Finset ℕ := (Finset.Ico 2 N).filter (fun p : ℕ =>
    Nat.Prime p ∧ 2 ≤ N - p ∧
    ∀ r : ℕ, Nat.Prime r → r ∣ (N - p) → z ≤ (r : ℝ));
  let Q_mid : Finset ℕ := (Finset.Icc 2 N).filter (fun q : ℕ =>
    Nat.Prime q ∧ z ≤ (q : ℝ) ∧ (q : ℝ) < y);
  let T3 : Finset ℕ := A_rough.filter (fun p : ℕ =>
    (N - p).primeFactorsList.length = 3 ∧
    ∃ q₁ q₂ q₃ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ Nat.Prime q₃ ∧
      N - p = q₁ * q₂ * q₃ ∧ z ≤ (q₁ : ℝ) ∧ (q₁ : ℝ) < y ∧
      y ≤ (q₂ : ℝ) ∧ q₂ ≤ q₃);
  (A_rough.card : ℝ) -
    ((1 : ℝ) / 2) * (∑ q ∈ Q_mid, ((A_rough.filter (fun p : ℕ => q ∣ (N - p))).card : ℝ)) -
    (T3.card : ℝ) -
    (∑ q ∈ Q_mid, ((A_rough.filter (fun p : ℕ => (q ^ 2) ∣ (N - p))).card : ℝ)) ≤
  (((Finset.Ico 2 N).filter (fun p : ℕ =>
      Nat.Prime p ∧ (N - p).primeFactorsList.length ≤ 2)).card : ℝ)) := by
  intro N z y hN hN2 hz hzy hNy A_rough Q_mid T3
  letI := Classical.propDecidable
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have point : ∀ p ∈ A_rough,
      (1 : ℝ) - (1 / 2) * ((Q_mid.filter (fun q : ℕ => q ∣ (N - p))).card : ℝ)
        - (if p ∈ T3 then (1 : ℝ) else 0)
        - ((Q_mid.filter (fun q : ℕ => q ^ 2 ∣ (N - p))).card : ℝ)
        ≤ (if (N - p).primeFactorsList.length ≤ 2 then (1 : ℝ) else 0) := by
    intro p hp
    have hpA := hp
    simp only [A_rough, Finset.mem_filter, Finset.mem_Ico] at hp
    obtain ⟨⟨hp2, hpN⟩, hpp, hm2, hr⟩ := hp
    set m := N - p with hm
    have hm0 : m ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le two_pos hm2)
    have hmN : m ≤ N := Nat.sub_le N p
    have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
    have hprime : ∀ q ∈ m.primeFactorsList, q.Prime := fun q hq => Nat.prime_of_mem_primeFactorsList hq
    have hdvd : ∀ q ∈ m.primeFactorsList, q ∣ m := fun q hq => Nat.dvd_of_mem_primeFactorsList hq
    have hge : ∀ q ∈ m.primeFactorsList, z ≤ (q : ℝ) := fun q hq => hr q (hprime q hq) (hdvd q hq)
    have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
    have hsorted := Nat.primeFactorsList_sorted m
    have hc1 : (0 : ℝ) ≤ ((Q_mid.filter (fun q : ℕ => q ∣ m)).card : ℝ) := Nat.cast_nonneg _
    have hc2 : (0 : ℝ) ≤ ((Q_mid.filter (fun q : ℕ => q ^ 2 ∣ m)).card : ℝ) := Nat.cast_nonneg _
    have ht0 : (0 : ℝ) ≤ (if p ∈ T3 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    by_cases hlen : m.primeFactorsList.length ≤ 2
    · rw [if_pos hlen]
      linarith
    rw [if_neg hlen]
    have hinQ : ∀ q ∈ m.primeFactorsList, (q : ℝ) < y → q ∈ Q_mid := by
      intro q hq hqy
      simp only [Q_mid, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨(hprime q hq).two_le, le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (hdvd q hq)) hmN⟩,
        hprime q hq, hge q hq, hqy⟩
    rcases h : m.primeFactorsList with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · rw [h] at hlen; simp at hlen
    · rw [h] at hlen; simp at hlen
    · rw [h] at hlen; simp at hlen
    rw [h] at hge hprime hprod hsorted hdvd hinQ
    have ha := hge a (by simp)
    have hb := hge b (by simp)
    have pa := hprime a (by simp)
    have pb := hprime b (by simp)
    have pc := hprime c (by simp)
    simp only [List.sortedLE_iff_pairwise, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hsorted
    obtain ⟨⟨hab, hac, harest⟩, ⟨hbc, hbrest⟩, hcrest, -⟩ := hsorted
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hbc' : (b : ℝ) ≤ c := by exact_mod_cast hbc
    by_cases hby : (b : ℝ) < y
    · have hay : (a : ℝ) < y := lt_of_le_of_lt hab' hby
      have haQ := hinQ a (by simp) hay
      have hbQ := hinQ b (by simp) hby
      have hadm : a ∣ m := hdvd a (by simp)
      have hbdm : b ∣ m := hdvd b (by simp)
      by_cases hab_eq : a = b
      · subst hab_eq
        have ha2 : a ^ 2 ∣ m := by
          rw [← hprod]; simp only [List.prod_cons]
          exact ⟨c * rest.prod, by ring⟩
        have h1 : 1 ≤ (Q_mid.filter (fun q : ℕ => q ^ 2 ∣ m)).card :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haQ, ha2⟩⟩
        have h1' : (1 : ℝ) ≤ ((Q_mid.filter (fun q : ℕ => q ^ 2 ∣ m)).card : ℝ) := by exact_mod_cast h1
        linarith
      · have h2 : 2 ≤ (Q_mid.filter (fun q : ℕ => q ∣ m)).card := by
          have hsub : ({a, b} : Finset ℕ) ⊆ Q_mid.filter (fun q : ℕ => q ∣ m) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨haQ, hadm⟩
            · exact Finset.mem_filter.mpr ⟨hbQ, hbdm⟩
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair hab_eq] at this
        have h2' : (2 : ℝ) ≤ ((Q_mid.filter (fun q : ℕ => q ∣ m)).card : ℝ) := by exact_mod_cast h2
        linarith
    push Not at hby
    have hcy : y ≤ (c : ℝ) := le_trans hby hbc'
    rcases rest with _ | ⟨d, rest⟩
    · simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
      by_cases hay : (a : ℝ) < y
      · have hT : p ∈ T3 := by
          simp only [T3, Finset.mem_filter]
          refine ⟨hpA, ?_, a, b, c, pa, pb, pc, ?_, ha, hay, hby, hbc⟩
          · rw [← hm, h]; simp
          · rw [← hm, ← hprod]; ring
        rw [if_pos hT]
        linarith
      · push Not at hay
        have h3 : y ^ 3 ≤ (m : ℝ) := by
          rw [← hprod]; push_cast
          calc y ^ 3 = y * y * y := by ring
            _ ≤ (a : ℝ) * b * c := by
              apply mul_le_mul (mul_le_mul hay hby hy0 (by linarith)) hcy hy0 (by positivity)
            _ = (a : ℝ) * (b * c) := by ring
        exfalso
        linarith
    · have hcd : c ≤ d := hcrest d (by simp)
      have hcd' : (c : ℝ) ≤ d := by exact_mod_cast hcd
      have hdy : y ≤ (d : ℝ) := le_trans hcy hcd'
      have hdvd' : b * c * d ∣ m := by
        rw [← hprod]; simp only [List.prod_cons]
        exact ⟨a * rest.prod, by ring⟩
      have hle : b * c * d ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd'
      have hle' : ((b * c * d : ℕ) : ℝ) ≤ m := by exact_mod_cast hle
      push_cast at hle'
      have h3 : y ^ 3 ≤ (b : ℝ) * c * d := by
        calc y ^ 3 = y * y * y := by ring
          _ ≤ (b : ℝ) * c * d := by
            apply mul_le_mul (mul_le_mul hby hcy hy0 (by linarith)) hdy hy0 (by positivity)
      exfalso
      linarith
  have hsum := Finset.sum_le_sum point
  have e1 : (∑ q ∈ Q_mid, ((A_rough.filter (fun p : ℕ => q ∣ (N - p))).card : ℝ)) =
      ∑ p ∈ A_rough, ((Q_mid.filter (fun q : ℕ => q ∣ (N - p))).card : ℝ) := by
    simp only [Finset.natCast_card_filter]
    exact Finset.sum_comm
  have e2 : (∑ q ∈ Q_mid, ((A_rough.filter (fun p : ℕ => q ^ 2 ∣ (N - p))).card : ℝ)) =
      ∑ p ∈ A_rough, ((Q_mid.filter (fun q : ℕ => q ^ 2 ∣ (N - p))).card : ℝ) := by
    simp only [Finset.natCast_card_filter]
    exact Finset.sum_comm
  have e3 : (T3.card : ℝ) = ∑ p ∈ A_rough, (if p ∈ T3 then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]
    congr 2
    ext p
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact ⟨(Finset.mem_filter.mp h).1, h⟩
    · exact fun h => h.2
  have e5 : ∑ p ∈ A_rough, (if (N - p).primeFactorsList.length ≤ 2 then (1 : ℝ) else 0) ≤
      (((Finset.Ico 2 N).filter (fun p : ℕ =>
        Nat.Prime p ∧ (N - p).primeFactorsList.length ≤ 2)).card : ℝ) := by
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      simp only [Finset.mem_filter, A_rough] at hp ⊢
      exact ⟨hp.1.1, hp.1.2.1, hp.2⟩)
  rw [e1, e2, e3]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  rw [← Finset.mul_sum] at hsum
  linarith
