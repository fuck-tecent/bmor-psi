import Mathlib

theorem Conjectures.Goldbach.SieveSelbergLambda2AndBuchstab : (let sifted : Finset ℕ → ℕ → Finset ℕ := fun A z => A.filter (fun n => ∀ p ∈ Finset.range z, Nat.Prime p → ¬ (p ∣ n)); (∀ (A : Finset ℕ) (w z : ℕ), (∀ n ∈ A, 1 ≤ n) → 2 ≤ w → w ≤ z → (sifted A w).card = (sifted A z).card + Finset.sum ((Finset.Ico w z).filter Nat.Prime) (fun p => (sifted (A.filter (fun n => p ∣ n)) p).card)) ∧ (∀ (A : Finset ℕ) (z D : ℕ) (lam : ℕ → ℝ), (∀ n ∈ A, 1 ≤ n) → 2 ≤ z → 1 ≤ D → lam 1 = 1 → (∀ d : ℕ, D < d → lam d = 0) → (∀ d : ℕ, (∃ p : ℕ, Nat.Prime p ∧ z ≤ p ∧ p ∣ d) → lam d = 0) → (((sifted A z).card : ℝ) ≤ Finset.sum A (fun n => (Finset.sum (Nat.divisors n) (fun d => lam d)) ^ 2)) ∧ (Finset.sum A (fun n => (Finset.sum (Nat.divisors n) (fun d => lam d)) ^ 2) = Finset.sum (Finset.Icc 1 D) (fun d₁ => Finset.sum (Finset.Icc 1 D) (fun d₂ => lam d₁ * lam d₂ * (((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℕ) : ℝ)))))) := by
  intro sifted
  refine ⟨?_, ?_⟩
  · intro A w z hA hw hwz
    let T : Finset ℕ := (Finset.Ico w z).filter Nat.Prime
    let fiber : ℕ → Finset ℕ := fun p => sifted (A.filter (fun n => p ∣ n)) p
    have h_eq : sifted A w = sifted A z ∪ T.biUnion fiber := by
      ext n
      simp only [sifted, T, fiber, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_Ico, Finset.mem_range]
      constructor
      · intro ⟨hnA, hn_w⟩
        by_cases h_z : ∀ p < z, p.Prime → ¬ p ∣ n
        · exact Or.inl ⟨hnA, h_z⟩
        · right
          push Not at h_z
          rcases h_z with ⟨q, hqz, hqp, hqn⟩
          have hn1 : n ≠ 1 := by
            intro h1
            subst h1
            exact Nat.Prime.ne_one hqp (Nat.eq_one_of_dvd_one hqn)
          let p := n.minFac
          have hp_prime : p.Prime := Nat.minFac_prime hn1
          have hp_dvd : p ∣ n := Nat.minFac_dvd n
          have hpw : w ≤ p := by
            by_contra hlt
            push Not at hlt
            exact hn_w p hlt hp_prime hp_dvd
          have hpz : p < z := lt_of_le_of_lt (Nat.minFac_le_of_dvd hqp.two_le hqn) hqz
          refine ⟨p, ⟨⟨hpw, hpz⟩, hp_prime⟩, ⟨⟨hnA, hp_dvd⟩, ?_⟩⟩
          intro r hrp hr_prime hr_dvd
          exact absurd (Nat.minFac_le_of_dvd hr_prime.two_le hr_dvd) (not_le_of_gt hrp)
      · rintro (⟨hnA, hn_z⟩ | ⟨p, ⟨⟨hpw, _⟩, _⟩, ⟨⟨hnA, _⟩, hn_p⟩⟩)
        · exact ⟨hnA, fun q hqw => hn_z q (lt_of_lt_of_le hqw hwz)⟩
        · exact ⟨hnA, fun q hqw => hn_p q (lt_of_lt_of_le hqw hpw)⟩
    have h_disj_union : Disjoint (sifted A z) (T.biUnion fiber) := by
      rw [Finset.disjoint_left]
      intro n hnz hnb
      simp only [sifted, T, fiber, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ico,
        Finset.mem_range] at hnz hnb
      rcases hnb with ⟨p, ⟨⟨_, hpz⟩, hp_prime⟩, ⟨⟨_, hp_dvd⟩, _⟩⟩
      exact hnz.2 p hpz hp_prime hp_dvd
    have h_pair : (T : Set ℕ).PairwiseDisjoint fiber := by
      intro p₁ hp₁ p₂ hp₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro n hn₁ hn₂
      simp only [Finset.mem_coe, sifted, T, fiber, Finset.mem_filter, Finset.mem_Ico,
        Finset.mem_range] at hp₁ hp₂ hn₁ hn₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hn₂.2 p₁ hlt hp₁.2 hn₁.1.2
      · exact hn₁.2 p₂ hgt hp₂.2 hn₂.1.2
    rw [h_eq, Finset.card_union_of_disjoint h_disj_union, Finset.card_biUnion h_pair]
  · intro A z D lam hA _ _ hlam1 hlamD hlam_smooth
    refine ⟨?_, ?_⟩
    · have h_sub : sifted A z ⊆ A := Finset.filter_subset _ A
      have h_one : ∀ n ∈ sifted A z, (Finset.sum (Nat.divisors n) (fun d => lam d)) ^ 2 = 1 := by
        intro n hn
        have hnA : n ∈ A := h_sub hn
        have hn_pos : 1 ≤ n := hA n hnA
        have hn_ne : n ≠ 0 := Nat.ne_of_gt hn_pos
        have hsum : Finset.sum (Nat.divisors n) (fun d => lam d) = 1 := by
          rw [Finset.sum_eq_single 1]
          · exact hlam1
          · intro d hd hd1
            rw [Nat.mem_divisors] at hd
            have hd_ne : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd; exact hn_ne hd.1
            have hd_gt : 1 < d := Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hd_ne) (Ne.symm hd1)
            let p := d.minFac
            have hp_prime : p.Prime := Nat.minFac_prime (Nat.ne_of_gt hd_gt)
            have hp_dvd_d : p ∣ d := Nat.minFac_dvd d
            have hp_dvd_n : p ∣ n := dvd_trans hp_dvd_d hd.1
            have hpz : z ≤ p := by
              by_contra hlt
              push Not at hlt
              have hnz := (Finset.mem_filter.mp hn).2 p (Finset.mem_range.mpr hlt) hp_prime
              exact hnz hp_dvd_n
            exact hlam_smooth d ⟨p, hp_prime, hpz, hp_dvd_d⟩
          · intro h1
            exact absurd (Nat.one_mem_divisors.mpr hn_ne) h1
        rw [hsum, one_pow]
      calc
        ((sifted A z).card : ℝ) = Finset.sum (sifted A z) (fun _ => (1 : ℝ)) := by simp
        _ = Finset.sum (sifted A z) (fun n => (Finset.sum (Nat.divisors n) (fun d => lam d)) ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro n hn
          exact (h_one n hn).symm
        _ ≤ Finset.sum A (fun n => (Finset.sum (Nat.divisors n) (fun d => lam d)) ^ 2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg h_sub ?_
          intro n _ _
          exact sq_nonneg _
    · have h_inner : ∀ n ∈ A,
          Finset.sum (Nat.divisors n) (fun d => lam d) =
            Finset.sum (Finset.Icc 1 D) (fun d => if d ∣ n then lam d else 0) := by
        intro n hnA
        have hn_ne : n ≠ 0 := Nat.ne_of_gt (hA n hnA)
        have h_trunc : Finset.sum (Nat.divisors n) (fun d => lam d) =
            Finset.sum ((Nat.divisors n).filter (· ≤ D)) (fun d => lam d) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro d hd hnot
          rw [Finset.mem_filter] at hnot
          have hgt : D < d := lt_of_not_ge (fun hle => hnot ⟨hd, hle⟩)
          exact hlamD d hgt
        rw [h_trunc, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hdn, _⟩, hdD⟩
          have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_dvd_iff] at hdn; exact hn_ne hdn)
          exact ⟨⟨hd_pos, hdD⟩, hdn⟩
        · rintro ⟨⟨_, hdD⟩, hdn⟩
          exact ⟨⟨hdn, hn_ne⟩, hdD⟩
      calc
        Finset.sum A (fun n => (Finset.sum (Nat.divisors n) (fun d => lam d)) ^ 2)
            = Finset.sum A (fun n =>
                (Finset.sum (Finset.Icc 1 D) (fun d => if d ∣ n then lam d else 0)) ^ 2) := by
              refine Finset.sum_congr rfl ?_
              intro n hnA
              rw [h_inner n hnA]
        _ = Finset.sum A (fun n =>
              Finset.sum (Finset.Icc 1 D) (fun d₁ =>
                Finset.sum (Finset.Icc 1 D) (fun d₂ =>
                  if Nat.lcm d₁ d₂ ∣ n then lam d₁ * lam d₂ else 0))) := by
              refine Finset.sum_congr rfl ?_
              intro n _
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl ?_
              intro d₁ _
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro d₂ _
              by_cases h1 : d₁ ∣ n <;> by_cases h2 : d₂ ∣ n
              · simp [h1, h2, Nat.lcm_dvd h1 h2]
              · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h2 (dvd_trans (Nat.dvd_lcm_right d₁ d₂) h)
                simp [h1, h2, hlcm]
              · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) h)
                simp [h1, h2, hlcm]
              · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) h)
                simp [h1, h2, hlcm]
        _ = Finset.sum (Finset.Icc 1 D) (fun d₁ =>
              Finset.sum (Finset.Icc 1 D) (fun d₂ =>
                Finset.sum A (fun n => if Nat.lcm d₁ d₂ ∣ n then lam d₁ * lam d₂ else 0))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl ?_
              intro d₁ _
              exact Finset.sum_comm
        _ = Finset.sum (Finset.Icc 1 D) (fun d₁ =>
              Finset.sum (Finset.Icc 1 D) (fun d₂ =>
                lam d₁ * lam d₂ * (((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℕ) : ℝ))) := by
              refine Finset.sum_congr rfl ?_
              intro d₁ _
              refine Finset.sum_congr rfl ?_
              intro d₂ _
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
