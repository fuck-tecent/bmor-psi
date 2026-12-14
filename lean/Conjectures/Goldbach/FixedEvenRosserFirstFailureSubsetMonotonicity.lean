import Mathlib

theorem Conjectures.Goldbach.FixedEvenRosserFirstFailureSubsetMonotonicity : (by
  classical
  exact ∀ (P : Finset ℕ) (D : ℝ) (u : ℕ → ℝ),
    1 < D → (∀ p ∈ P, p.Prime ∧ 0 ≤ u p ∧ u p ≤ 1) →
    let prod := fun S : Finset ℕ => ∏ p ∈ S, (p : ℝ)
    let upper := fun (S : Finset ℕ) (p : ℕ) => S.filter (fun q => p < q)
    let ok := fun S : Finset ℕ => ∀ p ∈ S,
      Even (upper S p).card → prod (upper S p) * (p : ℝ)^3 < D
    let lo := fun S : Finset ℕ => (∏ p ∈ S, p).minFac
    let bad := fun S : Finset ℕ => Odd S.card ∧ ok (S.erase (lo S)) ∧
      D ≤ prod (S.erase (lo S)) * (lo S : ℝ)^3
    let W := fun S : Finset ℕ => ∏ p ∈ S, u p
    let V := fun B : Finset ℕ => ∏ p ∈ B, (1-u p)
    let Z := fun B : Finset ℕ =>
      ∑ S ∈ B.powerset.filter ok, (-1 : ℝ)^S.card * W S
    (∀ S ∈ P.powerset, ok S → prod S < D) ∧
    (∀ B ∈ P.powerset,
      Z B = V B + (∑ S ∈ B.powerset.filter bad,
        W S * V (B.filter (fun q => q < lo S))) ∧
      V B ≤ Z B ∧ Z B * V P ≤ Z P * V B)) := by
  classical
  intro P D u hD hP prod upper ok lo bad W V Z
  have hlo_eq : ∀ (S : Finset ℕ) (hS : S ⊆ P) (hne : S.Nonempty), lo S = S.min' hne := by
    intro S hS hne
    let m := S.min' hne
    have hmS : m ∈ S := Finset.min'_mem S hne
    have hm_prime : m.Prime := (hP m (hS hmS)).1
    have hprod_ge2 : 2 ≤ ∏ p ∈ S, p := by
      have h1 : m ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem id hmS
      have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hP p (hS hp)).1.pos
      have hle : m ≤ ∏ p ∈ S, p := Nat.le_of_dvd hpos h1
      have hm2 : 2 ≤ m := hm_prime.two_le
      omega
    have hlo_prime : (lo S).Prime := Nat.minFac_prime (by omega)
    have hlo_le : lo S ≤ m :=
      Nat.minFac_le_of_dvd hm_prime.two_le (Finset.dvd_prod_of_mem id hmS)
    have hdvd_mem : ∀ (T : Finset ℕ), (lo S) ∣ ∏ p ∈ T, p → ∃ p ∈ T, (lo S) ∣ p := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro h1
        exact absurd (Nat.le_of_dvd Nat.one_pos h1) (by have := hlo_prime.two_le; omega)
      | insert a T ha ih =>
        intro hmul
        rw [Finset.prod_insert ha] at hmul
        rcases hlo_prime.dvd_mul.mp hmul with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a T, h1⟩
        · rcases ih h2 with ⟨p, hpT, hp⟩
          exact ⟨p, Finset.mem_insert_of_mem hpT, hp⟩
    rcases hdvd_mem S (Nat.minFac_dvd _) with ⟨q, hqS, hlo_dvd_q⟩
    have hlo_eq_q : lo S = q := (Nat.prime_dvd_prime_iff_eq hlo_prime (hP q (hS hqS)).1).mp hlo_dvd_q
    have hm_le_q : m ≤ q := Finset.min'_le S q hqS
    omega
  have hlo_mem : ∀ (S : Finset ℕ), S ⊆ P → S.Nonempty → lo S ∈ S := fun S hS hne => by
    rw [hlo_eq S hS hne]; exact Finset.min'_mem S hne
  have hlo_le : ∀ (S : Finset ℕ), S ⊆ P → S.Nonempty → ∀ q ∈ S, lo S ≤ q := fun S hS hne q hq => by
    rw [hlo_eq S hS hne]; exact Finset.min'_le S q hq
  have herase_lo : ∀ (S : Finset ℕ), S ⊆ P → S.Nonempty → S.erase (lo S) = upper S (lo S) := by
    intro S hS hne
    ext q
    simp only [Finset.mem_erase, upper, Finset.mem_filter]
    constructor
    · rintro ⟨hne_q, hqS⟩
      have hle := hlo_le S hS hne q hqS
      exact ⟨hqS, by omega⟩
    · rintro ⟨hqS, hgt⟩
      exact ⟨by omega, hqS⟩
  have hpart1 : ∀ S ∈ P.powerset, ok S → prod S < D := by
    intro S hSP hok
    have hS : S ⊆ P := Finset.mem_powerset.mp hSP
    by_cases hne : S.Nonempty
    · let m := lo S
      have hmS : m ∈ S := hlo_mem S hS hne
      have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hP m (hS hmS)).1.two_le
      have hprod_pos : ∀ T : Finset ℕ, T ⊆ P → 0 < prod T := fun T hT =>
        Finset.prod_pos fun p hp => by exact_mod_cast (hP p (hT hp)).1.pos
      have hup_m : upper S m = S.erase m := (herase_lo S hS hne).symm
      by_cases hev : Even (upper S m).card
      · have hlt : prod (upper S m) * (m : ℝ) ^ 3 < D := hok m hmS hev
        have hmul : prod S = prod (upper S m) * (m : ℝ) := by
          dsimp only [prod]
          rw [hup_m, mul_comm, Finset.mul_prod_erase S (fun p => (p : ℝ)) hmS]
        have hp0 : 0 < prod (upper S m) := hprod_pos _ (Finset.Subset.trans (Finset.filter_subset _ _) hS)
        have hle : prod (upper S m) * (m : ℝ) ≤ prod (upper S m) * (m : ℝ) ^ 3 := by
          have hm3eq : (m : ℝ) ^ 3 = (m : ℝ) * (m : ℝ) * (m : ℝ) := by ring
          have hm3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by rw [hm3eq]; nlinarith
          nlinarith
        linarith
      · have hodd : Odd (upper S m).card := Nat.not_even_iff_odd.mp hev
        have hup_ne : (upper S m).Nonempty := Finset.card_pos.mp (by rcases hodd with ⟨t, ht⟩; omega)
        let m' := (upper S m).min' hup_ne
        have hm'_up : m' ∈ upper S m := Finset.min'_mem _ hup_ne
        have hm'S : m' ∈ S := (Finset.mem_filter.mp hm'_up).1
        have hm_lt : m < m' := (Finset.mem_filter.mp hm'_up).2
        have hup_m' : upper S m' = (upper S m).erase m' := by
          ext q
          simp only [upper, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hqS, hqm'⟩
            exact ⟨by omega, hqS, by omega⟩
          · rintro ⟨hne', hqS, hqm⟩
            have hle : m' ≤ q := Finset.min'_le (upper S m) q (Finset.mem_filter.mpr ⟨hqS, hqm⟩)
            exact ⟨hqS, by omega⟩
        have hev' : Even (upper S m').card := by
          rw [hup_m', Finset.card_erase_of_mem hm'_up]
          rcases hodd with ⟨t, ht⟩
          exact ⟨t, by omega⟩
        have hlt : prod (upper S m') * (m' : ℝ) ^ 3 < D := hok m' hm'S hev'
        have hmul : prod S = prod (upper S m') * (m' : ℝ) * (m : ℝ) := by
          dsimp only [prod]
          have h1 : ∏ p ∈ S, (p : ℝ) = (m : ℝ) * ∏ p ∈ upper S m, (p : ℝ) := by
            rw [hup_m, Finset.mul_prod_erase S (fun p => (p : ℝ)) hmS]
          have h2 : ∏ p ∈ upper S m, (p : ℝ) = (m' : ℝ) * ∏ p ∈ upper S m', (p : ℝ) := by
            rw [hup_m', Finset.mul_prod_erase (upper S m) (fun p => (p : ℝ)) hm'_up]
          rw [h1, h2]; ring
        have hp0 : 0 < prod (upper S m') := hprod_pos _ (Finset.Subset.trans (Finset.filter_subset _ _) hS)
        have hm_lt' : (m : ℝ) < (m' : ℝ) := by exact_mod_cast hm_lt
        have hm'3eq : (m' : ℝ) ^ 3 = (m' : ℝ) * (m' : ℝ) * (m' : ℝ) := by ring
        have hle : (m' : ℝ) * (m : ℝ) ≤ (m' : ℝ) ^ 3 := by rw [hm'3eq]; nlinarith
        nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      dsimp only [prod]; simpa using hD
  have hV_expand : ∀ B : Finset ℕ, V B = ∑ T ∈ B.powerset, (-1 : ℝ) ^ T.card * W T := by
    intro B
    dsimp only [V, W]
    have hrew : ∏ p ∈ B, (1 - u p) = ∏ p ∈ B, ((-u p) + 1) :=
      Finset.prod_congr rfl fun p _ => by ring
    rw [hrew, Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
  have hV_nonneg : ∀ B : Finset ℕ, B ⊆ P → 0 ≤ V B := fun B hB =>
    Finset.prod_nonneg fun p hp => by linarith [(hP p (hB hp)).2.2]
  have hW_nonneg : ∀ S : Finset ℕ, S ⊆ P → 0 ≤ W S := fun S hS =>
    Finset.prod_nonneg fun p hp => (hP p (hS hp)).2.1
  have hV_le_one : ∀ B : Finset ℕ, B ⊆ P → V B ≤ 1 := by
    intro B hB
    induction B using Finset.induction_on with
    | empty => dsimp only [V]; simp
    | insert a B ha ih =>
      dsimp only [V]
      rw [Finset.prod_insert ha]
      have haP : a ∈ P := hB (Finset.mem_insert_self a B)
      have hBsub : B ⊆ P := fun x hx => hB (Finset.mem_insert_of_mem hx)
      have h1 : 0 ≤ 1 - u a := by linarith [(hP a haP).2.2]
      have h2 : 1 - u a ≤ 1 := by linarith [(hP a haP).2.1]
      have h3 : 0 ≤ V B := hV_nonneg B hBsub
      have h4 : V B ≤ 1 := ih hBsub
      dsimp only [V] at h3 h4
      nlinarith
  have hZ_eq_all : ∀ B ∈ P.powerset,
      Z B = V B + ∑ S ∈ B.powerset.filter bad, W S * V (B.filter (fun q => q < lo S)) := by
    intro B hBP
    have hB : B ⊆ P := Finset.mem_powerset.mp hBP
    have hsplit : V B = Z B + ∑ T ∈ B.powerset.filter (fun T => ¬ ok T), (-1 : ℝ) ^ T.card * W T := by
      rw [hV_expand B]
      dsimp only [Z]
      exact (Finset.sum_filter_add_sum_filter_not B.powerset ok (fun T => (-1 : ℝ) ^ T.card * W T)).symm
    have hneg_bad : ∑ T ∈ B.powerset.filter (fun T => ¬ ok T), (-1 : ℝ) ^ T.card * W T =
        -(∑ S ∈ B.powerset.filter bad, W S * V (B.filter (fun q => q < lo S))) := by
      let dom := (B.powerset.filter bad).sigma fun S => (B.filter (fun q => q < lo S)).powerset
      have hRHS : -(∑ S ∈ B.powerset.filter bad, W S * V (B.filter (fun q => q < lo S))) =
          ∑ x ∈ dom, (-1 : ℝ) ^ (x.1 ∪ x.2).card * W (x.1 ∪ x.2) := by
        dsimp only [dom]
        rw [Finset.sum_sigma, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S hS => ?_
        rcases Finset.mem_filter.mp hS with ⟨hSB, hoddS, _, _⟩
        have hSsub : S ⊆ P := Finset.Subset.trans (Finset.mem_powerset.mp hSB) hB
        have hSne : S.Nonempty := Finset.card_pos.mp (by rcases hoddS with ⟨t, ht⟩; rw [ht]; omega)
        rw [hV_expand, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun R hR => ?_
        have hRsub : R ⊆ B.filter (fun q => q < lo S) := Finset.mem_powerset.mp hR
        have hdisj : Disjoint S R := Finset.disjoint_left.2 fun x hxS hxR => by
          have h1 : lo S ≤ x := hlo_le S hSsub hSne x hxS
          have h2 : x < lo S := (Finset.mem_filter.mp (hRsub hxR)).2
          omega
        rw [Finset.card_union_of_disjoint hdisj, pow_add, Odd.neg_one_pow hoddS]
        dsimp only [W]
        rw [Finset.prod_union hdisj]
        ring
      rw [hRHS]
      symm
      refine Finset.sum_bij (fun x _ => x.1 ∪ x.2) ?_ ?_ ?_ ?_
      · rintro ⟨S, R⟩ hx
        rcases Finset.mem_sigma.mp hx with ⟨hS, hR⟩
        rcases Finset.mem_filter.mp hS with ⟨hSB, hoddS, _, hfailS⟩
        have hSsubB : S ⊆ B := Finset.mem_powerset.mp hSB
        have hSsubP : S ⊆ P := Finset.Subset.trans hSsubB hB
        have hSne : S.Nonempty := Finset.card_pos.mp (by rcases hoddS with ⟨t, ht⟩; rw [ht]; omega)
        have hRsub : R ⊆ B.filter (fun q => q < lo S) := Finset.mem_powerset.mp hR
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.union_subset hSsubB (Finset.Subset.trans hRsub (Finset.filter_subset _ _))), ?_⟩
        intro hokU
        have hlo_in : lo S ∈ S ∪ R := Finset.mem_union_left R (hlo_mem S hSsubP hSne)
        have hup_eq : upper (S ∪ R) (lo S) = S.erase (lo S) := by
          ext q; simp only [upper, Finset.mem_filter, Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro ⟨hqS | hqR, hgt⟩
            · exact ⟨by omega, hqS⟩
            · have := (Finset.mem_filter.mp (hRsub hqR)).2; omega
          · rintro ⟨hne, hqS⟩
            have hle := hlo_le S hSsubP hSne q hqS
            exact ⟨Or.inl hqS, by omega⟩
        have hev : Even (upper (S ∪ R) (lo S)).card := by
          rw [hup_eq, Finset.card_erase_of_mem (hlo_mem S hSsubP hSne)]
          rcases hoddS with ⟨t, ht⟩
          exact ⟨t, by rw [ht]; omega⟩
        have hlt := hokU (lo S) hlo_in hev
        rw [hup_eq] at hlt
        linarith
      · rintro ⟨S₁, R₁⟩ h1 ⟨S₂, R₂⟩ h2 heq
        rcases Finset.mem_sigma.mp h1 with ⟨hS1, hR1⟩
        rcases Finset.mem_sigma.mp h2 with ⟨hS2, hR2⟩
        rcases Finset.mem_filter.mp hS1 with ⟨hS1B, hodd1, hok1, hfail1⟩
        rcases Finset.mem_filter.mp hS2 with ⟨hS2B, hodd2, hok2, hfail2⟩
        have hS1P : S₁ ⊆ P := Finset.Subset.trans (Finset.mem_powerset.mp hS1B) hB
        have hS2P : S₂ ⊆ P := Finset.Subset.trans (Finset.mem_powerset.mp hS2B) hB
        have hS1ne : S₁.Nonempty := Finset.card_pos.mp (by rcases hodd1 with ⟨t, ht⟩; rw [ht]; omega)
        have hS2ne : S₂.Nonempty := Finset.card_pos.mp (by rcases hodd2 with ⟨t, ht⟩; rw [ht]; omega)
        have hR1sub : R₁ ⊆ B.filter (fun q => q < lo S₁) := Finset.mem_powerset.mp hR1
        have hR2sub : R₂ ⊆ B.filter (fun q => q < lo S₂) := Finset.mem_powerset.mp hR2
        have hlo_eq12 : lo S₁ = lo S₂ := by
          by_contra hne
          have hlt_or : lo S₁ < lo S₂ ∨ lo S₂ < lo S₁ := by omega
          rcases hlt_or with hlt | hlt
          · have hmem2 : lo S₂ ∈ S₁ ∪ R₁ := by rw [heq]; exact Finset.mem_union_left _ (hlo_mem S₂ hS2P hS2ne)
            have hmemS1 : lo S₂ ∈ S₁.erase (lo S₁) := by
              rcases Finset.mem_union.mp hmem2 with h | h
              · exact Finset.mem_erase.mpr ⟨by omega, h⟩
              · have := (Finset.mem_filter.mp (hR1sub h)).2; omega
            have hup_eq : upper (S₁.erase (lo S₁)) (lo S₂) = S₂.erase (lo S₂) := by
              ext q; simp only [upper, Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hqS1⟩, hqgt⟩
                have hqU : q ∈ S₂ ∪ R₂ := by rw [← heq]; exact Finset.mem_union_left _ hqS1
                rcases Finset.mem_union.mp hqU with h | h
                · exact ⟨by omega, h⟩
                · have := (Finset.mem_filter.mp (hR2sub h)).2; omega
              · rintro ⟨hne2, hqS2⟩
                have hqle := hlo_le S₂ hS2P hS2ne q hqS2
                have hqU : q ∈ S₁ ∪ R₁ := by rw [heq]; exact Finset.mem_union_left _ hqS2
                rcases Finset.mem_union.mp hqU with h | h
                · exact ⟨⟨by omega, h⟩, by omega⟩
                · have := (Finset.mem_filter.mp (hR1sub h)).2; omega
            have hev2 : Even (upper (S₁.erase (lo S₁)) (lo S₂)).card := by
              rw [hup_eq, Finset.card_erase_of_mem (hlo_mem S₂ hS2P hS2ne)]
              rcases hodd2 with ⟨t, ht⟩; exact ⟨t, by rw [ht]; omega⟩
            have hpass := hok1 (lo S₂) hmemS1 hev2
            rw [hup_eq] at hpass; linarith
          · have hmem1 : lo S₁ ∈ S₂ ∪ R₂ := by rw [← heq]; exact Finset.mem_union_left _ (hlo_mem S₁ hS1P hS1ne)
            have hmemS2 : lo S₁ ∈ S₂.erase (lo S₂) := by
              rcases Finset.mem_union.mp hmem1 with h | h
              · exact Finset.mem_erase.mpr ⟨by omega, h⟩
              · have := (Finset.mem_filter.mp (hR2sub h)).2; omega
            have hup_eq : upper (S₂.erase (lo S₂)) (lo S₁) = S₁.erase (lo S₁) := by
              ext q; simp only [upper, Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hqS2⟩, hqgt⟩
                have hqU : q ∈ S₁ ∪ R₁ := by rw [heq]; exact Finset.mem_union_left _ hqS2
                rcases Finset.mem_union.mp hqU with h | h
                · exact ⟨by omega, h⟩
                · have := (Finset.mem_filter.mp (hR1sub h)).2; omega
              · rintro ⟨hne1, hqS1⟩
                have hqle := hlo_le S₁ hS1P hS1ne q hqS1
                have hqU : q ∈ S₂ ∪ R₂ := by rw [← heq]; exact Finset.mem_union_left _ hqS1
                rcases Finset.mem_union.mp hqU with h | h
                · exact ⟨⟨by omega, h⟩, by omega⟩
                · have := (Finset.mem_filter.mp (hR2sub h)).2; omega
            have hev1 : Even (upper (S₂.erase (lo S₂)) (lo S₁)).card := by
              rw [hup_eq, Finset.card_erase_of_mem (hlo_mem S₁ hS1P hS1ne)]
              rcases hodd1 with ⟨t, ht⟩; exact ⟨t, by rw [ht]; omega⟩
            have hpass := hok2 (lo S₁) hmemS2 hev1
            rw [hup_eq] at hpass; linarith
        have hSeq : S₁ = S₂ := by
          ext q
          constructor
          · intro hq1
            have hqle := hlo_le S₁ hS1P hS1ne q hq1
            have hqU : q ∈ S₂ ∪ R₂ := by rw [← heq]; exact Finset.mem_union_left _ hq1
            rcases Finset.mem_union.mp hqU with h | h
            · exact h
            · have := (Finset.mem_filter.mp (hR2sub h)).2; omega
          · intro hq2
            have hqle := hlo_le S₂ hS2P hS2ne q hq2
            have hqU : q ∈ S₁ ∪ R₁ := by rw [heq]; exact Finset.mem_union_left _ hq2
            rcases Finset.mem_union.mp hqU with h | h
            · exact h
            · have := (Finset.mem_filter.mp (hR1sub h)).2; omega
        have hReq : R₁ = R₂ := by
          ext q
          constructor
          · intro hq1
            have hqlt := (Finset.mem_filter.mp (hR1sub hq1)).2
            have hqU : q ∈ S₂ ∪ R₂ := by rw [← heq]; exact Finset.mem_union_right _ hq1
            rcases Finset.mem_union.mp hqU with h | h
            · have := hlo_le S₂ hS2P hS2ne q h; omega
            · exact h
          · intro hq2
            have hqlt := (Finset.mem_filter.mp (hR2sub hq2)).2
            have hqU : q ∈ S₁ ∪ R₁ := by rw [heq]; exact Finset.mem_union_right _ hq2
            rcases Finset.mem_union.mp hqU with h | h
            · have := hlo_le S₁ hS1P hS1ne q h; omega
            · exact h
        exact Sigma.ext hSeq (heq_of_eq hReq)
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTB, hnotok⟩
        have hTsubB : T ⊆ B := Finset.mem_powerset.mp hTB
        have hTsubP : T ⊆ P := Finset.Subset.trans hTsubB hB
        let FT : Finset ℕ := T.filter (fun p => Even (upper T p).card ∧ D ≤ prod (upper T p) * (p : ℝ) ^ 3)
        have hFT_ne : FT.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hnotok
          intro p hp hev
          by_contra hge
          have hmem : p ∈ FT := Finset.mem_filter.mpr ⟨hp, hev, not_lt.mp hge⟩
          rw [hemp] at hmem; exact Finset.notMem_empty p hmem
        let p₀ := FT.max' hFT_ne
        have hp₀_FT : p₀ ∈ FT := Finset.max'_mem FT hFT_ne
        rcases Finset.mem_filter.mp hp₀_FT with ⟨hp₀T, hp₀_ev, hp₀_fail⟩
        let S : Finset ℕ := T.filter (fun q => p₀ ≤ q)
        let R : Finset ℕ := T.filter (fun q => q < p₀)
        have hSsubB : S ⊆ B := Finset.Subset.trans (Finset.filter_subset _ _) hTsubB
        have hSsubP : S ⊆ P := Finset.Subset.trans hSsubB hB
        have hp₀S : p₀ ∈ S := Finset.mem_filter.mpr ⟨hp₀T, le_rfl⟩
        have hSne : S.Nonempty := ⟨p₀, hp₀S⟩
        have hloS : lo S = p₀ := by
          rw [hlo_eq S hSsubP hSne]
          exact le_antisymm (Finset.min'_le S p₀ hp₀S)
            (Finset.le_min' S hSne p₀ fun q hq => (Finset.mem_filter.mp hq).2)
        have herase_eq : S.erase (lo S) = upper T p₀ := by
          rw [hloS]
          ext q; simp only [Finset.mem_erase, S, upper, Finset.mem_filter]
          constructor
          · rintro ⟨hne, hqT, hle⟩; exact ⟨hqT, by omega⟩
          · rintro ⟨hqT, hgt⟩; exact ⟨by omega, hqT, by omega⟩
        have hoddS : Odd S.card := by
          have hc : (S.erase (lo S)).card + 1 = S.card := by
            have := Finset.card_erase_add_one (hlo_mem S hSsubP hSne); omega
          rw [herase_eq] at hc
          rcases hp₀_ev with ⟨t, ht⟩
          exact ⟨t, by omega⟩
        have hok_er : ok (S.erase (lo S)) := by
          intro q hq hevq
          rw [herase_eq] at hq hevq ⊢
          rcases Finset.mem_filter.mp hq with ⟨hqT, hqgt⟩
          have hup_q : upper (upper T p₀) q = upper T q := by
            ext x; simp only [upper, Finset.mem_filter]
            exact ⟨fun ⟨⟨hxT, _⟩, hxq⟩ => ⟨hxT, hxq⟩, fun ⟨hxT, hxq⟩ => ⟨⟨hxT, by omega⟩, hxq⟩⟩
          rw [hup_q] at hevq ⊢
          by_contra hge
          have hqFT : q ∈ FT := Finset.mem_filter.mpr ⟨hqT, hevq, not_lt.mp hge⟩
          have hqle : q ≤ p₀ := Finset.le_max' FT q hqFT
          omega
        have hSbad : S ∈ B.powerset.filter bad :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSsubB, hoddS, hok_er, by rwa [herase_eq, hloS]⟩
        have hRmem : R ∈ (B.filter (fun q => q < lo S)).powerset := by
          rw [hloS, Finset.mem_powerset]
          intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqT, hqlt⟩
          exact Finset.mem_filter.mpr ⟨hTsubB hqT, hqlt⟩
        refine ⟨⟨S, R⟩, Finset.mem_sigma.mpr ⟨hSbad, hRmem⟩, ?_⟩
        ext q; simp only [Finset.mem_union, S, R, Finset.mem_filter]
        constructor
        · rintro (⟨hqT, _⟩ | ⟨hqT, _⟩) <;> exact hqT
        · intro hqT; by_cases hle : p₀ ≤ q
          · exact Or.inl ⟨hqT, hle⟩
          · exact Or.inr ⟨hqT, by omega⟩
      · intro x _; rfl
    linarith
  refine ⟨hpart1, ?_⟩
  intro B hBP
  have hB : B ⊆ P := Finset.mem_powerset.mp hBP
  have hZ_eq := hZ_eq_all B hBP
  have hZ_P := hZ_eq_all P (Finset.mem_powerset.mpr Finset.Subset.rfl)
  have hVB_le_ZB : V B ≤ Z B := by
    rw [hZ_eq]
    have hsum_nn : 0 ≤ ∑ S ∈ B.powerset.filter bad, W S * V (B.filter (fun q => q < lo S)) := by
      refine Finset.sum_nonneg fun S hS => ?_
      have hSsub : S ⊆ P := Finset.Subset.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hB
      exact mul_nonneg (hW_nonneg S hSsub) (hV_nonneg _ (Finset.Subset.trans (Finset.filter_subset _ _) hB))
    linarith
  have hcross : Z B * V P ≤ Z P * V B := by
    rw [hZ_eq, hZ_P, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    have hsub : B.powerset.filter bad ⊆ P.powerset.filter bad :=
      Finset.filter_subset_filter _ (Finset.powerset_mono.mpr hB)
    have hstep1 : ∑ S ∈ B.powerset.filter bad, W S * V (B.filter (fun q => q < lo S)) * V P ≤
        ∑ S ∈ B.powerset.filter bad, W S * V (P.filter (fun q => q < lo S)) * V B := by
      refine Finset.sum_le_sum fun S hS => ?_
      have hSsub : S ⊆ P := Finset.Subset.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hB
      have hW0 : 0 ≤ W S := hW_nonneg S hSsub
      have hsplit_P : V P = V (P.filter (fun q => q < lo S)) * V (P.filter (fun q => ¬ q < lo S)) := by
        dsimp only [V]
        have hdisj : Disjoint (P.filter (fun q => q < lo S)) (P.filter (fun q => ¬ q < lo S)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : P.filter (fun q => q < lo S) ∪ P.filter (fun q => ¬ q < lo S) = P := by
          ext q; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : q < lo S <;> tauto
        conv_lhs => rw [← hunion]
        exact Finset.prod_union hdisj
      have hsplit_B : V B = V (B.filter (fun q => q < lo S)) * V (B.filter (fun q => ¬ q < lo S)) := by
        dsimp only [V]
        have hdisj : Disjoint (B.filter (fun q => q < lo S)) (B.filter (fun q => ¬ q < lo S)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : B.filter (fun q => q < lo S) ∪ B.filter (fun q => ¬ q < lo S) = B := by
          ext q; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : q < lo S <;> tauto
        conv_lhs => rw [← hunion]
        exact Finset.prod_union hdisj
      have hVP_le_VB : V (P.filter (fun q => ¬ q < lo S)) ≤ V (B.filter (fun q => ¬ q < lo S)) := by
        let Bge := B.filter (fun q => ¬ q < lo S)
        let Pge := P.filter (fun q => ¬ q < lo S)
        have hBPge : Bge ⊆ Pge := Finset.filter_subset_filter _ hB
        have hdisj : Disjoint Bge (Pge \ Bge) := Finset.disjoint_left.2 fun x hx hxs =>
          (Finset.mem_sdiff.mp hxs).2 hx
        have hunion : Bge ∪ (Pge \ Bge) = Pge := Finset.union_sdiff_of_subset hBPge
        have hmul : V Pge = V Bge * V (Pge \ Bge) := by
          dsimp only [V]
          conv_lhs => rw [← hunion]
          exact Finset.prod_union hdisj
        rw [hmul]
        have hBge0 : 0 ≤ V Bge := hV_nonneg Bge (Finset.Subset.trans (Finset.filter_subset _ _) hB)
        have hdiff1 : V (Pge \ Bge) ≤ 1 := hV_le_one (Pge \ Bge)
          (Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ _))
        nlinarith
      have hBlt0 : 0 ≤ V (B.filter (fun q => q < lo S)) :=
        hV_nonneg _ (Finset.Subset.trans (Finset.filter_subset _ _) hB)
      have hPlt0 : 0 ≤ V (P.filter (fun q => q < lo S)) :=
        hV_nonneg _ (Finset.filter_subset _ _)
      have hprod_le : V (B.filter (fun q => q < lo S)) * V P ≤
          V (P.filter (fun q => q < lo S)) * V B := by
        rw [hsplit_P, hsplit_B]
        have hnn : 0 ≤ V (B.filter (fun q => q < lo S)) * V (P.filter (fun q => q < lo S)) :=
          mul_nonneg hBlt0 hPlt0
        nlinarith
      nlinarith
    have hstep2 : ∑ S ∈ B.powerset.filter bad, W S * V (P.filter (fun q => q < lo S)) * V B ≤
        ∑ S ∈ P.powerset.filter bad, W S * V (P.filter (fun q => q < lo S)) * V B := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun S hS _ => ?_
      have hSsub : S ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      exact mul_nonneg (mul_nonneg (hW_nonneg S hSsub) (hV_nonneg _ (Finset.filter_subset _ _)))
        (hV_nonneg B hB)
    linarith
  exact ⟨hZ_eq, hVB_le_ZB, hcross⟩
