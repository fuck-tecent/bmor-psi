import Mathlib

lemma sidon_diff_eq {A : Finset ℕ}
    (hSidon : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
      Multiset.ofList [a, b] = Multiset.ofList [c, d])
    {x y u v : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (hxy : y < x) (huv : v < u) (h : x - y = u - v) : x = u ∧ y = v := by
  have heq : x + v = u + y := by omega
  have hm : Multiset.ofList [x, v] = Multiset.ofList [u, y] := hSidon x hx v hv u hu y hy heq
  have hxm : x ∈ Multiset.ofList [u, y] := by
    rw [← hm]
    exact Multiset.mem_cons_self x {v}
  have hym : y ∈ Multiset.ofList [x, v] := by
    rw [hm]
    exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self y)
  have h1 : x = u ∨ x = y := by
    simpa using hxm
  have h2 : y = x ∨ y = v := by
    simpa using hym
  omega

theorem Conjectures.Goldbach.R32SidonDiffBound : (by
    classical
    have Sidon : Finset ℕ → Prop := fun A =>
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
        Multiset.ofList [a, b] = Multiset.ofList [c, d]
    exact ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → Sidon A →
      Nat.choose A.card 2 ≤ N - 1) := by
  intro Sidon N A hA hSidon
  rw [← Finset.card_powersetCard 2 A]
  have hicc : (Finset.Icc 1 (N - 1)).card = N - 1 := by
    simp [Nat.card_Icc]
  rw [← hicc]
  have hne : ∀ S ∈ A.powersetCard 2, S.Nonempty := by
    intro S hS
    have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    exact Finset.card_pos.mp (by omega)
  let d : Finset ℕ → ℕ := fun S => if h : S.Nonempty then S.max' h - S.min' h else 0
  refine Finset.card_le_card_of_injOn d ?_ ?_
  · intro S hS
    have hSsub : S ⊆ A := (Finset.mem_powersetCard.mp hS).1
    have hScard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    have hSne : S.Nonempty := hne S hS
    have hmax : S.max' hSne ∈ S := Finset.max'_mem S hSne
    have hmin : S.min' hSne ∈ S := Finset.min'_mem S hSne
    have hlt : S.min' hSne < S.max' hSne := by
      have hle : S.min' hSne ≤ S.max' hSne := Finset.min'_le S _ hmax
      have hneq : S.max' hSne ≠ S.min' hSne := by
        intro heq
        have hsub : S ⊆ {S.min' hSne} := by
          intro z hz
          have h1 : S.min' hSne ≤ z := Finset.min'_le S z hz
          have h2 : z ≤ S.max' hSne := Finset.le_max' S z hz
          rw [heq] at h2
          simp only [Finset.mem_singleton]
          omega
        have hle1 : S.card ≤ ({S.min' hSne} : Finset ℕ).card := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hle1
        omega
      omega
    have hmaxN : S.max' hSne ≤ N := (Finset.mem_Icc.mp (hA (hSsub hmax))).2
    have hmin1 : 1 ≤ S.min' hSne := (Finset.mem_Icc.mp (hA (hSsub hmin))).1
    have hd : d S = S.max' hSne - S.min' hSne := by simp [d, hSne]
    rw [hd]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro S hS T hT hd
    have hSsub : S ⊆ A := (Finset.mem_powersetCard.mp hS).1
    have hScard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    have hTsub : T ⊆ A := (Finset.mem_powersetCard.mp hT).1
    have hTcard : T.card = 2 := (Finset.mem_powersetCard.mp hT).2
    have hSne : S.Nonempty := hne S hS
    have hTne : T.Nonempty := hne T hT
    have hmaxS : S.max' hSne ∈ S := Finset.max'_mem S hSne
    have hminS : S.min' hSne ∈ S := Finset.min'_mem S hSne
    have hmaxT : T.max' hTne ∈ T := Finset.max'_mem T hTne
    have hminT : T.min' hTne ∈ T := Finset.min'_mem T hTne
    have hltS : S.min' hSne < S.max' hSne := by
      have hle : S.min' hSne ≤ S.max' hSne := Finset.min'_le S _ hmaxS
      have hneq : S.max' hSne ≠ S.min' hSne := by
        intro heq
        have hsub : S ⊆ {S.min' hSne} := by
          intro z hz
          have h1 : S.min' hSne ≤ z := Finset.min'_le S z hz
          have h2 : z ≤ S.max' hSne := Finset.le_max' S z hz
          rw [heq] at h2
          simp only [Finset.mem_singleton]
          omega
        have hle1 : S.card ≤ ({S.min' hSne} : Finset ℕ).card := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hle1
        omega
      omega
    have hltT : T.min' hTne < T.max' hTne := by
      have hle : T.min' hTne ≤ T.max' hTne := Finset.min'_le T _ hmaxT
      have hneq : T.max' hTne ≠ T.min' hTne := by
        intro heq
        have hsub : T ⊆ {T.min' hTne} := by
          intro z hz
          have h1 : T.min' hTne ≤ z := Finset.min'_le T z hz
          have h2 : z ≤ T.max' hTne := Finset.le_max' T z hz
          rw [heq] at h2
          simp only [Finset.mem_singleton]
          omega
        have hle1 : T.card ≤ ({T.min' hTne} : Finset ℕ).card := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hle1
        omega
      omega
    have hdS : d S = S.max' hSne - S.min' hSne := by simp [d, hSne]
    have hdT : d T = T.max' hTne - T.min' hTne := by simp [d, hTne]
    rw [hdS, hdT] at hd
    have hpair := sidon_diff_eq hSidon (hSsub hmaxS) (hSsub hminS) (hTsub hmaxT)
      (hTsub hminT) hltS hltT hd
    have hS_eq : S = {S.min' hSne, S.max' hSne} := by
      have hsub : ({S.min' hSne, S.max' hSne} : Finset ℕ) ⊆ S := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz
        · rw [hz]; exact hminS
        · rw [hz]; exact hmaxS
      have hcard2 : ({S.min' hSne, S.max' hSne} : Finset ℕ).card = 2 := by
        rw [Finset.card_pair]
        omega
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hT_eq : T = {T.min' hTne, T.max' hTne} := by
      have hsub : ({T.min' hTne, T.max' hTne} : Finset ℕ) ⊆ T := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz
        · rw [hz]; exact hminT
        · rw [hz]; exact hmaxT
      have hcard2 : ({T.min' hTne, T.max' hTne} : Finset ℕ).card = 2 := by
        rw [Finset.card_pair]
        omega
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    rw [hS_eq, hT_eq, hpair.1, hpair.2]
