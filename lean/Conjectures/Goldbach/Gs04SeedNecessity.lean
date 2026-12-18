import Mathlib

theorem Conjectures.Goldbach.Gs04SeedNecessity : (by
  classical
  exact
    let D := fun m : ℕ => (Finset.Icc 1 m).filter (fun d => d ∣ m ∧ Squarefree d)
    let P := fun m : ℕ => (Finset.Icc 1 m).filter (fun r => Nat.Prime r ∧ r ∣ m)
    let C := fun A : Finset ℕ => ∀ t : ℕ, t ≤ (∑ a ∈ A, a) → ∃ S : Finset ℕ, S ⊆ A ∧ (∑ a ∈ S, a) = t
    let R := fun m : ℕ => C (D m) ∧ ∀ r ∈ P m, 5 ≤ r → C ((D m).filter (fun d => ¬ r ∣ d))
    ∀ m : ℕ, 0 < m → 6 ∣ m → R m → 4≤(P m).card →
      2≤((P m).filter (fun s => 5 ≤ s ∧ s≤13)).card) := by
  classical
  intro D P C R m hm _ hr hc
  let B := (P m).filter (fun s => 5 ≤ s ∧ s ≤ 13)
  have pick (r : ℕ) : ∃ q ∈ P m, 5 ≤ q ∧ q ≠ r := by
    by_contra! h
    have sub : P m ⊆ ({2,3,r} : Finset ℕ) := by
      intro q hq
      have hp := (Finset.mem_filter.mp hq).2.1
      have h2 := hp.two_le
      have h4 : q ≠ 4 := by
        rintro rfl
        exact (by decide : ¬ Nat.Prime 4) hp
      simp only [Finset.mem_insert, Finset.mem_singleton]
      specialize h q hq
      omega
    have he := hc.trans (Finset.card_le_card sub)
    have hv := Finset.card_insert_le 3 ({r} : Finset ℕ)
    have hw := Finset.card_insert_le 2 ({3,r} : Finset ℕ)
    simp only [Finset.card_singleton] at hv
    omega
  have step (r : ℕ) (hrp : r ∈ P m) (hr5 : 5 ≤ r) : ∃ p ∈ B, p ≠ r := by
    obtain ⟨q,hq,hq5,hne⟩ := pick r
    by_cases hsmall : q ≤ 13
    · exact ⟨q, Finset.mem_filter.mpr ⟨hq,hq5,hsmall⟩, hne⟩
    let A := (D m).filter (fun d => ¬ r ∣ d)
    obtain ⟨hi,hp,hd⟩ := Finset.mem_filter.mp hq
    have ha : q ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi,hd,hp.squarefree⟩, ?_⟩
      intro h
      rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
    have hs : q ≤ ∑ a ∈ A, a := Finset.single_le_sum (f := fun a => a)
      (fun _ _ => Nat.zero_le _) ha
    obtain ⟨S, sub, eq⟩ := hr.2 r hrp hr5 13 (show 13 ≤ ∑ a ∈ A, a by omega)
    by_contra! bad
    have small : S ⊆ ({1,2,3,6} : Finset ℕ) := by
      intro d hdS
      have hd13 : d ≤ 13 := (Finset.single_le_sum (f := fun a => a)
        (fun _ _ => Nat.zero_le _) hdS).trans_eq eq
      obtain ⟨hdD,hn⟩ := Finset.mem_filter.mp (sub hdS)
      obtain ⟨_,hdm,hsq⟩ := Finset.mem_filter.mp hdD
      have aux : ∀ n ∈ Finset.range 14, ¬ 4 ∣ n → ¬ 9 ∣ n →
          n ∈ ({1,2,3,6} : Finset ℕ) ∨ ∃ p ∈ Finset.Icc 5 13, Nat.Prime p ∧ p ∣ n := by
        decide
      rcases aux d (Finset.mem_range.mpr (by omega)) (Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two) (Nat.squarefree_iff_prime_squarefree.mp hsq 3 Nat.prime_three) with h|⟨p,hpi,hpp,hpd⟩
      · exact h
      have hpm := hpd.trans hdm
      have hb : p ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpp.pos,Nat.le_of_dvd hm hpm⟩,hpp,hpm⟩,Finset.mem_Icc.mp hpi⟩
      exact (hn (bad p hb ▸ hpd)).elim
    have le := Finset.sum_le_sum_of_subset (f := fun a : ℕ => a) small
    rw [eq] at le
    norm_num at le
  obtain ⟨r,hrp,hr5,_⟩ := pick 0
  obtain ⟨p,hp,_⟩ := step r hrp hr5
  obtain ⟨hpm,hp5,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨q,hq,hne⟩ := step p hpm hp5
  have sub : ({q,p} : Finset ℕ) ⊆ B := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hq
    · exact hp
  exact le_trans (by simp [hne] : 2 ≤ ({q,p} : Finset ℕ).card) (Finset.card_le_card sub)
