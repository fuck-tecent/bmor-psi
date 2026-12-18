import Mathlib

theorem Conjectures.Goldbach.Gs04SeedTailCutoff : (by
  classical
  exact
    let P := fun m : ℕ => (Finset.Icc 1 m).filter (fun r => Nat.Prime r ∧ r ∣ m)
    let T := fun m r : ℕ => (P m).filter (fun s => s < r)
    let G := fun m r : ℕ => ∀ u : ℕ, (u = 1 ∨ (u ∈ T m r ∧ 5 ≤ u)) →
      r ≤ 1 + ∏ s ∈ (T m r).erase u, (s+1)
    ∀ m : ℕ, 0 < m → 6 ∣ m → 2≤((P m).filter (fun s => 5 ≤ s ∧ s≤13)).card →
      ∀ r ∈ P m, r≤73 → G m r) := by
  classical
  intro P T G m hm h6 hc r _ hr u hu
  let S := (T m r).erase u
  have lower (A : Finset ℕ) (ha : A ⊆ S) :
      (∏ i ∈ A, (i+1)) ≤ ∏ i ∈ S, (i+1) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ ha (by intros; omega) (by intros; omega)
  change r ≤ 1 + ∏ i ∈ S, (i+1)
  by_cases h2 : r ≤ 2
  · have h := lower ∅ (Finset.empty_subset _)
    rw [Finset.prod_empty] at h
    omega
  have small (i : ℕ) (hp : i.Prime) (hd : i ∣ 6) (hi : i ≤ 3) (hir : i < r) :
      i ∈ S := by
    have d := dvd_trans hd h6
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨?_, hir⟩⟩
    · have := hp.two_le
      rcases hu with h | ⟨_, h⟩ <;> omega
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, Nat.le_of_dvd hm d⟩, hp, d⟩
  have a := small 2 (by decide) (by decide) (by decide) (by omega)
  by_cases h3 : r ≤ 3
  · have h := lower {2} (Finset.singleton_subset_iff.mpr a)
    rw [Finset.prod_singleton] at h
    omega
  have b := small 3 (by decide) (by decide) (by decide) (by omega)
  have ab : ({2,3} : Finset ℕ) ⊆ S :=
    Finset.insert_subset a (Finset.singleton_subset_iff.mpr b)
  by_cases h13 : r ≤ 13
  · have h := lower _ ab
    norm_num [Finset.prod_insert] at h
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hc
  obtain ⟨z,hz,ne⟩ : ∃ z ∈ (P m).filter (fun s => 5 ≤ s ∧ s ≤ 13), z ≠ u := by
    by_cases e : x = u
    · exact ⟨y,hy,by omega⟩
    · exact ⟨x,hx,e⟩
  obtain ⟨hzp,h5,hz13⟩ := Finset.mem_filter.mp hz
  have c : z ∈ S := Finset.mem_erase.mpr ⟨ne, Finset.mem_filter.mpr ⟨hzp,by omega⟩⟩
  have h := lower _ (Finset.insert_subset c ab)
  have hn : z ∉ ({2,3} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [Finset.prod_insert hn] at h
  norm_num [Finset.prod_insert] at h
  omega
