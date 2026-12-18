import Mathlib

theorem Conjectures.Goldbach.Gs04PrefixMassObstruction : (by
  classical
  exact
    let D := fun m : ℕ => (Finset.Icc 1 m).filter (fun d => d ∣ m ∧ Squarefree d)
    let P := fun m : ℕ => (Finset.Icc 1 m).filter (fun r => Nat.Prime r ∧ r ∣ m)
    let T := fun m r : ℕ => (P m).filter (fun s => s < r)
    let C := fun A : Finset ℕ => ∀ t : ℕ, t ≤ (∑ a ∈ A, a) → ∃ S : Finset ℕ, S ⊆ A ∧ (∑ a ∈ S, a) = t
    ∀ m : ℕ, 0 < m → C (D m) → ∀ r ∈ P m, r≤1+∏ s ∈ T m r,(s+1)) := by
  classical
  intro D P T C m hm hC r hr
  obtain ⟨hi, hp, hd⟩ := Finset.mem_filter.mp hr
  have hD : r ∈ D m := Finset.mem_filter.mpr ⟨hi, hd, hp.squarefree⟩
  have bound : r ≤ ∑ a ∈ D m, a :=
    Finset.single_le_sum (f := fun a : ℕ => a) (fun _ _ => Nat.zero_le _) hD
  obtain ⟨S, hs, he⟩ := hC (r - 1) ((Nat.sub_le _ _).trans bound)
  have recov (d : ℕ) (h : d ∈ S) : ∏ p ∈ d.primeFactors, p = d :=
    Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp (hs h)).2.2
  have sub : S.image Nat.primeFactors ⊆ (T m r).powerset := by
    intro u hu
    obtain ⟨d, h, rfl⟩ := Finset.mem_image.mp hu
    have dl : d ≤ ∑ a ∈ S, a :=
      Finset.single_le_sum (f := fun a : ℕ => a) (fun _ _ => Nat.zero_le _) h
    have dr : d < r := dl.trans_lt (he ▸ by exact Nat.sub_lt hp.pos Nat.one_pos)
    apply Finset.mem_powerset.mpr
    intro p hpd
    have pp := Nat.prime_of_mem_primeFactors hpd
    have pm := dvd_trans (Nat.dvd_of_mem_primeFactors hpd) (Finset.mem_filter.mp (hs h)).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨pp.pos, Nat.le_of_dvd hm pm⟩, pp, pm⟩,
      (Nat.le_of_mem_primeFactors hpd).trans_lt dr⟩
  have inj : Set.InjOn Nat.primeFactors (↑S : Set ℕ) := by
    intro a ha b hb hab
    exact (recov a ha).symm.trans ((congrArg (fun u : Finset ℕ => ∏ p ∈ u, p) hab).trans (recov b hb))
  rw [Finset.prod_add_one (f := fun p : ℕ => p)]
  have key := Finset.sum_le_sum_of_subset (f := fun u : Finset ℕ => ∏ p ∈ u, p) sub
  rw [Finset.sum_image inj, Finset.sum_congr rfl recov, he] at key
  exact (show r ≤ 1 + (r - 1) by omega).trans (Nat.add_le_add_left key 1)
