import Mathlib

private lemma apart {a i : ℕ} (h : 2 ≤ i)
    (hu : IsSquare (24*i+a)) (hv : IsSquare (24*(i+1)+a)) : False := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  have h7 : 6 ≤ x := by
    by_contra! hl
    nlinarith
  have hgt : x < y := by
    by_contra! hl
    nlinarith
  have hlt : y < x+2 := by
    by_contra! hl
    nlinarith
  rw [show y = x+1 by omega] at hy
  have hh : 2*x+1 = 24 := by nlinarith
  omega

private lemma fourCap (a : ℕ) :
    Set.ncard {n : ℕ | n < 6 ∧ IsSquare (24*n+a)} ≤ 4 := by
  let f := fun i : ℕ => if i < 2 then i else i/2+1
  have hi : Set.InjOn f {n : ℕ | n < 6 ∧ IsSquare (24*n+a)} := by
    intro i hi j hj hij
    have h : i = j ∨ (2 ≤ i ∧ j = i+1) ∨ (2 ≤ j ∧ i = j+1) := by
      unfold f at hij
      split_ifs at hij <;> omega
    rcases h with h|⟨h,rfl⟩|⟨h,rfl⟩
    · exact h
    · exact (apart h hi.2 hj.2).elim
    · exact (apart h hj.2 hi.2).elim
  suffices Set.ncard {n : ℕ | n < 6 ∧ IsSquare (24*n+a)} ≤ (Set.Iio (4:ℕ)).ncard by
    simpa using this
  apply Set.ncard_le_ncard_of_injOn f _ hi
  intro i h
  have hlt := h.1
  change f i < 4
  unfold f
  split <;> omega

private lemma fourAttained :
    4 ≤ Set.ncard {n : ℕ | n < 6 ∧ IsSquare (120*n+49)} := by
  let F : Finset ℕ := {0,1,2,4}
  have hs : (F:Set ℕ) ⊆ {n : ℕ | n < 6 ∧ IsSquare (120*n+49)} := by
    intro i hi
    simp [F] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨by decide,7,rfl⟩
    · exact ⟨by decide,13,rfl⟩
    · exact ⟨by decide,17,rfl⟩
    · exact ⟨by decide,23,rfl⟩
  have hf : {n : ℕ | n < 6 ∧ IsSquare (120*n+49)}.Finite :=
    (Set.finite_Iio 6).subset fun _ h => h.1
  have hh := Set.ncard_le_ncard hs hf
  rw [Set.ncard_coe_finset] at hh
  exact le_trans (by decide : 4 ≤ F.card) hh

theorem Conjectures.Cuts.Refuteee7de5985bcee54908f79b03 : ¬ (by
  classical
  exact
    let Q := fun N q a : ℕ => Set.ncard {n : ℕ | n < N ∧ IsSquare (q*n+a)}
    let B := fun q a : ℕ => 1 ≤ q ∧ 1 ≤ a ∧ q.Coprime a ∧ (q,a) ≠ (1,1)
    let M := fun N : ℕ => sSup {m : ℕ | ∃ q a : ℕ, B q a ∧ Q N q a = m}
    ∀ N : ℕ, 6 ≤ N → ∀ q a : ℕ, B q a → Q N q a = M N → q = 24) := by
  intro h
  dsimp only at h
  let Q := fun q a : ℕ => Set.ncard {n : ℕ | n < 6 ∧ IsSquare (q*n+a)}
  let B := fun q a : ℕ => 1 ≤ q ∧ 1 ≤ a ∧ q.Coprime a ∧ (q,a) ≠ (1,1)
  let S := {m : ℕ | ∃ q a : ℕ, B q a ∧ Q q a = m}
  have hb : B 120 49 := by decide
  have hm : Q 120 49 ∈ S := ⟨120,49,hb,rfl⟩
  have hs : BddAbove S := by
    refine ⟨6, ?_⟩
    rintro _ ⟨q,a,_,rfl⟩
    have hi : {n : ℕ | n < 6 ∧ IsSquare (q*n+a)} ⊆ Set.Iio 6 := fun _ hn => hn.1
    simpa only [Q, Set.ncard_Iio_nat] using Set.ncard_le_ncard hi
  obtain ⟨q,a,hb',he⟩ := Nat.sSup_mem (show S.Nonempty from ⟨_,hm⟩) hs
  have hq := h 6 le_rfl q a hb' he
  subst q
  have hu : sSup S ≤ 4 := he ▸ fourCap a
  have hw : Q 120 49 = sSup S := le_antisymm (le_csSup hs hm) (hu.trans fourAttained)
  exact (by decide : 120 ≠ 24) (h 6 le_rfl 120 49 hb hw)
