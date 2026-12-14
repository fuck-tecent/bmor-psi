import Mathlib

theorem Conjectures.FiveFlow.ReachableUnitCurrent : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
    (∀ p q x y, Reach p q x y → ∃ w, Path p q x y w)) := by
  classical
  intro V E _ _ _ _ t h
  dsimp only
  intro p q x y hreach
  let Arc : V → V → Prop := fun u v => ∃ e, (p e ∧ t e = u ∧ h e = v) ∨ (q e ∧ h e = u ∧ t e = v)
  let ReachN : ℕ → V → V → Prop := Nat.rec (fun u v => u = v) (fun _ R u v => ∃ z, R u z ∧ Arc z v)
  have htoN : ∀ u v, Relation.ReflTransGen Arc u v → ∃ n, ReachN n u v := by
    intro u v hr
    induction hr with
    | refl => exact ⟨0, rfl⟩
    | tail _ huv ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, hn, huv⟩
  have hmain : ∀ n : ℕ, ∀ y : V, ReachN n x y →
      ∃ w : E → ℤ,
        (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧
        (∀ v, (∑ e, ((if t e = v then w e else 0) - (if h e = v then w e else 0))) =
          (if x = v then 1 else 0) - (if y = v then 1 else 0)) ∧
        (∀ e, w e ≠ 0 → (∃ j ≤ n, ReachN j x (t e)) ∧ (∃ j ≤ n, ReachN j x (h e))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hxy
      obtain ⟨m, ⟨hm_le, hm_spec⟩, hm_min⟩ :=
        Nat.lt_wfRel.wf.has_min {k | k ≤ n ∧ ReachN k x y} ⟨n, le_rfl, hxy⟩
      cases hm_eq : m with
      | zero =>
        rw [hm_eq] at hm_spec
        subst hm_spec
        refine ⟨fun _ => 0, fun _ => Or.inl rfl, fun v => by simp, fun e he => (he rfl).elim⟩
      | succ k =>
        rw [hm_eq] at hm_spec
        obtain ⟨z, hxz, e₀, he₀⟩ := hm_spec
        have hk_lt : k < n := by omega
        obtain ⟨w, hw_val, hw_div, hw_supp⟩ := ih k hk_lt z hxz
        have hwe0 : w e₀ = 0 := by
          by_contra hne
          obtain ⟨⟨jt, hjt, hrt⟩, ⟨jh, hjh, hrh⟩⟩ := hw_supp e₀ hne
          rcases he₀ with ⟨_, _, hhy⟩ | ⟨_, _, hty⟩
          · rw [hhy] at hrh
            exact hm_min jh ⟨by omega, hrh⟩ (show jh < m by omega)
          · rw [hty] at hrt
            exact hm_min jt ⟨by omega, hrt⟩ (show jt < m by omega)
        rcases he₀ with ⟨hpe, htz, hhy⟩ | ⟨hqe, hhz, hty⟩
        · let w' : E → ℤ := Function.update w e₀ 1
          refine ⟨w', ?_, ?_, ?_⟩
          · intro e
            by_cases he : e = e₀
            · subst he; exact Or.inr (Or.inl ⟨by simp [w'], hpe⟩)
            · simpa [w', he] using hw_val e
          · intro v
            have hdiff :
                (∑ e, ((if t e = v then w' e else 0) - (if h e = v then w' e else 0))) -
                (∑ e, ((if t e = v then w e else 0) - (if h e = v then w e else 0))) =
                (if z = v then (1 : ℤ) else 0) - (if y = v then 1 else 0) := by
              rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e₀]
              · simp [w', hwe0, htz, hhy]
              · intro e _ he
                simp [w', he]
              · intro hmem
                exact (hmem (Finset.mem_univ e₀)).elim
            have hv := hw_div v
            linarith
          · intro e he
            by_cases hee : e = e₀
            · subst hee
              exact ⟨⟨k, by omega, htz.symm ▸ hxz⟩, ⟨m, hm_le, hhy.symm ▸ (hm_eq.symm ▸ ⟨z, hxz, e, Or.inl ⟨hpe, htz, hhy⟩⟩)⟩⟩
            · simp only [w', Function.update_of_ne hee] at he
              obtain ⟨⟨jt, hjt, hrt⟩, ⟨jh, hjh, hrh⟩⟩ := hw_supp e he
              exact ⟨⟨jt, by omega, hrt⟩, ⟨jh, by omega, hrh⟩⟩
        · let w' : E → ℤ := Function.update w e₀ (-1)
          refine ⟨w', ?_, ?_, ?_⟩
          · intro e
            by_cases he : e = e₀
            · subst he; exact Or.inr (Or.inr ⟨by simp [w'], hqe⟩)
            · simpa [w', he] using hw_val e
          · intro v
            have hdiff :
                (∑ e, ((if t e = v then w' e else 0) - (if h e = v then w' e else 0))) -
                (∑ e, ((if t e = v then w e else 0) - (if h e = v then w e else 0))) =
                (if z = v then (1 : ℤ) else 0) - (if y = v then 1 else 0) := by
              rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e₀]
              · simp [w', hwe0, hhz, hty]
                split_ifs <;> ring
              · intro e _ he
                simp [w', he]
              · intro hmem
                exact (hmem (Finset.mem_univ e₀)).elim
            have hv := hw_div v
            linarith
          · intro e he
            by_cases hee : e = e₀
            · subst hee
              exact ⟨⟨m, hm_le, hty.symm ▸ (hm_eq.symm ▸ ⟨z, hxz, e, Or.inr ⟨hqe, hhz, hty⟩⟩)⟩, ⟨k, by omega, hhz.symm ▸ hxz⟩⟩
            · simp only [w', Function.update_of_ne hee] at he
              obtain ⟨⟨jt, hjt, hrt⟩, ⟨jh, hjh, hrh⟩⟩ := hw_supp e he
              exact ⟨⟨jt, by omega, hrt⟩, ⟨jh, by omega, hrh⟩⟩
  obtain ⟨n, hn⟩ := htoN x y hreach
  obtain ⟨w, hw1, hw2, _⟩ := hmain n y hn
  exact ⟨w, hw1, hw2⟩
