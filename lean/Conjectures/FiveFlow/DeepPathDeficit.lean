import Mathlib

theorem Conjectures.FiveFlow.DeepPathDeficit : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
    let Rim : E → Finset V → Finset E := fun d S => (Cut t h S).erase d
    let Wall : E → (E → K) → K → Finset V → Prop := fun d f a S => h d ∈ S ∧ t d ∉ S ∧ ∀ e ∈ Rim d S, (if t e ∈ S then f e else -f e) = -a
    let Double : E → (E → K) → K → Prop := fun d f a => ∃ S T, S ⊆ T ∧ Wall d f a S ∧ Wall d f a T ∧ Disjoint (Rim d S) (Rim d T)
    let Flip : E → (E → ℤ) → (E → K) := fun d w e => (w e : K) + if e = d then 1 else 0
    let Lift : E → (E → K) → K → (E → ℤ) → (E → K) := fun d f a w e => f e + a * Flip d w e
    let Zeros : (E → K) → Finset E := fun f => Finset.univ.filter (fun e => f e = 0)
    (∀ d f a w, Double d f a → Path (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) w → 2 ≤ (Zeros (Lift d f a w)).card)) := by
  classical
  intro V E _ _ _ _ t h K ZI Cut Path Rim Wall Double Flip Lift Zeros d f a w hd hw
  have select (S : Finset V) (hs : Wall d f a S) :
      ∃ e ∈ Rim d S, e ∈ Zeros (Lift d f a w) := by
    obtain ⟨hh, ht, hb⟩ := hs
    let F (e : E) : ℤ := (if t e ∈ S then w e else 0) - (if h e ∈ S then w e else 0)
    have hsum : ∑ e, F e = 1 := by
      calc
        _ = ∑ v ∈ S, ZI t h w v := by
          unfold ZI
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro e _
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
        _ = 1 := by
          simp only [hw.2, Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left hh,
            ite_eq_right ht, sub_zero]
    have hex : ∃ e, 0 < F e := by
      by_contra! hn
      have hle : ∑ e, F e ≤ 0 := Finset.sum_nonpos fun e _ => hn e
      omega
    obtain ⟨e, he⟩ := hex
    have hwne : w e ≠ 0 := by
      intro h0
      simp [F, h0] at he
    have hne : e ≠ d := by
      rcases hw.1 e with h0 | h1 | h1
      · exact (hwne h0).elim
      · exact h1.2
      · exact h1.2
    have hr : e ∈ Rim d S := by
      refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro iff
      simp [F, iff] at he
    refine ⟨e, hr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hm := hb e hr
    have hc := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2
    by_cases h1 : t e ∈ S
    · have h2 : h e ∉ S := fun h' => hc (iff_of_true h1 h')
      have hp : 0 < w e := by simpa [F, h1, h2] using he
      have he1 : w e = 1 := by
        rcases hw.1 e with h0 | ⟨hu, _⟩ | ⟨hu, _⟩ <;> omega
      rw [ite_eq_left h1] at hm
      simp [Lift, Flip, hne, he1, hm]
    · have h2 : h e ∈ S := by
        by_contra hn
        exact hc (iff_of_false h1 hn)
      have hp : w e < 0 := by simpa [F, h1, h2] using he
      have he1 : w e = -1 := by
        rcases hw.1 e with h0 | ⟨hu, _⟩ | ⟨hu, _⟩ <;> omega
      rw [ite_eq_right h1, neg_inj] at hm
      simp [Lift, Flip, hne, he1, hm]
  obtain ⟨S, T, _, hs, ht, hdis⟩ := hd
  obtain ⟨e, he, hz⟩ := select S hs
  obtain ⟨u, hu, hw'⟩ := select T ht
  have hne : e ≠ u := fun eq => Finset.disjoint_left.mp hdis he (eq.symm ▸ hu)
  exact Finset.one_lt_card.mpr ⟨e, hz, u, hw', hne⟩
