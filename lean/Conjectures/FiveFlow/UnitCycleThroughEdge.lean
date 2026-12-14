import Mathlib

theorem Conjectures.FiveFlow.UnitCycleThroughEdge : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    (∀ d, (Reach (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) ↔ (∃ u : E → ℤ, u d = 1 ∧ (∀ e, |u e| ≤ 1) ∧ ∀ x, ZI t h u x = 0)))) := by
  classical
  intro V E _ _ _ _ t h
  dsimp only
  intro d
  let Arc : V → V → Prop := fun u v => ∃ e, (e ≠ d ∧ t e = u ∧ h e = v) ∨ (e ≠ d ∧ h e = u ∧ t e = v)
  let R := Relation.ReflTransGen Arc
  constructor
  · intro hreach
    let ReachN : ℕ → V → V → Prop := Nat.rec (fun u v => u = v) (fun _ Q u v => ∃ z, Q u z ∧ Arc z v)
    have htoN : ∀ u v, R u v → ∃ n, ReachN n u v := by
      intro u v hr
      induction hr with
      | refl => exact ⟨0, rfl⟩
      | tail _ huv ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨n + 1, _, hn, huv⟩
    have hmain : ∀ n : ℕ, ∀ y : V, ReachN n (h d) y →
        ∃ w : E → ℤ,
          (∀ e, w e = 0 ∨ (w e = 1 ∧ e ≠ d) ∨ (w e = -1 ∧ e ≠ d)) ∧
          (∀ v, (∑ e, ((if t e = v then w e else 0) - (if h e = v then w e else 0))) =
            (if h d = v then 1 else 0) - (if y = v then 1 else 0)) ∧
          (∀ e, w e ≠ 0 → (∃ j ≤ n, ReachN j (h d) (t e)) ∧ (∃ j ≤ n, ReachN j (h d) (h e))) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro y hxy
        obtain ⟨m, ⟨hm_le, hm_spec⟩, hm_min⟩ :=
          Nat.lt_wfRel.wf.has_min {k | k ≤ n ∧ ReachN k (h d) y} ⟨n, le_rfl, hxy⟩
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
                · intro e _ he; simp [w', he]
                · intro hmem; exact (hmem (Finset.mem_univ e₀)).elim
              have hv := hw_div v
              linarith
            · intro e he
              by_cases hee : e = e₀
              · subst hee
                exact ⟨⟨k, by omega, htz.symm ▸ hxz⟩,
                  ⟨m, hm_le, hhy.symm ▸ (hm_eq.symm ▸ ⟨z, hxz, e, Or.inl ⟨hpe, htz, hhy⟩⟩)⟩⟩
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
                · intro e _ he; simp [w', he]
                · intro hmem; exact (hmem (Finset.mem_univ e₀)).elim
              have hv := hw_div v
              linarith
            · intro e he
              by_cases hee : e = e₀
              · subst hee
                exact ⟨⟨m, hm_le, hty.symm ▸ (hm_eq.symm ▸ ⟨z, hxz, e, Or.inr ⟨hqe, hhz, hty⟩⟩)⟩,
                  ⟨k, by omega, hhz.symm ▸ hxz⟩⟩
              · simp only [w', Function.update_of_ne hee] at he
                obtain ⟨⟨jt, hjt, hrt⟩, ⟨jh, hjh, hrh⟩⟩ := hw_supp e he
                exact ⟨⟨jt, by omega, hrt⟩, ⟨jh, by omega, hrh⟩⟩
    obtain ⟨n, hn⟩ := htoN (h d) (t d) hreach
    obtain ⟨w, hw1, hw2, _⟩ := hmain n (t d) hn
    have hwd : w d = 0 := by
      rcases hw1 d with h0 | ⟨_, hne⟩ | ⟨_, hne⟩
      · exact h0
      · exact (hne rfl).elim
      · exact (hne rfl).elim
    let u : E → ℤ := fun e => w e + if e = d then 1 else 0
    refine ⟨u, by simp [u, hwd], ?_, ?_⟩
    · intro e
      by_cases hed : e = d
      · subst hed; simp [u, hwd]
      · rcases hw1 e with h0 | ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp [u, hed, h0]
    · intro v
      have hsplit : ∀ e : E,
          ((if t e = v then u e else 0) - if h e = v then u e else 0) =
          ((if t e = v then w e else 0) - if h e = v then w e else 0) +
          ((if t e = v then if e = d then (1 : ℤ) else 0 else 0) -
            if h e = v then if e = d then (1 : ℤ) else 0 else 0) := by
        intro e; dsimp only [u]; split_ifs <;> ring
      have hdelta :
          (∑ e : E, ((if t e = v then if e = d then (1 : ℤ) else 0 else 0) -
            if h e = v then if e = d then (1 : ℤ) else 0 else 0)) =
          (if t d = v then (1 : ℤ) else 0) - if h d = v then 1 else 0 := by
        rw [Finset.sum_eq_single d]
        · simp
        · intro e _ he; simp [he]
        · intro hm; exact (hm (Finset.mem_univ d)).elim
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, hw2 v, hdelta]
      ring
  · rintro ⟨u, hud, hubd, hu0⟩
    by_contra hno
    let w : E → ℤ := fun e => if e = d then 0 else u e
    have hw_div : ∀ v,
        (∑ e, ((if t e = v then w e else 0) - if h e = v then w e else 0)) =
        (if h d = v then 1 else 0) - if t d = v then 1 else 0 := by
      intro v
      have hsplit : ∀ e : E,
          ((if t e = v then u e else 0) - if h e = v then u e else 0) =
          ((if t e = v then w e else 0) - if h e = v then w e else 0) +
          ((if t e = v then if e = d then (1 : ℤ) else 0 else 0) -
            if h e = v then if e = d then (1 : ℤ) else 0 else 0) := by
        intro e
        by_cases hed : e = d
        · subst hed; simp [w, hud]
        · simp [w, hed]
      have hdelta :
          (∑ e : E, ((if t e = v then if e = d then (1 : ℤ) else 0 else 0) -
            if h e = v then if e = d then (1 : ℤ) else 0 else 0)) =
          (if t d = v then (1 : ℤ) else 0) - if h d = v then 1 else 0 := by
        rw [Finset.sum_eq_single d]
        · simp
        · intro e _ he; simp [he]
        · intro hm; exact (hm (Finset.mem_univ d)).elim
      have hv := hu0 v
      simp_rw [hsplit] at hv
      rw [Finset.sum_add_distrib, hdelta] at hv
      linarith
    let S : Finset V := Finset.univ.filter (fun v => R (h d) v)
    have hxS : h d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hyS : t d ∉ S := fun hy => hno (Finset.mem_filter.mp hy).2
    have hlhs : (∑ v ∈ S, ∑ e, ((if t e = v then w e else 0) - if h e = v then w e else 0)) = 1 := by
      have h1 : (∑ v ∈ S, ∑ e, ((if t e = v then w e else 0) - if h e = v then w e else 0)) =
          ∑ v ∈ S, ((if h d = v then (1 : ℤ) else 0) - if t d = v then 1 else 0) :=
        Finset.sum_congr rfl fun v _ => hw_div v
      rw [h1, Finset.sum_sub_distrib]
      simp [hxS, hyS]
    have hrhs : (∑ v ∈ S, ∑ e, ((if t e = v then w e else 0) - if h e = v then w e else 0)) ≤ 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_nonpos fun e _ => ?_
      rw [Finset.sum_sub_distrib]
      have ht_eq : (∑ v ∈ S, if t e = v then w e else 0) = if t e ∈ S then w e else 0 := by simp
      have hh_eq : (∑ v ∈ S, if h e = v then w e else 0) = if h e ∈ S then w e else 0 := by simp
      rw [ht_eq, hh_eq]
      by_cases hed : e = d
      · simp [w, hed]
      · have hle : -1 ≤ w e ∧ w e ≤ 1 := by
          have := abs_le.mp (hubd e)
          simpa [w, hed] using this
        by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S
        · simp [ht, hh]
        · simp only [ite_eq_left ht, ite_eq_right hh, sub_zero]
          by_contra hpos
          have hstep : R (h d) (h e) :=
            Relation.ReflTransGen.tail (Finset.mem_filter.mp ht).2 ⟨e, Or.inl ⟨hed, rfl, rfl⟩⟩
          exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep⟩)
        · simp only [ite_eq_right ht, ite_eq_left hh, zero_sub]
          by_contra hneg
          have hstep : R (h d) (t e) :=
            Relation.ReflTransGen.tail (Finset.mem_filter.mp hh).2 ⟨e, Or.inr ⟨hed, rfl, rfl⟩⟩
          exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep⟩)
        · simp [ht, hh]
    omega
