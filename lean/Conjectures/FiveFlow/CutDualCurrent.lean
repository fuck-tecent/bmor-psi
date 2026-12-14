import Mathlib

theorem Conjectures.FiveFlow.CutDualCurrent : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
    (∀ p q x y w, Path p q x y w → Reach p q x y)) := by
  classical
  intro V E _ _ _ _ t h
  dsimp only
  intro p q x y w hw
  by_contra hno
  let R := Relation.ReflTransGen (fun u v => ∃ e, (p e ∧ t e = u ∧ h e = v) ∨ (q e ∧ h e = u ∧ t e = v))
  let S : Finset V := Finset.univ.filter (fun v => R x v)
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, Relation.ReflTransGen.refl⟩
  have hyS : y ∉ S := fun hy => hno (Finset.mem_filter.mp hy).2
  have hlhs : (∑ v ∈ S, ∑ e, ((if t e = v then w e else 0) - if h e = v then w e else 0)) = 1 := by
    have h1 : (∑ v ∈ S, ∑ e, ((if t e = v then w e else 0) - if h e = v then w e else 0)) =
        ∑ v ∈ S, ((if x = v then (1 : ℤ) else 0) - if y = v then 1 else 0) :=
      Finset.sum_congr rfl fun v _ => hw.2 v
    rw [h1, Finset.sum_sub_distrib]
    simp [hxS, hyS]
  have hrhs : (∑ v ∈ S, ∑ e, ((if t e = v then w e else 0) - if h e = v then w e else 0)) ≤ 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_nonpos fun e _ => ?_
    rw [Finset.sum_sub_distrib]
    have ht_eq : (∑ v ∈ S, if t e = v then w e else 0) = if t e ∈ S then w e else 0 := by simp
    have hh_eq : (∑ v ∈ S, if h e = v then w e else 0) = if h e ∈ S then w e else 0 := by simp
    rw [ht_eq, hh_eq]
    by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S
    · simp [ht, hh]
    · simp only [ite_eq_left ht, ite_eq_right hh, sub_zero]
      rcases hw.1 e with h0 | ⟨h1, hpe⟩ | ⟨hm1, _⟩
      · omega
      · exfalso
        have hstep : R x (h e) :=
          Relation.ReflTransGen.tail (Finset.mem_filter.mp ht).2 ⟨e, Or.inl ⟨hpe, rfl, rfl⟩⟩
        exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep⟩)
      · omega
    · simp only [ite_eq_right ht, ite_eq_left hh, zero_sub]
      rcases hw.1 e with h0 | ⟨h1, _⟩ | ⟨hm1, hqe⟩
      · omega
      · omega
      · exfalso
        have hstep : R x (t e) :=
          Relation.ReflTransGen.tail (Finset.mem_filter.mp hh).2 ⟨e, Or.inr ⟨hqe, rfl, rfl⟩⟩
        exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep⟩)
    · simp [ht, hh]
  omega
