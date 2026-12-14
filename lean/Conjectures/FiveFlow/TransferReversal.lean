import Mathlib

theorem Conjectures.FiveFlow.TransferReversal : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let Flip : E → (E → ℤ) → (E → K) := fun d w e => (w e : K) + if e = d then 1 else 0
    let Lift : E → (E → K) → K → (E → ℤ) → (E → K) := fun d f a w e => f e + a * Flip d w e
    let ChargeTransfer : E → E → (E → K) → (E → K) → Prop := fun d b f g => ∃ a : K, a ≠ 0 ∧ ∃ w, Path (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) w ∧ Lift d f a w = g ∧ w b ≠ 0
    (∀ d b f g, d ≠ b → Private d f → Private b g → ChargeTransfer d b f g → ChargeTransfer b d g f)) := by
  classical
  intro V E _ _ _ _ t h
  dsimp only
  intro d b f g hdb _ _ ⟨a, ha0, w, hw, hlift, hwb⟩
  have hwd : w d = 0 := by
    rcases hw.1 d with h0 | ⟨_, hne⟩ | ⟨_, hne⟩
    · exact h0
    · exact (hne rfl).elim
    · exact (hne rfl).elim
  let s : ℤ := w b
  have hs_cases : s = 1 ∨ s = -1 := by
    rcases hw.1 b with h0 | ⟨h1, _⟩ | ⟨hm1, _⟩
    · exact (hwb h0).elim
    · exact Or.inl h1
    · exact Or.inr hm1
  have hs_sq : s * s = 1 := by rcases hs_cases with hs | hs <;> simp [hs]
  have hsK_sq : (s : ZMod 5) * (s : ZMod 5) = 1 := by rcases hs_cases with hs | hs <;> simp [hs]
  let w' : E → ℤ := fun e => if e = b then 0 else if e = d then s else s * w e
  have hrel : ∀ e : E, w' e + (if e = b then 1 else 0) = s * (w e + if e = d then 1 else 0) := by
    intro e
    by_cases heb : e = b
    · subst heb
      simp only [w', ite_true, ite_eq_right (Ne.symm hdb), zero_add, add_zero]
      exact hs_sq.symm
    · by_cases hed : e = d
      · subst hed
        simp [w', heb, hwd]
      · simp [w', heb, hed]
  have ha' : -((s : ZMod 5) * a) ≠ 0 := by
    rcases hs_cases with hs | hs
    · simpa [hs] using ha0
    · simpa [hs] using ha0
  refine ⟨-((s : ZMod 5) * a), ha', w', ⟨?_, ?_⟩, ?_, ?_⟩
  · intro e
    by_cases heb : e = b
    · left; simp [w', heb]
    · by_cases hed : e = d
      · rcases hs_cases with hs | hs
        · exact Or.inr (Or.inl ⟨by simp [w', hed, hdb, hs], heb⟩)
        · exact Or.inr (Or.inr ⟨by simp [w', hed, hdb, hs], heb⟩)
      · rcases hw.1 e with h0 | ⟨h1, _⟩ | ⟨hm1, _⟩ <;> rcases hs_cases with hs | hs
        · exact Or.inl (by simp [w', heb, hed, h0])
        · exact Or.inl (by simp [w', heb, hed, h0])
        · exact Or.inr (Or.inl ⟨by simp [w', heb, hed, h1, hs], heb⟩)
        · exact Or.inr (Or.inr ⟨by simp [w', heb, hed, h1, hs], heb⟩)
        · exact Or.inr (Or.inr ⟨by simp [w', heb, hed, hm1, hs], heb⟩)
        · exact Or.inr (Or.inl ⟨by simp [w', heb, hed, hm1, hs], heb⟩)
  · intro v
    have hzero :
        (∑ e : E, ((if t e = v then w e + if e = d then 1 else 0 else 0) -
          if h e = v then w e + if e = d then 1 else 0 else 0)) = 0 := by
      have hsplit : ∀ e : E,
          ((if t e = v then w e + if e = d then 1 else 0 else 0) -
            if h e = v then w e + if e = d then 1 else 0 else 0) =
          ((if t e = v then w e else 0) - if h e = v then w e else 0) +
          ((if t e = v then if e = d then (1 : ℤ) else 0 else 0) -
            if h e = v then if e = d then (1 : ℤ) else 0 else 0) := by
        intro e; split_ifs <;> ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, hw.2 v, Finset.sum_eq_single d]
      · simp only [ite_true]; split_ifs <;> ring
      · intro e _ he; simp [he]
      · intro hm; exact (hm (Finset.mem_univ d)).elim
    have hzero' :
        (∑ e : E, ((if t e = v then w' e + if e = b then 1 else 0 else 0) -
          if h e = v then w' e + if e = b then 1 else 0 else 0)) = 0 := by
      have hmul : ∀ e : E,
          ((if t e = v then w' e + if e = b then 1 else 0 else 0) -
            if h e = v then w' e + if e = b then 1 else 0 else 0) =
          s * ((if t e = v then w e + if e = d then 1 else 0 else 0) -
            if h e = v then w e + if e = d then 1 else 0 else 0) := by
        intro e
        rw [hrel e]
        split_ifs <;> ring
      simp_rw [hmul]
      rw [← Finset.mul_sum, hzero, mul_zero]
    have hsplit' : ∀ e : E,
        ((if t e = v then w' e + if e = b then 1 else 0 else 0) -
          if h e = v then w' e + if e = b then 1 else 0 else 0) =
        ((if t e = v then w' e else 0) - if h e = v then w' e else 0) +
        ((if t e = v then if e = b then (1 : ℤ) else 0 else 0) -
          if h e = v then if e = b then (1 : ℤ) else 0 else 0) := by
      intro e; split_ifs <;> ring
    have hdelta_b :
        (∑ e : E, ((if t e = v then if e = b then (1 : ℤ) else 0 else 0) -
          if h e = v then if e = b then (1 : ℤ) else 0 else 0)) =
        (if t b = v then (1 : ℤ) else 0) - if h b = v then 1 else 0 := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro e _ he; simp [he]
      · intro hm; exact (hm (Finset.mem_univ b)).elim
    simp_rw [hsplit'] at hzero'
    rw [Finset.sum_add_distrib, hdelta_b] at hzero'
    linarith
  · funext e
    have hge : g e = f e + a * ((w e : ZMod 5) + if e = d then 1 else 0) :=
      (congrFun hlift e).symm
    have hrelK : (w' e : ZMod 5) + (if e = b then 1 else 0) =
        (s : ZMod 5) * ((w e : ZMod 5) + if e = d then 1 else 0) := by
      have hcast := congrArg (Int.cast (R := ZMod 5)) (hrel e)
      simpa using hcast
    rw [hge, hrelK]
    linear_combination -(a * ((w e : ZMod 5) + if e = d then 1 else 0)) * hsK_sq
  · simp only [w', ite_eq_right hdb, ite_true]
    exact hwb
