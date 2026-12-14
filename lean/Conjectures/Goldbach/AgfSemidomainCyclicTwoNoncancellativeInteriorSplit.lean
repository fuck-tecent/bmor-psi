import Mathlib

theorem Conjectures.Goldbach.AgfSemidomainCyclicTwoNoncancellativeInteriorSplit : (by
  classical
  exact
    let mulC2 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ := fun u v =>
      (u.1 * v.1 + u.2 * v.2, u.1 * v.2 + u.2 * v.1)
    let isUnitC2 : ℕ × ℕ → Prop := fun u => u = (1, 0) ∨ u = (0, 1)
    let isAtomC2 : ℕ × ℕ → Prop := fun f =>
      f ≠ (0, 0) ∧ ¬ isUnitC2 f ∧
      ∀ u v : ℕ × ℕ, mulC2 u v = f → isUnitC2 u ∨ isUnitC2 v
    mulC2 (1, 1) (1, 0) = mulC2 (1, 1) (0, 1) ∧
    (∀ b : ℕ, 1 ≤ b → isAtomC2 (1, b) ∧ isAtomC2 (b, 1)) ∧
    (∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
      ∃ g h : ℕ × ℕ, isAtomC2 g ∧ isAtomC2 h ∧ g.1 + h.1 = a ∧ g.2 + h.2 = b) ∧
    (¬ isAtomC2 (27, 0) ∧
      ¬ ∃ g h : ℕ × ℕ, isAtomC2 g ∧ isAtomC2 h ∧ g.1 + h.1 = 27 ∧ g.2 + h.2 = 0)) := by
  let mulC2 := fun u v : ℕ × ℕ => (u.1 * v.1 + u.2 * v.2, u.1 * v.2 + u.2 * v.1)
  let unit := fun u : ℕ × ℕ => u = (1,0) ∨ u = (0,1)
  let atom := fun f : ℕ × ℕ => f ≠ (0,0) ∧ ¬ unit f ∧
    ∀ u v, mulC2 u v = f → unit u ∨ unit v
  have pairs (a b c d : ℕ) (h : a * c + b * d = 1) :
      (a = 1 ∧ c = 1 ∧ (b = 0 ∨ d = 0)) ∨ (b = 1 ∧ d = 1 ∧ (a = 0 ∨ c = 0)) := by
    rcases (show (a * c = 1 ∧ b * d = 0) ∨ (b * d = 1 ∧ a * c = 0) by omega) with e|e
    · obtain ⟨u,v⟩ := mul_eq_one.mp e.1
      exact Or.inl ⟨u,v,mul_eq_zero.mp e.2⟩
    · obtain ⟨u,v⟩ := mul_eq_one.mp e.1
      exact Or.inr ⟨u,v,mul_eq_zero.mp e.2⟩
  have sides (n : ℕ) (hn : 1 ≤ n) : atom (1,n) ∧ atom (n,1) := by
    constructor
    · refine ⟨by simp, by simp [unit,show n ≠ 0 by omega], ?_⟩
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      have e := pairs a b c d (congrArg Prod.fst h)
      simp only [unit, Prod.mk.injEq]
      tauto
    · refine ⟨by simp, by simp [unit,show n ≠ 0 by omega], ?_⟩
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      have e := pairs a b d c (congrArg Prod.snd h)
      simp only [unit, Prod.mk.injEq]
      tauto
  have axis (n : ℕ) (h : atom (n,0)) : (n % 2 = 0 → n = 2) ∧ n ≠ 25 := by
    constructor
    · intro he
      have e := h.2.2 (2,0) (n/2,0) (by simp [mulC2]; omega)
      simp [unit] at e
      omega
    · rintro rfl
      have e := h.2.2 (5,0) (5,0) rfl
      simp [unit] at e
  refine ⟨rfl, sides, ?_, ?_, ?_⟩
  · intro a b ha hb
    exact ⟨(1,b-1),(a-1,1),(sides _ (by omega)).1,(sides _ (by omega)).2,
      by dsimp; omega, by dsimp; omega⟩
  · intro h
    have e := h.2.2 (3,0) (9,0) rfl
    simp at e
  · rintro ⟨⟨a,b⟩,⟨c,d⟩,hg,hh,h1,h2⟩
    change a + c = 27 at h1
    change b + d = 0 at h2
    have eb : b = 0 := by omega
    have ed : d = 0 := by omega
    subst b d
    have ga := axis a hg
    have gc := axis c hh
    omega
