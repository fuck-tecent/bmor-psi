import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Find

private def Route {V : Type} (A : V → V → Prop) (n : ℕ) (u v : V) : Prop :=
  ∃ f : ℕ → V, f 0 = u ∧ f n = v ∧ ∀ i < n, A (f i) (f (i+1))

private theorem joinRoute {V : Type} {A : V → V → Prop} {m n : ℕ} {x y z : V}
    (h : Route A m x y) (g : Route A n y z) : Route A (m+n) x z := by
  obtain ⟨f, hf, he, ha⟩ := h
  obtain ⟨p, hp, pe, pa⟩ := g
  let r := fun i : ℕ => if i < m then f i else p (i-m)
  have left : ∀ i ≤ m, r i = f i := by
    intro i hi
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact ite_eq_left hlt
    · simp [r, hp, he]
  have right : ∀ i, m ≤ i → r i = p (i-m) := by
    intro i hi
    exact ite_eq_right (not_lt.mpr hi)
  refine ⟨r, (left 0 (Nat.zero_le _)).trans hf, ?_, ?_⟩
  · rw [right _ (by omega), Nat.add_sub_cancel_left, pe]
  intro i hi
  by_cases him : i < m
  · rw [left i him.le, left (i+1) him]
    exact ha i him
  · rw [right i (by omega), right (i+1) (by omega), show i+1-m = i-m+1 by omega]
    exact pa _ (by omega)

private theorem forwardPart {V : Type} {A : V → V → Prop} {k : ℕ} {f : ℕ → V}
    (word : f (k+1) = f 0 ∧ ∀ i ≤ k, A (f i) (f (i+1)))
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ k+1) : Route A (j-i) (f i) (f j) := by
  refine ⟨fun n => f (i+n), rfl, ?_, ?_⟩
  · change f (i+(j-i)) = f j
    rw [Nat.add_sub_of_le hi]
  intro t ht
  change A (f (i+t)) (f (i+(t+1)))
  rw [← Nat.add_assoc]
  exact word.2 (i+t) (by omega)


theorem Conjectures.CaccettaHaggkvist.MarkedRingExistence : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let Split : Rel → Prop := fun A => ∀ u v, A u v → Lapse A v u k
    let Ring : Rel → V → V → Finset V → Prop := fun A u v S => ∃ f : ℕ → V, f 0 = u ∧ f 1 = v ∧ f (k+1) = u ∧ (∀ i ≤ k, A (f i) (f (i+1))) ∧ S = (Finset.range (k+1)).image f
    (2 ≤ k → ∀ A, Avoid A → Split A → ∀ u v, A u v → ∃ S, Ring A u v S ∧ S.card = k+1)) := by
  classical
  intro k V instV neV
  dsimp only
  intro hk A avoid split u v huv
  obtain ⟨g, hg0, hgk, hge⟩ := (split u v huv).1
  let f : ℕ → V := fun n => match n with
    | 0 => u
    | t+1 => g t
  have links : ∀ i ≤ k, A (f i) (f (i+1)) := by
    intro i hi
    cases i with
    | zero =>
      change A u (g 0)
      rw [hg0]
      exact huv
    | succ t => exact hge t (by omega)
  have word : f (k+1) = f 0 ∧ ∀ i ≤ k, A (f i) (f (i+1)) := ⟨hgk, links⟩
  have diff : ∀ i j, i < j → j < k+1 → f i ≠ f j := by
    intro i j hij hj he
    have r := forwardPart (k := k) (A := A) (f := f) word hij.le hj.le
    rw [he] at r
    exact avoid _ (j-i) (by omega) (by omega) r
  have inj : Set.InjOn f ↑(Finset.range (k+1)) := by
    intro i hi j hj he
    have bi := Finset.mem_range.mp hi
    have bj := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact (diff i j h bj he).elim
    · exact h
    · exact (diff j i h bi he.symm).elim
  exact ⟨(Finset.range (k+1)).image f, ⟨f, rfl, hg0, hgk, links, rfl⟩,
    (Finset.card_image_of_injOn inj).trans (Finset.card_range _)⟩
