import Mathlib

theorem Conjectures.MolsTen.WalkColourParity : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Cols : Base → Line → Line → Prop := fun F R W => W ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) → ((x ∈ W) ↔ (y ∉ W))
  let Neighbour : Base → Grid → Grid → Prop := fun F x y => x ≠ y ∧ ∃ i, F i x = F i y
  let Walk : Base → Line → Grid → Grid → ℕ → Prop := fun F R x y n => ∃ a : ℕ → Grid, a 0 = x ∧ a n = y ∧ (∀ i ≤ n, a i ∈ R) ∧ ∀ i < n, Neighbour F (a i) (a (i+1))
  let Opposite : Line → Grid → Grid → Prop := fun W x y => ((x ∈ W) ↔ (y ∉ W))
  exact (∀ F R W, Cols F R W → ∀ x y n, Walk F R x y n → (Opposite W x y ↔ Odd n))) := by
  classical
  dsimp only
  intro F R W col x y n
  rintro ⟨a,rfl,rfl,mem,step⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i h => mem i (Nat.le_succ_of_le h))
      (fun i h => step i (Nat.lt_succ_of_lt h))
    obtain ⟨ne,edge⟩ := step n (Nat.lt_succ_self _)
    have flip := col.2 _ (mem n (Nat.le_succ _)) _ (mem _ le_rfl) ne edge
    rw [Nat.odd_add_one, ← prev]
    tauto
