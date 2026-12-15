import Mathlib
import Conjectures.LogRank.McgDepth
import Conjectures.LogRank.McgSimulate

namespace Conjectures.LogRank.McgPullbackAux

def parent (v : ℕ) : ℕ := v / 2

theorem rewind (bit : ℕ → Bool) (d e : ℕ) (h : d ≤ e) (root : ℕ) :
    let step := fun v : ℕ => 2 * v + (if bit v then 1 else 0)
    (parent^[e - d]) ((step^[e]) root) = (step^[d]) root := by
  intro step
  have inv : Function.LeftInverse parent step := by
    intro v
    dsimp only [parent, step]
    split <;> omega
  have he : (step^[e]) root = (step^[e - d]) ((step^[d]) root) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]
  rw [he]
  exact inv.iterate (e - d) ((step^[d]) root)

theorem relabelPad {I J A B : Type} {d e : ℕ} (h : d ≤ e)
    (X : I → A) (Y : J → B) (F : A → B → ℝ)
    (owner : ℕ → Bool) (row : ℕ → A → Bool) (col : ℕ → B → Bool) (out : ℕ → ℝ)
    (run : ∀ x y, let step := fun v : ℕ => 2*v + (if (if owner v then row v x else col v y) then 1 else 0)
      F x y = out ((step^[d]) 1)) :
    ∃ (who : ℕ → Bool) (r : ℕ → I → Bool) (c : ℕ → J → Bool) (o : ℕ → ℝ),
      ∀ i j, let step := fun v : ℕ => 2*v + (if (if who v then r v i else c v j) then 1 else 0)
      F (X i) (Y j) = o ((step^[e]) 1) := by
  refine ⟨owner, fun v i => row v (X i), fun v j => col v (Y j),
    fun v => out ((parent^[e - d]) v), ?_⟩
  intro i j
  exact (run (X i) (Y j)).trans (congrArg out
    (rewind (fun v => if owner v then row v (X i) else col v (Y j)) d e h 1).symm)

end Conjectures.LogRank.McgPullbackAux

theorem Conjectures.LogRank.McgPullback : (by
  classical
  exact
    ∃ C : ℕ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    ∀ (k : ℕ) (a : Finset (Fin k) → ℝ) (X : Fin m → Finset (Fin k)) (Y : Fin n → Finset (Fin k)),
    let f := fun X : Finset (Fin k) => ∑ S ∈ X.powerset, a S
    let s := (Finset.univ.filter (fun S : Finset (Fin k) => S ≠ ∅ ∧ a S ≠ 0)).card
    (∀ i j, M i j = f (X i ∩ Y j)) →
    (∀ X, f X = 0 ∨ f X = 1) →
    ∃ (owner : ℕ → Bool) (row : ℕ → (Fin m) → Bool) (col : ℕ → (Fin n) → Bool) (out : ℕ → ℝ),
    ∀ i j, let step := fun v : ℕ => 2*v + (if (if owner v then row v i else col v j) then 1 else 0)
    M i j = out ((step^[C*(1+Nat.log 2 s)^7]) 1)) := by
  classical
  obtain ⟨C, hC, tree⟩ := Conjectures.LogRank.McgDepth
  refine ⟨2 * C, Nat.mul_pos (by decide) hC, ?_⟩
  intro m n M _ _ _ k a X Y f s reprM boolF
  obtain ⟨b, hb, queries⟩ := tree k a boolF
  obtain ⟨owner, row, col, out, run⟩ :=
    Conjectures.LogRank.McgSimulate k a b queries
  have bound : 2 * b ≤ 2 * C * (1 + Nat.log 2 s)^7 := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 hb
  obtain ⟨who, r, c, o, hrun⟩ :=
    Conjectures.LogRank.McgPullbackAux.relabelPad bound X Y
      (fun x y => f (x ∩ y)) owner row col out run
  exact ⟨who, r, c, o, fun i j => (reprM i j).trans (hrun i j)⟩
