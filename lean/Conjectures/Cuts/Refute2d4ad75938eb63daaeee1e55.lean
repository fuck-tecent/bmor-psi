import Mathlib.Data.Nat.Basic

theorem Conjectures.Cuts.Refute2d4ad75938eb63daaeee1e55 : ¬ (by
  classical
  exact
    let A := fun i : ℕ => (Nat.rec (motive := fun _ => ℕ × ℕ) (1,1) (fun _ z => (z.2,2*z.2+z.1)) i).1
    ∀ i : ℕ, A i % 8 = if i % 4=0 ∨ i % 4=1 then 1 else 3) := by
  intro h
  have h3 := h 3
  change (7 : ℕ) = 3 at h3
  exact (by decide : (7 : ℕ) ≠ 3) h3
