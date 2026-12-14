import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Tauto

set_option maxHeartbeats 800000 in
theorem Conjectures.MolsTen.ProfileSpectrum : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Amount : Pool → Line → ℕ → ℕ := fun C U n => (C.filter (fun T => (T ∩ U).card = n)).card
  exact (∀ (E : Pool) (U : Line), Amount E U 1 + Amount E U 2 + Amount E U 3 + Amount E U 4 = 10 → Amount E U 2 + 2*Amount E U 3 + 3*Amount E U 4 = 6 → (Amount E U 1, Amount E U 2, Amount E U 3, Amount E U 4) ∈ ({(4,6,0,0),(5,4,1,0),(6,2,2,0),(7,0,3,0),(6,3,0,1),(7,1,1,1),(8,0,0,2)} : Finset (ℕ × ℕ × ℕ × ℕ)))) := by
  dsimp only
  have key (a b c d : ℕ) (h : a+b+c+d=10) (k : b+2*c+3*d=6) :
      (a,b,c,d) ∈ ({(4,6,0,0),(5,4,1,0),(6,2,2,0),(7,0,3,0),(6,3,0,1),(7,1,1,1),(8,0,0,2)} :
        Finset (ℕ × ℕ × ℕ × ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  intro E U h k
  exact key _ _ _ _ h k
