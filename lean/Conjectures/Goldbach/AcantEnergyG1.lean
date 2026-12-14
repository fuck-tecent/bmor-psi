import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

theorem Conjectures.Goldbach.AcantEnergyG1 : (by
  classical
  exact ∀ A : Finset ℤ, ((Fintype.piFinset (fun _ : Fin 4 => A)).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)).card ≤ A.card^3) := by
  classical
  intro A
  let S := (Fintype.piFinset (fun _ : Fin 4 => A)).filter (fun f : Fin 4 → ℤ => f 0 + f 1 = f 2 + f 3)
  let T := A ×ˢ (A ×ˢ A)
  have hT : T.card = A.card ^ 3 := by
    simp only [T, Finset.card_product]
    ring
  rw [← hT]
  refine Finset.card_le_card_of_injOn (fun f => (f 0, (f 1, f 2))) ?_ ?_
  · intro f hf
    have hmem := (Finset.mem_filter.mp hf).1
    rw [Fintype.mem_piFinset] at hmem
    exact Finset.mem_product.mpr ⟨hmem 0, Finset.mem_product.mpr ⟨hmem 1, hmem 2⟩⟩
  · intro f hf g hg hfg
    have hfeq := (Finset.mem_filter.mp hf).2
    have hgeq := (Finset.mem_filter.mp hg).2
    have h0 : f 0 = g 0 := congrArg Prod.fst hfg
    have h1 : f 1 = g 1 := congrArg (fun p => p.2.1) hfg
    have h2 : f 2 = g 2 := congrArg (fun p => p.2.2) hfg
    have h3 : f 3 = g 3 := by omega
    funext i
    fin_cases i <;> assumption
