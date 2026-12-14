import Mathlib
import Conjectures.Goldbach.AcantCriticalG1
import Conjectures.Goldbach.AcantCriticalG2

theorem Conjectures.Goldbach.AcantCriticalS09 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p], p.Prime → ∀ A B : Finset (ZMod p), 2 ≤ A.card → 2 ≤ B.card → (((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1+x.2)).card = A.card+B.card-1) → (((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1+x.2)).card ≤ p-2) → ∃ c d : ZMod p, d ≠ 0 ∧ ((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1+x.2)) = (Finset.range (A.card+B.card-1)).image (fun i => c+(i:ZMod p)*d)) := by
  classical
  intro p hp_nz hp A B hA hB hcard hle
  rcases Conjectures.Goldbach.AcantCriticalG1 p hp A B hA hB hcard hle with ⟨a, b, d, hd, hAeq, hBeq⟩
  refine ⟨a + b, d, hd, ?_⟩
  have hsum := Conjectures.Goldbach.AcantCriticalG2 p A.card B.card hp (by omega) (by omega) (by omega) a b d hd
  conv_lhs => rw [hAeq, hBeq]
  exact hsum
