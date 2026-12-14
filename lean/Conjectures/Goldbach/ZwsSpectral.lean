import Mathlib
import Conjectures.Goldbach.ZwsSpectral.ChenGroup
import Conjectures.Goldbach.ZwsPartition
import Conjectures.Goldbach.ZwsMatrix

theorem Conjectures.Goldbach.ZwsSpectral : (by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let S := fun N : ℕ =>
      2 * (⨅ n : ℕ, ∏ i ∈ Finset.range n, if (i+3).Prime then 1 - 1 / ((i:ℝ)+2)^2 else (1:ℝ)) *
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let J := fun m : ℕ => if P m then (1 : ℝ) else 0
    let D := fun m : ℕ => if m.Prime then (1 : ℝ) else 0
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    ∀ [hN : NeZero N],
    let W := fun (J : ℕ → ℝ) (χ : DirichletCharacter ℂ N) =>
      ∑ m ∈ I N, (J m : ℂ) * star (χ m)
    (N.totient : ℝ)*(S N * (N : ℝ) / (74 * Real.log N ^ 2)) < (∑ χ : DirichletCharacter ℂ N, χ (-1)*W J χ*star (W D χ)).re) := by
  classical
  intro P I S J D
  obtain ⟨M, hM⟩ := SpectralChen.PaperCount.sharp_statement
  refine ⟨M, fun N hN he hNZ => ?_⟩
  intro W
  have h₁ := hM N hN he
  dsimp only [SpectralChen.PaperCount.paper, SpectralChen.PaperCount.outside] at h₁
  have h₂ := Conjectures.Goldbach.ZwsPartition N
  have h₃ := Conjectures.Goldbach.ZwsMatrix N
  let R := ((I N).filter (fun p => p.Prime ∧ P (N-p))).card
  have bound : S N * (N : ℝ) / (74 * Real.log N ^ 2) < (R : ℝ) := by
    rw [← Nat.cast_add, h₂, Nat.cast_add] at h₁
    exact lt_of_add_lt_add_left h₁
  exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left bound
    (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N) : (0 : ℝ) < N.totient)) h₃.symm
