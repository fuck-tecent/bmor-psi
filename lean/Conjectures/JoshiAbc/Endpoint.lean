import Mathlib
import Conjectures.JoshiAbc.HeightBridge
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul

private theorem joshiCoprime {a b : ℕ} (hab : Nat.Coprime a b) :
    ({a, b, a + b} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : a.Coprime (a + b) := Nat.coprime_self_add_right.mpr hab
  have hbc : b.Coprime (a + b) := by
    rw [add_comm, Nat.coprime_self_add_right]
    exact hab.symm
  intro i hi j hj hij
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    first | exact (hij rfl).elim | exact hab | exact hab.symm | exact hac |
      exact hac.symm | exact hbc | exact hbc.symm

private def JoshiB01 : Prop :=
  let radical := fun n : ℕ => n.primeFactors.prod id
  ∀ (ε : ℝ) (_ : 0 < ε), ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ) ^ (1 + ε)

private theorem joshiLogBound (hb01 : JoshiB01) (B : ℝ) (hB : 1 < B) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
      Real.log (↑(a + b) : ℝ) ≤ B * Real.log ↑((a * b * (a + b)).primeFactors.prod id) + C := by
  obtain ⟨K, hK⟩ := hb01 (B - 1) (sub_pos.mpr hB)
  refine ⟨Real.log K, ?_⟩
  intro a b ha hb hab
  have hp := joshiCoprime hab
  let R : ℝ := ↑((a * b * (a + b)).primeFactors.prod id)
  have hR : 0 < R := by
    apply Nat.cast_pos.mpr
    exact Finset.prod_pos fun p h => (Nat.prime_of_mem_primeFactors h).pos
  have hc := Nat.add_pos_left ha b
  have hc' : (0 : ℝ) < ↑(a + b) := Nat.cast_pos.mpr hc
  have hu : (↑(a + b) : ℝ) < K * R ^ (1 + (B - 1)) := hK a b (a + b) ha hb hc hp rfl
  rw [show 1 + (B - 1) = B by ring] at hu
  have hKR := hc'.trans hu
  have hpow := Real.rpow_pos_of_pos hR B
  have hk : 0 < K := pos_of_mul_pos_left hKR hpow.le
  have hl := Real.log_le_log hc' hu.le
  rw [Real.log_mul hk.ne' hpow.ne', Real.log_rpow hR, add_comm (Real.log K)] at hl
  exact hl

section

variable (hb01 : JoshiB01)
end

theorem Conjectures.JoshiAbc.Endpoint : (let rad := fun (n : ℕ) => n.primeFactors.prod id; let h := fun (a b : ℕ) => Real.log ((a:ℝ)+b); let r := fun (a b : ℕ) => Real.log (rad (a*b*(a+b))); ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b : ℕ, 0<a → 0<b → Nat.Coprime a b → h a b ≤ (1+ε)*r a b+C) := by
  intro rad h r ε hε
  obtain ⟨C, hc⟩ := joshiLogBound Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul (1 + ε) (by linarith)
  refine ⟨C, ?_⟩
  intro a b ha hb hp
  simpa only [h, r, rad, Nat.cast_add] using hc a b ha hb hp

