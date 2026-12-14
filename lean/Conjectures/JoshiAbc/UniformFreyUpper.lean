import Mathlib
import Conjectures.JoshiAbc.FreyHullTransfer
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

theorem Conjectures.JoshiAbc.UniformFreyUpper : (let rad := fun (n : ℕ) => n.primeFactors.prod id; let r := fun (a b : ℕ) => Real.log (rad (a*b*(a+b))); ∀ l : ℕ, l.Prime → 7 ≤ l → ∃ K : ℝ, ∀ a b : ℕ, 0<a → 0<b → Nat.Coprime a b → Real.log (16*((a:ℝ)^2+a*b+(b:ℝ)^2))/2 ≤ (1+4*(l:ℝ)/(((l:ℝ)-3)*(l+1)))*r a b+K) := by
  intro rad r l _ hl
  let B := 1+4*(l:ℝ)/(((l:ℝ)-3)*(l+1))
  have hB : 1 < B := by
    have hl' : 3 < (l:ℝ) := by exact_mod_cast (show 3 < l by omega)
    unfold B
    exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨C, hc⟩ := joshiLogBound Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul B hB
  refine ⟨Real.log 16 / 2 + C, ?_⟩
  intro a b ha hb hp
  have hh := hc a b ha hb hp
  rw [Nat.cast_add] at hh
  have hpos : (0 : ℝ) < (a : ℝ) + b := by positivity
  have hl := Real.log_le_log (show (0 : ℝ) < 16 * ((a : ℝ)^2 + a*b + (b : ℝ)^2) by positivity)
    (show 16 * ((a : ℝ)^2 + a*b + (b : ℝ)^2) ≤ 16 * ((a : ℝ) + b)^2 by nlinarith [show 0 ≤ (a : ℝ) * b by positivity])
  rw [Real.log_mul (by norm_num : (16:ℝ) ≠ 0) (pow_ne_zero 2 hpos.ne'), Real.log_pow] at hl
  change _ ≤ B * Real.log ↑((a * b * (a + b)).primeFactors.prod id) + _
  push_cast at hl
  linarith only [hl, hh]

