import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev046

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.Nodes -/
section
open Real Finset

namespace Matveev

namespace MData

variable {P : MData}

noncomputable def nodeδ (s ν : ℕ) : ℝ := if ν = 0 ∧ s ≠ 0 then 2 else 1

lemma one_le_nodeδ (s ν : ℕ) : 1 ≤ nodeδ s ν := by unfold nodeδ; split_ifs <;> norm_num

lemma nodeδ_le_two (s ν : ℕ) : nodeδ s ν ≤ 2 := by unfold nodeδ; split_ifs <;> norm_num

lemma card_Xset_nat (s ν : ℕ) :
    (P.Xset s ν).card =
      if ν = 0 then (if s = 0 then 2 * P.X 0 + 1 else 2 * P.X s) else 2 ^ (ν + 1) * P.X s + 1 := by
  have h := card_Xset (P := P) s ν
  split_ifs at h ⊢ <;> exact_mod_cast h

theorem nodes_mem (s ν : ℕ) {k : ℕ} (hk : k < (P.Xset s ν).card) :
    ∃ x : ℤ, (x : ℝ) = apPt (P.Xset s ν).card (nodeδ s ν) k ∧ x ∈ P.Xset s ν := by
  have hc := card_Xset_nat (P := P) s ν
  unfold apPt nodeδ
  by_cases hν : ν = 0
  · subst hν
    by_cases hs : s = 0
    · subst hs
      simp only [↓reduceIte] at hc
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, mul_one]
      refine ⟨(k : ℤ) - P.X 0, ?_, ?_⟩
      · rw [hc]; push_cast; ring
      · simp only [Xset, ↓reduceIte, mem_Icc]
        rw [hc] at hk
        omega
    · simp only [hs, ↓reduceIte] at hc
      simp only [ne_eq, hs, not_false_eq_true, and_self, ↓reduceIte]
      refine ⟨2 * ((k : ℤ) - P.X s) + 1, ?_, ?_⟩
      · rw [hc]; push_cast; ring
      · simp only [Xset, hs, ↓reduceIte, mem_image, mem_Icc]
        rw [hc] at hk
        exact ⟨(k : ℤ) - P.X s, by omega, rfl⟩
  · simp only [hν, ↓reduceIte] at hc
    simp only [hν, false_and, ↓reduceIte, mul_one]
    set t := 2 ^ ν * P.X s with ht
    have h2 : 2 ^ (ν + 1) * P.X s = 2 * t := by rw [ht, pow_succ]; ring
    rw [h2] at hc
    refine ⟨(k : ℤ) - t, ?_, ?_⟩
    · rw [hc]; push_cast; ring
    · simp only [Xset, hν, ↓reduceIte, mem_Icc]
      rw [hc] at hk
      have : ((2 : ℤ) ^ ν * (P.X s : ℤ)) = (t : ℤ) := by rw [ht]; push_cast; ring
      rw [this]
      omega

theorem abs_le_card (s ν : ℕ) {z : ℤ} (hz : z ∈ P.Xset s (ν + 1)) :
    |(z : ℝ)| ≤ (P.Xset s ν).card := by
  have hc := card_Xset_nat (P := P) s ν
  simp only [Xset, Nat.add_one_ne_zero, ↓reduceIte, mem_Icc] at hz
  have hz' : |z| ≤ 2 ^ (ν + 1) * (P.X s : ℤ) := abs_le.mpr ⟨by linarith, hz.2⟩
  have hzr : |(z : ℝ)| ≤ 2 ^ (ν + 1) * (P.X s : ℝ) := by exact_mod_cast hz'
  refine hzr.trans ?_
  by_cases hν : ν = 0
  · subst hν
    by_cases hs : s = 0
    · subst hs
      simp only [↓reduceIte] at hc
      rw [hc]; push_cast; linarith
    · simp only [hs, ↓reduceIte] at hc
      rw [hc]; push_cast; linarith
  · simp only [hν, ↓reduceIte] at hc
    rw [hc]; push_cast; linarith

lemma X_pos (hP : P.Valid) (s : ℕ) : 0 < P.X s := by
  have h := X_mul_ge (P := P) s
  have hG := hP.G_pos
  have hD : (0 : ℝ) < P.D := by linarith [hP.hD]
  by_contra h0
  push Not at h0
  have : P.X s = 0 := by omega
  rw [this] at h
  simp at h
  nlinarith

lemma one_le_card_Xset (hP : P.Valid) (s ν : ℕ) : 1 ≤ (P.Xset s ν).card := by
  have hc := card_Xset_nat (P := P) s ν
  have hX := X_pos hP s
  have hX0 := X_pos hP 0
  split_ifs at hc <;> rw [hc] <;> omega

end MData

end Matveev
end
