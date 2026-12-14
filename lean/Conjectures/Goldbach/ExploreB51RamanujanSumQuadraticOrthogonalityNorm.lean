import Mathlib

namespace Conjectures.Goldbach.ExploreB51RamanujanSumQuadraticOrthogonalityNormAux

theorem var (q : ℕ) (hq : 0 < q) (c : Fin q → ℝ) (M1 M2 t : ℝ)
    (hc : ∀ r : Fin q, M1 ≤ c r ∧ c r ≤ M2) :
    Finset.univ.sum (fun r : Fin q => (c r - Finset.univ.sum c / (q : ℝ)) ^ (2 : ℕ)) =
        Finset.univ.sum (fun r : Fin q => (c r) ^ (2 : ℕ)) - (Finset.univ.sum c) ^ (2 : ℕ) / (q : ℝ) ∧
      Finset.univ.sum (fun r : Fin q => ((c r + t) - (Finset.univ.sum c / (q : ℝ) + t)) ^ (2 : ℕ)) =
        Finset.univ.sum (fun r : Fin q => (c r - Finset.univ.sum c / (q : ℝ)) ^ (2 : ℕ)) ∧
      Finset.univ.sum (fun r : Fin q => (c r - Finset.univ.sum c / (q : ℝ)) ^ (2 : ℕ)) ≤
        (q : ℝ) * (M2 - M1) ^ (2 : ℕ) / 4 := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq' := hq0.ne'
  have key : ∀ a : ℝ, Finset.univ.sum (fun r : Fin q => (c r - a) ^ (2 : ℕ)) =
      Finset.univ.sum (fun r : Fin q => (c r) ^ (2 : ℕ)) - 2 * a * Finset.univ.sum c + (q : ℝ) * a ^ 2 := by
    intro a
    have h1 : ∀ r : Fin q, (c r - a) ^ (2 : ℕ) = (c r) ^ (2 : ℕ) - 2 * a * c r + a ^ 2 := fun r => by ring
    simp only [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb : ∀ r : Fin q, (c r - (M1 + M2) / 2) ^ (2 : ℕ) ≤ (M2 - M1) ^ (2 : ℕ) / 4 := by
    intro r
    obtain ⟨h1, h2⟩ := hc r
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have hsum : Finset.univ.sum (fun r : Fin q => (c r - (M1 + M2) / 2) ^ (2 : ℕ)) ≤
      (q : ℝ) * (M2 - M1) ^ (2 : ℕ) / 4 := by
    calc Finset.univ.sum (fun r : Fin q => (c r - (M1 + M2) / 2) ^ (2 : ℕ))
        ≤ Finset.univ.sum (fun _r : Fin q => (M2 - M1) ^ (2 : ℕ) / 4) :=
          Finset.sum_le_sum (fun r _ => hb r)
      _ = (q : ℝ) * (M2 - M1) ^ (2 : ℕ) / 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have k1 := key (Finset.univ.sum c / (q : ℝ))
  have k2 := key ((M1 + M2) / 2)
  generalize Finset.univ.sum c = S at k1 k2 ⊢
  generalize Finset.univ.sum (fun r : Fin q => (c r) ^ (2 : ℕ)) = T at k1 k2 ⊢
  have e1 : T - 2 * (S / (q : ℝ)) * S + (q : ℝ) * (S / (q : ℝ)) ^ 2 = T - S ^ (2 : ℕ) / (q : ℝ) := by
    field_simp
    ring
  refine ⟨by rw [k1, e1], ?_, ?_⟩
  · apply Finset.sum_congr rfl
    intro r _
    ring
  · rw [k1, e1]
    rw [k2] at hsum
    have e2 : (q : ℝ) * ((M1 + M2) / 2 - S / (q : ℝ)) ^ 2 =
        (q : ℝ) * ((M1 + M2) / 2) ^ 2 - 2 * ((M1 + M2) / 2) * S + S ^ (2 : ℕ) / (q : ℝ) := by
      field_simp
      ring
    have h3 : 0 ≤ (q : ℝ) * ((M1 + M2) / 2 - S / (q : ℝ)) ^ 2 := by positivity
    linarith

end Conjectures.Goldbach.ExploreB51RamanujanSumQuadraticOrthogonalityNormAux

theorem Conjectures.Goldbach.ExploreB51RamanujanSumQuadraticOrthogonalityNorm : (letI := Classical.propDecidable;
∀ (q : ℕ), 0 < q → ∀ (c : Fin q → ℝ) (M1 M2 t : ℝ),
  (∀ r : Fin q, M1 ≤ c r ∧ c r ≤ M2) →
  let S : ℝ := Finset.univ.sum c
  let μ : ℝ := S / (q : ℝ)
  let V : ℝ := Finset.univ.sum (fun r : Fin q => (c r - μ) ^ (2 : ℕ))
  V = Finset.univ.sum (fun r : Fin q => (c r) ^ (2 : ℕ)) - S ^ (2 : ℕ) / (q : ℝ) ∧
  Finset.univ.sum (fun r : Fin q => ((c r + t) - (μ + t)) ^ (2 : ℕ)) = V ∧
  V ≤ (q : ℝ) * (M2 - M1) ^ (2 : ℕ) / 4) := by
  intro q hq c M1 M2 t hc S μ V
  exact Conjectures.Goldbach.ExploreB51RamanujanSumQuadraticOrthogonalityNormAux.var q hq c M1 M2 t hc
