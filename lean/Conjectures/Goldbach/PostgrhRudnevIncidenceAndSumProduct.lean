import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.RudnevIncidence
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.SumProductFromRudnev
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordLowerFinal
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordUpperFinal
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FlatLevelLock

theorem Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct : (by
  classical
  exact (∃ C_R : ℝ, 0 < C_R ∧ ∀ (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (P : Finset (ZMod p × ZMod p × ZMod p)) (Planes : Finset (ZMod p × ZMod p × ZMod p × ZMod p)) (k : ℕ), 2 < p → P.card ≤ Planes.card → P.card ≤ p ^ 2 → (∀ π ∈ Planes, (π.1 ≠ 0 ∨ π.2.1 ≠ 0 ∨ π.2.2.1 ≠ 0)) → (∀ π₁ ∈ Planes, ∀ π₂ ∈ Planes, π₁ ≠ π₂ → ¬∃ t : ZMod p, t ≠ 0 ∧ π₁ = (t * π₂.1, t * π₂.2.1, t * π₂.2.2.1, t * π₂.2.2.2)) → (∀ x₀ v : ZMod p × ZMod p × ZMod p, (v.1 ≠ 0 ∨ v.2.1 ≠ 0 ∨ v.2.2 ≠ 0) → (P.filter (fun x => ∃ t : ZMod p, x = (x₀.1 + t * v.1, x₀.2.1 + t * v.2.1, x₀.2.2 + t * v.2.2))).card ≤ k) → ((((P ×ˢ Planes).filter (fun z => z.2.1 * z.1.1 + z.2.2.1 * z.1.2.1 + z.2.2.2.1 * z.1.2.2 = z.2.2.2.2)).card : ℝ) ≤ C_R * ((P.card : ℝ) * (Planes.card : ℝ) / (p : ℝ) + Real.sqrt (P.card : ℝ) * (Planes.card : ℝ) + (k : ℝ) * (Planes.card : ℝ)))) ∧ (∀ δ : ℝ, 0 < δ → δ < 1 → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (A : Finset (ZMod p)), 1 ≤ A.card → (A.card : ℝ) ≤ (p : ℝ) ^ (1 - δ) → C * (A.card : ℝ) ^ (1 + ε) ≤ max (((A ×ˢ A).image (fun z => z.1 + z.2)).card : ℝ) (((A ×ˢ A).image (fun z => z.1 * z.2)).card : ℝ)) ∧ (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ let γ : ℝ := 1 - (1 + Real.log (Real.log 2)) / Real.log 2; ∀ U : ℕ, 16 ≤ U → let M_U : ℝ := (((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).image (fun z => z.1 * z.2)).card : ℝ); let denom : ℝ := (Real.log (U : ℝ)) ^ γ * (Real.log (Real.log (U : ℝ))) ^ ((3 : ℝ) / 2); C₁ * (U : ℝ) ^ 2 / denom ≤ M_U ∧ M_U ≤ C₂ * (U : ℝ) ^ 2 / denom) ∧ (∀ (q : ℕ) [NeZero q] (h v : ZMod q → ℂ) (a : ZMod q) (M_h M_v lam : ℝ), 2 ≤ q → Nat.Coprime a.val q → 0 < M_h → 0 < M_v → 0 < lam → Finset.sum Finset.univ (fun r : ZMod q => ‖h r‖ ^ 2) ≤ M_h → (∀ n : ZMod q, ‖v n‖ ≤ M_v) → let h_hat : ZMod q → ℂ := fun n => Finset.sum Finset.univ (fun r : ZMod q => h r * Complex.exp ((((2 * Real.pi * (((n * r).val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)); let A_lam : Finset (ZMod q) := Finset.univ.filter (fun n : ZMod q => lam ≤ ‖h_hat (a * n)‖ ∧ ‖h_hat (a * n)‖ < 2 * lam); ‖Finset.sum A_lam (fun n => h_hat (a * n) * star (v n))‖ ≤ 2 * M_v * min ((q : ℝ) * M_h / lam) ((q : ℝ) * lam))) := by
  have hRud := Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.RudnevIncidence.rudnev_incidence
  have hBGK := Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.SumProductFromRudnev.bgk_from_rudnev hRud
  have hFordDiag : Conjectures.Goldbach.Ford.DivisorDiagonalEstimate := by
    obtain ⟨a, ha, A, hlo⟩ := Conjectures.Goldbach.Ford.divisorDiagonal_lower
    obtain ⟨b, hb, B, hup⟩ := Conjectures.Goldbach.Ford.divisorDiagonal_upper
    refine ⟨a, b, ha, hb, max A B, ?_⟩
    intro y hy
    exact ⟨hlo y ((le_max_left A B).trans hy), hup y ((le_max_right A B).trans hy)⟩
  have hFord := Conjectures.Goldbach.Ford.ford_multiplication_table_of_diagonal hFordDiag
  have hFlat := Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FlatLevelLock.flat_level_lock
  exact ⟨hRud, hBGK, hFord, hFlat⟩
