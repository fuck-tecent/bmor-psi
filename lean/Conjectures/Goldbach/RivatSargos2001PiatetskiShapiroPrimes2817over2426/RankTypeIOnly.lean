import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankTypeIISaving

/-! Elimination of the Type II hypothesis at α=1−γ+η, with η chosen
strictly inside the complementary-product range. -/
namespace RivatSargos2001
open Finset
noncomputable section

theorem mangoldt_of_typeI_cells {γ η ρ σ A : ℝ} (hg : 6/7 < γ) (hg' : γ≤9/10)
    (hη : 0<η) (ha : 1-γ+η ≤ 1/6) (hmargin : 5*η < 2*(7*γ-6))
    (hρ : 0<ρ) (hσ : 0<σ) (hA : 0≤A) {N : ℕ}
    (hI : ∀ X ≥ N, ∀ r ∈ Ioc (X/2) X, ∀ j : ℕ, ((2^j:ℕ):ℝ) ≤ ((X:ℝ)+1)^(1-γ+ρ) →
      hbTypeICells γ (1-γ+η) X r (2^j) (A*((X:ℝ)+1)^(1-σ))) : mangoldtBlockCancellation γ := by
  let ε := min (η/400) (min γ (1/4))
  have hε : 0<ε := lt_min (by positivity) (lt_min (by linarith only [hg]) (by norm_num))
  have hε₁ : ε≤η/400 := min_le_left _ _
  have hε₂ : ε≤γ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₃ : ε≤1/4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C,hC,N₂,hII⟩ := hb_typeII_cells_saving (γ := γ) (α := 1-γ+η) (μ := η/2) (ε := ε)
    (by linarith) (by linarith) (by linarith) (by linarith) hε hε₂ (by linarith) (by linarith)
    (by linarith) (by linarith)
  let ρ' := min ρ (ε/2)
  let σ' := min σ ε
  let A' := max A C
  have hρ' : 0<ρ' := lt_min hρ (half_pos hε)
  have hσ' : 0<σ' := lt_min hσ hε
  have hA' : 0≤A' := hA.trans (le_max_left _ _)
  apply mangoldt_of_dyadic_cells (α := 1-γ+η) (N := max N N₂) (by linarith) ha hρ' hσ' hA'
  intro X hX r hr j hf
  let Z := (X:ℝ)+1
  have hZ : 1≤Z := by dsimp [Z]; linarith [Nat.cast_nonneg (α := ℝ) X]
  have hρ'₁ : ρ'≤ρ := min_le_left _ _
  have hρ'₂ : ρ'≤ε/2 := min_le_right _ _
  have hσ'₁ : σ'≤σ := min_le_left _ _
  have hσ'₂ : σ'≤ε := min_le_right _ _
  have hI' := hI X ((le_max_left _ _).trans hX) r hr j (hf.trans (Real.rpow_le_rpow_of_exponent_le hZ (by linarith)))
  have hII' := hII X ((le_max_right _ _).trans hX) r (mem_Ioc.mp hr).2 (2^j)
    (Nat.one_le_two_pow (n := j)) (hf.trans (Real.rpow_le_rpow_of_exponent_le hZ (by linarith)))
  have hB : A*Z^(1-σ) ≤ A'*Z^(1-σ') := mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hZ (by linarith)) (by positivity) hA'
  have hB' : C*Z^(1-ε) ≤ A'*Z^(1-σ') := mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hZ (by linarith)) (by positivity) hA'
  constructor
  · intro e he M hM h1 h2 a hau w; exact (hI' e he M hM h1 h2 a hau w).trans hB
  · intro D hD hlo hhi M hM h1 h2 a b hau hbu hs; exact (hII' D hD hlo hhi M hM h1 h2 a b hau hbu hs).trans hB'

end
end RivatSargos2001
