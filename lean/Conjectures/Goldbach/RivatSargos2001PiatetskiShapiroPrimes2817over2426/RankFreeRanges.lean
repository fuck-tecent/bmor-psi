import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankTypeIOnly

/-! Combination of the two free-variable ranges with independent positive
savings and frequency margins. -/
namespace RivatSargos2001
open Finset
noncomputable section

def hbRangeSaving (g α : ℝ) (large : Bool) : Prop :=
  ∃ ρ σ A : ℝ, 0<ρ ∧ 0<σ ∧ 0≤A ∧ ∃ N : ℕ, ∀ X ≥ N, ∀ r ∈ Ioc (X/2) X,
    ∀ H : ℕ, 1≤H → (H:ℝ)≤((X:ℝ)+1)^(1-g+ρ) → ∀ e : ℕ,
    (if large then (X:ℝ)^((1-α)/2) ≤ 65536*(2:ℝ)^e else
      (X:ℝ)^(2*α) ≤ 65536*(2:ℝ)^e ∧ (2:ℝ)^e ≤ 32*(X:ℝ)^(1/3:ℝ)) →
    ∀ M ∈ hbOuterLabels X, X < 8*(max 1 M)*2^e → max 1 M*2^e≤X →
    ∀ a : ℕ → ℂ, hbUnit X a → ∀ w : Bool,
      hbCellNorm g X r H M a (hbFreeWeight e w) ≤ A*((X:ℝ)+1)^(1-σ)

theorem mangoldt_of_free_ranges {g η : ℝ} (hg : 6/7<g) (hg' : g≤9/10)
    (hη : 0<η) (ha : 1-g+η≤1/6) (hmargin : 5*η<2*(7*g-6))
    (hshort : hbRangeSaving g (1-g+η) false) (hlong : hbRangeSaving g (1-g+η) true) :
    mangoldtBlockCancellation g := by
  obtain ⟨ρ,σ,A,hρ,hσ,hA,N,hs⟩ := hshort
  obtain ⟨ρ',σ',A',hρ',hσ',hA',N',hl⟩ := hlong
  apply mangoldt_of_typeI_cells hg hg' hη ha hmargin (lt_min hρ hρ') (lt_min hσ hσ')
    (hA.trans (le_max_left A A')) (N := max N N')
  intro X hX r hr j hf e he M hM h1 h2 a hau w
  let Z := (X:ℝ)+1
  have hZ : 1≤Z := by dsimp [Z]; linarith [Nat.cast_nonneg (α := ℝ) X]
  have hmax : 0 ≤ max A A' := hA.trans (le_max_left _ _)
  cases he with
  | inl h =>
    have hfreq := hf.trans (Real.rpow_le_rpow_of_exponent_le hZ (add_le_add le_rfl (min_le_left ρ ρ')))
    have hh := hs X ((le_max_left _ _).trans hX) r hr (2^j) (Nat.one_le_two_pow (n := j)) hfreq e h M hM h1 h2 a hau w
    exact hh.trans (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hZ (sub_le_sub_left (min_le_left σ σ') _)) (by positivity) hmax)
  | inr h =>
    have hfreq := hf.trans (Real.rpow_le_rpow_of_exponent_le hZ (add_le_add le_rfl (min_le_right ρ ρ')))
    have hh := hl X ((le_max_right _ _).trans hX) r hr (2^j) (Nat.one_le_two_pow (n := j)) hfreq e h M hM h1 h2 a hau w
    exact hh.trans (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hZ (sub_le_sub_left (min_le_right σ σ') _)) (by positivity) hmax)

theorem hb_choose_free_margin {g : ℝ} (hg : 2426/2817 < g) :
    ∃ η : ℝ, 0<η ∧ 1-g+η≤1/6 ∧ 5*η<2*(7*g-6) := by
  let η := min ((g-5/6)/2) ((7*g-6)/5)
  have h1 : η ≤ (g-5/6)/2 := min_le_left _ _
  have h2 : η ≤ (7*g-6)/5 := min_le_right _ _
  exact ⟨η,lt_min (by linarith) (by linarith),by linarith,by linarith⟩

end
end RivatSargos2001
