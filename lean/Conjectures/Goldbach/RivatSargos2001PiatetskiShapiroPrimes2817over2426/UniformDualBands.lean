import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.DualBandSaving
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.ShortTypeIParameters

namespace RivatSargos2001
open Filter Finset
open scoped Classical
noncomputable section

/-- All occupied large positive bands of every short free dyadic cell have
    the same power saving. The tent is narrow enough and the rational grid
    is fine enough uniformly in H, N and the summation endpoints. -/
theorem rs_uniform_dual_bands {γ κ η : ℝ} (hg : 2426/2817 < γ) (hg1 : γ ≤ 9/10)
    (hκ : 0 < κ) (hk : κ ≤ (γ-2426/2817)/10000) (hη : 3*κ < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ X : ℝ in atTop, ∀ {M N H lo hi : ℕ},
    0 < M → 0 < N → 0 < H → X=(M:ℝ)*N →
    X^(2*(1-γ+η)) ≤ (N:ℝ) → (N:ℝ) ≤ X^(1/3+κ) → (H:ℝ) ≤ X^(1-γ+κ) →
    M ≤ lo → hi ≤ 2*M → lo ≤ hi →
    let δ := rsTentWidth X κ H N
    let W := δ*((H:ℝ)*(N:ℝ)^γ)
    δ ≤ 1/8 ∧ ∀ D U ξ : ℝ, U < W → (H:ℝ)*(N:ℝ)^γ < U*(H:ℝ)^2 →
      (M:ℝ)/δ*rsDualBandSum γ ξ D W U lo hi H N ≤ C₀*X^(2-19*κ) := by
  obtain ⟨ε,C₀,hε,hC₀,hcost⟩ := rs_dual_band_saving hg (by linarith) hκ hk
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),rs_short_parameter_choice hg hg1 hκ hη hk hε]
    with X hx hgeo
  intro M N H lo hi hM hN hH hX hnlo hnhi hh hlo hhi hlh δ W
  have hx1 : 1 < X := by linarith
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have hL' := rs_logWidth_one hH hN
  have hδ : 0 < δ := by dsimp only [δ,rsTentWidth]; positivity
  obtain ⟨hδ8,hs,hδ',hwide,_⟩ := hgeo hM hN hH hX hnlo hh
  refine ⟨hδ8,?_⟩
  intro D U ξ hUW hlarge
  let L := (H:ℝ)*(N:ℝ)^γ
  have hLg : 0 < L := mul_pos hH' (Real.rpow_pos_of_pos hN' _)
  let Δ := U/L
  have hU : 0 < U := pos_of_mul_pos_left (hLg.trans hlarge) (sq_nonneg _)
  have hΔ : 0 < Δ := div_pos hU hLg
  have hΔδ : Δ ≤ δ := (div_le_iff₀ hLg).mpr hUW.le
  have hΔH : 1 ≤ Δ*(H:ℝ)^2 := by
    change 1 ≤ U/L*(H:ℝ)^2
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hLg).mpr (by simpa only [one_mul] using hlarge.le)
  have hw := rs_large_band_denominators hx1.le hH' hΔ hΔH hnlo hh
  have hwidth := (div_le_iff₀ hε).mp (hwide.trans hw)
  have hEq : U=Δ*H*(N:ℝ)^γ := by change U=U/L*(H:ℝ)*(N:ℝ)^γ; rw [mul_assoc,← show L=(H:ℝ)*(N:ℝ)^γ from rfl,div_mul_cancel₀ _ hLg.ne']
  exact hcost hN hH hM1 hx1 hX (by exact_mod_cast hlo) (by exact_mod_cast hhi) hlh
    (mul_pos hδ hLg) hδ hΔ hΔδ (lt_of_le_of_lt (by gcongr : 264*Δ ≤ 264*δ) hs)
    (by linarith only [hwidth]) hEq hnhi hh hδ'

end
end RivatSargos2001

