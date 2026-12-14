import Conjectures.Tfc.Tf022Part01.BoundaryRows
open TfcTf000 MeasureTheory SmallSetInteraction Filter
open scoped Topology
namespace CriticalScale
theorem radius_diverges_of_edge {N : ℕ} (hn : 1≤N) {α : ℝ} (ha : 0<α) (han : α<N)
    {ρ : ℕ → Profile N} (hi : ∀ j, Integrable (ρ j) (lebesgue N))
    (hb : ∀ j, ∀ᵐ y ∂lebesgue N, 0≤ρ j y ∧ ρ j y≤1)
    (hp : ∀ j, ∃ x, 1/2 ≤ densityPotential N α (ρ j) x)
    {R : ℕ → ℝ} (hs : ∀ j, ∀ᵐ y ∂lebesgue N, R j≤‖y‖ → ρ j y=0)
    {x : ℕ → Space N} (hx : ∀ j, ‖x j‖=R j)
    (hedge : Tendsto (fun j => densityPotential N α (ρ j) (x j)) atTop (𝓝 0)) :
    Tendsto R atTop atTop := by
  obtain ⟨c,hc,H⟩ := peak_mass_floor hn ha han
  apply tendsto_atTop.2
  intro A
  let K := max 1 A
  have hK : 0<K := zero_lt_one.trans_le (le_max_left _ _)
  let b := rieszConstant N α*(2*K)^(α-(N:ℝ))
  have hpos : 0<b := mul_pos (rieszConstant_pos ha han) (Real.rpow_pos_of_pos (mul_pos two_pos hK) _)
  filter_upwards [hedge.eventually_lt_const (mul_pos hpos hc)] with j hj
  by_contra! hsmall
  have hle : R j≤K := hsmall.le.trans (le_max_right _ _)
  have he := supported_row_lower hn ha han hK (hi j) (hb j)
    ((hs j).mono fun y hy hKy => hy (hle.trans hKy.le)) (x:=x j) ((hx j).le.trans hle)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left (H _ (hi j) (hb j) (hp j)) hpos.le).trans he)) hj
end CriticalScale
