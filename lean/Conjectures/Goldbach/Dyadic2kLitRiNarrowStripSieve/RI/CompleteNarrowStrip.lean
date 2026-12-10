import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.DesignedReady
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.LowerRosserMass
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.UpperRosserMass
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RichertAssembly

/-! Combine the constructed weights with the three main-term estimates. -/

open Filter

namespace Dyadic2k.RI
noncomputable section

open Dyadic2k.P3star (twinConstant)

theorem narrowStripFrozen : NarrowStripFrozen := by
  let μ := 2 * twinConstant * normalizedRichertProfile
  let ε := (μ - 198 / 100) / 4
  have hμ : (198 / 100 : ℝ) < μ := actual_profile_margin
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hmargin : (198 / 100 : ℝ) < μ - 2 * ε := by dsimp [ε]; linarith
  let σ : ℝ := 1 / 20000
  have hσ : 0 < σ := by norm_num [σ]
  have hσa : σ < a := by norm_num [σ, a]
  have hlevel : σ + design ≤ 14 / 25 := by norm_num [σ, design]
  obtain ⟨eL, heL, hL⟩ := lowerRosser_normalized_eventually_ge hε hlevel
  obtain ⟨eU, heU, hU⟩ := upperRosser_normalized_eventually_le hε hlevel
  let e := min eL eU / 2
  have he : 0 < e := div_pos (lt_min heL heU) (by norm_num)
  have heL' : e < eL := (half_lt_self (lt_min heL heU)).trans_le (min_le_left _ _)
  have heU' : e < eU := (half_lt_self (lt_min heL heU)).trans_le (min_le_right _ _)
  obtain ⟨η, hη, _, sL, sU, haux⟩ := exists_dyadic_auxiliary_weights hσ hσa he
  have hcut := haux.mono fun _ hk => hk.2
  have hLo := hL e he heL' (dyadicFloorPower η) sL sU hcut
  have hUp := hU e he heU' (dyadicFloorPower η) sL sU hcut
  have hlevel' : σ + design < 14 / 25 := by norm_num [σ, design]
  have hmiddle : σ + middle < 332 / 1000 := by norm_num [σ, middle, b]
  obtain ⟨J, hready⟩ := designedWeights_eventuallyReady hη hlevel' hmiddle sL sU haux
  exact frozen_of_richert_mass_bounds (designedLower η sL sU) (designedFirstUpper η sU)
    J hε hmargin hready hLo hUp

end
end Dyadic2k.RI
