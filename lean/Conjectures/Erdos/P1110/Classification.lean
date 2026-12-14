import Conjectures.Erdos.P1110.Alphabets
import Conjectures.Erdos.P1110.Centres

-- Adapted for the Goldbach research desk from Erdos 1110 by Ben Cresswell, copyright 2026.
-- Licensed under the Apache License, Version 2.0. Upstream revision 4c889214cbaad7d085bdf2564ce9f07e040a1dc6.
-- The generating set and representability predicate are adapted from Formal Conjectures.
-- Copyright 2026 The Formal Conjectures Authors, also under the Apache License, Version 2.0.
-- The adaptation reorganizes source modules, omits optional material and uses the desk's module naming.

namespace Erdos1110

open Filter Topology Finset
open scoped Classical

theorem unitFull_of_supplies {p q : ℕ}
    (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (loc : Localisation p q) (left : PivotSupply p q) (right : PivotSupply q p) :
    UnitFull p q :=
  unitFull_of_localisation loc (unitEnvelope_of_search hp hq hc
    (left.hasSearch hp hq hc) (right.hasSearch hq hp hc.symm))

section Criteria

variable {p q r s : ℕ} [NeZero p] [NeZero q]

noncomputable def centred (G : GridAlphabet p q) : G.Settings where
  α := 1/2
  τ := 1 / ((((p ^ (G.h + G.step) : ℕ) : ℝ) + ((q ^ G.w : ℕ) : ℝ)) + 1)
  α_pos := by norm_num
  α_lt := by norm_num
  τ_pos := by positivity
  threshold := by
    rw [mul_one_div]
    exact (div_lt_one (by positivity)).mpr (lt_add_one _)
  small := by
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (by positivity)

theorem PricedAlphabets.matched (h : PricedAlphabets p q r s) (hc : Nat.Coprime p q) :
    MatchedEstimates p q r s := by
  obtain ⟨G, H, K, L, d, e, hG, hH, slack⟩ := h
  obtain ⟨F⟩ := hG.flip
  obtain ⟨E⟩ := hH.flip
  let μ := centred G
  let ν := centred H
  exact μ.matched_of_pressure ν hc hG.dvd hH.dvd hG.fast hH.fast rfl rfl
    (μ.fibreBound_of_coprime hc) (ν.fibreBound_of_coprime hc.symm)
    (μ.pressureBound_of_price ν F E hc rfl rfl hG hH slack)

end Criteria

theorem PricedAlphabets.unitFull {p q r s : ℕ} [NeZero p] [NeZero q]
    (h : PricedAlphabets p q r s)
    (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (f : FrontBasis p q r) (g : FrontBasis q p s) :
    UnitFull p q := by
  have law := (h.matched hc).localise hp hq hc
  exact unitFull_of_supplies hp hq hc law.localisation
    (law.pivotSupplyLeft hp hq hc hr f) (law.pivotSupplyRight hp hq hc hs g)

theorem PricedAlphabets.density {p q r s : ℕ} [NeZero p] [NeZero q]
    (h : PricedAlphabets p q r s)
    (hp : 2 ≤ p) (hq : 3 ≤ q) (hc : p.Coprime q)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (f : FrontBasis p q r) (g : FrontBasis q p s) :
    HasRepresentedDensity p q
      ((UniformLift.unitCount p q : ℝ) / (((p-1)*(q-1) : ℕ) : ℝ)) :=
  (h.unitFull hp (by omega) hc hr hs f g).density hp hq hc

theorem density_25 : HasRepresentedDensity 2 5 1 := by
  have h := priced_alphabets_25.density (by decide) (by decide) (by decide)
    (by decide) (by decide) frontBasis25 frontBasis52
  rw [show UniformLift.unitCount 2 5 = 4 by decide +kernel] at h
  convert h using 1
  norm_num

theorem density_27 : HasRepresentedDensity 2 7 (1 / 2) := by
  have h := priced_alphabets_27.density (by decide) (by decide) (by decide)
    (by decide) (by decide) frontBasis27 frontBasis72
  rw [show UniformLift.unitCount 2 7 = 3 by decide +kernel] at h
  convert h using 1
  norm_num

theorem density_29 : HasRepresentedDensity 2 9 (3 / 4) := by
  have h := priced_alphabets_29.density (by decide) (by decide) (by decide)
    (by decide) (by decide) frontBasis29 frontBasis92
  rw [show UniformLift.unitCount 2 9 = 6 by decide +kernel] at h
  convert h using 1
  norm_num

theorem density_34 : HasRepresentedDensity 3 4 (1 / 3) := by
  have h := priced_alphabets_34.density (by decide) (by decide) (by decide)
    (by decide) (by decide) frontBasis34 frontBasis43
  rw [show UniformLift.unitCount 3 4 = 2 by decide +kernel] at h
  convert h using 1
  norm_num

theorem density_35 : HasRepresentedDensity 3 5 1 := by
  have h := priced_alphabets_35.density (by decide) (by decide) (by decide)
    (by decide) (by decide) frontBasis35 frontBasis53
  rw [show UniformLift.unitCount 3 5 = 8 by decide +kernel] at h
  convert h using 1
  norm_num

end Erdos1110
