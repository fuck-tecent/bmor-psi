import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionDoubleLogUpper.ResidueLevels

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI
noncomputable section
open Filter

namespace Problem337.GeometricRandomRanges

 
def cutoff (D S : ℝ) (j : ℕ) : ℝ :=
  ResidueLevels.level (D * S) (ResidueLevels.scale S) (1 / 10000) j

 
def middleTests (D S : ℝ) : Finset ℕ :=
  (Finset.range (ResidueLevels.depth (D * S) (ResidueLevels.scale S) (1 / 10000))).filter
    (fun j => cutoff D S j ≤ Real.exp S)

 
def middleLevel (D S : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊cutoff D S j⌋₊).filter
    (fun u => cutoff D S (j + 1) < (u : ℝ))

 
private noncomputable def powerRange (S k : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊Real.exp (ResidueLevels.scale S)⌋₊).filter
    (fun u => S ^ k < (u : ℝ))

private def terminalExponent : ℝ := 100000

theorem terminalExponent_eq : terminalExponent = 100000 := rfl

def terminalRange (S : ℝ) : Finset ℕ := powerRange S terminalExponent

private theorem terminalRange_eq (S : ℝ) :
    terminalRange S = powerRange S terminalExponent := rfl

private theorem mem_powerRange_iff (S k : ℝ) (u : ℕ) :
    u ∈ powerRange S k ↔ 0 < u ∧ S ^ k < (u : ℝ) ∧
      (u : ℝ) ≤ Real.exp (ResidueLevels.scale S) := by
  constructor
  · intro hu
    obtain ⟨huI, hlo⟩ := Finset.mem_filter.mp hu
    obtain ⟨hupos, huhi⟩ := Finset.mem_Icc.mp huI
    have hcast : (u : ℝ) ≤ (⌊Real.exp (ResidueLevels.scale S)⌋₊ : ℝ) := Nat.cast_le.mpr huhi
    exact ⟨hupos, hlo, hcast.trans (Nat.floor_le (Real.exp_pos _).le)⟩
  · rintro ⟨hu, hlo, hhi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu, Nat.le_floor hhi⟩, hlo⟩

private theorem terminal_log_lower {S x : ℝ} (hS : 0 < S)
    (h : S ^ terminalExponent < x) :
    terminalExponent * Real.log S < Real.log x := by
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hS terminalExponent) h
  rw [Real.log_rpow hS] at hlog
  exact hlog

private theorem self_le_terminal_pow {S : ℝ} (hS : 1 ≤ S) :
    S ≤ S ^ terminalExponent := by
  calc
    S = S ^ (1 : ℝ) := (Real.rpow_one S).symm
    _ ≤ S ^ terminalExponent :=
      Real.rpow_le_rpow_of_exponent_le hS (by norm_num [terminalExponent])

theorem eventually_log_mul_le_scale (K : ℝ) :
    ∀ᶠ S : ℝ in atTop, K * Real.log S ≤ (ResidueLevels.scale S : ℝ) := by
  let C : ℝ := max K 1
  have hC : 0 < C := by dsimp [C]; positivity
  have ht : Tendsto (fun S : ℝ => Real.log S ^ 2 / S) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have heps : 0 < 1 / (2 * C) := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds heps),
    ResidueLevels.eventually_scale_bounds, eventually_gt_atTop (1 : ℝ)] with S hsmall hm hS
  have hSpos : 0 < S := by linarith
  have hlog : 0 < Real.log S := Real.log_pos hS
  have hcross : 2 * C * Real.log S ^ 2 < S := by
    have h := (div_lt_div_iff₀ hSpos (by positivity : 0 < 2 * C)).mp hsmall
    nlinarith
  have hfloor := (div_le_iff₀ (by positivity : 0 < 2 * Real.log S)).mp hm.2.2.1
  have hCle : C * Real.log S ≤ (ResidueLevels.scale S : ℝ) := by
    nlinarith
  exact (mul_le_mul_of_nonneg_right (le_max_left K 1) hlog.le).trans hCle

theorem mem_middleTests {D S : ℝ} {j : ℕ} (hj : j ∈ middleTests D S) :
    j < ResidueLevels.depth (D * S) (ResidueLevels.scale S) (1 / 10000) ∧
      cutoff D S j ≤ Real.exp S := by
  simpa only [middleTests, Finset.mem_filter, Finset.mem_range] using hj

theorem mem_middleLevel {D S : ℝ} {j u : ℕ} (hu : u ∈ middleLevel D S j) :
    0 < u ∧ cutoff D S (j + 1) < (u : ℝ) ∧ (u : ℝ) ≤ cutoff D S j := by
  obtain ⟨huI, hlo⟩ := Finset.mem_filter.mp hu
  obtain ⟨hupos, huhi⟩ := Finset.mem_Icc.mp huI
  refine ⟨hupos, hlo, ?_⟩
  exact (Nat.cast_le.mpr huhi).trans
    (Nat.floor_le (ResidueLevels.level_pos _ _ _ _).le)

theorem middleLevel_card_le (D S : ℝ) (j : ℕ) :
    ((middleLevel D S j).card : ℝ) ≤ cutoff D S j := by
  have hcard : (middleLevel D S j).card ≤ ⌊cutoff D S j⌋₊ := by
    apply le_trans (Finset.card_filter_le _ _)
    simp
  exact (Nat.cast_le.mpr hcard).trans
    (Nat.floor_le (ResidueLevels.level_pos _ _ _ _).le)

 

theorem middle_log_bounds {D S : ℝ}
    (hm : 0 < (ResidueLevels.scale S : ℝ)) {j u : ℕ}
    (hj : j ∈ middleTests D S) (hu : u ∈ middleLevel D S j) :
    (9999 / 10000 : ℝ) * (ResidueLevels.scale S : ℝ) < Real.log (u : ℝ) ∧
      Real.log (u : ℝ) ≤ S := by
  obtain ⟨hjdepth, hjtop⟩ := mem_middleTests hj
  obtain ⟨hupos, hulow, huhi⟩ := mem_middleLevel hu
  have hur : (0 : ℝ) < u := by exact_mod_cast hupos
  have hbefore := (ResidueLevels.before_depth_iff hm
    (by norm_num : (0 : ℝ) < 1 / 10000) j).mp hjdepth
  have hloglower : D * S - (1 / 10000 : ℝ) * ResidueLevels.scale S * (j + 1 : ℕ) <
      Real.log (u : ℝ) := by
    exact (Real.lt_log_iff_exp_lt hur).mpr hulow
  have hnext : (9999 / 10000 : ℝ) * (ResidueLevels.scale S : ℝ) <
      D * S - (1 / 10000 : ℝ) * ResidueLevels.scale S * (j + 1 : ℕ) := by
    push_cast
    nlinarith
  refine ⟨hnext.trans hloglower, ?_⟩
  exact (Real.log_le_iff_le_exp hur).mpr (huhi.trans hjtop)

theorem mem_terminalRange {S : ℝ} {u : ℕ} (hu : u ∈ terminalRange S) :
    0 < u ∧ S ^ terminalExponent < (u : ℝ) ∧
      (u : ℝ) ≤ Real.exp (ResidueLevels.scale S) := by
  rw [terminalRange_eq] at hu
  exact (mem_powerRange_iff S terminalExponent u).mp hu


theorem terminal_log_bounds {S : ℝ} (hS : 0 < S) {u : ℕ}
    (hu : u ∈ terminalRange S) :
    terminalExponent * Real.log S < Real.log (u : ℝ) ∧
      Real.log (u : ℝ) ≤ (ResidueLevels.scale S : ℝ) := by
  obtain ⟨hupos, hlo, hhi⟩ := mem_terminalRange hu
  have hur : (0 : ℝ) < u := by exact_mod_cast hupos
  constructor
  · exact @terminal_log_lower S (u : ℝ) hS hlo
  · exact (Real.log_le_iff_le_exp hur).mpr hhi

 


structure SelectionRanges (D S : ℝ) (N : ℕ) : Prop where
  parameter_large : 8 ≤ S
  scale_large : 500000 ≤ (ResidueLevels.scale S : ℝ)
  tests_card : ((middleTests D S).card : ℝ) ≤ (ResidueLevels.scale S : ℝ)
  cutoff_positive : ∀ j ∈ middleTests D S, 0 < cutoff D S j
  level_card : ∀ j ∈ middleTests D S, ((middleLevel D S j).card : ℝ) ≤ cutoff D S j
  middle_window : ∀ j ∈ middleTests D S, ∀ u ∈ middleLevel D S j,
    terminalExponent * Real.log S ≤ Real.log (u : ℝ) ∧ Real.log (u : ℝ) ≤ S ∧
      (9999 / 10000 : ℝ) * (ResidueLevels.scale S : ℝ) ≤ Real.log (u : ℝ)
  terminal_threshold : ∀ u ∈ terminalRange S, N ≤ u
  terminal_window : ∀ u ∈ terminalRange S,
    terminalExponent * Real.log S ≤ Real.log (u : ℝ) ∧
      Real.log (u : ℝ) ≤ (ResidueLevels.scale S : ℝ)

 


theorem eventually_selectionRanges (D : ℝ) (hD : 1 ≤ D) (N : ℕ) :
    ∀ᶠ S : ℝ in atTop, SelectionRanges D S N := by
  filter_upwards [ResidueLevels.eventually_scale_bounds,
    ResidueLevels.eventually_depth_log_bound hD (by norm_num : (0 : ℝ) < 1 / 10000)
      (by norm_num : (1 / 10000 : ℝ) ≤ 1),
    eventually_log_mul_le_scale (3 * D / (1 / 10000)),
    eventually_log_mul_le_scale 200000,
    ResidueLevels.tendsto_scale.eventually (eventually_ge_atTop (500000 : ℝ)),
    eventually_ge_atTop (8 : ℝ), eventually_ge_atTop (N : ℝ)]
    with S hscale hdepth hcount hlogscale hlarge hS8 hN
  have hS : 1 < S := by linarith
  have hm : 0 < (ResidueLevels.scale S : ℝ) := by linarith
  have hlog : 0 ≤ Real.log S := (Real.log_pos hS).le
  refine ⟨hS8, hlarge, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcard : (middleTests D S).card ≤
        ResidueLevels.depth (D * S) (ResidueLevels.scale S) (1 / 10000) := by
      apply le_trans (Finset.card_filter_le _ _)
      simp
    exact (Nat.cast_le.mpr hcard).trans (hdepth.trans hcount)
  · intro j hj
    exact ResidueLevels.level_pos _ _ _ _
  · intro j hj
    exact middleLevel_card_le D S j
  · intro j hj u hu
    obtain ⟨hlo, hhi⟩ := middle_log_bounds hm hj hu
    refine ⟨?_, hhi, hlo.le⟩
    rw [terminalExponent_eq]
    linarith [hlogscale, hm, hlo]
  · intro u hu
    obtain ⟨_, hlo, _⟩ := mem_terminalRange hu
    have hpow : S ≤ S ^ terminalExponent := self_le_terminal_pow hS.le
    have hNu : (N : ℝ) ≤ u := hN.trans (hpow.trans hlo.le)
    exact_mod_cast hNu
  · intro u hu
    obtain ⟨hlo, hhi⟩ := terminal_log_bounds (by linarith : 0 < S) hu
    exact ⟨hlo.le, hhi⟩

 

theorem mem_middleLevel_iff {D S : ℝ} {j u : ℕ} :
    u ∈ middleLevel D S j ↔
      0 < u ∧ cutoff D S (j + 1) < (u : ℝ) ∧ (u : ℝ) ≤ cutoff D S j := by
  constructor
  · exact mem_middleLevel
  · rintro ⟨hu, hlo, hhi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu, Nat.le_floor hhi⟩, hlo⟩

 

theorem mem_terminalRange_iff {S : ℝ} {u : ℕ} :
    u ∈ terminalRange S ↔ 0 < u ∧ S ^ terminalExponent < (u : ℝ) ∧
      (u : ℝ) ≤ Real.exp (ResidueLevels.scale S) := by
  rw [terminalRange_eq]
  exact mem_powerRange_iff S terminalExponent u


theorem mem_terminalRange_of_rpow {S : ℝ} {u : ℕ}
    (hu : 0 < u) (hlo : S ^ (100000 : ℝ) < (u : ℝ))
    (hhi : (u : ℝ) ≤ Real.exp (ResidueLevels.scale S)) :
    u ∈ terminalRange S := by
  exact mem_terminalRange_iff.mpr ⟨hu, hlo, hhi⟩

theorem mem_middleTests_iff {D S : ℝ} {j : ℕ} :
    j ∈ middleTests D S ↔
      j < ResidueLevels.depth (D * S) (ResidueLevels.scale S) (1 / 10000) ∧
        cutoff D S j ≤ Real.exp S := by
  simp only [middleTests, Finset.mem_filter, Finset.mem_range]

end Problem337.GeometricRandomRanges

end

end OAI
