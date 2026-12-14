import Mathlib

theorem Conjectures.Erdos.SmoothTriplesRealCutoffFidelity : (by
      classical
      exact ∀ a : ℝ,
        let C := fun X : ℝ =>
          let A := fun k : ℕ => ∀ p : ℕ, p.Prime → p ∣ k → ((p ^ 2 : ℕ) : ℝ) ≤ X
          ((Finset.Icc 2 (⌊X⌋₊ - 1)).filter
            (fun m : ℕ => A (m - 1) ∧ A m ∧ A (m + 1))).card
        (Filter.Tendsto (fun N : ℕ => (C (N : ℝ) : ℝ) / (N : ℝ)) Filter.atTop (nhds a) ↔
          Filter.Tendsto (fun X : ℝ => (C X : ℝ) / X) Filter.atTop (nhds a))) := by
  classical
  intro a
  intro C
  have hAeq : ∀ (k : ℕ) (X : ℝ), 0 ≤ X →
      (((∀ p : ℕ, p.Prime → p ∣ k → ((p ^ 2 : ℕ) : ℝ) ≤ X))
        ↔ (∀ p : ℕ, p.Prime → p ∣ k → ((p ^ 2 : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ))) := by
    intro k X hX
    constructor
    · intro h p hp hdvd
      have h1 := h p hp hdvd
      have h2 : p ^ 2 ≤ ⌊X⌋₊ := (Nat.le_floor_iff hX).2 h1
      exact_mod_cast h2
    · intro h p hp hdvd
      have h1 := h p hp hdvd
      have h2 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX
      linarith
  have hCeq : ∀ X : ℝ, 0 ≤ X → C X = C (⌊X⌋₊ : ℝ) := by
    intro X hX
    simp only [C]
    rw [Nat.floor_natCast]
    congr 1
    apply Finset.filter_congr
    intro m hm
    simp only [hAeq (m - 1) X hX, hAeq m X hX, hAeq (m + 1) X hX]
  have hlim_frac : Filter.Tendsto (fun X : ℝ => (X - (⌊X⌋₊ : ℝ)) / X) Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ))
    · filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with X hX
      apply div_nonneg
      · have hfl : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le (le_of_lt hX)
        linarith
      · linarith
    · filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with X hX
      have hfl : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le (le_of_lt hX)
      have h0 : 0 ≤ X - (⌊X⌋₊ : ℝ) := by
        linarith
      have h1 : X - (⌊X⌋₊ : ℝ) < 1 := by
        have hlt : X < ((⌊X⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one X
        linarith
      rw [show (X:ℝ)⁻¹ = 1/X from (one_div X).symm]
      rw [div_le_div_iff_of_pos_right hX]
      linarith
  have hfloor_div : Filter.Tendsto (fun X : ℝ => (⌊X⌋₊ : ℝ) / X) Filter.atTop (nhds 1) := by
    have h2 : Filter.Tendsto (fun X : ℝ => 1 - (X - (⌊X⌋₊ : ℝ)) / X) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hlim_frac
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with X hX
    field_simp
    ring
  constructor
  · intro hN
    have hcomp : Filter.Tendsto (fun X : ℝ => (C (⌊X⌋₊ : ℝ) : ℝ) / (⌊X⌋₊ : ℝ))
        Filter.atTop (nhds a) :=
      hN.comp tendsto_nat_floor_atTop
    have hprod := hcomp.mul hfloor_div
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with X hX
    have hX0 : 0 ≤ X := by linarith
    have hfl : (1:ℝ) ≤ (⌊X⌋₊ : ℝ) := by
      have h2 : ((1:ℕ):ℝ) ≤ X := by push_cast; linarith
      have h1 : (1:ℕ) ≤ ⌊X⌋₊ := (Nat.le_floor_iff hX0).2 h2
      exact_mod_cast h1
    have hflne : (⌊X⌋₊ : ℝ) ≠ 0 := by linarith
    have hXne : X ≠ 0 := by linarith
    rw [hCeq X hX0]
    field_simp
  · intro hR
    exact hR.comp tendsto_natCast_atTop_atTop

