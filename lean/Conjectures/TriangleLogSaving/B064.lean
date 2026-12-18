import Mathlib

theorem Conjectures.TriangleLogSaving.B064 :
    (∀ (C θ : ℝ) (N : ℕ → ℕ) (r B : ℕ → ℝ) (FP : ℂ → ℂ)
      (FM : ℕ → ℂ → ℂ) (K : ℕ → Set ℂ),
      0 < C → 0 < θ → θ < 1 / 4 →
      (∀ j : ℕ, 1 ≤ j → 0 < r j ∧ 0 ≤ B j) →
      (∀ j : ℕ, 1 ≤ j → ∀ s ∈ K j, 4 * r j ≤ ‖FP s‖) →
      (∀ (M j : ℕ), 2 ≤ M → 1 ≤ j → ∀ s ∈ K j,
        let σj : ℝ := θ + (1 / 2 - θ) / ((j : ℝ) + 1)
        ‖FP s - FM M s‖ ≤
          C * B j * Real.rpow (M : ℝ) (θ - σj) / (σj - θ)) →
      ∀ J : ℕ, 1 ≤ J →
        ∃ M : ℕ, max J (N J) ≤ M ∧ 2 ≤ M ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ J →
            let σj : ℝ := θ + (1 / 2 - θ) / ((j : ℝ) + 1)
            C * B j * Real.rpow (M : ℝ) (θ - σj) / (σj - θ) ≤ r j ∧
            ∀ s ∈ K j, 2 * r j ≤ ‖FM M s‖) := by
  intro C θ N r B FP FM K hC hθ0 hθ1 hrB hFP herr J hJ
  have hsingle : ∀ j : ℕ, 1 ≤ j → ∃ Mj : ℕ, ∀ M : ℕ, Mj ≤ M →
      C * B j *
          Real.rpow (M : ℝ)
            (θ - (θ + (1 / 2 - θ) / ((j : ℝ) + 1))) /
          ((θ + (1 / 2 - θ) / ((j : ℝ) + 1)) - θ) ≤ r j := by
    intro j hj
    let d : ℝ := (1 / 2 - θ) / ((j : ℝ) + 1)
    have hd : 0 < d := by
      dsimp [d]
      have h1 : 0 < 1 / 2 - θ := by linarith
      positivity
    have hr : 0 < r j := (hrB j hj).1
    let g : ℕ → ℝ := fun M =>
      C * B j * Real.rpow (M : ℝ) (-d) / d
    have ht : Filter.Tendsto g Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun x : ℝ => Real.rpow x (-d))
          Filter.atTop (nhds 0) := tendsto_rpow_neg_atTop hd
      have h1 : Filter.Tendsto (fun M : ℕ => Real.rpow (M : ℝ) (-d))
          Filter.atTop (nhds 0) := h0.comp tendsto_natCast_atTop_atTop
      have h2 := (h1.const_mul (C * B j)).mul_const d⁻¹
      simpa [g, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h2
    have hev : ∀ᶠ M : ℕ in Filter.atTop, g M < r j :=
      ht.eventually (eventually_lt_nhds hr)
    rcases Filter.eventually_atTop.mp hev with ⟨Mj, hMj⟩
    refine ⟨Mj, fun M hM => ?_⟩
    have hle : g M ≤ r j := le_of_lt (hMj M hM)
    dsimp [g] at hle
    have he1 : θ - (θ + (1 / 2 - θ) / ((j : ℝ) + 1)) = -d := by
      dsimp [d]
      ring
    have he2 : θ + (1 / 2 - θ) / ((j : ℝ) + 1) - θ = d := by
      dsimp [d]
      ring
    rw [he1, he2]
    exact hle
  classical
  let Mj : ℕ → ℕ := fun j => if h : 1 ≤ j then Classical.choose (hsingle j h) else 0
  have hMj : ∀ j : ℕ, 1 ≤ j → ∀ M : ℕ, Mj j ≤ M →
      C * B j *
          Real.rpow (M : ℝ)
            (θ - (θ + (1 / 2 - θ) / ((j : ℝ) + 1))) /
          ((θ + (1 / 2 - θ) / ((j : ℝ) + 1)) - θ) ≤ r j := by
    intro j hj
    have h := Classical.choose_spec (hsingle j hj)
    have hMjEq : Mj j = Classical.choose (hsingle j hj) := by
      dsimp [Mj]
      exact dif_pos hj
    intro M hM
    rw [hMjEq] at hM
    exact h M hM
  let S : ℕ := (Finset.Icc 1 J).sup Mj
  let M : ℕ := max (max J (N J)) (max 2 S)
  refine ⟨M, ?_, ?_, ?_⟩
  · exact le_max_left _ _
  · exact le_trans (le_max_left 2 S) (le_max_right _ _)
  · intro j hj1 hjJ
    dsimp only
    have hjmem : j ∈ Finset.Icc 1 J := Finset.mem_Icc.mpr ⟨hj1, hjJ⟩
    have hleS : Mj j ≤ S := Finset.le_sup (s := Finset.Icc 1 J) (f := Mj) hjmem
    have hleM : Mj j ≤ M := le_trans hleS (le_max_right _ _ |>.trans (le_max_right _ _))
    have herrle := hMj j hj1 M hleM
    constructor
    · exact herrle
    · intro s hs
      have h2 := herr M j (le_trans (le_max_left 2 S) (le_max_right _ _)) hj1 s hs
      dsimp only at h2
      have h4 := hFP j hj1 s hs
      have htri : ‖FP s‖ ≤ ‖FM M s‖ + ‖FP s - FM M s‖ := by
        have h := norm_add_le (FM M s) (FP s - FM M s)
        have heq : FM M s + (FP s - FM M s) = FP s := by ring
        rwa [heq] at h
      have herr_le : ‖FP s - FM M s‖ ≤ r j := le_trans h2 herrle
      have hchain : ‖FP s‖ ≤ ‖FM M s‖ + r j :=
        le_trans htri (by linarith)
      have hrj : 0 < r j := (hrB j hj1).1
      linarith
