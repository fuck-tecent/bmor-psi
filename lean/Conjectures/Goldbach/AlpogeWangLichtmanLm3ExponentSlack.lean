import Mathlib

theorem Conjectures.Goldbach.AlpogeWangLichtmanLm3ExponentSlack : (by
  classical
  exact
    let θ : ℝ := 7/32
    ∀ (a u v : ℝ), 0 < a → a < 1 → 0 < u → 0 < v →
      2*u+v < 1 → 2*u+5*v < 2-(1-a)*θ →
      (2+2*θ)*u+(5-2*θ)*v < 2 → 4*u+5*v < 3 →
      ∃ δ τ₀ κ₀ : ℝ, 0 < δ ∧ 0 < τ₀ ∧ τ₀ < a ∧ 0 < κ₀ ∧
        ∀ (τ κ θ' : ℝ), 0 ≤ τ → τ ≤ τ₀ → 0 ≤ κ → κ ≤ κ₀ → 0 ≤ θ' → θ' ≤ θ →
          2*u+v-1+κ ≤ -δ ∧
          θ*(1-a+τ)+2*u+5*v-2+κ ≤ -δ ∧
          (1+θ)*(1-a+τ)+2*u+5*v-3+κ ≤ -δ ∧
          (2+2*θ')*u+(5-2*θ')*v-2+κ ≤ -δ ∧
          4*u+5*v-3+κ ≤ -δ) := by
  intro θ a u v ha ha1 hu hv h1 h2 h3 h4
  let d := min (1-(2*u+v)) (min (2-(1-a)*θ-(2*u+5*v))
    (min (2-((2+2*θ)*u+(5-2*θ)*v)) (3-(4*u+5*v)))) / 4
  have hd : 0 < d := by
    dsimp [d]
    apply div_pos _ (by norm_num)
    simp only [lt_min_iff]
    exact ⟨sub_pos.mpr h1,sub_pos.mpr h2,sub_pos.mpr h3,sub_pos.mpr h4⟩
  have bounds : 4*d ≤ 1-(2*u+v) ∧ 4*d ≤ 2-(1-a)*θ-(2*u+5*v) ∧
      4*d ≤ 2-((2+2*θ)*u+(5-2*θ)*v) ∧ 4*d ≤ 3-(4*u+5*v) := by
    have h : 4*d ≤ min (1-(2*u+v)) (min (2-(1-a)*θ-(2*u+5*v))
      (min (2-((2+2*θ)*u+(5-2*θ)*v)) (3-(4*u+5*v)))) := by dsimp [d]; linarith
    simpa only [le_min_iff] using h
  refine ⟨d,min (a/2) d,d,hd,lt_min (by positivity) hd,
    (min_le_left ..).trans_lt (by linarith),hd,?_⟩
  intro τ κ t ht ht' hk hk' h0 hθ
  have hτ : τ ≤ d := ht'.trans (min_le_right ..)
  have hτa : τ < a := (ht'.trans (min_le_left ..)).trans_lt (by linarith)
  obtain ⟨b1,b2,b3,b4⟩ := bounds
  have htuv : (2+2*t)*u+(5-2*t)*v-2+κ ≤ -d := by
    by_cases huv : v ≤ u
    · nlinarith [mul_nonneg (sub_nonneg.mpr hθ) (sub_nonneg.mpr huv)]
    · dsimp only [θ] at b2
      nlinarith [mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.mpr (le_of_not_ge huv))]
  dsimp only [θ] at b2 ⊢
  exact ⟨by linarith, by linarith, by linarith, htuv, by linarith⟩
