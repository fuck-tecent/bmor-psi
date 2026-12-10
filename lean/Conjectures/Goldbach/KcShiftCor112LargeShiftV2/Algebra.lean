import Mathlib

/-!
Real-number bookkeeping for Corollary 1.12: from the weighted estimates of Theorem 1.11 to the
unweighted counts.  `L` stands for `log x`, `y` for `x / L ^ 3`, `η` for `L ^ (-(γ / 2))`,
`δ` for the relative error between `log p * log q` and `L ^ 2`.
-/

namespace KcC112

theorem hi_bounds {L Mm hi W δ η : ℝ} (hL : 0 < L) (hMpos : 0 < Mm)
    (hRw_err : |W - Mm * L ^ 2| ≤ 2 * η * (Mm * L ^ 2))
    (hW1 : (1 - δ) * L ^ 2 * hi ≤ W) (hW2 : W ≤ (1 + δ) * L ^ 2 * hi)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ η / 4) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4) :
    (1 - 3 * η) * Mm ≤ hi ∧ hi ≤ (1 + 6 * η) * Mm := by
  have hL2_pos : 0 < L ^ 2 := by positivity
  have hηδ : 0 ≤ η * δ := mul_nonneg hη0 hδ0
  have hηδ' : η * δ ≤ 1 / 4 * δ := mul_le_mul_of_nonneg_right hη hδ0
  constructor
  · have h1 : (1 - 2 * η) * (Mm * L ^ 2) ≤ W := by
      have := (abs_le.mp hRw_err).1; linarith
    have h2 : (1 - 2 * η) * (Mm * L ^ 2) ≤ (1 + δ) * L ^ 2 * hi := le_trans h1 hW2
    have h3 : (1 - 2 * η) * Mm ≤ (1 + δ) * hi := by
      have : (1 - 2 * η) * Mm * L ^ 2 ≤ (1 + δ) * hi * L ^ 2 := by linarith
      exact le_of_mul_le_mul_right this hL2_pos
    have h4 : (1 - 3 * η) * (1 + δ) ≤ 1 - 2 * η := by linarith
    have h5 : (1 - 3 * η) * (1 + δ) * Mm ≤ (1 + δ) * hi :=
      le_trans (mul_le_mul_of_nonneg_right h4 hMpos.le) h3
    have h6' : (1 + δ) * ((1 - 3 * η) * Mm) ≤ (1 + δ) * hi := by linarith
    exact le_of_mul_le_mul_left h6' (by linarith)
  · have h1 : W ≤ (1 + 2 * η) * (Mm * L ^ 2) := by
      have := (abs_le.mp hRw_err).2; linarith
    have h2 : (1 - δ) * L ^ 2 * hi ≤ (1 + 2 * η) * (Mm * L ^ 2) := le_trans hW1 h1
    have h3 : (1 - δ) * hi ≤ (1 + 2 * η) * Mm := by
      have : (1 - δ) * hi * L ^ 2 ≤ (1 + 2 * η) * Mm * L ^ 2 := by linarith
      exact le_of_mul_le_mul_right this hL2_pos
    have h4 : 1 + 2 * η ≤ (1 - δ) * (1 + 6 * η) := by linarith
    have h5 : (1 - δ) * hi ≤ (1 - δ) * ((1 + 6 * η) * Mm) := by
      have := mul_le_mul_of_nonneg_right h4 hMpos.le
      linarith
    exact le_of_mul_le_mul_left h5 (by linarith)

/-- One multiplier: the count is `lo + hi` (below and above `y`). -/
theorem per_a_bound {x L y S a n lo hi W δ η : ℝ}
    (hL : 0 < L) (hx : 0 < x) (hy : y = x / L ^ 3) (ha1 : 1 ≤ a) (hay : a ≤ y) (hS : 1 ≤ S)
    (hn0 : 0 ≤ n) (hn : n ≤ y / 2) (hlo0 : 0 ≤ lo) (hlo : lo ≤ (y + n) / a + 1) (hhi : 0 ≤ hi)
    (hW1 : (1 - δ) * L ^ 2 * hi ≤ W) (hW2 : W ≤ (1 + δ) * L ^ 2 * hi)
    (hWa : |W - S * (x - y) / a| ≤ η * S * x / a)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ η / 4) (hη : η ≤ 1 / 4) (h6 : 6 / L ≤ η) :
    |(lo + hi) - S * x / (a * L ^ 2)| ≤ 7 * η * S * x / (a * L ^ 2) := by
  have ha0 : 0 < a := by linarith
  have hS0 : 0 < S := by linarith
  have hL6 : 6 / L ≤ 1 / 4 := le_trans h6 hη
  have hL24 : 24 ≤ L := by
    rw [div_le_iff₀ hL] at hL6
    linarith
  have hη0 : 0 ≤ η := le_trans (by positivity) h6
  have h1L : 1 / L ≤ η / 6 := by
    have : 6 / L = 6 * (1 / L) := by ring
    linarith
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ (by linarith)
  obtain ⟨Mm, hMm⟩ : ∃ Mm : ℝ, Mm = S * x / (a * L ^ 2) := ⟨_, rfl⟩
  have hR : 7 * η * S * x / (a * L ^ 2) = 7 * (η * Mm) := by rw [hMm]; ring
  rw [← hMm, hR]
  have hMpos : 0 < Mm := by rw [hMm]; exact div_pos (mul_pos hS0 hx) (by positivity)
  have hML2 : Mm * L ^ 2 = S * x / a := by
    rw [hMm]; field_simp
  -- the primes below `y`
  have hya : 1 ≤ y / a := (one_le_div ha0).mpr hay
  have hna : n / a ≤ y / a := div_le_div_of_nonneg_right (by linarith) ha0.le
  have hlo3 : lo ≤ 3 * (y / a) := by
    have h2 : (y + n) / a = y / a + n / a := add_div _ _ _
    linarith
  have e1 : y / a = x / (a * L ^ 3) := by rw [hy]; ring
  have e2 : Mm * (1 / L) = S * (x / (a * L ^ 3)) := by rw [hMm]; ring
  have hxa : 0 ≤ x / (a * L ^ 3) := by positivity
  have hyaM : y / a ≤ Mm * (1 / L) := by
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_right hS hxa
    linarith
  have hMη : Mm * (1 / L) ≤ Mm * (η / 6) := mul_le_mul_of_nonneg_left h1L hMpos.le
  have hlo_le : lo ≤ (η / 2) * Mm := by linarith
  -- the weighted count against `Mm * L ^ 2`
  have e3 : S * (x - y) / a = Mm * L ^ 2 - S * (y / a) := by rw [hML2]; ring
  have e4 : η * S * x / a = η * (Mm * L ^ 2) := by rw [hML2]; ring
  have e5 : S * (y / a) ≤ S * (Mm * (1 / L)) := mul_le_mul_of_nonneg_left hyaM hS0.le
  have hSy : S * (y / a) ≤ η * (Mm * L ^ 2) := by
    have h1 : S * (y / a) = (Mm * L ^ 2) * (1 / L ^ 3) := by
      rw [e1, hML2]; field_simp
    have h2 : (1 : ℝ) / L ^ 3 ≤ 1 / L := by
      apply div_le_div_of_nonneg_left (by norm_num) hL
      nlinarith
    have h3 : (Mm * L ^ 2) * (1 / L ^ 3) ≤ (Mm * L ^ 2) * (η / 6) :=
      mul_le_mul_of_nonneg_left (le_trans h2 h1L) (by positivity)
    have h4 : 0 ≤ η * (Mm * L ^ 2) := by positivity
    linarith
  have hRw_err : |W - Mm * L ^ 2| ≤ 2 * η * (Mm * L ^ 2) := by
    rw [e3, e4] at hWa
    have hS_y0 : 0 ≤ S * (y / a) := by positivity
    rw [abs_le] at hWa ⊢
    constructor <;> linarith [hWa.1, hWa.2]
  obtain ⟨hcnt_hi_lo, hcnt_hi_hi⟩ := hi_bounds hL hMpos hRw_err hW1 hW2 hδ0 hδ hη0 hη
  rw [abs_le]
  constructor <;> linarith

/-- All multipliers together: the count `tot` lies between `H` and `y + 1 + H`, where `H` is the
count above `y`, and `W` (the weighted count above `y`) is close to `(x - y) * σ`. -/
theorem total_bound {x L y σ c₀ C₁ tot H W δ η : ℝ}
    (hL : 1 ≤ L) (hx : 0 < x) (hy : y = x / L ^ 3) (hy1 : 1 ≤ y) (hc₀ : 0 < c₀) (hσ : c₀ ≤ σ)
    (hC₁ : 0 ≤ C₁) (hH0 : 0 ≤ H) (htot1 : H ≤ tot) (htot2 : tot ≤ y + 1 + H)
    (hW1 : (1 - δ) * L ^ 2 * H ≤ W) (hW2 : W ≤ (1 + δ) * L ^ 2 * H)
    (hWs : |W - (x - y) * σ| ≤ C₁ * x * η)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ η / 4) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4) (h1L : 1 / L ≤ η) :
    |tot - σ * x / L ^ 2| ≤ ((3 * C₁ + 3) / c₀ + 10) * η * σ * x / L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hσ0 : 0 < σ := lt_of_lt_of_le hc₀ hσ
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = x / L ^ 2 := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hxu : x = u * L ^ 2 := by rw [hu]; field_simp
  have hyu : y = u * (1 / L) := by rw [hy, hu]; field_simp
  obtain ⟨Mn, hMn⟩ : ∃ Mn : ℝ, Mn = σ * u := ⟨_, rfl⟩
  have hMn0 : 0 ≤ Mn := by rw [hMn]; positivity
  have hgoalL : σ * x / L ^ 2 = Mn := by rw [hMn, hu]; ring
  have hgoalR : ((3 * C₁ + 3) / c₀ + 10) * η * σ * x / L ^ 2 =
      ((3 * C₁ + 3) / c₀ + 10) * (η * Mn) := by rw [hMn, hu]; ring
  rw [hgoalL, hgoalR]
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = C₁ / c₀ := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = 1 / c₀ := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hI0 : 0 ≤ I := by rw [hI]; positivity
  have hcoef : (3 * C₁ + 3) / c₀ + 10 = 3 * K₁ + 3 * I + 10 := by rw [hK₁, hI]; ring
  rw [hcoef]
  have hc₀u : c₀ * u ≤ Mn := by rw [hMn]; exact mul_le_mul_of_nonneg_right hσ hu0
  have hCu : C₁ * u ≤ K₁ * Mn := by
    have e : C₁ * u = K₁ * (c₀ * u) := by rw [hK₁]; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hc₀u hK₁0
  have hu_le : u ≤ I * Mn := by
    have e : u = I * (c₀ * u) := by rw [hI]; field_simp
    calc u = I * (c₀ * u) := e
      _ ≤ I * Mn := mul_le_mul_of_nonneg_left hc₀u hI0
  have hP0 : 0 ≤ η * Mn := mul_nonneg hη0 hMn0
  have hKP : 0 ≤ K₁ * (η * Mn) := mul_nonneg hK₁0 hP0
  have hIP : 0 ≤ I * (η * Mn) := mul_nonneg hI0 hP0
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL
  have hL2_pos : 0 < L ^ 2 := by positivity
  have hxσ : (x - y) * σ = Mn * L ^ 2 - Mn * (1 / L) := by rw [hxu, hyu, hMn]; ring
  have hCx : C₁ * x * η = (C₁ * u) * (η * L ^ 2) := by rw [hxu]; ring
  have hCx2 : (C₁ * u) * (η * L ^ 2) ≤ (K₁ * Mn) * (η * L ^ 2) :=
    mul_le_mul_of_nonneg_right hCu (by positivity)
  have hML : Mn * (1 / L) ≤ Mn * η := mul_le_mul_of_nonneg_left h1L hMn0
  have hML2 : (η * Mn) * 1 ≤ (η * Mn) * L ^ 2 := mul_le_mul_of_nonneg_left hL2 hP0
  rw [abs_le] at hWs
  obtain ⟨hWs1, hWs2⟩ := hWs
  -- lower bound for `H`
  have hMl0 : 0 ≤ Mn * (1 / L) := by positivity
  have hlow1 : (Mn - η * Mn - K₁ * (η * Mn)) * L ^ 2 ≤ ((1 + δ) * H) * L ^ 2 := by
    linarith
  have hlow2 : Mn - η * Mn - K₁ * (η * Mn) ≤ (1 + δ) * H := le_of_mul_le_mul_right hlow1 hL2_pos
  have hHlow : Mn - (K₁ + 2) * (η * Mn) ≤ H := by
    rcases le_or_gt H Mn with hHM | hHM
    · have h1 : δ * H ≤ δ * Mn := mul_le_mul_of_nonneg_left hHM hδ0
      have h2 : δ * Mn ≤ (η / 4) * Mn := mul_le_mul_of_nonneg_right hδ hMn0
      linarith
    · linarith
  -- upper bound for `H`
  have hup1 : ((1 - δ) * H) * L ^ 2 ≤ (Mn + K₁ * (η * Mn)) * L ^ 2 := by
    linarith
  have hup2 : (1 - δ) * H ≤ Mn + K₁ * (η * Mn) := le_of_mul_le_mul_right hup1 hL2_pos
  have hδH : δ * H ≤ (η / 4) * H := mul_le_mul_of_nonneg_right hδ hH0
  have hδH2 : δ * H ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right (by linarith) hH0
  have hH2 : H ≤ 2 * (Mn + K₁ * (η * Mn)) := by linarith
  have hηH : (η / 4) * H ≤ (η / 4) * (2 * (Mn + K₁ * (η * Mn))) :=
    mul_le_mul_of_nonneg_left hH2 (by positivity)
  have hηK : η * (K₁ * (η * Mn)) ≤ (1 / 4) * (K₁ * (η * Mn)) :=
    mul_le_mul_of_nonneg_right hη hKP
  have hHup : H ≤ Mn + (2 * K₁ + 1) * (η * Mn) := by linarith
  -- the small primes
  have hy_le : y ≤ I * (η * Mn) := by
    have h1 : u * (1 / L) ≤ u * η := mul_le_mul_of_nonneg_left h1L hu0
    have h2 : u * η ≤ (I * Mn) * η := mul_le_mul_of_nonneg_right hu_le hη0
    rw [hyu]
    linarith
  rw [abs_le]
  constructor <;> linarith

end KcC112
