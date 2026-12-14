import Mathlib

theorem Conjectures.LonelyRunner.BudgetThreshold : (by
  classical
  exact ∀ (N m : ℕ), 2 ≤ m → 2 * m < N →
    let β : ℝ := 2 / (N : ℝ)
    let U : ℝ → ℝ := fun y => β * (⌊y⌋ : ℤ) + min (Int.fract y) β
    let K : ℕ := ⌈2 * ((m : ℝ) - 1) / ((N : ℝ) - 2 * (m : ℝ))⌉₊
    (∀ (h : ℕ) (z : ℝ), 0 ≤ z → z < 1 →
      ((m : ℝ) * U ((h : ℝ) + z) ≤ (h : ℝ) + z ↔
        K ≤ h ∨ z ≤ (1 - (m : ℝ) * β) * (h : ℝ) / ((m : ℝ) - 1) ∨
        (m : ℝ) * β * ((h : ℝ) + 1) - (h : ℝ) ≤ z)) ∧
    IsLeast {a : ℝ | 0 < a ∧ ∀ y : ℝ, a ≤ y → (m : ℝ) * U y ≤ y}
      ((m : ℝ) * β * (K : ℝ))) := by
  classical
  intro N m hm h2mN β U K
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hN2mpos : (0 : ℝ) < (N : ℝ) - 2 * (m : ℝ) := by
    have : (2 * m : ℝ) < (N : ℝ) := by exact_mod_cast h2mN
    linarith
  have hβpos : 0 < β := by dsimp only [β]; positivity
  have hmβ_lt1 : (m : ℝ) * β < 1 := by
    dsimp only [β]
    rw [mul_div_assoc', div_lt_one hNpos]
    have : (2 * m : ℝ) < (N : ℝ) := by exact_mod_cast h2mN
    linarith
  have h1mβ_pos : 0 < 1 - (m : ℝ) * β := by linarith
  have hratio_eq : 2 * ((m : ℝ) - 1) / ((N : ℝ) - 2 * (m : ℝ)) =
      β * ((m : ℝ) - 1) / (1 - (m : ℝ) * β) := by
    dsimp only [β]
    field_simp
  have hK_iff : ∀ h : ℕ, K ≤ h ↔
      (m : ℝ) * β * ((h : ℝ) + 1) - (h : ℝ) ≤ (1 - (m : ℝ) * β) * (h : ℝ) / ((m : ℝ) - 1) := by
    intro h
    dsimp only [K]
    rw [Nat.ceil_le, hratio_eq, div_le_iff₀ h1mβ_pos, le_div_iff₀ hm1pos]
    have hdiff : ((m : ℝ) * β * ((h : ℝ) + 1) - (h : ℝ)) * ((m : ℝ) - 1) -
        (1 - (m : ℝ) * β) * (h : ℝ) =
        (m : ℝ) * (β * ((m : ℝ) - 1) - (h : ℝ) * (1 - (m : ℝ) * β)) := by ring
    constructor
    · intro hle; nlinarith
    · intro hle; nlinarith
  have hU_nat : ∀ (h : ℕ) (z : ℝ), 0 ≤ z → z < 1 →
      U ((h : ℝ) + z) = β * (h : ℝ) + min z β := by
    intro h z hz0 hz1
    dsimp only [U]
    have hfl : ⌊(h : ℝ) + z⌋ = (h : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hfr : Int.fract ((h : ℝ) + z) = z := by
      rw [Int.fract, hfl]
      push_cast
      ring
    rw [hfl, hfr]
    push_cast
    rfl
  have hpart1 : ∀ (h : ℕ) (z : ℝ), 0 ≤ z → z < 1 →
      ((m : ℝ) * U ((h : ℝ) + z) ≤ (h : ℝ) + z ↔
        K ≤ h ∨ z ≤ (1 - (m : ℝ) * β) * (h : ℝ) / ((m : ℝ) - 1) ∨
        (m : ℝ) * β * ((h : ℝ) + 1) - (h : ℝ) ≤ z) := by
    intro h z hz0 hz1
    rw [hU_nat h z hz0 hz1]
    have hcore : (m : ℝ) * (β * (h : ℝ) + min z β) ≤ (h : ℝ) + z ↔
        z ≤ (1 - (m : ℝ) * β) * (h : ℝ) / ((m : ℝ) - 1) ∨
        (m : ℝ) * β * ((h : ℝ) + 1) - (h : ℝ) ≤ z := by
      rw [mul_add, mul_min_of_nonneg _ _ (le_of_lt hmpos), add_min, min_le_iff]
      constructor
      · rintro (h1 | h2)
        · left
          rw [le_div_iff₀ hm1pos]
          linarith
        · right; linarith
      · rintro (h1 | h2)
        · left
          rw [le_div_iff₀ hm1pos] at h1
          linarith
        · right; linarith
    rw [hcore]
    constructor
    · intro h'
      exact Or.inr h'
    · rintro (hKh | hrest)
      · have hLR := (hK_iff h).mp hKh
        rcases le_total z ((1 - (m : ℝ) * β) * (h : ℝ) / ((m : ℝ) - 1)) with hle | hge
        · exact Or.inl hle
        · exact Or.inr (le_trans hLR hge)
      · exact hrest
  refine ⟨hpart1, ?_⟩
  have hKpos_real : 0 < 2 * ((m : ℝ) - 1) / ((N : ℝ) - 2 * (m : ℝ)) := by positivity
  have hKpos : 0 < K := Nat.ceil_pos.mpr hKpos_real
  have ha0_pos : 0 < (m : ℝ) * β * (K : ℝ) := by
    have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    positivity
  refine ⟨⟨ha0_pos, ?_⟩, ?_⟩
  · intro y hy
    have hy0 : 0 ≤ y := le_trans (le_of_lt ha0_pos) hy
    let h : ℕ := ⌊y⌋₊
    let z : ℝ := Int.fract y
    have hfl : (h : ℝ) = (⌊y⌋ : ℝ) := by
      have hfl_int : ⌊y⌋ = (h : ℤ) := by
        rw [Int.floor_eq_iff]
        refine ⟨?_, ?_⟩
        · exact_mod_cast Nat.floor_le hy0
        · exact_mod_cast Nat.lt_floor_add_one y
      rw [hfl_int]
      norm_cast
    have hy_eq : y = (h : ℝ) + z := by
      dsimp only [z]
      rw [Int.fract, hfl]
      ring
    have hz0 : 0 ≤ z := Int.fract_nonneg y
    have hz1 : z < 1 := Int.fract_lt_one y
    rw [hy_eq] at hy ⊢
    rw [hpart1 h z hz0 hz1]
    by_cases hKh : K ≤ h
    · exact Or.inl hKh
    · right; right
      have hK_le : (h + 1 : ℕ) ≤ K := by omega
      have hK_leR : (h : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hK_le
      have hmul : (m : ℝ) * β * ((h : ℝ) + 1) ≤ (m : ℝ) * β * (K : ℝ) := by
        exact mul_le_mul_of_nonneg_left hK_leR (by positivity)
      linarith
  · intro a ha
    rcases ha with ⟨_hapos, hall⟩
    by_contra hlt
    push Not at hlt
    let h : ℕ := K - 1
    have hh1 : (h : ℝ) + 1 = (K : ℝ) := by
      have : h + 1 = K := by omega
      exact_mod_cast this
    have hnotK : ¬ (K ≤ h) := by omega
    have hLR : (1 - (m : ℝ) * β) * (h : ℝ) / ((m : ℝ) - 1) <
        (m : ℝ) * β * ((h : ℝ) + 1) - (h : ℝ) := by
      by_contra hge
      push Not at hge
      exact hnotK ((hK_iff h).mpr hge)
    set Lh := (1 - (m : ℝ) * β) * (h : ℝ) / ((m : ℝ) - 1)
    set Rh := (m : ℝ) * β * ((h : ℝ) + 1) - (h : ℝ)
    have hLh_nonneg : 0 ≤ Lh := by
      dsimp only [Lh]
      positivity
    have hRh_lt1 : Rh < 1 := by
      dsimp only [Rh]
      have hh1pos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
      nlinarith
    have ha_lt : a - (h : ℝ) < Rh := by
      dsimp only [Rh]
      rw [hh1]
      linarith
    set z := (max (a - (h : ℝ)) Lh + Rh) / 2
    have hmax_lt : max (a - (h : ℝ)) Lh < Rh := max_lt ha_lt hLR
    have hz_gt_Lh : Lh < z := by
      dsimp only [z]
      have : Lh ≤ max (a - (h : ℝ)) Lh := le_max_right _ _
      linarith
    have hz_lt_Rh : z < Rh := by dsimp only [z]; linarith
    have hz0 : 0 ≤ z := by linarith
    have hz1 : z < 1 := by linarith
    have hay : a ≤ (h : ℝ) + z := by
      dsimp only [z]
      have : a - (h : ℝ) ≤ max (a - (h : ℝ)) Lh := le_max_left _ _
      linarith
    have hgood := hall ((h : ℝ) + z) hay
    rw [hpart1 h z hz0 hz1] at hgood
    rcases hgood with h1 | h2 | h3
    · exact hnotK h1
    · linarith
    · linarith
