import Mathlib
import Conjectures.Goldbach.AlpogeWangLowFareyDispersionLargeGcd
import Conjectures.Goldbach.AlpogeWangLowFareyOffcenterSaving
import Conjectures.Goldbach.AlpogeWangLowFareyPlancherelShift
import Conjectures.Goldbach.AlpogeWangLowFareyRamanujanArcEnergy
import Conjectures.Goldbach.AlpogeWangLowFareyScaledPoisson
import Conjectures.Goldbach.AlpogeWangLowFareyWeightedArcError
import Conjectures.Goldbach.AlpogeWangLowFareyZeroFrequencyDiagonal
import Conjectures.Goldbach.AlpogeWangLowFareyZeroModeLargeGcd
import Conjectures.Goldbach.AlpogeWangLowFareyZeroModeSubtraction
import Conjectures.Goldbach.AlpogeWangLowFareyCancellationLemma.Part1
import Conjectures.Goldbach.AlpogeWangLowFareyCancellationLemma.Part2
import Conjectures.Goldbach.AlpogeWangLowFareyCancellationLemma.Part3

/-! ### Section 6: Main Theorem Assembly -/

open AlpogeWangLowFareyCancel Finset MeasureTheory Set

theorem Conjectures.Goldbach.AlpogeWangLowFareyCancellationLemma : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    ∀ (κ a ρ ν ω : ℝ), 0 < κ → 0 < a →
      0 < ρ → ρ < min (1/10) (κ/4) →
      0 < ν → ν < min (ρ/4) (a/4) → 0 < ω → ω < ρ/4 →
      ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
        ∀ (A lo hi : ℝ) (M : ℕ → ℝ), 0 ≤ A → 0 < lo → lo ≤ hi → (∀ j, 0 ≤ M j) →
        ∃ C : ℝ, 0 ≤ C ∧
        ∀ (X D : ℝ) (ψ : ℝ → ℝ) (γ : ℕ → ℂ) (w : ℤ → ℝ)
           (b : ℝ → ℤ) (q : ℝ → ℕ),
          2 ≤ X → 1 ≤ D → D ≤ X^(1-κ) →
          ContDiff ℝ ⊤ ψ → Function.support ψ ⊆ Set.Icc lo hi →
          (∀ j x, |iteratedDeriv j ψ x| ≤ M j * X^(ω*(j : ℝ))) →
          Measurable b → Measurable q →
          (∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < q α ∧ (q α : ℝ) ≤ Real.sqrt X ∧
            (b α).natAbs.Coprime (q α) ∧
            |α - (b α : ℝ)/(q α : ℝ)| ≤ 2/((q α : ℝ)*Real.sqrt X)) →
          (∀ f, 0 ≤ w f ∧ w (-f) = w f) →
          let N := Finset.Icc 1 ⌊hi*X⌋₊
          let S := Finset.Icc (-Int.floor X) (Int.floor X)
          let Dset : Finset ℕ := (Finset.Icc 1 ⌊2*D⌋₊).filter (fun (d : ℕ) => D < (d : ℝ))
          let W := fun α : ℝ => (∑ f ∈ S, (w f : ℂ)*e ((f : ℝ)*α)).re
          let mass := ∑ f ∈ S, w f
          let T := fun α : ℝ => ∑ n ∈ N,
            (∑ d ∈ Dset.filter (fun d => d ∣ n), γ d) *
              (ψ ((n : ℝ)/X) : ℂ)*e ((n : ℝ)*α)
          let corr := fun f : ℤ => ∫ y : ℝ, ψ y * ψ (y+(f : ℝ)/X)
          let residual := fun f : ℤ => ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter
            (fun d => (Nat.gcd d₁ d : ℝ) ≤ X^ν ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
            let s := ∑ n ∈ N.filter (fun n =>
              d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
              ψ ((n : ℝ)/X)*ψ (((n : ℝ)+(f : ℝ))/X)
            let z := X*(Nat.gcd d₁ d₂ : ℝ)/((d₁ : ℝ)*(d₂ : ℝ))*corr f
            γ d₁ * star (γ d₂) * ((s-z : ℝ) : ℂ)
          let P := ∑ f ∈ S.erase 0, (w f : ℂ) * residual f
          let high := {α ∈ Set.Icc (0 : ℝ) 1 |
            X^ρ ≤ (q α : ℝ)*(1+X*|α-(b α : ℝ)/(q α : ℝ)|)}
          (∀ d ∈ Dset, ‖γ d‖ ≤ A*X^ε) →
          (∀ α : ℝ, 0 ≤ W α) → w 0 ≤ mass * X^(-a+ε) →
          0 ≤ (∫ α in high, W α * ‖T α‖^2) ∧
            (∫ α in high, W α * ‖T α‖^2) ≤ ‖P‖ + C*mass*X^(1-δ)) := by
  classical
  intro e_loc κ a ρ ν ω hκ ha hρ hρ_ub hν hν_ub hω hω_ub
  have hρ_10 : ρ < 1 / 10 := lt_of_lt_of_le hρ_ub (min_le_left _ _)
  have hρ_κ : ρ < κ / 4 := lt_of_lt_of_le hρ_ub (min_le_right _ _)
  have hν_ρ : ν < ρ / 4 := lt_of_lt_of_le hν_ub (min_le_left _ _)
  have hν_a : ν < a / 4 := lt_of_lt_of_le hν_ub (min_le_right _ _)
  let η : ℝ := ρ / 3
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hη_ub : η < 1 / 30 := by dsimp [η]; linarith
  let τ : ℝ := min (ν / 12) (min (a / 12) (ρ / 24))
  have hτ_pos : 0 < τ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hτ_ν : τ ≤ ν / 12 := min_le_left _ _
  have hτ_a : τ ≤ a / 12 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ_ρ : τ ≤ ρ / 24 := (min_le_right _ _).trans (min_le_right _ _)
  have hτ_lt1 : τ < 1 := by linarith
  refine ⟨τ, τ, hτ_pos, hτ_pos, ?_⟩
  intro A lo hi M hA hlo hlo_hi hM
  have hhi_pos : 0 < hi := lt_of_lt_of_le hlo hlo_hi
  -- Universal constants depending only on `κ, a, ρ, ν, ω, A, lo, hi, M`
  obtain ⟨C_div, hC_div1, hdiv⟩ := card_divisors_le_rpow hτ_pos
  have hC_div0 : 0 ≤ C_div := by linarith
  let κ' : ℝ := min (κ / 2) 1
  have hκ'_pos : 0 < κ' := lt_min (by linarith) zero_lt_one
  have hκ'_le1 : κ' ≤ 1 := min_le_right _ _
  have hηω_lt_κ' : η + ω < κ' := lt_min (by dsimp [η]; linarith) (by dsimp [η]; linarith)
  obtain ⟨K_off, hK_off0, hoff_save⟩ :=
    Conjectures.Goldbach.AlpogeWangLowFareyOffcenterSaving κ' η ω 5
      hκ'_pos hκ'_le1 hη_pos.le hω.le hηω_lt_κ' (by norm_num)
      (fun k => (hi - lo) * M k) (fun k => mul_nonneg (by linarith) (hM k))
  have hη_sub_ω : 0 < η - ω := by dsimp [η]; linarith
  let k_tail : ℕ := max 1 (Nat.ceil (3 / (η - ω)))
  have hk_tail1 : 1 ≤ k_tail := le_max_left 1 _
  have hk_tail_mul : 3 ≤ (k_tail : ℝ) * (η - ω) := by
    have h1 : 3 / (η - ω) ≤ (k_tail : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    exact (div_le_iff₀ hη_sub_ω).mp h1
  -- Seven power-threshold cutoffs depending only on `κ, ρ, ν`
  obtain ⟨X₁, hX₁2, hX₁⟩ := exists_rpow_ge (α := κ / 2) (B := 2) (by linarith) (by norm_num)
  obtain ⟨X₂, hX₂2, hX₂⟩ := exists_rpow_ge (α := 5 * κ / 6) (B := 4) (by linarith) (by norm_num)
  obtain ⟨X₃, hX₃2, hX₃⟩ := exists_rpow_ge (α := ν) (B := 2) hν (by norm_num)
  obtain ⟨X₄, hX₄2, hX₄⟩ := exists_rpow_ge (α := η) (B := 2) hη_pos (by norm_num)
  obtain ⟨X₅, hX₅2, hX₅⟩ := exists_rpow_ge (α := 1 - 3 * η) (B := 4) (by linarith) (by norm_num)
  obtain ⟨X₆, hX₆2, hX₆⟩ := exists_rpow_ge (α := 1 / 2 - 2 * η) (B := 4) (by linarith) (by norm_num)
  obtain ⟨X₇, hX₇2, hX₇⟩ := exists_rpow_ge (α := ρ - 2 * η) (B := 3) (by dsimp [η]; linarith) (by norm_num)
  let X₀ : ℝ := max X₁ (max X₂ (max X₃ (max X₄ (max X₅ (max X₆ X₇)))))
  have hX₀2 : 2 ≤ X₀ := hX₁2.trans (le_max_left _ _)
  -- Explicit nonnegative constants for small `X` and the four large-`X` errors
  let B_small : ℝ := (hi * X₀) * (2 * X₀) * (A * X₀ ^ τ) * M 0
  let C_small : ℝ := B_small ^ 2
  let H_hi : ℝ := max 1 hi
  have hH_hi1 : 1 ≤ H_hi := le_max_left 1 hi
  have hhi_le_H : hi ≤ H_hi := le_max_right 1 hi
  let M_corr : ℝ := (hi - lo) * (M 0) ^ 2
  have hM_corr0 : 0 ≤ M_corr := mul_nonneg (by linarith) (sq_nonneg _)
  let C_diag : ℝ :=
    4 * hi * C_div ^ 2 * H_hi ^ (2 * τ) * A ^ 2 * (M 0) ^ 2 +
    M_corr * (8 * (1 + 1 / τ) + 2) * A ^ 2
  let C_gcd : ℝ :=
    8 * hi * C_div ^ 3 * H_hi ^ (2 * τ) * A ^ 2 * (M 0) ^ 2 +
    24 * M_corr * A ^ 2 * C_div
  let C_den : ℝ := 16 * M_corr * A ^ 2 * C_div ^ 2
  let C_arc : ℝ :=
    16 * A ^ 2 * K_off * (hi - lo) * M 0 +
    8 * A ^ 2 * K_off ^ 2 +
    8 * A ^ 2 * ((hi - lo) * M k_tail) ^ 2
  let C : ℝ := max C_small (C_diag + C_gcd + C_den + C_arc)
  have hC0 : 0 ≤ C := (sq_nonneg B_small).trans (le_max_left _ _)
  refine ⟨C, hC0, ?_⟩
  intro X D ψ γ w b q hX2 hD1 hDX hψ hsupp hderiv hb_meas hq_meas happrox hw N S Dset W mass T corr residual P high hγ hW_nn hw0
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hmass_nn : 0 ≤ mass := Finset.sum_nonneg fun f _ => (hw f).1
  have hψ_bd0 : ∀ x : ℝ, |ψ x| ≤ M 0 := by
    intro x
    have h0 := hderiv 0 x
    simpa [iteratedDeriv_zero] using h0
  -- Continuity of `W`, `T`, and measurability of `high`
  have hW_cont : Continuous W := by
    dsimp only [W]
    refine Complex.continuous_re.comp (continuous_finset_sum' S _ fun f _ => ?_)
    exact continuous_const.mul
      (continuous_cexp_ofReal_mul_I (continuous_const.mul (continuous_const.mul continuous_id)))
  have hT_cont : Continuous T := by
    dsimp only [T]
    refine continuous_finset_sum' N _ fun n _ => ?_
    exact continuous_const.mul
      (continuous_cexp_ofReal_mul_I (continuous_const.mul (continuous_const.mul continuous_id)))
  have hf_cont : Continuous (fun α : ℝ => W α * ‖T α‖ ^ 2) := hW_cont.mul (hT_cont.norm.pow 2)
  have hf_nn : ∀ α : ℝ, 0 ≤ W α * ‖T α‖ ^ 2 := fun α => mul_nonneg (hW_nn α) (sq_nonneg _)
  have hhigh_meas : MeasurableSet high := by
    have hq_r : Measurable (fun α : ℝ => (q α : ℝ)) := measurable_from_top.comp hq_meas
    have hb_r : Measurable (fun α : ℝ => (b α : ℝ)) := measurable_from_top.comp hb_meas
    have hval : Measurable (fun α : ℝ => (q α : ℝ) * (1 + X * |α - (b α : ℝ) / (q α : ℝ)|)) :=
      hq_r.mul (measurable_const.add (measurable_const.mul
        ((measurable_id.sub (hb_r.div hq_r)).abs)))
    exact measurableSet_Icc.inter (measurableSet_le measurable_const hval)
  -- Split into small `X < X₀` vs large `X₀ ≤ X`
  by_cases hX_large : X₀ ≤ X
  · -- LARGE `X ≥ X₀` CASE
    -- Extract all 7 threshold inequalities
    have hX_1 : 2 ≤ X ^ (κ / 2) := hX₁ X ((le_max_left _ _).trans hX_large)
    have hX_2 : 4 ≤ X ^ (5 * κ / 6) := hX₂ X (((le_max_left _ _).trans (le_max_right _ _)).trans hX_large)
    have hX_3 : 2 ≤ X ^ ν := hX₃ X (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX_large)
    have hX_4 : 2 ≤ X ^ η := hX₄ X (((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hX_large)
    have hX_5 : 4 ≤ X ^ (1 - 3 * η) := hX₅ X (((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hX_large)
    have hX_6 : 4 ≤ X ^ (1 / 2 - 2 * η) := hX₆ X (((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hX_large)
    have hX_7 : 3 ≤ X ^ (ρ - 2 * η) := hX₇ X (((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hX_large)
    -- Deduce `κ ≤ 1` from `1 ≤ D ≤ X^(1 - κ)` and `2 ≤ X`, hence `κ' = κ / 2`
    have hκ_le1 : κ ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h1 : X ^ (1 - κ) < X ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
      rw [Real.rpow_zero] at h1
      linarith
    have hκ'_eq : κ' = κ / 2 := min_eq_left (by linarith)
    -- Parameters `K`, `Q₀`, `r`, `T_div`, `B_γ`, `z_q`
    let K : ℕ := ⌊X ^ ν⌋₊
    let Q₀ : ℕ := ⌊X ^ η⌋₊
    let r : ℝ := X ^ (η - 1)
    let T_div : ℕ := ⌈C_div * (H_hi * X) ^ τ⌉₊
    let B_γ : ℝ := A * X ^ τ
    let z_q : ℕ → ℂ := fun q => ∑ d ∈ Dset.filter (q ∣ ·), γ d / (d : ℂ)
    have hK_pos : 0 < K := Nat.floor_pos.mpr (by linarith)
    have hK_ge : X ^ ν / 2 ≤ (K : ℝ) := by
      have h1 : X ^ ν < (K : ℝ) + 1 := Nat.lt_floor_add_one (X ^ ν)
      linarith
    have hQ0_ge1 : 1 ≤ Q₀ := Nat.floor_pos.mpr (by linarith)
    have hQ0_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ0_ge1
    have hQ0_le : (Q₀ : ℝ) ≤ X ^ η := Nat.floor_le (Real.rpow_nonneg hX0.le _)
    have hQ0_ge : X ^ η / 2 ≤ (Q₀ : ℝ) := by
      have h1 : X ^ η < (Q₀ : ℝ) + 1 := Nat.lt_floor_add_one (X ^ η)
      linarith
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hX0 _
    have hBγ_nn : 0 ≤ B_γ := mul_nonneg hA (Real.rpow_nonneg hX0.le _)
    have hT_div_bound : ∀ n ∈ N, n.divisors.card ≤ T_div := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_le : (n : ℝ) ≤ H_hi * X := by
        have h1 : (n : ℝ) ≤ (⌊hi * X⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        have h2 : (⌊hi * X⌋₊ : ℝ) ≤ hi * X := Nat.floor_le (by positivity)
        have h3 : hi * X ≤ H_hi * X := mul_le_mul_of_nonneg_right hhi_le_H hX0.le
        linarith
      have h1 := hdiv n hn1
      have h2 : (n : ℝ) ^ τ ≤ (H_hi * X) ^ τ := Real.rpow_le_rpow (by positivity) hn_le hτ_pos.le
      have h3 : (n.divisors.card : ℝ) ≤ C_div * (H_hi * X) ^ τ :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hC_div0)
      exact_mod_cast h3.trans (Nat.le_ceil _)
    have hT_div_le : (T_div : ℝ) ≤ 2 * C_div * H_hi ^ τ * X ^ τ := by
      have hge1 : 1 ≤ C_div * (H_hi * X) ^ τ := by
        have h1 : (1 : ℝ) ≤ H_hi * X := one_le_mul_of_one_le_of_one_le hH_hi1 hX1
        have h2 : (1 : ℝ) ≤ (H_hi * X) ^ τ := Real.one_le_rpow h1 hτ_pos.le
        exact one_le_mul_of_one_le_of_one_le hC_div1 h2
      have hlt : (T_div : ℝ) < C_div * (H_hi * X) ^ τ + 1 :=
        Nat.ceil_lt_add_one (by linarith only [hge1])
      rw [Real.mul_rpow (by linarith only [hH_hi1] : 0 ≤ H_hi) hX0.le] at hlt hge1
      linarith only [hlt, hge1]
    have hcorr_bd : ∀ f : ℤ, |corr f| ≤ M_corr := fun f =>
      abs_corr_le hlo_hi (hM 0) hψ.continuous hsupp hψ_bd0 f
    have hdiv_f : ∀ f ∈ S.erase 0, (f.natAbs.divisors.card : ℝ) ≤ C_div * X ^ τ := by
      intro f hf
      have hf_ne : f ≠ 0 := (Finset.mem_erase.mp hf).1
      have hf_mem : f ∈ S := (Finset.mem_erase.mp hf).2
      have hf0_pos : 1 ≤ f.natAbs := Int.natAbs_pos.mpr hf_ne
      have hf0_le : (f.natAbs : ℝ) ≤ X := by
        have hS := Finset.mem_Icc.mp hf_mem
        have habs : (f.natAbs : ℤ) ≤ Int.floor X := by
          rw [Int.natCast_natAbs]; exact abs_le.mpr hS
        have hfl : (Int.floor X : ℝ) ≤ X := Int.floor_le X
        have habs_r : (f.natAbs : ℝ) ≤ (Int.floor X : ℝ) := by
          have h1 : ((f.natAbs : ℤ) : ℝ) ≤ (Int.floor X : ℝ) := Int.cast_le.mpr habs
          rwa [Int.cast_natCast] at h1
        linarith only [habs_r, hfl]
      exact (hdiv f.natAbs hf0_pos).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hf0_le hτ_pos.le) hC_div0)
    -- Step 1: Major arc set `L`, disjointness from `high`, and `|∫_L U - Z| ≤ eArc`
    have hr_sep : 2 * r < 1 / (Q₀ : ℝ) ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hQ0_pos)]
      have h1 : 2 * r * (Q₀ : ℝ) ^ 2 ≤ 2 * X ^ (η - 1) * (X ^ η) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ0_pos.le hQ0_le 2) (by positivity)
      have h2 : X ^ (η - 1) * (X ^ η) ^ 2 = X ^ (-(1 - 3 * η)) := by
        rw [← Real.rpow_natCast (X ^ η) 2, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
        congr 1; push_cast; ring
      have h3 : X ^ (-(1 - 3 * η)) ≤ 1 / 4 := by
        rw [Real.rpow_neg hX0.le, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) hX_5
      linarith only [h1, h2, h3]
    have hwide_sep : 2 * (Q₀ : ℝ) / Real.sqrt X + (Q₀ : ℝ) * Real.sqrt X * r < 1 := by
      have hsqrt_eq : Real.sqrt X = X ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow X
      have h1 : 2 * (Q₀ : ℝ) / Real.sqrt X ≤ 2 * X ^ (-(1 / 2 - 2 * η)) := by
        have ha1 : (Q₀ : ℝ) / Real.sqrt X ≤ X ^ η / X ^ ((1 : ℝ) / 2) := by
          rw [hsqrt_eq]; exact div_le_div_of_nonneg_right hQ0_le (Real.rpow_nonneg hX0.le _)
        have ha2 : X ^ η / X ^ ((1 : ℝ) / 2) = X ^ (η - 1 / 2) := (Real.rpow_sub hX0 _ _).symm
        have ha3 : X ^ (η - 1 / 2) ≤ X ^ (-(1 / 2 - 2 * η)) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hη_pos])
        rw [mul_div_assoc]
        linarith only [ha1, ha2, ha3]
      have h2 : (Q₀ : ℝ) * Real.sqrt X * r ≤ X ^ (-(1 / 2 - 2 * η)) := by
        have hb1 : (Q₀ : ℝ) * Real.sqrt X * r ≤ X ^ η * X ^ ((1 : ℝ) / 2) * X ^ (η - 1) := by
          rw [hsqrt_eq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hQ0_le (Real.rpow_nonneg hX0.le _)) hr_pos.le
        have hb2 : X ^ η * X ^ ((1 : ℝ) / 2) * X ^ (η - 1) = X ^ (-(1 / 2 - 2 * η)) := by
          rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; congr 1; ring
        linarith only [hb1, hb2]
      have h3 : X ^ (-(1 / 2 - 2 * η)) ≤ 1 / 4 := by
        rw [Real.rpow_neg hX0.le, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) hX_6
      linarith only [h1, h2, h3]
    have hwide_H : (Q₀ : ℝ) * (1 + X * r) < X ^ ρ := by
      have hXr : X * r = X ^ η := by
        dsimp only [r]
        rw [rpow_one_mul hX0]; congr 1; ring
      have h1 : (Q₀ : ℝ) * (1 + X * r) ≤ 2 * X ^ (2 * η) := by
        rw [hXr]
        have h2 : (Q₀ : ℝ) * (1 + X ^ η) ≤ X ^ η * (X ^ η + X ^ η) :=
          mul_le_mul hQ0_le (by linarith only [hX_4]) (by positivity) (Real.rpow_nonneg hX0.le _)
        have h3 : X ^ η * (X ^ η + X ^ η) = 2 * X ^ (2 * η) := by
          have hsq : X ^ η * X ^ η = X ^ (2 * η) := by rw [← Real.rpow_add hX0]; congr 1; ring
          calc X ^ η * (X ^ η + X ^ η) = 2 * (X ^ η * X ^ η) := by ring
          _ = 2 * X ^ (2 * η) := by rw [hsq]
        linarith only [h2, h3]
      have h2 : 3 * X ^ (2 * η) ≤ X ^ ρ := by
        have h3 : X ^ (ρ - 2 * η) * X ^ (2 * η) = X ^ ρ := by
          rw [← Real.rpow_add hX0]; congr 1; ring
        have h4 := mul_le_mul_of_nonneg_right hX_7 (Real.rpow_nonneg hX0.le (2 * η))
        linarith only [h3, h4]
      have hpos : 0 < X ^ (2 * η) := Real.rpow_pos_of_pos hX0 _
      linarith only [h1, h2, hpos]
    -- Check `OffcenterSaving` + `FT_sq_tail_bound` parameters for `major_arc_set_and_integral`
    let ψC : ℝ → ℂ := fun x => (ψ x : ℂ)
    have hFT_tail := FT_sq_tail_bound hlo_hi hX0 hr_pos hψ hsupp hderiv k_tail hk_tail1
    let H_arc : ℝ := 2 * A * (hi - lo) * M 0 * X ^ (1 + τ)
    let E_arc : ℝ := 2 * A * K_off * X ^ (-(3 : ℝ))
    let R_arc : ℝ := 8 * A ^ 2 * ((hi - lo) * M k_tail) ^ 2 * X ^ (-(2 : ℝ))
    have hH_arc0 : 0 ≤ H_arc := by
      have : 0 ≤ hi - lo := by linarith only [hlo_hi]
      have : 0 ≤ M 0 := hM 0
      positivity
    have hE_arc0 : 0 ≤ E_arc := by positivity
    have hR_arc0 : 0 ≤ R_arc := by positivity
    have harc_bounds : ∀ q₀ ∈ Finset.Icc 1 Q₀, ∀ b₀ ∈ reduced q₀, ∀ β ∈ Set.Icc (-r) r,
        ‖z_q q₀ * (X : ℂ) * FT ψC (-X * β)‖ ≤ H_arc ∧
        ‖T ((b₀ : ℝ) / (q₀ : ℝ) + β) - z_q q₀ * (X : ℂ) * FT ψC (-X * β)‖ ≤ E_arc := by
      intro q₀ hq₀ b₀ hb₀ β hβ
      have hq₀1 : 1 ≤ q₀ := (Finset.mem_Icc.mp hq₀).1
      have hq₀Q : q₀ ≤ Q₀ := (Finset.mem_Icc.mp hq₀).2
      have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀1
      have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀1
      have hq₀_le : (q₀ : ℝ) ≤ X ^ η := (by exact_mod_cast hq₀Q : (q₀ : ℝ) ≤ (Q₀ : ℝ)).trans hQ0_le
      have hβ_abs : |β| ≤ r := abs_le.mpr hβ
      constructor
      · have hz_le : ‖z_q q₀‖ ≤ 2 * B_γ / (q₀ : ℝ) := norm_zq_le hD1 hBγ_nn hγ q₀ hq₀1
        have hz_le1 : ‖z_q q₀‖ ≤ 2 * B_γ :=
          hz_le.trans (div_le_self (by positivity) hq₀_ge1)
        have hFT_le : ‖FT ψC (-X * β)‖ ≤ (hi - lo) * M 0 := by
          have hsuppC : Function.support ψC ⊆ Set.Icc lo hi := fun x hx =>
            hsupp (Function.mem_support.mpr fun h0 => hx (by simp [ψC, h0]))
          exact norm_FT_Icc_le hlo_hi (Complex.continuous_ofReal.comp hψ.continuous) hsuppC
            (fun x => by simpa [ψC] using hψ_bd0 x) (-X * β)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hX0.le]
        have hmul1 : ‖z_q q₀‖ * X ≤ 2 * B_γ * X :=
          mul_le_mul_of_nonneg_right hz_le1 hX0.le
        have hmul2 := mul_le_mul hmul1 hFT_le (norm_nonneg _) (by positivity)
        have hexp : 2 * B_γ * X * ((hi - lo) * M 0) = H_arc := by
          dsimp only [B_γ, H_arc]
          have hXpow : X ^ τ * X = X ^ (1 + τ) := by
            rw [rpow_mul_one hX0]; congr 1; ring
          calc
            2 * (A * X ^ τ) * X * ((hi - lo) * M 0)
                = 2 * A * (hi - lo) * M 0 * (X ^ τ * X) := by ring
            _ = 2 * A * (hi - lo) * M 0 * X ^ (1 + τ) := by rw [hXpow]
        linarith only [hmul2, hexp]
      · have hoff_d : ∀ d ∈ Dset,
            let tail := fun ell : ℤ =>
              if ell * (q₀ : ℤ) = (b₀ : ℤ) * (d : ℤ) then 0
              else ‖FT ψC (X * ((ell : ℝ) / (d : ℝ) - (b₀ : ℝ) / (q₀ : ℝ) - β))‖
            Summable tail ∧ (X / (d : ℝ)) * (∑' ell : ℤ, tail ell) ≤ K_off * X ^ (-(5 : ℝ)) := by
          intro d hd
          have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          have hd_le_2D : (d : ℝ) ≤ 2 * D :=
            (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2 : (d : ℝ) ≤ (⌊2 * D⌋₊ : ℝ)).trans
              (Nat.floor_le (by positivity))
          have hd_le_X : (d : ℝ) ≤ X ^ (1 - κ') := by
            rw [hκ'_eq]
            have h1 : 2 * D ≤ 2 * X ^ (1 - κ) := by linarith only [hDX]
            have h2 : 2 * X ^ (1 - κ) ≤ X ^ (κ / 2) * X ^ (1 - κ) :=
              mul_le_mul_of_nonneg_right hX_1 (Real.rpow_nonneg hX0.le _)
            have h3 : X ^ (κ / 2) * X ^ (1 - κ) = X ^ (1 - κ / 2) := by
              rw [← Real.rpow_add hX0]; congr 1; ring
            linarith only [hd_le_2D, h1, h2, h3]
          have hβ_le_dq : |β| ≤ 1 / (2 * (d : ℝ) * (q₀ : ℝ)) := by
            refine hβ_abs.trans ?_
            rw [le_div_iff₀ (by positivity)]
            have h1 : r * (2 * (d : ℝ) * (q₀ : ℝ)) ≤ X ^ (η - 1) * (2 * (2 * X ^ (1 - κ)) * X ^ η) := by
              have hdq : 2 * (d : ℝ) * (q₀ : ℝ) ≤ 2 * (2 * X ^ (1 - κ)) * X ^ η :=
                mul_le_mul (by linarith only [hd_le_2D, hDX]) hq₀_le hq₀_pos.le (by positivity)
              exact mul_le_mul_of_nonneg_left hdq hr_pos.le
            have h2 : X ^ (η - 1) * (2 * (2 * X ^ (1 - κ)) * X ^ η) = 4 * X ^ (2 * η - κ) := by
              have hpow : X ^ (η - 1) * X ^ (1 - κ) * X ^ η = X ^ (2 * η - κ) := by
                rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; congr 1; ring
              calc X ^ (η - 1) * (2 * (2 * X ^ (1 - κ)) * X ^ η)
                  = 4 * (X ^ (η - 1) * X ^ (1 - κ) * X ^ η) := by ring
              _ = 4 * X ^ (2 * η - κ) := by rw [hpow]
            have h3 : X ^ (2 * η - κ) ≤ X ^ (-(5 * κ / 6)) :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp [η]; linarith only [hρ_κ])
            have h4 : X ^ (-(5 * κ / 6)) ≤ 1 / 4 := by
              rw [Real.rpow_neg hX0.le, ← one_div]
              exact one_div_le_one_div_of_le (by norm_num) hX_2
            linarith only [h1, h2, h3, h4]
          exact hoff_save X (FT ψC) (b₀ : ℤ) d q₀ β hX2 hd_pos hq₀1 hd_le_X hq₀_le hβ_le_dq
            (fun k t ht => FT_ofReal_decay hlo_hi hX0 hψ hsupp hderiv k t ht)
        have hpois := major_arc_poisson_approx hX2 hlo hlo_hi hD1 hBγ_nn hK_off0
          hψ hsupp hγ q₀ b₀ β hq₀1 hb₀ hoff_d
        have hDX_le : D ≤ X := by
          have h1 : X ^ (1 - κ) ≤ X ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hκ])
          rw [Real.rpow_one] at h1
          linarith only [hDX, h1]
        have hbound : 2 * D * B_γ * (K_off * X ^ (-(5 : ℝ))) ≤ E_arc := by
          dsimp only [B_γ, E_arc]
          have h1 : 2 * D * (A * X ^ τ) * (K_off * X ^ (-(5 : ℝ))) ≤
              2 * X * (A * X ^ τ) * (K_off * X ^ (-(5 : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith only [hDX_le]) (by positivity)) (by positivity)
          have h2 : 2 * X * (A * X ^ τ) * (K_off * X ^ (-(5 : ℝ))) =
              2 * A * K_off * X ^ (τ - 4) := by
            have hpow : X * X ^ τ * X ^ (-(5 : ℝ)) = X ^ (τ - 4) := by
              rw [rpow_one_mul hX0, ← Real.rpow_add hX0]; congr 1; ring
            calc
              2 * X * (A * X ^ τ) * (K_off * X ^ (-(5 : ℝ)))
                  = 2 * A * K_off * (X * X ^ τ * X ^ (-(5 : ℝ))) := by ring
              _ = 2 * A * K_off * X ^ (τ - 4) := by rw [hpow]
          have h3 : X ^ (τ - 4) ≤ X ^ (-(3 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hτ_lt1])
          have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * A * K_off)
          linarith only [h1, h2, h4]
        exact hpois.trans hbound
    have htail_bounds : ∀ q₀ ∈ Finset.Icc 1 Q₀,
        (∫ β in (Set.Icc (-r) r)ᶜ, ‖z_q q₀ * (X : ℂ) * FT ψC (-X * β)‖ ^ 2) ≤ R_arc := by
      intro q₀ hq₀
      have hq₀1 : 1 ≤ q₀ := (Finset.mem_Icc.mp hq₀).1
      have hz_le1 : ‖z_q q₀‖ ≤ 2 * B_γ :=
        (norm_zq_le hD1 hBγ_nn hγ q₀ hq₀1).trans
          (div_le_self (by positivity) (by exact_mod_cast hq₀1))
      have heq_fn : (fun β : ℝ => ‖z_q q₀ * (X : ℂ) * FT ψC (-X * β)‖ ^ 2) =
          fun β : ℝ => ‖z_q q₀‖ ^ 2 * (X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2) := by
        ext β; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hX0.le]; ring
      rw [heq_fn, integral_const_mul]
      have hzsq : ‖z_q q₀‖ ^ 2 ≤ 4 * A ^ 2 * X ^ (2 * τ) := by
        have h1 : ‖z_q q₀‖ ^ 2 ≤ (2 * B_γ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_le1 2
        have h2 : (2 * B_γ) ^ 2 = 4 * A ^ 2 * X ^ (2 * τ) := by
          dsimp only [B_γ]
          have hpow : (X ^ τ) ^ 2 = X ^ (2 * τ) := by
            rw [← Real.rpow_natCast (X ^ τ) 2, ← Real.rpow_mul hX0.le]; push_cast; ring_nf
          calc
            (2 * (A * X ^ τ)) ^ 2 = 4 * A ^ 2 * (X ^ τ) ^ 2 := by ring
            _ = 4 * A ^ 2 * X ^ (2 * τ) := by rw [hpow]
        linarith only [h1, h2]
      have hpow_tail :
          X ^ 2 * (X ^ ω / X) ^ (2 * k_tail) * r ^ (1 - (2 * k_tail : ℝ)) =
          X ^ (1 + η - 2 * (k_tail : ℝ) * (η - ω)) := by
        dsimp only [r]
        rw [rpow_div_one hX0, ← Real.rpow_natCast X 2, ← Real.rpow_natCast (X ^ (ω - 1)) (2 * k_tail),
          ← Real.rpow_mul hX0.le, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
        congr 1; push_cast; ring
      have htail_le : (∫ β in (Set.Icc (-r) r)ᶜ, X ^ 2 * ‖FT ψC (-X * β)‖ ^ 2) ≤
          2 * ((hi - lo) * M k_tail) ^ 2 * X ^ (1 + η - 2 * (k_tail : ℝ) * (η - ω)) := by
        have h1 := hFT_tail.2
        rw [mul_assoc (2 * ((hi - lo) * M k_tail) ^ 2), mul_assoc (2 * ((hi - lo) * M k_tail) ^ 2),
          hpow_tail] at h1
        exact h1
      have hprod := mul_le_mul hzsq htail_le
        (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
      have hexp_le : X ^ (2 * τ) * X ^ (1 + η - 2 * (k_tail : ℝ) * (η - ω)) ≤ X ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add hX0]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hτ_lt1, hη_ub, hk_tail_mul])
      have hfin : (4 * A ^ 2 * X ^ (2 * τ)) *
          (2 * ((hi - lo) * M k_tail) ^ 2 * X ^ (1 + η - 2 * (k_tail : ℝ) * (η - ω))) ≤ R_arc := by
        dsimp only [R_arc]
        have h1 : (4 * A ^ 2 * X ^ (2 * τ)) *
            (2 * ((hi - lo) * M k_tail) ^ 2 * X ^ (1 + η - 2 * (k_tail : ℝ) * (η - ω))) =
            8 * A ^ 2 * ((hi - lo) * M k_tail) ^ 2 *
              (X ^ (2 * τ) * X ^ (1 + η - 2 * (k_tail : ℝ) * (η - ω))) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      exact hprod.trans hfin
    have hψ_cs : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
    let c_coef : ℕ → ℂ := fun n => (∑ d ∈ Dset.filter (fun d => d ∣ n), γ d) * (ψ ((n : ℝ) / X) : ℂ)
    obtain ⟨hL_meas, hL_sub, hL_err⟩ :=
      major_arc_set_and_integral hX0 hr_pos hH_arc0 hE_arc0 hR_arc0 Q₀ hQ0_ge1 hr_sep
        N c_coef w hw hψ hψ_cs z_q hW_nn hFT_tail.1 harc_bounds htail_bounds
    let L : Set ℝ := Set.Icc (0 : ℝ) r ∪ Set.Icc (1 - r) 1 ∪
      ⋃ p ∈ (Finset.Icc 2 Q₀).sigma reduced,
        Set.Icc ((p.2 : ℝ) / (p.1 : ℝ) - r) ((p.2 : ℝ) / (p.1 : ℝ) + r)
    let Z : ℝ := (∑ f ∈ S, (w f : ℂ) * ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
      (∑ q ∈ Finset.Icc 1 Q₀, ramanujan q f * (‖z_q q‖ ^ 2 : ℂ))).re
    have hL_disj : Disjoint L high :=
      major_arc_disjoint_high hr_pos hX2 Q₀ hQ0_ge1 hwide_sep hwide_H b q happrox
    -- Step 2: Total decomposition via `large_X_total_decomp`
    let diag_N : ℝ := w 0 * ∑ n ∈ N, ‖c_coef n‖ ^ 2
    let Z0 : ℝ := w 0 * (X * corr 0) * ∑ q ∈ Finset.Icc 1 Q₀, (q.totient : ℝ) * ‖z_q q‖ ^ 2
    let rDiag : ℝ := diag_N - Z0
    let disp_large : ℂ := ∑ f ∈ S.erase 0, (w f : ℂ) *
      ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
        γ d₁ * star (γ d₂) *
          ((∑ n ∈ N.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ) + f),
            ψ ((n : ℝ) / X) * ψ (((n : ℝ) + (f : ℝ)) / X) : ℝ) : ℂ)
    let zmode_large : ℂ := ∑ f ∈ S.erase 0, (w f : ℂ) * ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
      ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter (fun d => K < Nat.gcd d₁ d ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
        ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ) * (d₂ : ℂ))) * γ d₁ * star (γ d₂)
    let rGcd : ℝ := (disp_large - zmode_large).re
    let den_tail : ℂ := ∑ f ∈ S.erase 0, (w f : ℂ) * ((X : ℂ) * ((corr f : ℝ) : ℂ)) *
      ∑ q ∈ Finset.Ioc Q₀ ⌊2 * D⌋₊, ramanujan q f * (‖z_q q‖ ^ 2 : ℂ)
    let rDen : ℝ := den_tail.re
    have htotal_decomp : (∫ α in Set.Icc (0 : ℝ) 1, W α * ‖T α‖ ^ 2) =
        Z + P.re + rDiag + rGcd + rDen :=
      large_X_total_decomp hX0 hlo hD1 hsupp γ w (fun f => (hw f).2) Q₀
    -- Step 3: Four modular error bounds
    have hrDiag_le : |rDiag| ≤ C_diag * mass * X ^ (1 - τ) :=
      large_X_rDiag_bound hX1 hD1 (by linarith only [hη_ub]) hτ_pos (by linarith only [hτ_a, ha])
        hA hhi_pos hH_hi1 (hM 0) hM_corr0 hC_div0 hmass_nn (hw 0).1 hw0 (hcorr_bd 0)
        Q₀ T_div hQ0_ge1 hQ0_le hT_div_le hψ_bd0 hγ hT_div_bound
    have hrGcd_le : |rGcd| ≤ C_gcd * mass * X ^ (1 - τ) :=
      large_X_rGcd_bound hX1 hD1 hτ_pos (by linarith only [hτ_ν, hν])
        hA hlo hhi_pos hH_hi1 (hM 0) hM_corr0 hC_div0 K T_div hK_pos hK_ge hT_div_le
        hsupp hψ_bd0 hγ w (fun f => (hw f).1) hT_div_bound hcorr_bd hdiv_f
    have hrDen_le : |rDen| ≤ C_den * mass * X ^ (1 - τ) :=
      large_X_rDen_bound hX1 hD1 (by dsimp [η]; linarith only [hτ_ρ, hρ])
        hA hM_corr0 hC_div0 Q₀ hQ0_ge1 hQ0_ge corr hcorr_bd hγ w (fun f => (hw f).1) hdiv_f
    have heArc_le : (Q₀ : ℝ) ^ 2 * mass * (2 * r * E_arc * (2 * H_arc + E_arc) + R_arc) ≤
        C_arc * mass * X ^ (1 - τ) :=
      large_X_arc_error_bound hX1 hη_ub hτ_lt1 hA hlo_hi (hM 0) hK_off0 hmass_nn Q₀ hQ0_le
    -- Step 4: Apply `AlpogeWangLowFareyZeroModeSubtraction`!
    let U : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun α => W α * ‖T α‖ ^ 2)
    have hU_int : Integrable U :=
      (integrable_indicator_iff measurableSet_Icc).mpr hf_cont.continuousOn.integrableOn_Icc
    have hU_nn : ∀ x : ℝ, 0 ≤ U x := fun x => by
      dsimp only [U]
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx]; exact hf_nn x
      · rw [Set.indicator_of_notMem hx]
    have hU_total : (∫ x : ℝ, U x) = Z + P.re + rDiag + rGcd + rDen := by
      dsimp only [U]
      rw [integral_indicator measurableSet_Icc]
      exact htotal_decomp
    have hU_L : (∫ x in L, U x) = ∫ α in L, W α * ‖T α‖ ^ 2 :=
      setIntegral_congr_fun hL_meas fun α hα => Set.indicator_of_mem (hL_sub hα) _
    have hU_high : (∫ x in high, U x) = ∫ α in high, W α * ‖T α‖ ^ 2 :=
      setIntegral_congr_fun hhigh_meas fun α hα => Set.indicator_of_mem hα.1 _
    have hsub := Conjectures.Goldbach.AlpogeWangLowFareyZeroModeSubtraction
      U L high Z P.re rDiag rGcd rDen
      (C_diag * mass * X ^ (1 - τ)) (C_gcd * mass * X ^ (1 - τ))
      (C_den * mass * X ^ (1 - τ)) (C_arc * mass * X ^ (1 - τ))
      hL_meas hhigh_meas hL_disj hU_int hU_nn hU_total
      hrDiag_le hrGcd_le hrDen_le (by rw [hU_L]; exact hL_err.trans heArc_le)
    rw [hU_high] at hsub
    refine ⟨hsub.1, ?_⟩
    have hPre : |P.re| ≤ ‖P‖ := Complex.abs_re_le_norm P
    have hC_ge : C_diag + C_gcd + C_den + C_arc ≤ C := le_max_right _ _
    have hsum_err :
        C_diag * mass * X ^ (1 - τ) + C_gcd * mass * X ^ (1 - τ) +
        C_den * mass * X ^ (1 - τ) + C_arc * mass * X ^ (1 - τ) ≤
        C * mass * X ^ (1 - τ) := by
      have heq : C_diag * mass * X ^ (1 - τ) + C_gcd * mass * X ^ (1 - τ) +
          C_den * mass * X ^ (1 - τ) + C_arc * mass * X ^ (1 - τ) =
          (C_diag + C_gcd + C_den + C_arc) * (mass * X ^ (1 - τ)) := by ring
      rw [heq, mul_assoc]
      exact mul_le_mul_of_nonneg_right hC_ge (mul_nonneg hmass_nn (Real.rpow_nonneg hX0.le _))
    linarith [hsub.2]
  · -- SMALL `2 ≤ X < X₀` CASE
    push Not at hX_large
    have hT_bd : ∀ α : ℝ, ‖T α‖ ≤ B_small := by
      intro α
      have hN_card : (N.card : ℝ) ≤ hi * X₀ := by
        have h1 : (N.card : ℝ) = (⌊hi * X⌋₊ : ℝ) := by simp [N, Nat.card_Icc]
        rw [h1]
        exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left hX_large.le hhi_pos.le)
      have hD_card : (Dset.card : ℝ) ≤ 2 * X₀ := by
        have h1 : Dset.card ≤ ⌊2 * D⌋₊ :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Nat.card_Icc])
        have h2 : (⌊2 * D⌋₊ : ℝ) ≤ 2 * D := Nat.floor_le (by positivity)
        have h3 : D ≤ X := hDX.trans (by
          have : X ^ (1 - κ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
          simpa using this)
        exact (by exact_mod_cast h1 : (Dset.card : ℝ) ≤ _).trans (h2.trans (by linarith))
      have hXτ_le : X ^ τ ≤ X₀ ^ τ := Real.rpow_le_rpow hX0.le hX_large.le hτ_pos.le
      have hterm : ∀ n ∈ N,
          ‖(∑ d ∈ Dset.filter (fun d => d ∣ n), γ d) * (ψ ((n : ℝ) / X) : ℂ) * e_loc ((n : ℝ) * α)‖ ≤
          (2 * X₀) * (A * X₀ ^ τ) * M 0 := by
        intro n _
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show ‖e_loc ((n : ℝ) * α)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
        have hd_sum : ‖∑ d ∈ Dset.filter (fun d => d ∣ n), γ d‖ ≤ (2 * X₀) * (A * X₀ ^ τ) := by
          calc
            ‖∑ d ∈ Dset.filter (fun d => d ∣ n), γ d‖
                ≤ ∑ d ∈ Dset.filter (fun d => d ∣ n), ‖γ d‖ := norm_sum_le _ _
            _ ≤ ∑ _d ∈ Dset.filter (fun d => d ∣ n), (A * X₀ ^ τ) := by
                apply Finset.sum_le_sum; intro d hd
                exact (hγ d (Finset.mem_filter.mp hd).1).trans
                  (mul_le_mul_of_nonneg_left hXτ_le hA)
            _ = ((Dset.filter (fun d => d ∣ n)).card : ℝ) * (A * X₀ ^ τ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * X₀) * (A * X₀ ^ τ) := by
                have hc : ((Dset.filter (fun d => d ∣ n)).card : ℝ) ≤ (Dset.card : ℝ) := by
                  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
                exact mul_le_mul_of_nonneg_right (hc.trans hD_card) (by positivity)
        exact mul_le_mul hd_sum (hψ_bd0 _) (abs_nonneg _) (by positivity)
      calc
        ‖T α‖ ≤ ∑ _n ∈ N, ((2 * X₀) * (A * X₀ ^ τ) * M 0) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
        _ = (N.card : ℝ) * ((2 * X₀) * (A * X₀ ^ τ) * M 0) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (hi * X₀) * ((2 * X₀) * (A * X₀ ^ τ) * M 0) := by
            have : 0 ≤ M 0 := hM 0
            exact mul_le_mul_of_nonneg_right hN_card (by positivity)
        _ = B_small := by dsimp only [B_small]; ring
    refine ⟨integral_nonneg hf_nn, ?_⟩
    have hpt : ∀ α ∈ Set.Icc (0 : ℝ) 1, ‖W α * ‖T α‖ ^ 2‖ ≤ mass * C_small := by
      intro α _
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn α)]
      exact mul_le_mul (W_le_mass (Int.floor X) w (fun f => (hw f).1) α)
        (pow_le_pow_left₀ (norm_nonneg _) (hT_bd α) 2) (sq_nonneg _) hmass_nn
    have hint_mono : (∫ α in high, W α * ‖T α‖ ^ 2) ≤ ∫ α in Set.Icc (0 : ℝ) 1, W α * ‖T α‖ ^ 2 :=
      setIntegral_mono_set hf_cont.continuousOn.integrableOn_Icc
        (Filter.Eventually.of_forall hf_nn) (Filter.Eventually.of_forall fun α hα => hα.1)
    have hbd_Icc : (∫ α in Set.Icc (0 : ℝ) 1, W α * ‖T α‖ ^ 2) ≤ mass * C_small := by
      have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (show volume (Set.Icc (0 : ℝ) 1) < ⊤ from measure_Icc_lt_top) hpt
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hf_nn), Real.volume_real_Icc] at hb
      norm_num at hb
      exact hb
    have hX_pow : 1 ≤ X ^ (1 - τ) := Real.one_le_rpow hX1 (by linarith)
    have hC_ge : C_small ≤ C := le_max_left _ _
    have hfin : mass * C_small ≤ C * mass * X ^ (1 - τ) := by
      calc
        mass * C_small = C_small * mass * 1 := by ring
        _ ≤ C * mass * X ^ (1 - τ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC_ge hmass_nn) hX_pow zero_le_one (by positivity)
    linarith [norm_nonneg P]
