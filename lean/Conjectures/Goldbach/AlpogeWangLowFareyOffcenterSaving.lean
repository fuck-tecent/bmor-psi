import Mathlib
import Conjectures.Goldbach.AlpogeWangLowFareyNoncentralSpacing
import Conjectures.Goldbach.AlpogeWangLowFareyFourierLatticeTail

theorem Conjectures.Goldbach.AlpogeWangLowFareyOffcenterSaving : (by
  classical
  exact
    ∀ (κ ν ω B : ℝ), 0 < κ → κ ≤ 1 → 0 ≤ ν → 0 ≤ ω → ν + ω < κ → 0 < B →
      ∀ C : ℕ → ℝ, (∀ k : ℕ, 0 ≤ C k) →
        ∃ K : ℝ, 0 ≤ K ∧
          ∀ (X : ℝ) (F : ℝ → ℂ) (b : ℤ) (d q : ℕ) (β : ℝ),
            2 ≤ X → 0 < d → 0 < q →
            (d : ℝ) ≤ X^(1-κ) → (q : ℝ) ≤ X^ν →
            |β| ≤ 1 / (2 * (d : ℝ) * (q : ℝ)) →
            (∀ (k : ℕ) (t : ℝ), t ≠ 0 → ‖F t‖ ≤ C k * (X^ω / |t|)^k) →
            let tail := fun ell : ℤ =>
              if ell * (q : ℤ) = b * (d : ℤ) then 0
              else ‖F (X * ((ell : ℝ) / d - (b : ℝ) / q - β))‖
            Summable tail ∧ (X / (d : ℝ)) * (∑' ell : ℤ, tail ell) ≤ K * X^(-B)) := by
  classical
  intro κ ν ω B _ _ _ _ hgap _ C hC
  let δ : ℝ := κ - ν - ω
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let k : ℕ := max 2 (Nat.ceil ((B + 1) / δ))
  have hk2 : 2 ≤ k := le_max_left 2 _
  have hk_mul : B + 1 ≤ (k : ℝ) * δ := by
    have hceil : (B + 1) / δ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
    exact (div_le_iff₀ hδ).mp hceil
  refine ⟨4 * (2 : ℝ)^k * C k, by have := hC k; positivity, ?_⟩
  intro X F b d q β hX2 hd hq hdX hqX hβ hF tail
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  let a : ℝ := -X * ((b : ℝ) / (q : ℝ) + β)
  let p : ℝ := X / (d : ℝ)
  let A : ℝ := X / (2 * (d : ℝ) * (q : ℝ))
  let S : ℝ := X^ω
  have hA : 0 < A := by dsimp only [A]; positivity
  have hAp : A ≤ p := by
    dsimp only [A, p]
    exact div_le_div_of_nonneg_left hX0.le hd0 (by nlinarith)
  have hS : 0 < S := Real.rpow_pos_of_pos hX0 ω
  have hFk : ∀ u : ℝ, A ≤ |u| → ‖F u‖ ≤ C k * (S / |u|)^k := by
    intro u hu
    have hu_ne : u ≠ 0 := abs_pos.mp (hA.trans_le hu)
    exact hF k u hu_ne
  obtain ⟨hmajor_sum, hmajor_le⟩ :=
    Conjectures.Goldbach.AlpogeWangLowFareyFourierLatticeTail
      F a p A S (C k) k hA hAp hS (hC k) hk2 hFk
  let major := fun n : ℤ => if A ≤ |a + (n : ℝ) * p| then ‖F (a + (n : ℝ) * p)‖ else 0
  have hlin (ell : ℤ) : a + (ell : ℝ) * p = X * ((ell : ℝ) / (d : ℝ) - (b : ℝ) / (q : ℝ) - β) := by
    dsimp only [a, p]
    ring
  have htail_nonneg (ell : ℤ) : 0 ≤ tail ell := by
    dsimp only [tail]
    split_ifs <;> positivity
  have htail_le (ell : ℤ) : tail ell ≤ major ell := by
    dsimp only [tail, major]
    by_cases h0 : ell * (q : ℤ) = b * (d : ℤ)
    · simp only [h0, ite_true]
      split_ifs <;> positivity
    · simp only [h0, ite_false]
      have hdet : ell * (q : ℤ) - b * (d : ℤ) ≠ 0 := sub_ne_zero.mpr h0
      have hsp : A ≤ |X * ((ell : ℝ) / (d : ℝ) - (b : ℝ) / (q : ℝ) - β)| :=
        Conjectures.Goldbach.AlpogeWangLowFareyNoncentralSpacing X b ell d q β hX0 hd hq hdet hβ
      rw [hlin ell]
      simp only [hsp, ite_true, le_rfl]
  have htail_sum : Summable tail :=
    Summable.of_nonneg_of_le htail_nonneg htail_le hmajor_sum
  refine ⟨htail_sum, ?_⟩
  have htsum_le : (∑' ell : ℤ, tail ell) ≤ 4 * C k * (S / A)^k :=
    (htail_sum.tsum_le_tsum htail_le hmajor_sum).trans hmajor_le
  have hratio : S / A ≤ 2 * X^(-δ) := by
    have hSA : S / A = 2 * ((d : ℝ) * (q : ℝ) * X^ω / X) := by
      dsimp only [S, A]
      field_simp
    rw [hSA]
    have hmul : (d : ℝ) * (q : ℝ) * X^ω ≤ X^(1 - κ + ν + ω) := by
      have h1 : (d : ℝ) * (q : ℝ) ≤ X^(1 - κ) * X^ν :=
        mul_le_mul hdX hqX hq0.le (Real.rpow_nonneg hX0.le _)
      have h2 : (d : ℝ) * (q : ℝ) * X^ω ≤ (X^(1 - κ) * X^ν) * X^ω :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hX0.le _)
      simpa only [← Real.rpow_add hX0] using h2
    have hdiv : (d : ℝ) * (q : ℝ) * X^ω / X ≤ X^(-δ) := by
      calc
        (d : ℝ) * (q : ℝ) * X^ω / X ≤ X^(1 - κ + ν + ω) / X :=
          div_le_div_of_nonneg_right hmul hX0.le
        _ = X^(1 - κ + ν + ω) / X^(1 : ℝ) := by rw [Real.rpow_one]
        _ = X^((1 - κ + ν + ω) - 1) := (Real.rpow_sub hX0 _ _).symm
        _ = X^(-δ) := by congr 1; dsimp only [δ]; ring
    linarith
  have hpow : (S / A)^k ≤ (2 : ℝ)^k * X^((-δ) * (k : ℝ)) := by
    calc
      (S / A)^k ≤ (2 * X^(-δ))^k :=
        pow_le_pow_left₀ (div_nonneg hS.le hA.le) hratio k
      _ = (2 : ℝ)^k * (X^(-δ))^k := mul_pow _ _ _
      _ = (2 : ℝ)^k * X^((-δ) * (k : ℝ)) := by
        rw [← Real.rpow_natCast (X^(-δ)) k, ← Real.rpow_mul hX0.le]
  have hXd : X / (d : ℝ) ≤ X := div_le_self hX0.le hd1
  have hK : 0 ≤ 4 * (2 : ℝ)^k * C k := by have := hC k; positivity
  calc
    (X / (d : ℝ)) * (∑' ell : ℤ, tail ell)
        ≤ (X / (d : ℝ)) * (4 * C k * (S / A)^k) :=
          mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ ≤ X * (4 * C k * (S / A)^k) :=
          mul_le_mul_of_nonneg_right hXd (by have := hC k; positivity)
    _ ≤ X * (4 * C k * ((2 : ℝ)^k * X^((-δ) * (k : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ hX0.le
          exact mul_le_mul_of_nonneg_left hpow (by have := hC k; positivity)
    _ = (4 * (2 : ℝ)^k * C k) * (X^(1 : ℝ) * X^((-δ) * (k : ℝ))) := by
          rw [Real.rpow_one]; ring
    _ = (4 * (2 : ℝ)^k * C k) * X^(1 + (-δ) * (k : ℝ)) := by
          rw [← Real.rpow_add hX0]
    _ ≤ (4 * (2 : ℝ)^k * C k) * X^(-B) := by
          apply mul_le_mul_of_nonneg_left _ hK
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
