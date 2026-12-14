import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

namespace GoldfeldBT

open Filter

/-- Primes above `Y` carry von Mangoldt weight at least `L`, so the primes of a class up to `X`
number at most `Y` plus the von Mangoldt sum of the class divided by `L`. -/
theorem count_le {P : ℕ → Prop} (inst : DecidablePred P) (X q a : ℕ) {Y L : ℝ} (hY : 0 ≤ Y)
    (hL : 0 < L) (hP : ∀ p, P p → p.Prime ∧ p % q = a % q)
    (hlog : ∀ p : ℕ, p.Prime → Y < (p : ℝ) → L ≤ Real.log p) :
    ((@Finset.filter ℕ P inst (Finset.Icc 2 X)).card : ℝ) ≤
      Y + (∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) / L := by
  set F := @Finset.filter ℕ P inst (Finset.Icc 2 X) with hF
  have h1 : (F.card : ℝ) ≤ ∑ p ∈ F, ((if (p : ℝ) ≤ Y then (1 : ℝ) else 0) +
      ArithmeticFunction.vonMangoldt p / L) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpP := (Finset.mem_filter.mp hp).2
    have hpr := (hP p hpP).1
    have hΛ : ArithmeticFunction.vonMangoldt p = Real.log p :=
      ArithmeticFunction.vonMangoldt_apply_prime hpr
    have hnn : 0 ≤ ArithmeticFunction.vonMangoldt p / L :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg hL.le
    split_ifs with hpY
    · push_cast; linarith
    · push Not at hpY
      have := hlog p hpr hpY
      rw [hΛ, zero_add, Nat.cast_one, le_div_iff₀ hL]
      linarith
  rw [Finset.sum_add_distrib, Finset.sum_boole, ← Finset.sum_div] at h1
  refine h1.trans (add_le_add ?_ ?_)
  · have hsub : F.filter (fun p : ℕ => (p : ℝ) ≤ Y) ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1).1
      rw [Finset.mem_Icc]
      exact ⟨by omega, Nat.le_floor hp.2⟩
    calc ((F.filter (fun p : ℕ => (p : ℝ) ≤ Y)).card : ℝ)
        ≤ ((Finset.Icc 1 ⌊Y⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊Y⌋₊ : ℝ) := by simp
      _ ≤ Y := Nat.floor_le hY
  · apply div_le_div_of_nonneg_right _ hL.le
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have hpF := Finset.mem_filter.mp hp
      have hIcc := Finset.mem_Icc.mp hpF.1
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (hP p hpF.2).2⟩
    · intro k _ _
      exact ArithmeticFunction.vonMangoldt_nonneg

/-- A square-root error term for the von Mangoldt sum of a class gives a Brun–Titchmarsh bound
with constant two for moduli up to `X ^ θ`, `θ < 24 / 71`, which is below `16 / (8 - 3θ) + ε`. -/
theorem final_bound (C : ℝ) (hC : 0 < C)
    (hψ : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (ε θ : ℝ) (hε : 0 < ε) (hθ : 0 < θ) (hθ3 : θ < 24 / 71) :
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X q a : ℕ, X₀ ≤ X → 2 ≤ q → Nat.Coprime a q →
      (q : ℝ) ≤ (X : ℝ) ^ θ →
      ∀ inst : DecidablePred (fun p : ℕ => Nat.Prime p ∧ p % q = a % q),
      ((@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ p % q = a % q) inst
          (Finset.Icc 2 X)).card : ℝ) ≤
        ((16 / (8 - 3 * θ)) + ε) * (X : ℝ) / ((Nat.totient q : ℝ) * Real.log (X : ℝ)) := by
  have E1 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ (1 / 6) * x ^ (1 / 20 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1 / 20)).bound
      (by norm_num : (0:ℝ) < 1 / 6)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    exact hx
  have E2 : ∀ᶠ x : ℝ in atTop, Real.log x ^ 2 ≤ (1 / (90 * C)) * x ^ (3 / 20 : ℝ) := by
    have hc0 : 0 < min 1 (1 / (90 * C)) := lt_min one_pos (by positivity)
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 3 / 40)).bound hc0
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    have hl0 := Real.log_nonneg hx1
    have hsq : (x ^ (3 / 40 : ℝ)) ^ 2 = x ^ (3 / 20 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hr0 : 0 ≤ x ^ (3 / 20 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hc1 : min 1 (1 / (90 * C)) ≤ 1 := min_le_left _ _
    have hc2 : min 1 (1 / (90 * C)) ≤ 1 / (90 * C) := min_le_right _ _
    have hcc : min 1 (1 / (90 * C)) ^ 2 ≤ 1 / (90 * C) := by nlinarith
    calc Real.log x ^ 2 ≤ (min 1 (1 / (90 * C)) * x ^ (3 / 40 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hl0 hx 2
      _ = min 1 (1 / (90 * C)) ^ 2 * x ^ (3 / 20 : ℝ) := by rw [mul_pow, hsq]
      _ ≤ (1 / (90 * C)) * x ^ (3 / 20 : ℝ) := mul_le_mul_of_nonneg_right hcc hr0
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp (E1.and E2)
  refine ⟨max 16 ⌈x₁⌉₊, le_max_left _ _, ?_⟩
  intro X q a hX hq hcop hqX inst
  have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX
  have hXr : x₁ ≤ (X : ℝ) := by
    have : ⌈x₁⌉₊ ≤ X := le_trans (le_max_right _ _) hX
    exact (Nat.le_ceil x₁).trans (by exact_mod_cast this)
  obtain ⟨hE1, hE2⟩ := hx₁ X hXr
  have hq0 : 0 < q := by omega
  have hψX := hψ q a X hq0 hcop (by omega)
  have hcount := count_le inst X q a
    (Real.rpow_nonneg (Nat.cast_nonneg X) (3 / 5 : ℝ))
    (L := 3 / 5 * Real.log (X : ℝ))
    (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (by omega : 1 < X))))
    (fun p hp => hp)
    (fun p hp hpY => by
      have hx0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
      calc 3 / 5 * Real.log (X : ℝ) = Real.log ((X : ℝ) ^ (3 / 5 : ℝ)) := by
            rw [Real.log_rpow hx0]
        _ ≤ Real.log p := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hpY.le)
  set x : ℝ := (X : ℝ) with hxdef
  set S := (Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) with hSdef
  set N := ((@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ p % q = a % q) inst
          (Finset.Icc 2 X)).card : ℝ) with hNdef
  have hx16 : (16 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hX16
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set L := Real.log x with hLdef
  have hL0 : 0 < L := Real.log_pos (by linarith)
  set φ : ℝ := (Nat.totient q : ℝ) with hφdef
  have hφ0 : 0 < φ := by
    rw [hφdef]; exact_mod_cast Nat.totient_pos.mpr hq0
  have hφq : φ ≤ (q : ℝ) := by rw [hφdef]; exact_mod_cast Nat.totient_le q
  have hq13 : (q : ℝ) ≤ x ^ (7 / 20 : ℝ) :=
    hqX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hφ13 : φ ≤ x ^ (7 / 20 : ℝ) := hφq.trans hq13
  set Y : ℝ := x ^ (3 / 5 : ℝ) with hYdef
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hqx : (q : ℝ) ≤ x := hq13.trans (by
    calc x ^ (7 / 20 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x)
  have hlog2 : Real.log (2 * (q : ℝ) * x) ≤ 3 * L := by
    have h3 : Real.log (x ^ 3) = 3 * L := by rw [Real.log_pow, hLdef]; push_cast; ring
    rw [← h3]
    apply Real.log_le_log (by positivity)
    have h1 : 2 * (q : ℝ) * x ≤ 2 * x * x := by nlinarith
    have h2 : 2 * x * x ≤ x ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hx0.le hx0.le) (by linarith : (0:ℝ) ≤ x - 2)]
    linarith
  have hlog2nn : 0 ≤ Real.log (2 * (q : ℝ) * x) := Real.log_nonneg (by nlinarith)
  have hlogsq : Real.log (2 * (q : ℝ) * x) ^ 2 ≤ 9 * L ^ 2 := by
    have := pow_le_pow_left₀ hlog2nn hlog2 2
    nlinarith
  have hsqrt0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hSup : S ≤ x / φ + 9 * C * Real.sqrt x * L ^ 2 := by
    have h := (abs_le.mp hψX).2
    have h' : C * Real.sqrt x * Real.log (2 * (q : ℝ) * x) ^ 2 ≤
        C * Real.sqrt x * (9 * L ^ 2) :=
      mul_le_mul_of_nonneg_left hlogsq (mul_nonneg hC.le hsqrt0)
    linarith
  -- the two error terms
  have h1415 : x ^ (3 / 5 : ℝ) * x ^ (7 / 20 : ℝ) = x ^ (19 / 20 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  have hone1 : x ^ (19 / 20 : ℝ) * x ^ (1 / 20 : ℝ) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have h56 : x ^ (7 / 20 : ℝ) * Real.sqrt x = x ^ (17 / 20 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; norm_num
  have hone2 : x ^ (17 / 20 : ℝ) * x ^ (3 / 20 : ℝ) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have hA : Y * φ * L ≤ x / 6 := by
    have h1 : Y * φ ≤ Y * x ^ (7 / 20 : ℝ) := mul_le_mul_of_nonneg_left hφ13 hY0.le
    have h2 : Y * φ * L ≤ Y * x ^ (7 / 20 : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL0.le
    have h3 : x ^ (19 / 20 : ℝ) * L ≤ x ^ (19 / 20 : ℝ) * ((1 / 6) * x ^ (1 / 20 : ℝ)) :=
      mul_le_mul_of_nonneg_left hE1 (Real.rpow_nonneg hx0.le _)
    have h4 : x ^ (19 / 20 : ℝ) * ((1 / 6) * x ^ (1 / 20 : ℝ)) = x / 6 := by
      rw [mul_left_comm, hone1]; ring
    rw [hYdef, h1415] at h2
    linarith
  have hB : φ * Real.sqrt x * L ^ 2 ≤ x / (90 * C) := by
    have h1 : φ * Real.sqrt x ≤ x ^ (7 / 20 : ℝ) * Real.sqrt x :=
      mul_le_mul_of_nonneg_right hφ13 hsqrt0
    have h2 : φ * Real.sqrt x * L ^ 2 ≤ x ^ (7 / 20 : ℝ) * Real.sqrt x * L ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg L)
    have h3 : x ^ (17 / 20 : ℝ) * L ^ 2 ≤ x ^ (17 / 20 : ℝ) * ((1 / (90 * C)) * x ^ (3 / 20 : ℝ)) :=
      mul_le_mul_of_nonneg_left hE2 (Real.rpow_nonneg hx0.le _)
    have h4 : x ^ (17 / 20 : ℝ) * ((1 / (90 * C)) * x ^ (3 / 20 : ℝ)) = x / (90 * C) := by
      rw [mul_left_comm, hone2]; ring
    rw [h56] at h2
    linarith
  have hB' : 15 * C * (φ * Real.sqrt x * L ^ 2) ≤ x / 6 := by
    have := mul_le_mul_of_nonneg_left hB (by positivity : (0:ℝ) ≤ 15 * C)
    have h : 15 * C * (x / (90 * C)) = x / 6 := by field_simp; ring
    linarith
  -- assemble
  have hmain : N ≤ 2 * x / (φ * L) := by
    have hφL : 0 < φ * L := mul_pos hφ0 hL0
    rw [le_div_iff₀ hφL]
    have hN : N * (φ * L) ≤ (Y + S / (3 / 5 * L)) * (φ * L) :=
      mul_le_mul_of_nonneg_right hcount hφL.le
    have hkey : (Y + S / (3 / 5 * L)) * (φ * L) = Y * φ * L + 5 / 3 * φ * S := by
      field_simp
    have hS' : 5 / 3 * φ * S ≤ 5 / 3 * φ * (x / φ + 9 * C * Real.sqrt x * L ^ 2) :=
      mul_le_mul_of_nonneg_left hSup (by positivity)
    have hexp : 5 / 3 * φ * (x / φ + 9 * C * Real.sqrt x * L ^ 2) =
        5 / 3 * x + 15 * C * (φ * Real.sqrt x * L ^ 2) := by
      field_simp; ring
    linarith
  have hconst : (2 : ℝ) ≤ 16 / (8 - 3 * θ) + ε := by
    have h8 : 0 < 8 - 3 * θ := by linarith
    have : (2 : ℝ) ≤ 16 / (8 - 3 * θ) := by rw [le_div_iff₀ h8]; linarith
    linarith
  calc N ≤ 2 * x / (φ * L) := hmain
    _ ≤ (16 / (8 - 3 * θ) + ε) * x / (φ * L) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hx0.le)
        (mul_pos hφ0 hL0).le

end GoldfeldBT

theorem Conjectures.Goldbach.Goldfeld1975BrunTitchmarsh24over71 : (letI := Classical.propDecidable;
∀ (ε θ : ℝ), 0 < ε → 0 < θ → θ < (24 : ℝ) / 71 →
  ∃ (X₀ : ℕ), 16 ≤ X₀ ∧
    ∀ (X q a : ℕ), X₀ ≤ X → 2 ≤ q → Nat.Coprime a q →
      (q : ℝ) ≤ ((X : ℝ) ^ θ) →
      (((Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧ p % q = a % q)).card : ℝ) ≤
        ((16 / (8 - 3 * θ)) + ε) * (X : ℝ) / ((Nat.totient q : ℝ) * Real.log (X : ℝ))) := by
  intro ε θ hε hθ hθ3
  obtain ⟨C, hC, hψ⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  obtain ⟨X₀, h16, h⟩ := GoldfeldBT.final_bound C hC hψ ε θ hε hθ hθ3
  exact ⟨X₀, h16, fun X q a hX hq hcop hqX => h X q a hX hq hcop hqX _⟩
