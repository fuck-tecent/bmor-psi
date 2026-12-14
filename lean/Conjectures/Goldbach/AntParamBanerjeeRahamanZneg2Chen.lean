import Mathlib
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Arithmetic
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2PNT
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2BombieriVinogradov
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2LinearSieve
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2ChenSieveCore
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2ChenAssembly

namespace Zneg2Chen

open Filter Topology Finset BigOperators

noncomputable section

open Classical

/-- Elementary upper bound `∫_{chenTLo}^{chenTHi} chenOuterFn t / t ≤ 1` deduced from `chen_integral_margin`. -/
private lemma chen_outer_integral_le_one :
    ∫ t in chenTLo..chenTHi, chenOuterFn t / t ≤ 1 := by
  have hmar := chen_integral_margin
  have hlog9_le : Real.log (9 : ℝ) ≤ 23 / 10 := by
    have h1 : (9 : ℝ) ≤ Real.exp (23 / 10 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (x := (23 / 10 : ℝ)) (by norm_num) 6
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith only [h]
    have h2 := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at h2
  have hI2_ge : (17 / 10 : ℝ) ≤ 4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) := by
    rw [chen_term2_integral_eq]
    have hexp : Real.exp (17 / 10 : ℝ) ≤ (chenTHi / (1 - 2 * chenTHi)) / (chenTLo / (1 - 2 * chenTLo)) := by
      have hb := Real.exp_bound (x := (17 / 20 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      have hup := (abs_le.1 hb).2
      norm_num at hup
      have hsq : Real.exp (17 / 10 : ℝ) = (Real.exp (17 / 20 : ℝ)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
      have hsq_le : (Real.exp (17 / 20 : ℝ)) ^ 2 ≤ (24 / 10 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [hup]) 2
      have hrat : (24 / 10 : ℝ) ^ 2 ≤ (chenTHi / (1 - 2 * chenTHi)) / (chenTLo / (1 - 2 * chenTLo)) := by
        unfold chenTLo chenTHi; norm_num
      linarith only [hsq, hsq_le, hrat]
    have h := Real.log_le_log (Real.exp_pos _) hexp; rwa [Real.log_exp] at h
  linarith only [hmar, hlog9_le, hI2_ge]

/-- Inner sum bound for Chen's bilinear total: for each `q₁ ∈ gPrimeAnnulus z y`,
`∑_{y ≤ N(q₂) ≤ √(Xtilde / N(q₁))} gPi(Xtilde / (N(q₁) N(q₂))) ≤ (1 + 1/2500) (Xtilde / log Xtilde) * (1 / N(q₁)) * (chenOuterFn t₁ + 1/1000)`. -/
private lemma chen_bilin_inner_bound {C_pi C_b : ℝ}
    (hCpi : 0 < C_pi) (hpi : ∀ X : ℕ, 3 ≤ X → |(gPi X : ℝ) - (X : ℝ) / Real.log (X : ℝ)| ≤ C_pi * (X : ℝ) / (Real.log (X : ℝ)) ^ 2)
    (hCb : 1 ≤ C_b)
    (hbuck : ∀ (Y a b F_max L : ℝ) (M w_lo w_hi : ℕ),
      Real.exp 2 ≤ Y → 0 < a → a ≤ b → 2 ≤ Y ^ a → Y ^ a ≤ (w_lo : ℝ) → (w_hi : ℝ) ≤ Y ^ b →
      1 ≤ M → 0 ≤ F_max → 0 ≤ L → ∀ f : ℝ → ℝ,
      (∀ t ∈ Set.Icc a b, 0 ≤ f t ∧ f t ≤ F_max) →
      (∀ x ∈ Set.Icc a b, ∀ y' ∈ Set.Icc a b, |f x - f y'| ≤ L * |x - y'|) →
      ∑ p ∈ gPrimeAnnulus w_lo w_hi, (1 / (gnorm p : ℝ)) * f (Real.log (gnorm p : ℝ) / Real.log Y) ≤
        (∫ t in a..b, f t / t) + 2 * L * ((b - a) / (M : ℝ)) * Real.log (b / a) +
        (M : ℝ) * (F_max + L * ((b - a) / (M : ℝ))) * (C_b / (a * Real.log Y)))
    {X Xtilde z y : ℕ}
    (hz10 : 10 ≤ z) (hz_lt_y : z < y)
    (hX_le_Xt : X ≤ Xtilde) (hExp2 : Real.exp 2 ≤ (X : ℝ))
    (hy_le_XTHi : (y : ℝ) ≤ (X : ℝ) ^ chenTHi)
    (hXtTLo_le_z : (Xtilde : ℝ) ^ chenTLo ≤ (z : ℝ))
    (hy_le_XtTHi : (y : ℝ) ≤ (Xtilde : ℝ) ^ chenTHi)
    (hXtULo_le_y : (Xtilde : ℝ) ^ chenULo ≤ (y : ℝ))
    (h2_le_XtULo : 2 ≤ (Xtilde : ℝ) ^ chenULo)
    (hpi_in_err : C_pi / (Real.log (X : ℝ) / 5) ≤ 1 / 10000)
    (hN3_err : 1 / ((X : ℝ) ^ (1 / 4 : ℝ) / 2) ≤ 1 / 100000)
    (hbuck_in_err : (20000 : ℝ) * (4 + 16 * ((1 / 2 - chenULo) / 20000)) * (C_b / (chenULo * Real.log (X : ℝ))) ≤ 1 / 10000)
    (hsqrt_q : ∀ q : ℕ, z ≤ q → q < y →
      (Real.sqrt ((Xtilde : ℝ) / (q : ℝ)) + 1 : ℝ) ≤
        (Xtilde : ℝ) ^ ((1 - Real.log (q : ℝ) / Real.log (Xtilde : ℝ)) / 2 + 1 / 100000))
    {q₁ : ZInt} (hq₁ : q₁ ∈ gPrimeAnnulus z y) :
    ∑ q₂ ∈ gPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ + 1),
        (gPi (Xtilde / (gnorm q₁ * gnorm q₂)) : ℝ) ≤
    (1 + 1 / 2500) * ((Xtilde : ℝ) / Real.log (Xtilde : ℝ)) *
      ((1 / (gnorm q₁ : ℝ)) * (chenOuterFn (Real.log (gnorm q₁ : ℝ) / Real.log (Xtilde : ℝ)) + 1 / 1000)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hExp2
  have hXt_ge_X : (X : ℝ) ≤ (Xtilde : ℝ) := by exact_mod_cast hX_le_Xt
  have hXt_pos : (0 : ℝ) < (Xtilde : ℝ) := lt_of_lt_of_le hX_pos hXt_ge_X
  have hExp2_Xt : Real.exp 2 ≤ (Xtilde : ℝ) := hExp2.trans hXt_ge_X
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hlogXt_ge : Real.log (X : ℝ) ≤ Real.log (Xtilde : ℝ) := Real.log_le_log hX_pos hXt_ge_X
  have hlogXt_pos : 0 < Real.log (Xtilde : ℝ) := lt_of_lt_of_le hlogX_pos hlogXt_ge
  have hq₁_ge : z ≤ gnorm q₁ := (Finset.mem_filter.1 hq₁).2
  have hq₁_lt : gnorm q₁ < y := by have := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hq₁).1).2; omega
  have hq₁_pos : (0 : ℝ) < (gnorm q₁ : ℝ) := by exact_mod_cast (by omega : 0 < gnorm q₁)
  set t₁ : ℝ := Real.log (gnorm q₁ : ℝ) / Real.log (Xtilde : ℝ)
  have ht₁_lo : chenTLo ≤ t₁ := by
    dsimp only [t₁]; rw [le_div_iff₀ hlogXt_pos]
    have h := Real.log_le_log (Real.rpow_pos_of_pos hXt_pos _)
      (hXtTLo_le_z.trans (by exact_mod_cast hq₁_ge : (z : ℝ) ≤ (gnorm q₁ : ℝ)))
    rwa [Real.log_rpow hXt_pos] at h
  have ht₁_hi : t₁ ≤ chenTHi := by
    dsimp only [t₁]; rw [div_le_iff₀ hlogXt_pos]
    have h := Real.log_le_log hq₁_pos ((by exact_mod_cast hq₁_lt.le : (gnorm q₁ : ℝ) ≤ (y : ℝ)).trans hy_le_XtTHi)
    rwa [Real.log_rpow hXt_pos] at h
  have h1mt₁ : 1 / 2 ≤ 1 - t₁ := by unfold chenTHi at ht₁_hi; linarith only [ht₁_hi]
  set w₂ := ⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ + 1
  by_cases hemp : w₂ ≤ y
  · have hempty : gPrimeAnnulus y w₂ = ∅ := by
      ext q₂; simp only [gPrimeAnnulus, Finset.mem_filter, mem_gPrimaryPrimes, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hpp, h1⟩, h2⟩; have := gnorm_prime_ge_two hpp.2; omega
    rw [hempty, Finset.sum_empty]
    have houter_nn : 0 ≤ chenOuterFn t₁ := by
      unfold chenOuterFn
      have h1 : 1 ≤ (1 - t₁ - chenULo) / chenULo := by unfold chenULo chenTHi at *; linarith only [ht₁_hi]
      exact div_nonneg (Real.log_nonneg h1) (by linarith only [h1mt₁])
    have hnn : 0 ≤ chenOuterFn t₁ + 1 / 1000 := by linarith only [houter_nn]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hnn)
  have hterm_q₂ : ∀ q₂ ∈ gPrimeAnnulus y w₂,
      (gPi (Xtilde / (gnorm q₁ * gnorm q₂)) : ℝ) ≤
      (1 + 1 / 2500) * ((Xtilde : ℝ) / Real.log (Xtilde : ℝ)) * (1 / (gnorm q₁ : ℝ)) *
        ((1 / (gnorm q₂ : ℝ)) * (1 / (1 - t₁ - Real.log (gnorm q₂ : ℝ) / Real.log (Xtilde : ℝ)))) := by
    intro q₂ hq₂
    have hq₂_ge : y ≤ gnorm q₂ := (Finset.mem_filter.1 hq₂).2
    have hq₂_le_fl : gnorm q₂ ≤ ⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ := by
      have := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hq₂).1).2; omega
    have hq₂_le_sq : (gnorm q₂ : ℝ) ≤ Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ)) :=
      (by exact_mod_cast hq₂_le_fl : (gnorm q₂ : ℝ) ≤ (⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hq₂_pos : (0 : ℝ) < (gnorm q₂ : ℝ) := by exact_mod_cast (by omega : 0 < gnorm q₂)
    set t₂ : ℝ := Real.log (gnorm q₂ : ℝ) / Real.log (Xtilde : ℝ)
    have ht₂_le : t₂ ≤ (1 - t₁) / 2 := by
      dsimp only [t₂, t₁]
      rw [div_le_iff₀ hlogXt_pos]
      have h1 := Real.log_le_log hq₂_pos hq₂_le_sq
      rw [Real.log_sqrt (by positivity), Real.log_div hXt_pos.ne' hq₁_pos.ne'] at h1
      have hrew : (1 - Real.log (gnorm q₁ : ℝ) / Real.log (Xtilde : ℝ)) / 2 * Real.log (Xtilde : ℝ) =
          (Real.log (Xtilde : ℝ) - Real.log (gnorm q₁ : ℝ)) / 2 := by field_simp [hlogXt_pos.ne']
      linarith only [h1, hrew]
    have hden_ge : 1 / 4 ≤ 1 - t₁ - t₂ := by linarith only [h1mt₁, ht₂_le]
    set R₃ : ℝ := (Xtilde : ℝ) / ((gnorm q₁ : ℝ) * (gnorm q₂ : ℝ))
    set N₃ : ℕ := Xtilde / (gnorm q₁ * gnorm q₂)
    have hR₃_ge : (X : ℝ) ^ (1 / 4 : ℝ) ≤ R₃ := by
      have h1 : (gnorm q₁ : ℝ) * (gnorm q₂ : ℝ) ≤ Real.sqrt ((Xtilde : ℝ) * (gnorm q₁ : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left hq₂_le_sq hq₁_pos.le
        have heq : (gnorm q₁ : ℝ) * Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ)) =
            Real.sqrt ((Xtilde : ℝ) * (gnorm q₁ : ℝ)) := by
          rw [Real.sqrt_div hXt_pos.le, Real.sqrt_mul hXt_pos.le]
          have hsq := Real.mul_self_sqrt hq₁_pos.le
          field_simp [(Real.sqrt_pos.2 hq₁_pos).ne']; nlinarith only [hsq]
        linarith only [h, heq]
      have h2 : Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ)) ≤ R₃ := by
        dsimp only [R₃]
        rw [le_div_iff₀ (mul_pos hq₁_pos hq₂_pos)]
        have hsq : Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ)) * Real.sqrt ((Xtilde : ℝ) * (gnorm q₁ : ℝ)) = (Xtilde : ℝ) := by
          rw [← Real.sqrt_mul (by positivity)]
          have heq : (Xtilde : ℝ) / (gnorm q₁ : ℝ) * ((Xtilde : ℝ) * (gnorm q₁ : ℝ)) = (Xtilde : ℝ) ^ 2 := by
            field_simp [hq₁_pos.ne']
          rw [heq, Real.sqrt_sq hXt_pos.le]
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg ((Xtilde : ℝ) / (gnorm q₁ : ℝ)))
        linarith only [hmul, hsq]
      have h3 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ)) := by
        rw [Real.le_sqrt (Real.rpow_nonneg hX_pos.le _) (by positivity), le_div_iff₀ hq₁_pos]
        have hsq : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
        rw [hsq]
        have h4 : (X : ℝ) ^ (1 / 2 : ℝ) * (gnorm q₁ : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ chenTHi :=
          mul_le_mul_of_nonneg_left ((by exact_mod_cast hq₁_lt.le : (gnorm q₁ : ℝ) ≤ (y : ℝ)).trans hy_le_XTHi) (by positivity)
        rw [← Real.rpow_add hX_pos] at h4
        have hX1 : (1 : ℝ) ≤ (X : ℝ) := le_trans (by have := Real.add_one_le_exp (2 : ℝ); linarith only [this]) hExp2
        have h5 : (X : ℝ) ^ ((1 / 2 : ℝ) + chenTHi) ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by unfold chenTHi; norm_num)
        rw [Real.rpow_one] at h5
        exact h4.trans (h5.trans hXt_ge_X)
      exact h3.trans h2
    have hN₃_le : (N₃ : ℝ) ≤ R₃ := by
      dsimp only [N₃, R₃]
      rw [le_div_iff₀ (mul_pos hq₁_pos hq₂_pos)]
      exact_mod_cast Nat.div_mul_le_self Xtilde (gnorm q₁ * gnorm q₂)
    have hN₃_ge_sub : R₃ - 1 ≤ (N₃ : ℝ) := by
      dsimp only [N₃, R₃]
      have hlt : Xtilde < (Xtilde / (gnorm q₁ * gnorm q₂) + 1) * (gnorm q₁ * gnorm q₂) := by
        have := Nat.lt_div_mul_add (a := Xtilde) (Nat.mul_pos (by omega : 0 < gnorm q₁) (by omega : 0 < gnorm q₂))
        linarith only [this]
      have hlt_r : (Xtilde : ℝ) < ((Xtilde / (gnorm q₁ * gnorm q₂) : ℕ) + 1 : ℝ) * ((gnorm q₁ : ℝ) * (gnorm q₂ : ℝ)) := by
        exact_mod_cast hlt
      have hdiv := (div_lt_iff₀ (mul_pos hq₁_pos hq₂_pos)).2 hlt_r
      linarith only [hdiv]
    have hX14_big : (100000 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (X : ℝ) ^ (1 / 4 : ℝ) / 2 ≥ 100000 := by
        have hpos : 0 < (X : ℝ) ^ (1 / 4 : ℝ) / 2 := by positivity
        rw [ge_iff_le]
        have := (div_le_iff₀ hpos).1 hN3_err; linarith only [this]
      linarith only [h1]
    have hN₃_ge_half : (X : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (N₃ : ℝ) := by linarith only [hR₃_ge, hN₃_ge_sub, hX14_big]
    have hN₃_ge3 : 3 ≤ N₃ := by
      have : (3 : ℝ) ≤ (N₃ : ℝ) := by linarith only [hN₃_ge_half, hX14_big]
      exact_mod_cast this
    have hN₃_pos : (0 : ℝ) < (N₃ : ℝ) := by exact_mod_cast (by omega : 0 < N₃)
    have hR₃_pos : 0 < R₃ := by linarith only [hR₃_ge, hX14_big]
    have hlogR₃ : Real.log R₃ = (1 - t₁ - t₂) * Real.log (Xtilde : ℝ) := by
      dsimp only [R₃, t₁, t₂]
      rw [Real.log_div hXt_pos.ne' (mul_pos hq₁_pos hq₂_pos).ne', Real.log_mul hq₁_pos.ne' hq₂_pos.ne']
      field_simp [hlogXt_pos.ne']; ring
    have hlogN₃_ge : (1 - 1 / 100000) * Real.log R₃ ≤ Real.log (N₃ : ℝ) := by
      have hdiff : Real.log R₃ - Real.log (N₃ : ℝ) ≤ 1 / (N₃ : ℝ) := by
        rw [← Real.log_div hR₃_pos.ne' hN₃_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hR₃_pos hN₃_pos)
        have h2 : R₃ / (N₃ : ℝ) - 1 ≤ 1 / (N₃ : ℝ) := by
          rw [sub_le_iff_le_add, div_add_one hN₃_pos.ne', div_le_div_iff_of_pos_right hN₃_pos]
          linarith only [hN₃_ge_sub]
        linarith only [h1, h2]
      have hinv : 1 / (N₃ : ℝ) ≤ 1 / 100000 :=
        (one_div_le_one_div_of_le (by positivity) hN₃_ge_half).trans hN3_err
      have hlogR₃_ge1 : 1 ≤ Real.log R₃ := by
        rw [hlogR₃]
        have hlogX_ge4 : 4 ≤ Real.log (X : ℝ) := by
          have h1 := Real.log_le_log (by norm_num) hX14_big
          rw [Real.log_rpow hX_pos] at h1
          have h2 : (1 : ℝ) ≤ Real.log 100000 := by
            have he : Real.exp 1 ≤ 100000 := by have := Real.exp_one_lt_d9; linarith only [this]
            have := Real.log_le_log (Real.exp_pos 1) he; rwa [Real.log_exp] at this
          linarith only [h1, h2]
        nlinarith only [hden_ge, hlogXt_ge, hlogX_ge4]
      nlinarith only [hdiff, hinv, hlogR₃_ge1]
    have hlogN₃_ge5 : Real.log (X : ℝ) / 5 ≤ Real.log (N₃ : ℝ) := by
      have h1 : (1 - 1 / 100000) * ((1 / 4) * Real.log (X : ℝ)) ≤ (1 - 1 / 100000) * Real.log R₃ := by
        rw [hlogR₃]; nlinarith only [hden_ge, hlogXt_ge, hlogX_pos]
      nlinarith only [hlogN₃_ge, h1, hlogX_pos]
    have hlogN₃_pos : 0 < Real.log (N₃ : ℝ) := by linarith only [hlogN₃_ge5, hlogX_pos]
    have hpi_bd := (abs_le.1 (hpi N₃ hN₃_ge3)).2
    have hpi_le : (gPi N₃ : ℝ) ≤ (1 + 1 / 10000) * ((N₃ : ℝ) / Real.log (N₃ : ℝ)) := by
      have h1 : C_pi * (N₃ : ℝ) / (Real.log (N₃ : ℝ)) ^ 2 = (C_pi / Real.log (N₃ : ℝ)) * ((N₃ : ℝ) / Real.log (N₃ : ℝ)) := by ring
      have h2 : C_pi / Real.log (N₃ : ℝ) ≤ 1 / 10000 :=
        (div_le_div_of_nonneg_left hCpi.le (by positivity) hlogN₃_ge5).trans hpi_in_err
      have h3 := mul_le_mul_of_nonneg_right h2 (div_nonneg hN₃_pos.le hlogN₃_pos.le)
      linarith only [hpi_bd, h1, h3]
    have hdiv_le : (N₃ : ℝ) / Real.log (N₃ : ℝ) ≤ (1 / (1 - 1 / 100000)) * (R₃ / Real.log R₃) := by
      have hlogR₃_pos : 0 < Real.log R₃ := by rw [hlogR₃]; exact mul_pos (by linarith only [hden_ge]) hlogXt_pos
      have h1 : (N₃ : ℝ) / Real.log (N₃ : ℝ) ≤ R₃ / ((1 - 1 / 100000) * Real.log R₃) :=
        div_le_div₀ hR₃_pos.le hN₃_le (mul_pos (by norm_num) hlogR₃_pos) hlogN₃_ge
      have h2 : R₃ / ((1 - 1 / 100000) * Real.log R₃) = (1 / (1 - 1 / 100000)) * (R₃ / Real.log R₃) := by ring
      linarith only [h1, h2]
    have hR₃_rew : R₃ / Real.log R₃ =
        ((Xtilde : ℝ) / Real.log (Xtilde : ℝ)) * (1 / (gnorm q₁ : ℝ)) *
          ((1 / (gnorm q₂ : ℝ)) * (1 / (1 - t₁ - t₂))) := by
      rw [hlogR₃]; dsimp only [R₃]
      have hden0 : 1 - t₁ - t₂ ≠ 0 := by linarith only [hden_ge]
      field_simp [hq₁_pos.ne', hq₂_pos.ne', hlogXt_pos.ne', hden0]
    have hcoef_le : (1 + 1 / 10000 : ℝ) * (1 / (1 - 1 / 100000 : ℝ)) ≤ 1 + 1 / 2500 := by norm_num
    have hR₃_nn : 0 ≤ R₃ / Real.log R₃ := by rw [hR₃_rew]; positivity
    have h1 := hpi_le.trans (mul_le_mul_of_nonneg_left hdiv_le (by norm_num))
    rw [← mul_assoc] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_right hcoef_le hR₃_nn)
    rw [hR₃_rew] at h2
    linarith only [h2]
  set b₂ : ℝ := (1 - t₁) / 2 + 1 / 100000
  have hlo_b2 : chenULo ≤ b₂ := by dsimp only [b₂]; unfold chenULo chenTHi at *; linarith only [ht₁_hi]
  have hw2_le_b2 : (w₂ : ℝ) ≤ (Xtilde : ℝ) ^ b₂ := by
    have h1 : (w₂ : ℝ) ≤ Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ)) + 1 := by
      dsimp only [w₂]; push_cast
      have := Nat.floor_le (Real.sqrt_nonneg ((Xtilde : ℝ) / (gnorm q₁ : ℝ)))
      linarith only [this]
    exact h1.trans (hsqrt_q (gnorm q₁) hq₁_ge hq₁_lt)
  have hbuck_in := hbuck (Xtilde : ℝ) chenULo b₂ 4 16 20000 y w₂ hExp2_Xt
    (by unfold chenULo; norm_num) hlo_b2 h2_le_XtULo hXtULo_le_y hw2_le_b2
    (by norm_num) (by norm_num) (by norm_num) (fun t₂ => 1 / (1 - t₁ - t₂))
    (fun t₂ ht₂ => by
      have hden : (1 / 4 : ℝ) ≤ 1 - t₁ - t₂ := by
        dsimp only [b₂] at ht₂; unfold chenTHi at ht₁_hi; linarith only [ht₂.2, ht₁_hi]
      exact ⟨div_nonneg zero_le_one (by linarith only [hden]),
        (one_div_le_one_div_of_le (by norm_num) hden).trans (by norm_num)⟩)
    (fun x hx y' hy' => by
      have hx1 : (1 / 4 : ℝ) ≤ 1 - t₁ - x := by dsimp only [b₂] at hx; unfold chenTHi at ht₁_hi; linarith only [hx.2, ht₁_hi]
      have hy1 : (1 / 4 : ℝ) ≤ 1 - t₁ - y' := by dsimp only [b₂] at hy'; unfold chenTHi at ht₁_hi; linarith only [hy'.2, ht₁_hi]
      have hdiff : 1 / (1 - t₁ - x) - 1 / (1 - t₁ - y') = (x - y') / ((1 - t₁ - x) * (1 - t₁ - y')) := by
        field_simp [(show 1 - t₁ - x ≠ 0 by linarith only [hx1]), (show 1 - t₁ - y' ≠ 0 by linarith only [hy1])]; ring
      rw [hdiff, abs_div, abs_of_pos (show 0 < (1 - t₁ - x) * (1 - t₁ - y') by nlinarith only [hx1, hy1])]
      rw [div_le_iff₀ (show 0 < (1 - t₁ - x) * (1 - t₁ - y') by nlinarith only [hx1, hy1])]
      have hprod : (1 / 16 : ℝ) ≤ (1 - t₁ - x) * (1 - t₁ - y') := by nlinarith only [hx1, hy1]
      nlinarith only [hprod, abs_nonneg (x - y')])
  simp only [Nat.cast_ofNat] at hbuck_in
  have hint_in_le : ∫ t₂ in chenULo..b₂, (1 / (1 - t₁ - t₂)) / t₂ ≤ chenOuterFn t₁ + 16 / 100000 := by
    have hmid_ge : chenULo ≤ (1 - t₁) / 2 := by unfold chenULo chenTHi at *; linarith only [ht₁_hi]
    have hmid_le : (1 - t₁) / 2 ≤ b₂ := by dsimp only [b₂]; linarith only
    have hcont_in : ContinuousOn (fun t₂ : ℝ => (1 / (1 - t₁ - t₂)) / t₂) (Set.Icc chenULo b₂) := by
      refine (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t₂ ht₂ => by
        change 1 - t₁ - t₂ ≠ 0; dsimp only [b₂] at ht₂; unfold chenTHi at ht₁_hi; linarith only [ht₂.2, ht₁_hi]).div
        continuousOn_id fun t₂ ht₂ => by change t₂ ≠ 0; unfold chenULo at ht₂; linarith only [ht₂.1]
    have hi1 : IntervalIntegrable (fun t₂ : ℝ => (1 / (1 - t₁ - t₂)) / t₂) MeasureTheory.volume chenULo ((1 - t₁) / 2) :=
      (hcont_in.mono (by rw [Set.uIcc_of_le hmid_ge]; exact Set.Icc_subset_Icc le_rfl hmid_le)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t₂ : ℝ => (1 / (1 - t₁ - t₂)) / t₂) MeasureTheory.volume ((1 - t₁) / 2) b₂ :=
      (hcont_in.mono (by rw [Set.uIcc_of_le hmid_le]; exact Set.Icc_subset_Icc hmid_ge le_rfl)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, chen_term3_inner_integral_eq ht₁_lo ht₁_hi]
    have htail : ∫ t₂ in ((1 - t₁) / 2)..b₂, (1 / (1 - t₁ - t₂)) / t₂ ≤ 16 / 100000 := by
      have h1 : ∫ t₂ in ((1 - t₁) / 2)..b₂, (1 / (1 - t₁ - t₂)) / t₂ ≤ ∫ _t₂ in ((1 - t₁) / 2)..b₂, (16 : ℝ) := by
        refine intervalIntegral.integral_mono_on hmid_le hi2 intervalIntegrable_const fun t₂ ht₂ => ?_
        have hden1 : (1 / 4 : ℝ) ≤ 1 - t₁ - t₂ := by
          dsimp only [b₂] at ht₂; unfold chenTHi at ht₁_hi; linarith only [ht₂.2, ht₁_hi]
        have hden2 : (1 / 4 : ℝ) ≤ t₂ := by
          have : chenULo ≤ t₂ := le_trans hmid_ge ht₂.1; unfold chenULo at this; linarith only [this]
        rw [div_div, div_le_iff₀ (mul_pos (by linarith only [hden1]) (by linarith only [hden2]))]
        nlinarith only [hden1, hden2]
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hsub : b₂ - (1 - t₁) / 2 = 1 / 100000 := by dsimp only [b₂]; ring
      rw [hsub] at h1; linarith only [h1]
    linarith only [htail]
  have hb2_le : b₂ ≤ 1 / 2 := by dsimp only [b₂]; unfold chenTLo at ht₁_lo; linarith only [ht₁_lo]
  have hlog_in_le : Real.log (b₂ / chenULo) ≤ 1 := by
    have h1 : b₂ / chenULo ≤ 2 := by unfold chenULo; linarith only [hb2_le]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
    have h := Real.log_le_log (div_pos (by unfold chenULo at hlo_b2; linarith only [hlo_b2]) (by unfold chenULo; norm_num)) (h1.trans h2)
    rwa [Real.log_exp] at h
  have hdisc_in : 2 * 16 * ((b₂ - chenULo) / (20000 : ℝ)) * Real.log (b₂ / chenULo) ≤ 4 / 10000 := by
    have h1 : 2 * 16 * ((b₂ - chenULo) / (20000 : ℝ)) ≤ 4 / 10000 := by unfold chenULo; linarith only [hb2_le]
    have hnn : 0 ≤ 2 * 16 * ((b₂ - chenULo) / (20000 : ℝ)) := by
      exact mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.2 hlo_b2) (by norm_num))
    have h2 := mul_le_mul_of_nonneg_left hlog_in_le hnn
    linarith only [h1, h2]
  have hmert_in : (20000 : ℝ) * (4 + 16 * ((b₂ - chenULo) / (20000 : ℝ))) * (C_b / (chenULo * Real.log (Xtilde : ℝ))) ≤
      1 / 10000 := by
    have h1 : (20000 : ℝ) * (4 + 16 * ((b₂ - chenULo) / (20000 : ℝ))) ≤
        (20000 : ℝ) * (4 + 16 * ((1 / 2 - chenULo) / (20000 : ℝ))) := by linarith only [hb2_le]
    have h2 : C_b / (chenULo * Real.log (Xtilde : ℝ)) ≤ C_b / (chenULo * Real.log (X : ℝ)) :=
      div_le_div_of_nonneg_left (by linarith only [hCb]) (mul_pos (by unfold chenULo; norm_num) hlogX_pos)
        (mul_le_mul_of_nonneg_left hlogXt_ge (by unfold chenULo; norm_num))
    have h3 := mul_le_mul h1 h2 (by unfold chenULo; positivity) (by unfold chenULo; norm_num)
    exact h3.trans hbuck_in_err
  have hsum_q₂ : ∑ q₂ ∈ gPrimeAnnulus y w₂, (gPi (Xtilde / (gnorm q₁ * gnorm q₂)) : ℝ) ≤
      (1 + 1 / 2500) * ((Xtilde : ℝ) / Real.log (Xtilde : ℝ)) * (1 / (gnorm q₁ : ℝ)) *
        (chenOuterFn t₁ + 1 / 1000) := by
    refine (Finset.sum_le_sum hterm_q₂).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [hbuck_in, hint_in_le, hdisc_in, hmert_in]
  have hrew : (1 + 1 / 2500) * ((Xtilde : ℝ) / Real.log (Xtilde : ℝ)) * (1 / (gnorm q₁ : ℝ)) *
      (chenOuterFn t₁ + 1 / 1000) =
    (1 + 1 / 2500) * ((Xtilde : ℝ) / Real.log (Xtilde : ℝ)) *
      ((1 / (gnorm q₁ : ℝ)) * (chenOuterFn t₁ + 1 / 1000)) := by ring
  linarith only [hsum_q₂, hrew]

/-- Asymptotic upper bound on Chen's triple-prime total `gChenBilinTotal Xtilde z y`. -/
private lemma chen_bilin_total_upper :
    ∃ N : ℕ, 100 ≤ N ∧ ∀ m : ℕ, N ≤ m →
      let X : ℕ := 1000000 * m
      let Xtilde : ℕ := 1002001 * m
      let z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
      let y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
      (gChenBilinTotal Xtilde z y : ℝ) ≤
        (2 * (gPi X : ℝ)) * (1002001 / 1000000 : ℝ) *
          ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 4 / 1000) := by
  obtain ⟨C_pi, hCpi, hpi⟩ := gPi_asymp
  obtain ⟨C_b, hCb, hbuck⟩ := sum_gPrimeAnnulus_comp_le
  obtain ⟨C_m, hCm, hmert⟩ := gMertens_sum_inv_error
  obtain ⟨N₀, hN₀, hpar⟩ := chen_param_asymptotics 1 le_rfl
  have hev : ∀ᶠ x : ℝ in atTop,
      C_pi / (Real.log x / 5) ≤ 1 / 10000 ∧
      C_pi / Real.log x ≤ 1 / 10000 ∧
      1 / (x ^ (1 / 4 : ℝ) / 2) ≤ 1 / 100000 ∧
      (20000 : ℝ) * (4 + 16 * ((1 / 2 - chenULo) / 20000)) * (C_b / (chenULo * Real.log x)) ≤ 1 / 10000 ∧
      (20000 : ℝ) * (2 + 12 * ((chenTHi - chenTLo) / 20000)) * (C_b / (chenTLo * Real.log x)) ≤ 1 / 10000 ∧
      C_m / ((1 / 8 - 1 / 1000000 : ℝ) * Real.log x) ≤ 1 / 10 := by
    have h1 : Tendsto (fun x : ℝ => C_pi / (Real.log x / 5)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.atTop_div_const (by norm_num))
    have h2 : Tendsto (fun x : ℝ => C_pi / Real.log x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h3 : Tendsto (fun x : ℝ => 1 / (x ^ (1 / 4 : ℝ) / 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).atTop_div_const (by norm_num))
    have h4 : Tendsto (fun x : ℝ => (20000 : ℝ) * (4 + 16 * ((1 / 2 - chenULo) / 20000)) * (C_b / (chenULo * Real.log x)))
        atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by unfold chenULo; norm_num) Real.tendsto_log_atTop))
    have h5 : Tendsto (fun x : ℝ => (20000 : ℝ) * (2 + 12 * ((chenTHi - chenTLo) / 20000)) * (C_b / (chenTLo * Real.log x)))
        atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by unfold chenTLo; norm_num) Real.tendsto_log_atTop))
    have h6 : Tendsto (fun x : ℝ => C_m / ((1 / 8 - 1 / 1000000 : ℝ) * Real.log x)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) Real.tendsto_log_atTop)
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
      h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
      h3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100000)),
      h4.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
      h5.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
      h6.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with x hx1 hx2 hx3 hx4 hx5 hx6
    exact ⟨hx1.le, hx2.le, hx3.le, hx4.le, hx5.le, hx6.le⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X1, hX1⟩ := hev
  refine ⟨max N₀ (⌈X1⌉₊ + 1), le_trans hN₀ (le_max_left _ _), fun m hm => ?_⟩
  set X : ℕ := 1000000 * m
  set Xtilde : ℕ := 1002001 * m
  set z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  set D : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (1 : ℝ)
  have hp := hpar m (le_trans (le_max_left _ _) hm) X Xtilde z z' y D rfl rfl rfl rfl rfl rfl
  rcases hp with ⟨hz10, hz_lt_z', hz'_lt_y, hy_lt_X, hXt_lt_y3, _, _, hXTLo_le_z, hy_le_XTHi,
    hXtTLo_le_z, hy_le_XtTHi, hXtULo_le_y, hExp2, h2_le_XTLo, h2_le_XtULo, _, _, _, _, _, _,
    _, _, _, _, hlogz_ge, _, _, _, _, hsqrt_q⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hExp2
  have hXt_ge_X : (X : ℝ) ≤ (Xtilde : ℝ) := by exact_mod_cast (by omega : X ≤ Xtilde)
  have hXt_pos : (0 : ℝ) < (Xtilde : ℝ) := lt_of_lt_of_le hX_pos hXt_ge_X
  have hExp2_Xt : Real.exp 2 ≤ (Xtilde : ℝ) := hExp2.trans hXt_ge_X
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hlogXt_ge : Real.log (X : ℝ) ≤ Real.log (Xtilde : ℝ) := Real.log_le_log hX_pos hXt_ge_X
  have hlogXt_pos : 0 < Real.log (Xtilde : ℝ) := lt_of_lt_of_le hlogX_pos hlogXt_ge
  have hX_ge_X1 : X1 ≤ (X : ℝ) := by
    have h1 : X1 ≤ (⌈X1⌉₊ : ℝ) := Nat.le_ceil X1
    have h2 : (⌈X1⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := le_trans (le_max_right N₀ _) hm; omega : ⌈X1⌉₊ ≤ m)
    have h3 : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : m ≤ X)
    linarith only [h1, h2, h3]
  obtain ⟨hpi_in_err, hpi_X_err, hN3_err, hbuck_in_err, hbuck_out_err, hCm_err⟩ := hX1 (X : ℝ) hX_ge_X1
  -- Step 1: Combinatorial upper bound on gChenBilinTotal via triples (q₁, q₂, q₃)
  have hcomb_nat : gChenBilinTotal Xtilde z y ≤
      2 * ∑ q₁ ∈ gPrimeAnnulus z y,
        ∑ q₂ ∈ gPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ + 1),
          gPi (Xtilde / (gnorm q₁ * gnorm q₂)) := by
    unfold gChenBilinTotal
    refine Nat.mul_le_mul_left 2 ?_
    set S_tgt := (gPrimaryBall Xtilde ×ˢ gPrimaryBall y).filter (fun t =>
      IsChenBimodule y t.1 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
      gnorm t.1 * gnorm t.2 ≤ Xtilde)
    set T_src := (gPrimeAnnulus z y).sigma fun q₁ =>
      (gPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ + 1)).sigma fun q₂ =>
        gPrimaryPrimes (Xtilde / (gnorm q₁ * gnorm q₂))
    have hcard_T : T_src.card = ∑ q₁ ∈ gPrimeAnnulus z y,
        ∑ q₂ ∈ gPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ + 1),
          gPi (Xtilde / (gnorm q₁ * gnorm q₂)) := by
      simp only [T_src, Finset.card_sigma, gPi]
    rw [← hcard_T]
    refine Finset.card_le_card_of_surjOn (fun s => (primary (s.2.1 * s.2.2), s.1)) ?_
    rintro ⟨m', q₁⟩ ht
    simp only [Finset.mem_coe, S_tgt, Finset.mem_filter, Finset.mem_product] at ht
    rcases ht with ⟨⟨_, _⟩, ⟨_, q₂, q₃, hq₂_pp, hq₃_pp, hq₂_ge, hq₂₃, hm_eq⟩, hq₁_pp, hq₁_ge, hq₁_lt, hprod_le⟩
    have hgn_m : gnorm m' = gnorm q₂ * gnorm q₃ := by rw [hm_eq, gnorm_primary, gnorm_mul]
    rw [hgn_m] at hprod_le
    have hq₁_pos : 0 < gnorm q₁ := by omega
    have hq₂_sq : gnorm q₂ ^ 2 * gnorm q₁ ≤ Xtilde := by
      calc gnorm q₂ ^ 2 * gnorm q₁ = gnorm q₂ * gnorm q₂ * gnorm q₁ := by ring
        _ ≤ gnorm q₂ * gnorm q₃ * gnorm q₁ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq₂₃)
        _ ≤ Xtilde := hprod_le
    have hq₂_le_sqrt : gnorm q₂ ≤ ⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ := by
      refine Nat.le_floor ?_
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity), le_div_iff₀ (by exact_mod_cast hq₁_pos)]
      exact_mod_cast hq₂_sq
    have hq₃_le : gnorm q₃ ≤ Xtilde / (gnorm q₁ * gnorm q₂) := by
      refine Nat.le_div_iff_mul_le (Nat.mul_pos hq₁_pos (by omega)) |>.2 ?_
      linarith only [hprod_le]
    refine ⟨⟨q₁, ⟨q₂, q₃⟩⟩, ?_, Prod.ext hm_eq.symm rfl⟩
    simp only [Finset.mem_coe, T_src, Finset.mem_sigma, gPrimeAnnulus, Finset.mem_filter, mem_gPrimaryPrimes]
    exact ⟨⟨⟨hq₁_pp, by omega⟩, hq₁_ge⟩, ⟨⟨hq₂_pp, by omega⟩, hq₂_ge⟩, ⟨hq₃_pp, hq₃_le⟩⟩
  have hcomb_r : (gChenBilinTotal Xtilde z y : ℝ) ≤
      2 * ∑ q₁ ∈ gPrimeAnnulus z y,
        ∑ q₂ ∈ gPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ + 1),
          (gPi (Xtilde / (gnorm q₁ * gnorm q₂)) : ℝ) := by
    exact_mod_cast hcomb_nat
  -- Step 2: Bound inner sum over q₂ via chen_bilin_inner_bound
  have hinner : ∀ q₁ ∈ gPrimeAnnulus z y,
      ∑ q₂ ∈ gPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (gnorm q₁ : ℝ))⌋₊ + 1),
          (gPi (Xtilde / (gnorm q₁ * gnorm q₂)) : ℝ) ≤
      (1 + 1 / 2500) * ((Xtilde : ℝ) / Real.log (Xtilde : ℝ)) *
        ((1 / (gnorm q₁ : ℝ)) * (chenOuterFn (Real.log (gnorm q₁ : ℝ) / Real.log (Xtilde : ℝ)) + 1 / 1000)) :=
    fun q₁ hq₁ => chen_bilin_inner_bound hCpi hpi hCb hbuck hz10 (by omega) (by omega) hExp2
      hy_le_XTHi hXtTLo_le_z hy_le_XtTHi hXtULo_le_y h2_le_XtULo hpi_in_err hN3_err hbuck_in_err hsqrt_q hq₁
  -- Step 3: Sum over q₁ ∈ gPrimeAnnulus z y and apply sum_gPrimeAnnulus_comp_le to chenOuterFn!
  have hsum_outer := hcomb_r.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by norm_num))
  rw [← Finset.mul_sum] at hsum_outer
  have hsplit_q₁ : ∑ q₁ ∈ gPrimeAnnulus z y, (1 / (gnorm q₁ : ℝ)) *
        (chenOuterFn (Real.log (gnorm q₁ : ℝ) / Real.log (Xtilde : ℝ)) + 1 / 1000) =
      (∑ q₁ ∈ gPrimeAnnulus z y, (1 / (gnorm q₁ : ℝ)) * chenOuterFn (Real.log (gnorm q₁ : ℝ) / Real.log (Xtilde : ℝ))) +
      (1 / 1000 : ℝ) * ∑ q₁ ∈ gPrimeAnnulus z y, (1 : ℝ) / (gnorm q₁ : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit_q₁] at hsum_outer
  have hbuck_out := hbuck (Xtilde : ℝ) chenTLo chenTHi 2 12 20000 z y hExp2_Xt
    (by unfold chenTLo; norm_num) (by unfold chenTLo chenTHi; norm_num)
    (h2_le_XTLo.trans (Real.rpow_le_rpow hX_pos.le hXt_ge_X (by unfold chenTLo; norm_num)))
    hXtTLo_le_z hy_le_XtTHi (by norm_num) (by norm_num) (by norm_num) chenOuterFn
    (fun t ht => by
      unfold chenOuterFn
      have h1 : 1 ≤ (1 - t - chenULo) / chenULo := by unfold chenULo chenTHi at *; linarith only [ht.2]
      have h2 : (1 - t - chenULo) / chenULo ≤ 2 := by unfold chenULo chenTLo at *; linarith only [ht.1]
      have h1mt : 1 / 2 ≤ 1 - t := by unfold chenTHi at ht; linarith only [ht.2]
      have hlog_le : Real.log ((1 - t - chenULo) / chenULo) ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by linarith only [h1] : 0 < (1 - t - chenULo) / chenULo)
        linarith only [h, h2]
      exact ⟨div_nonneg (Real.log_nonneg h1) (by linarith only [h1mt]),
        by rw [div_le_iff₀ (by linarith only [h1mt])]; linarith only [hlog_le, h1mt]⟩)
    (fun x hx y' hy' => by
      -- Elementary Lipschitz bound |chenOuterFn x - chenOuterFn y'| ≤ 12 * |x - y'|
      have hlip_le : ∀ a b : ℝ, a ∈ Set.Icc chenTLo chenTHi → b ∈ Set.Icc chenTLo chenTHi → a ≤ b →
          |chenOuterFn a - chenOuterFn b| ≤ 12 * (b - a) := by
        intro a b ha hb hab
        unfold chenOuterFn
        set Aa := (1 - a - chenULo) / chenULo
        set Ab := (1 - b - chenULo) / chenULo
        have hAb1 : 1 ≤ Ab := by dsimp only [Ab]; unfold chenULo chenTHi at *; linarith only [hb.2]
        have hAb2 : Ab ≤ 2 := by dsimp only [Ab]; unfold chenULo chenTLo at *; linarith only [hb.1]
        have hAa_ge : Ab ≤ Aa := by dsimp only [Aa, Ab]; unfold chenULo; linarith only [hab]
        have h1ma : 1 / 2 ≤ 1 - a := by unfold chenTHi at ha; linarith only [ha.2]
        have h1mb : 1 / 2 ≤ 1 - b := by unfold chenTHi at hb; linarith only [hb.2]
        have hlog_diff : |Real.log Aa - Real.log Ab| ≤ 4 * (b - a) := by
          have hAa_pos : 0 < Aa := by linarith only [hAb1, hAa_ge]
          have hAb_pos : 0 < Ab := by linarith only [hAb1]
          rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hAb_pos hAa_ge)),
            ← Real.log_div hAa_pos.ne' hAb_pos.ne']
          have h1 := Real.log_le_sub_one_of_pos (div_pos hAa_pos hAb_pos)
          have h2 : Aa / Ab - 1 = (Aa - Ab) / Ab := by field_simp [hAb_pos.ne']
          have h3 : (Aa - Ab) / Ab ≤ Aa - Ab := div_le_self (by linarith only [hAa_ge]) hAb1
          have h4 : Aa - Ab = (b - a) / chenULo := by dsimp only [Aa, Ab]; ring
          have h5 : (b - a) / chenULo ≤ 4 * (b - a) := by unfold chenULo; linarith only [hab]
          linarith only [h1, h2, h3, h4, h5]
        have hlogAb_le : |Real.log Ab| ≤ 1 := by
          rw [abs_of_nonneg (Real.log_nonneg hAb1)]
          have := Real.log_le_sub_one_of_pos (by linarith only [hAb1] : 0 < Ab); linarith only [this, hAb2]
        have hinv_diff : |1 / (1 - a) - 1 / (1 - b)| ≤ 4 * (b - a) := by
          have h1 : 1 / (1 - a) - 1 / (1 - b) = -(b - a) / ((1 - a) * (1 - b)) := by
            field_simp [(show 1 - a ≠ 0 by linarith only [h1ma]), (show 1 - b ≠ 0 by linarith only [h1mb])]; ring
          rw [h1, abs_div, abs_neg, abs_of_nonneg (sub_nonneg.2 hab),
            abs_of_pos (show 0 < (1 - a) * (1 - b) by nlinarith only [h1ma, h1mb]),
            div_le_iff₀ (show 0 < (1 - a) * (1 - b) by nlinarith only [h1ma, h1mb])]
          have hprod : (1 / 4 : ℝ) ≤ (1 - a) * (1 - b) := by nlinarith only [h1ma, h1mb]
          nlinarith only [hprod, hab]
        have hsplit : Real.log Aa / (1 - a) - Real.log Ab / (1 - b) =
            (Real.log Aa - Real.log Ab) / (1 - a) + Real.log Ab * (1 / (1 - a) - 1 / (1 - b)) := by ring
        rw [hsplit]
        have htri := abs_add_le ((Real.log Aa - Real.log Ab) / (1 - a)) (Real.log Ab * (1 / (1 - a) - 1 / (1 - b)))
        rw [abs_div, abs_of_pos (show 0 < 1 - a by linarith only [h1ma]), abs_mul] at htri
        have ht1 : |Real.log Aa - Real.log Ab| / (1 - a) ≤ 8 * (b - a) := by
          rw [div_le_iff₀ (by linarith only [h1ma])]; nlinarith only [hlog_diff, h1ma, hab]
        have ht2 : |Real.log Ab| * |1 / (1 - a) - 1 / (1 - b)| ≤ 4 * (b - a) := by
          have := mul_le_mul hlogAb_le hinv_diff (abs_nonneg _) (by norm_num); linarith only [this]
        linarith only [htri, ht1, ht2]
      rcases le_total x y' with hxy | hyx
      · rw [abs_sub_comm x y', abs_of_nonneg (sub_nonneg.2 hxy)]; exact hlip_le x y' hx hy' hxy
      · rw [abs_sub_comm (chenOuterFn x), abs_of_nonneg (sub_nonneg.2 hyx)]; exact hlip_le y' x hy' hx hyx)
  simp only [Nat.cast_ofNat] at hbuck_out
  -- Bound discretization + Mertens errors of hbuck_out and ∑ 1/q₁
  have hlog_ra : Real.log (chenTHi / chenTLo) ≤ 1 := by
    have hexp : chenTHi / chenTLo ≤ Real.exp 1 := by unfold chenTHi chenTLo; have := Real.exp_one_gt_d9; linarith only [this]
    have h := Real.log_le_log (by unfold chenTHi chenTLo; norm_num) hexp; rwa [Real.log_exp] at h
  have hdisc_out : 2 * 12 * ((chenTHi - chenTLo) / (20000 : ℝ)) * Real.log (chenTHi / chenTLo) ≤ 3 / 10000 := by
    have h1 : 2 * 12 * ((chenTHi - chenTLo) / (20000 : ℝ)) ≤ 3 / 10000 := by unfold chenTLo chenTHi; norm_num
    have hnn : 0 ≤ 2 * 12 * ((chenTHi - chenTLo) / (20000 : ℝ)) := by unfold chenTLo chenTHi; norm_num
    have h2 := mul_le_mul_of_nonneg_left hlog_ra hnn; linarith only [h1, h2]
  have hmert_out : (20000 : ℝ) * (2 + 12 * ((chenTHi - chenTLo) / (20000 : ℝ))) *
      (C_b / (chenTLo * Real.log (Xtilde : ℝ))) ≤ 1 / 10000 := by
    have h1 : C_b / (chenTLo * Real.log (Xtilde : ℝ)) ≤ C_b / (chenTLo * Real.log (X : ℝ)) :=
      div_le_div_of_nonneg_left (by linarith only [hCb]) (mul_pos (by unfold chenTLo; norm_num) hlogX_pos)
        (mul_le_mul_of_nonneg_left hlogXt_ge (by unfold chenTLo; norm_num))
    exact (mul_le_mul_of_nonneg_left h1 (by unfold chenTLo chenTHi; norm_num)).trans hbuck_out_err
  have hinv_q₁ : ∑ q₁ ∈ gPrimeAnnulus z y, (1 : ℝ) / (gnorm q₁ : ℝ) ≤ 2 := by
    have hm := (abs_le.1 (hmert z y (by omega) (by omega))).2
    have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith only [hlogz_ge, hlogX_pos]
    have hlogy_le : Real.log (y : ℝ) ≤ chenTHi * Real.log (X : ℝ) := by
      have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hy_le_XTHi
      rwa [Real.log_rpow hX_pos] at h
    have hratio : Real.log (y : ℝ) / Real.log (z : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hlogz_pos]; unfold chenTHi at hlogy_le; nlinarith only [hlogy_le, hlogz_ge, hlogX_pos]
    have hlog3 : Real.log (Real.log (y : ℝ) / Real.log (z : ℝ)) ≤ 3 / 2 := by
      have h1 : Real.log (Real.log (y : ℝ) / Real.log (z : ℝ)) ≤ Real.log 3 :=
        Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < y))) hlogz_pos) hratio
      have h2 : (3 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
        have h := Real.sum_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num) 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
        norm_num at h; linarith only [h]
      have h3 := Real.log_le_log (by norm_num) h2
      rw [Real.log_exp] at h3; linarith only [h1, h3]
    have hCm_le : C_m / Real.log (z : ℝ) ≤ 1 / 10 :=
      (div_le_div_of_nonneg_left hCm.le (by linarith only [hlogX_pos]) hlogz_ge).trans hCm_err
    linarith only [hm, hlog3, hCm_le]
  -- Compare 4 * (Xtilde / log Xtilde) to (2 * gPi X) * (1002001 / 1000000)
  have hpi_X_ge : (1 - 1 / 10000) * ((X : ℝ) / Real.log (X : ℝ)) ≤ (gPi X : ℝ) := by
    have h1 := (abs_le.1 (hpi X (by omega))).1
    have h2 : C_pi * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 = (C_pi / Real.log (X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    have h3 := mul_le_mul_of_nonneg_right hpi_X_err (div_nonneg hX_pos.le hlogX_pos.le)
    linarith only [h1, h2, h3]
  have hXt_div_le : (Xtilde : ℝ) / Real.log (Xtilde : ℝ) ≤
      (1002001 / 1000000 : ℝ) * (1 / (1 - 1 / 10000)) * (gPi X : ℝ) := by
    have h1 : (Xtilde : ℝ) / Real.log (Xtilde : ℝ) ≤ (Xtilde : ℝ) / Real.log (X : ℝ) :=
      div_le_div_of_nonneg_left hXt_pos.le hlogX_pos hlogXt_ge
    have h2 : (Xtilde : ℝ) / Real.log (X : ℝ) = (1002001 / 1000000 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := by
      dsimp only [Xtilde, X]; push_cast; ring
    have h3 : (X : ℝ) / Real.log (X : ℝ) ≤ (1 / (1 - 1 / 10000)) * (gPi X : ℝ) := by
      nlinarith only [hpi_X_ge]
    nlinarith only [h1, h2, h3]
  have hI_chen_le1 : ∫ t in chenTLo..chenTHi, chenOuterFn t / t ≤ 1 := chen_outer_integral_le_one
  have hI_chen_nn : 0 ≤ ∫ t in chenTLo..chenTHi, chenOuterFn t / t := by
    refine intervalIntegral.integral_nonneg (by unfold chenTLo chenTHi; norm_num) fun t ht => ?_
    unfold chenOuterFn
    have h1 : 1 ≤ (1 - t - chenULo) / chenULo := by unfold chenULo chenTHi at *; linarith only [ht.2]
    have h1mt : 0 < 1 - t := by unfold chenTHi at ht; linarith only [ht.2]
    have ht_pos : 0 < t := by unfold chenTLo at ht; linarith only [ht.1]
    exact div_nonneg (div_nonneg (Real.log_nonneg h1) h1mt.le) ht_pos.le
  have houter_bd : (∑ q₁ ∈ gPrimeAnnulus z y, (1 / (gnorm q₁ : ℝ)) * chenOuterFn (Real.log (gnorm q₁ : ℝ) / Real.log (Xtilde : ℝ))) +
      (1 / 1000 : ℝ) * ∑ q₁ ∈ gPrimeAnnulus z y, (1 : ℝ) / (gnorm q₁ : ℝ) ≤
      (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000 := by
    linarith only [hbuck_out, hdisc_out, hmert_out, hinv_q₁]
  rw [← mul_assoc] at hsum_outer
  have h1 := hsum_outer.trans (mul_le_mul_of_nonneg_left houter_bd (by positivity))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXt_div_le (by norm_num : (0 : ℝ) ≤ 2 * (1 + 1 / 2500)))
    (by linarith only [hI_chen_nn] : 0 ≤ (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000)
  have hrew : 2 * (1 + 1 / 2500) * ((1002001 / 1000000 : ℝ) * (1 / (1 - 1 / 10000)) * (gPi X : ℝ)) *
      ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000) =
    (2 * (gPi X : ℝ)) * (1002001 / 1000000 : ℝ) *
      (((1 + 1 / 2500) / (1 - 1 / 10000)) * ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000)) := by ring
  have hcoef : ((1 + 1 / 2500 : ℝ) / (1 - 1 / 10000)) * ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000) ≤
      (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 4 / 1000 := by
    nlinarith only [hI_chen_le1, hI_chen_nn]
  have h3 := mul_le_mul_of_nonneg_left hcoef (by positivity : 0 ≤ (2 * (gPi X : ℝ)) * (1002001 / 1000000 : ℝ))
  have hrew0 : 2 * ((1 + 1 / 2500) * ((Xtilde : ℝ) / Real.log (Xtilde : ℝ))) *
      ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000) =
    2 * (1 + 1 / 2500) * ((Xtilde : ℝ) / Real.log (Xtilde : ℝ)) *
      ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000) := by ring
  linarith only [h1, h2, hrew, hrew0, h3]

/-- Term 3 upper bound:
`(1/2) * S(B̃, P_w(z')) ≤ (2 * gPi X) * chenV w z * ((sieveConst/8) * ((1002001/1000000) * I_chen + 6/1000)) + C₃ * Xtilde / (log Xtilde)^20`. -/
private lemma chen_term3_upper :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∃ N : ℕ, 100 ≤ N ∧ ∀ w : ZInt,
      Even (gnorm w) → N ≤ gnorm w →
      let X : ℕ := 1000000 * gnorm w
      let Xtilde : ℕ := 1002001 * gnorm w
      let z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
      let z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
      let y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
      let S3 := ((chenBilinIdx Xtilde z y).filter
        (fun t => ∀ r ∈ chenSiftPrimes w z', ¬ r ∣ w - t.1.1 * t.1.2 * t.2)).card
      (1 / 2 : ℝ) * (S3 : ℝ) ≤
        (2 * (gPi X : ℝ)) * chenV w z *
          ((sieveConst / 8) * ((1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 6 / 1000)) +
        C₃ * (Xtilde : ℝ) / (Real.log (Xtilde : ℝ)) ^ (20 : ℝ) := by
  obtain ⟨Cs, hCs, hsieve⟩ := gaussian_linear_sieve_upper
  obtain ⟨B_bv, C_bv, hBbv, hCbv, hbv⟩ := gaussian_bv_chen_bilinear 20 (by norm_num)
  obtain ⟨_, _, N_V, hNV, hVbds⟩ := chen_V_bounds
  obtain ⟨N_tot, hNtot, htot_bd⟩ := chen_bilin_total_upper
  let B₃ : ℝ := B_bv + 10
  have hB₃ : 1 ≤ B₃ := by dsimp only [B₃]; linarith only [hBbv]
  obtain ⟨N₀, hN₀, hpar⟩ := chen_param_asymptotics B₃ hB₃
  have hev : ∀ᶠ x : ℝ in atTop,
      (2 : ℝ) ^ B_bv ≤ (Real.log x) ^ (10 : ℝ) ∧
      3 * Cs * (Real.log x / 8) ^ (-(1 / 10 : ℝ)) ≤ 1 / 10000 := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ (10 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 10)).comp Real.tendsto_log_atTop
    have h2 : Tendsto (fun x : ℝ => 3 * Cs * (Real.log x / 8) ^ (-(1 / 10 : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
        (Real.tendsto_log_atTop.atTop_div_const (by norm_num)))
    filter_upwards [h1.eventually (eventually_ge_atTop ((2 : ℝ) ^ B_bv)),
      h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))] with x hx1 hx2
    exact ⟨hx1, hx2.le⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X1, hX1⟩ := hev
  refine ⟨C_bv / 2, by positivity, max (max N₀ N_V) (max N_tot (⌈X1⌉₊ + 1)),
    le_trans hN₀ (le_trans (le_max_left _ _) (le_max_left _ _)), fun w heven hw_ge => ?_⟩
  set m := gnorm w
  set X : ℕ := 1000000 * m
  set Xtilde : ℕ := 1002001 * m
  set z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  set D : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B₃
  have hm_N0 : N₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw_ge
  have hm_NV : N_V ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hw_ge
  have hm_Ntot : N_tot ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw_ge
  have hp := hpar m hm_N0 X Xtilde z z' y D rfl rfl rfl rfl rfl rfl
  rcases hp with ⟨hz10, hz_lt_z', hz'_lt_y, _, _, hXt10_le_z, hy_le_Xt910, _, _, _, _, _,
    hExp2, _, _, hD_ge1, hD_le_X, _, hz'_le_D, _, _, _, _, hs2_ge, hs2_le, _, _, _, _, hlogDy, _⟩
  obtain ⟨hVz_pos, _, hVz'_le⟩ := hVbds w heven hm_NV
  have htot := htot_bd m hm_Ntot
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hExp2
  have hXt_ge_X : (X : ℝ) ≤ (Xtilde : ℝ) := by exact_mod_cast (by omega : X ≤ Xtilde)
  have hXt_le_2X : (Xtilde : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : Xtilde ≤ 2 * X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hw0 : w ≠ 0 := (gnorm_pos_iff w).1 (by omega)
  have hX_ge_X1 : X1 ≤ (X : ℝ) := by
    have h1 : X1 ≤ (⌈X1⌉₊ : ℝ) := Nat.le_ceil X1
    have h2 : (⌈X1⌉₊ : ℝ) ≤ (m : ℝ) := by
      have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw_ge
      exact_mod_cast (by omega : ⌈X1⌉₊ ≤ m)
    have h3 : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : m ≤ X)
    linarith only [h1, h2, h3]
  obtain ⟨h2B_le, hCs_small⟩ := hX1 (X : ℝ) hX_ge_X1
  have hup := hsieve (chenBilinIdx Xtilde z y) (fun t => w - t.1.1 * t.1.2 * t.2)
    (chenSiftPrimes w z') (gChenBilinTotal Xtilde z y : ℝ) D (z' : ℝ)
    (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 2 ≤ z')) hz'_le_D
    (fun p hp => by
      rcases (mem_chenSiftPrimes (by omega)).1 hp with ⟨hpp, hlt, hnd⟩
      exact ⟨hpp, three_le_gnorm_of_not_dvd_even heven hpp hnd, by exact_mod_cast hlt.le⟩)
  -- Bound remainder via gaussian_bv_chen_bilinear
  have hrem_le : ∑ d ∈ (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ chenSiftPrimes w z'),
        |(((chenBilinIdx Xtilde z y).filter (fun t => d ∣ w - t.1.1 * t.1.2 * t.2)).card : ℝ) -
          (gChenBilinTotal Xtilde z y : ℝ) / (gPhi d : ℝ)| ≤
      C_bv * (Xtilde : ℝ) / (Real.log (Xtilde : ℝ)) ^ (20 : ℝ) := by
    have hcongr : ∑ d ∈ (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ chenSiftPrimes w z'),
          |(((chenBilinIdx Xtilde z y).filter (fun t => d ∣ w - t.1.1 * t.1.2 * t.2)).card : ℝ) -
            (gChenBilinTotal Xtilde z y : ℝ) / (gPhi d : ℝ)| =
        ∑ d ∈ (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ chenSiftPrimes w z'),
          |(gChenBilinCount Xtilde z y d w : ℝ) - (gChenBilinTotal Xtilde z y : ℝ) / (gPhi d : ℝ)| := by
      refine Finset.sum_congr rfl fun d _ => ?_
      have hcard : ((chenBilinIdx Xtilde z y).filter (fun t => d ∣ w - t.1.1 * t.1.2 * t.2)).card =
          gChenBilinCount Xtilde z y d w := by
        unfold chenBilinIdx gChenBilinCount; congr 1; ext t; simp only [Finset.mem_filter]; tauto
      rw [hcard]
    rw [hcongr]
    have hsub : (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ chenSiftPrimes w z') ⊆
        (gPrimaryBall ⌊D⌋₊).filter (fun d => IsCoprime w d) := fun d hd => by
      rcases Finset.mem_filter.1 hd with ⟨hdb, _, hpf⟩
      exact Finset.mem_filter.2 ⟨hdb, isCoprime_of_sift_factors hw0 (mem_gPrimaryBall.1 hdb).1 hpf⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans ?_
    have hD_le_bv : (⌊D⌋₊ : ℝ) ≤ Real.sqrt (Xtilde : ℝ) / (Real.log (Xtilde : ℝ)) ^ B_bv := by
      refine (Nat.floor_le (by linarith only [hz'_le_D, (by exact_mod_cast (by omega : 0 ≤ z') : (0 : ℝ) ≤ z')])).trans ?_
      dsimp only [D]
      have hlogXt_le : Real.log (Xtilde : ℝ) ≤ 2 * Real.log (X : ℝ) := by
        have h1 : Real.log (Xtilde : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
          Real.log_le_log (lt_of_lt_of_le hX_pos hXt_ge_X) hXt_le_2X
        rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
        have hlog2 : Real.log (2 : ℝ) ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
        have hlogX_ge2 : 2 ≤ Real.log (X : ℝ) := by
          have := Real.log_le_log (Real.exp_pos 2) hExp2; rwa [Real.log_exp] at this
        linarith only [h1, hlog2, hlogX_ge2]
      have hpow_le : (Real.log (Xtilde : ℝ)) ^ B_bv ≤ (Real.log (X : ℝ)) ^ B₃ := by
        have h1 : (Real.log (Xtilde : ℝ)) ^ B_bv ≤ (2 * Real.log (X : ℝ)) ^ B_bv :=
          Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Xtilde))) hlogXt_le hBbv.le
        rw [Real.mul_rpow (by norm_num) hlogX_pos.le] at h1
        have h2 : (2 : ℝ) ^ B_bv * (Real.log (X : ℝ)) ^ B_bv ≤ (Real.log (X : ℝ)) ^ (10 : ℝ) * (Real.log (X : ℝ)) ^ B_bv :=
          mul_le_mul_of_nonneg_right h2B_le (Real.rpow_nonneg hlogX_pos.le _)
        rw [← Real.rpow_add hlogX_pos, add_comm] at h2
        exact h1.trans h2
      have hsq : Real.sqrt (X : ℝ) ≤ Real.sqrt (Xtilde : ℝ) := Real.sqrt_le_sqrt hXt_ge_X
      exact div_le_div₀ (Real.sqrt_nonneg _) hsq (Real.rpow_pos_of_pos (lt_of_lt_of_le hlogX_pos (Real.log_le_log hX_pos hXt_ge_X)) _) hpow_le
    exact hbv Xtilde (by omega) ⌊D⌋₊ hD_ge1 (by omega) hD_le_bv z y hXt10_le_z hy_le_Xt910 w
  -- Upper bound sieveF s₂ + Cs * (log D)^(-1/10) * sieveHPlus s₂ ≤ (sieveConst / 2) * (1 + 1 / 5000)
  set s₂ := Real.log D / Real.log (z' : ℝ)
  have hF2_le : sieveF s₂ + Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s₂ ≤
      (sieveConst / 2) * (1 + 1 / 2000) := by
    have hF_eq : sieveF s₂ = sieveConst / s₂ := sieveF_Icc_one_three (by linarith only [hs2_ge]) (by linarith only [hs2_le])
    have hF_bd : sieveF s₂ ≤ (sieveConst / 2) * (1 + 1 / 5000) := by
      rw [hF_eq, div_le_iff₀ (by linarith only [hs2_ge])]
      have hsc_pos : 0 < sieveConst := by linarith only [sieveConst_bounds.1]
      nlinarith only [hs2_ge, hsc_pos]
    have hD_ge_Dy : Real.log (X : ℝ) / 8 ≤ Real.log D := by
      have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
      have hD_pos : 0 < D := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < z')) hz'_le_D
      exact hlogDy.trans (Real.log_le_log (div_pos hD_pos (by linarith only [hy1])) (div_le_self hD_pos.le hy1))
    have hH_le3 : sieveHPlus s₂ ≤ 3 := by
      unfold sieveHPlus; rw [if_pos (by linarith only [hs2_le])]
      have hdiv : 3 / s₂ ≤ 3 := div_le_self (by norm_num) (by linarith only [hs2_ge])
      have he3 : Real.exp (-3) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
      nlinarith only [hdiv, he3, Real.exp_pos (-3 : ℝ)]
    have hrp : (Real.log D) ^ (-(1 / 10 : ℝ)) ≤ (Real.log (X : ℝ) / 8) ^ (-(1 / 10 : ℝ)) := by
      rw [Real.rpow_neg (by linarith only [hD_ge_Dy, hlogX_pos]), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hD_ge_Dy (by norm_num))
    have herr_bd : Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s₂ ≤ 1 / 10000 := by
      have h1 := mul_le_mul_of_nonneg_left hH_le3
        (mul_nonneg (by linarith only [hCs] : 0 ≤ Cs)
          (Real.rpow_nonneg (by linarith only [hD_ge_Dy, hlogX_pos] : 0 ≤ Real.log D) (-(1 / 10 : ℝ))))
      have h2 := mul_le_mul_of_nonneg_left hrp (by linarith only [hCs] : 0 ≤ Cs)
      linarith only [h1, h2, hCs_small]
    have hsc3 := sieveConst_bounds.1
    linarith only [hF_bd, herr_bd, hsc3]
  -- Assemble Term 3 with factor 1/2
  have hI_chen_le1 : ∫ t in chenTLo..chenTHi, chenOuterFn t / t ≤ 1 := chen_outer_integral_le_one
  have hI_chen_nn : 0 ≤ ∫ t in chenTLo..chenTHi, chenOuterFn t / t := by
    refine intervalIntegral.integral_nonneg (by unfold chenTLo chenTHi; norm_num) fun t ht => ?_
    unfold chenOuterFn
    have h1 : 1 ≤ (1 - t - chenULo) / chenULo := by unfold chenULo chenTHi at *; linarith only [ht.2]
    have h1mt : 0 < 1 - t := by unfold chenTHi at ht; linarith only [ht.2]
    have ht_pos : 0 < t := by unfold chenTLo at ht; linarith only [ht.1]
    exact div_nonneg (div_nonneg (Real.log_nonneg h1) h1mt.le) ht_pos.le
  have hVz'_nn : 0 ≤ chenV w z' := by
    unfold chenV
    refine Finset.prod_nonneg fun p hp => ?_
    rcases (mem_chenSiftPrimes (by omega)).1 hp with ⟨hpp, _, hnd⟩
    have h5 : (3 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast three_le_gnorm_of_not_dvd_even heven hpp hnd
    have h1 : 1 / ((gnorm p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [h5])
    linarith only [h1]
  have hmain_le : (1 / 2 : ℝ) * ((gChenBilinTotal Xtilde z y : ℝ) * chenV w z' *
        (sieveF s₂ + Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s₂)) ≤
      (2 * (gPi X : ℝ)) * chenV w z *
        ((sieveConst / 8) * ((1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 6 / 1000)) := by
    have hprod_le := mul_le_mul (mul_le_mul htot hVz'_le hVz'_nn (by positivity)) hF2_le
      (by
        have hFnn : 0 ≤ sieveF s₂ := by rw [sieveF_Icc_one_three (by linarith only [hs2_ge]) (by linarith only [hs2_le])]; exact div_nonneg (by linarith only [sieveConst_bounds.1]) (by linarith only [hs2_ge])
        have hEnn : 0 ≤ Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s₂ :=
          mul_nonneg (mul_nonneg (by linarith only [hCs]) (Real.rpow_nonneg (by
            have hD_pos : 0 < D := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < z')) hz'_le_D
            have : (1 : ℝ) ≤ D := le_trans (by exact_mod_cast (by omega : 1 ≤ z')) hz'_le_D
            exact Real.log_nonneg this) _)) (sieveHPlus_pos (by linarith only [hs2_ge])).le
        linarith only [hFnn, hEnn])
      (mul_nonneg (by positivity) (mul_nonneg (by norm_num) hVz_pos.le))
    have h1 := mul_le_mul_of_nonneg_left hprod_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hrew : (1 / 2 : ℝ) * ((2 * (gPi X : ℝ)) * (1002001 / 1000000 : ℝ) *
        ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 4 / 1000) *
        ((1 / 2 + 1 / 5000 : ℝ) * chenV w z) * ((sieveConst / 2) * (1 + 1 / 2000))) =
      (2 * (gPi X : ℝ)) * chenV w z * ((sieveConst / 8) *
        ((1002001 / 1000000 : ℝ) * ((1 + 2 / 5000) * (1 + 1 / 2000)) *
          ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 4 / 1000))) := by ring
    rw [hrew] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (by linarith only [sieveConst_bounds.1] : 0 ≤ sieveConst / 8)) (mul_nonneg (by positivity) hVz_pos.le))
    nlinarith only [hI_chen_le1, hI_chen_nn]
  change (1 / 2 : ℝ) * _ ≤ _
  change _ ≤ (gChenBilinTotal Xtilde z y : ℝ) * chenV w z' *
        (sieveF s₂ + Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s₂) +
      ∑ d ∈ (gPrimaryBall ⌊D⌋₊).filter (fun d => gSquarefree d ∧ ∀ p ∈ gPrimeFactors d, p ∈ chenSiftPrimes w z'),
        |(((chenBilinIdx Xtilde z y).filter (fun t => d ∣ w - t.1.1 * t.1.2 * t.2)).card : ℝ) -
          (gChenBilinTotal Xtilde z y : ℝ) / (gPhi d : ℝ)| at hup
  have hdiv2 : (1 / 2 : ℝ) * (C_bv * (Xtilde : ℝ) / (Real.log (Xtilde : ℝ)) ^ (20 : ℝ)) =
      (C_bv / 2) * (Xtilde : ℝ) / (Real.log (Xtilde : ℝ)) ^ (20 : ℝ) := by ring
  nlinarith only [hup, hmain_le, hrem_le, hdiv2]

end

end Zneg2Chen

/-! ### Part 4: Main Theorem `Conjectures.Goldbach.GaussianChenRepresentation` -/

open Zneg2Chen Filter

theorem Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen : (by
  classical
  exact ∃ N : ℕ, ∀ z : Zsqrtd (-2),
    z.re % 2 = 0 → (N : ℤ) ≤ z.norm →
    ∃ p q : Zsqrtd (-2),
      Prime p ∧
      (Prime q ∨ ∃ a b : Zsqrtd (-2), Prime a ∧ Prime b ∧ q = a * b) ∧
      p + q = z) := by
  classical
  obtain ⟨c_M, hcM, N_V, hNV, hVbds⟩ := chen_V_bounds
  obtain ⟨B₁, C₁, hB₁, hC₁, N₁, hN₁, ht1⟩ := chen_term1_lower
  obtain ⟨B₂, C₂, hB₂, hC₂, N₂, hN₂, ht2⟩ := chen_term2_upper
  obtain ⟨C₃, hC₃, N₃, hN₃, ht3⟩ := chen_term3_upper
  obtain ⟨C_pi, hCpi, hpi⟩ := gPi_asymp
  obtain ⟨N₀, hN₀, hpar⟩ := chen_param_asymptotics 1 le_rfl
  -- Eventual threshold so main term c₀ * X / (log X)^2 strictly dominates BV remainders + chenBad
  let c₀ : ℝ := 3 * c_M / 100
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hev : ∀ᶠ x : ℝ in atTop,
      C_pi / Real.log x ≤ 1 / 2 ∧
      (C₁ + C₂ + 2 * C₃) / (Real.log x) ^ (18 : ℝ) < c₀ / 2 ∧
      (1 + 81 * x ^ (1 / 4 : ℝ) + 8 * Real.log x + 640 * x ^ (7 / 8 : ℝ) +
        400 * ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) * x ^ (3 / 8 : ℝ) +
        580 * ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) + 3) < (c₀ / 2) * (x / (Real.log x) ^ 2) := by
    have h1 : Tendsto (fun x : ℝ => C_pi / Real.log x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun x : ℝ => (C₁ + C₂ + 2 * C₃) / (Real.log x) ^ (18 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 18)).comp Real.tendsto_log_atTop)
    have h3 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (2 : ℝ) ≤ x ^ (1 / 16 : ℝ) :=
      eventually_log_rpow_le_rpow 2 (1 / 16) (by norm_num)
    have h4 : ∀ᶠ x : ℝ in atTop, (6000 / c₀) * x ^ (7 / 8 : ℝ) ≤ x ^ (15 / 16 : ℝ) :=
      eventually_mul_rpow_le_rpow (by norm_num) _
    have h5 : ∀ᶠ x : ℝ in atTop, Real.exp 10 ≤ x := eventually_ge_atTop _
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h2.eventually (gt_mem_nhds (by positivity : 0 < c₀ / 2)), h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 10) hx5
    have hx_ge1 : 1 ≤ x := le_trans (by have := Real.add_one_le_exp (10 : ℝ); linarith only [this]) hx5
    have hlog_pos : 0 < Real.log x := by
      have := Real.log_le_log (Real.exp_pos 10) hx5; rw [Real.log_exp] at this; linarith only [this]
    refine ⟨hx1.le, hx2, ?_⟩
    -- Bound LHS ≤ 2000 * x^(7/8) and RHS ≥ (c₀ / 2) * x^(15/16)
    have h1_le : (1 : ℝ) ≤ x ^ (7 / 8 : ℝ) := Real.one_le_rpow hx_ge1 (by norm_num)
    have h14_le : x ^ (1 / 4 : ℝ) ≤ x ^ (7 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
    have hlog_le : Real.log x ≤ x ^ (7 / 8 : ℝ) := by
      have ha : Real.log x ≤ x ^ (1 / 2 : ℝ) * 2 := by
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx_pos)
        rw [Real.log_sqrt hx_pos.le, Real.sqrt_eq_rpow] at h; linarith only [h]
      have hb : x ^ (1 / 2 : ℝ) ≤ x ^ (7 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
      have hc : (Real.log x) ^ (2 : ℝ) ≤ x ^ (1 / 16 : ℝ) := hx3
      rw [Real.rpow_two] at hc
      have hsq : Real.log x ≤ (Real.log x) ^ 2 := by
        have h10 : 10 ≤ Real.log x := by have := Real.log_le_log (Real.exp_pos 10) hx5; rwa [Real.log_exp] at this
        nlinarith only [h10]
      exact hsq.trans (hc.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)))
    have h13_le : ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) ≤ 2 * x ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hx_pos.le]
      have hc : (1003 / 1000 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow (by norm_num) (by norm_num : (1003 / 1000 : ℝ) ≤ 8) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
          rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
        linarith only [this, h8]
      exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx_pos.le _)
    have hprod_le : ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) * x ^ (3 / 8 : ℝ) ≤ 2 * x ^ (7 / 8 : ℝ) := by
      have h1' := mul_le_mul_of_nonneg_right h13_le (Real.rpow_nonneg hx_pos.le (3 / 8 : ℝ))
      rw [mul_assoc, ← Real.rpow_add hx_pos] at h1'
      have h2' : x ^ ((1 / 3 : ℝ) + 3 / 8) ≤ x ^ (7 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
      linarith only [h1', h2']
    have h13_78 : ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) ≤ 2 * x ^ (7 / 8 : ℝ) :=
      h13_le.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)) (by norm_num))
    have hlhs_le : 1 + 81 * x ^ (1 / 4 : ℝ) + 8 * Real.log x + 640 * x ^ (7 / 8 : ℝ) +
        400 * ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) * x ^ (3 / 8 : ℝ) +
        580 * ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) + 3 ≤ 2710 * x ^ (7 / 8 : ℝ) := by
      have h400 : 400 * ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) * x ^ (3 / 8 : ℝ) =
          400 * (((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) * x ^ (3 / 8 : ℝ)) := by ring
      nlinarith only [h1_le, h14_le, hlog_le, hprod_le, h13_78, h400]
    have hrhs_ge : (c₀ / 2) * x ^ (15 / 16 : ℝ) ≤ (c₀ / 2) * (x / (Real.log x) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
      rw [Real.rpow_two] at hx3
      have h1' := mul_le_mul_of_nonneg_left hx3 (Real.rpow_nonneg hx_pos.le (15 / 16 : ℝ))
      rw [← Real.rpow_add hx_pos, show (15 / 16 : ℝ) + 1 / 16 = 1 by norm_num, Real.rpow_one] at h1'
      exact h1'
    have h6000 : 3000 * x ^ (7 / 8 : ℝ) ≤ (c₀ / 2) * x ^ (15 / 16 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hx4 (by positivity : 0 ≤ c₀ / 2)
      have hrew : (c₀ / 2) * ((6000 / c₀) * x ^ (7 / 8 : ℝ)) = 3000 * x ^ (7 / 8 : ℝ) := by
        field_simp [hc₀.ne']; ring
      linarith only [h, hrew]
    have hx78_pos : 0 < x ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos hx_pos (7 / 8 : ℝ)
    linarith only [hlhs_le, hrhs_ge, h6000, hx78_pos]
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X1, hX1⟩ := hev
  let N_all : ℕ := max (max (max N₀ N_V) (max N₁ N₂)) (max N₃ (⌈X1⌉₊ + 1))
  refine ⟨N_all, fun w hw_re hw_norm => ?_⟩
  have heven : Even (gnorm w) := by
    rw [even_gnorm_iff_gSqrtNeg2_dvd, gSqrtNeg2_dvd_iff_even_re]
    exact Int.dvd_of_emod_eq_zero hw_re
  have hw_ge : N_all ≤ gnorm w := by
    have hcoe : (gnorm w : ℤ) = w.norm := gnorm_coe_int w
    omega
  set m := gnorm w
  have hm_N0 : N₀ ≤ m := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hw_ge
  have hm_NV : N_V ≤ m := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hw_ge
  have hm_N1 : N₁ ≤ m := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hw_ge
  have hm_N2 : N₂ ≤ m := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hw_ge
  have hm_N3 : N₃ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw_ge
  have hm_X1 : ⌈X1⌉₊ + 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw_ge
  set X : ℕ := 1000000 * m
  set Xtilde : ℕ := 1002001 * m
  set z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  set D : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (1 : ℝ)
  have hp := hpar m hm_N0 X Xtilde z z' y D rfl rfl rfl rfl rfl rfl
  rcases hp with ⟨hz10, hz_lt_z', hz'_lt_y, hy_lt_X, hXt_lt_y3, _, _, _, _, _, _, _, hExp2, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hlogz_le, _, _, _, _⟩
  have hw0 : w ≠ 0 := (gnorm_pos_iff w).1 (by omega)
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hExp2
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hX_ge_X1 : X1 ≤ (X : ℝ) := by
    have h1 : X1 ≤ (⌈X1⌉₊ : ℝ) := Nat.le_ceil X1
    have h2 : (⌈X1⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : ⌈X1⌉₊ ≤ m)
    have h3 : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : m ≤ X)
    linarith only [h1, h2, h3]
  obtain ⟨hpi_half, hbv_small, hbad_small⟩ := hX1 (X : ℝ) hX_ge_X1
  -- Pull all 5 pieces together!
  have hcomb := chen_weighted_sieve_ineq w X Xtilde z z' y hw0 (by omega) (by omega) hXt_lt_y3
    (fun p hp => gnorm_sub_le_Xtilde (mem_gPrimeBall.1 hp).2)
  have h1 := ht1 w heven hm_N1
  have h2 := ht2 w heven hm_N2
  have h3 := ht3 w heven hm_N3
  have hbad := chen_bad_card_bound w X z z' y (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hVz_pos, hVz_low, _⟩ := hVbds w heven hm_NV
  have hmar := chen_integral_margin
  -- Lower bound on net main term: ≥ c₀ * X / (log X)^2
  have hpi_ge : (1 / 2 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) ≤ (gPi X : ℝ) := by
    have h := (abs_le.1 (hpi X (by omega))).1
    have hrew : C_pi * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 = (C_pi / Real.log (X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    have hmul := mul_le_mul_of_nonneg_right hpi_half (div_nonneg hX_pos.le hlogX_pos.le)
    linarith only [h, hrew, hmul]
  have hVz_ge : 8 * c_M / Real.log (X : ℝ) ≤ chenV w z := by
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have h1' : c_M / (Real.log (X : ℝ) / 8) ≤ c_M / Real.log (z : ℝ) :=
      div_le_div_of_nonneg_left hcM.le hlogz_pos hlogz_le
    have hrew : c_M / (Real.log (X : ℝ) / 8) = 8 * c_M / Real.log (X : ℝ) := by ring
    linarith only [hVz_low, h1', hrew]
  have hmain_pos : c₀ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) ≤
      (2 * (gPi X : ℝ)) * chenV w z * ((sieveConst / 8) *
        ((Real.log 9 - 1 / 1000) - (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000) -
          ((1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 6 / 1000))) := by
    have hnet_ge : (1 / 100 : ℝ) ≤
        (Real.log 9 - 1 / 1000) - (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000) -
          ((1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 6 / 1000) := by
      linarith only [hmar]
    have hsc3 : (3 : ℝ) ≤ sieveConst := sieveConst_bounds.1
    have hfac_ge : (3 / 800 : ℝ) ≤ (sieveConst / 8) *
        ((Real.log 9 - 1 / 1000) - (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000) -
          ((1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 6 / 1000)) := by
      nlinarith only [hnet_ge, hsc3]
    have h4pi : (X : ℝ) / Real.log (X : ℝ) ≤ 2 * (gPi X : ℝ) := by linarith only [hpi_ge]
    have hmul1 : ((X : ℝ) / Real.log (X : ℝ)) * (8 * c_M / Real.log (X : ℝ)) ≤
        (2 * (gPi X : ℝ)) * chenV w z :=
      mul_le_mul h4pi hVz_ge (by positivity) (by positivity)
    have hmul2 := mul_le_mul hmul1 hfac_ge (by norm_num) (mul_nonneg (by positivity) hVz_pos.le)
    have hrew : ((X : ℝ) / Real.log (X : ℝ)) * (8 * c_M / Real.log (X : ℝ)) * (3 / 800) =
        c₀ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by dsimp only [c₀]; ring
    linarith only [hmul2, hrew]
  -- Upper bound on total BV remainder: < (c₀ / 2) * X / (log X)^2
  have hbv_tot_lt : C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) +
        C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) +
        C₃ * (Xtilde : ℝ) / (Real.log (Xtilde : ℝ)) ^ (20 : ℝ) <
      (c₀ / 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have hXt_le_2X : (Xtilde : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : Xtilde ≤ 2 * X)
    have hlogXt_ge : Real.log (X : ℝ) ≤ Real.log (Xtilde : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast (by omega : X ≤ Xtilde))
    have h3_le : C₃ * (Xtilde : ℝ) / (Real.log (Xtilde : ℝ)) ^ (20 : ℝ) ≤
        (2 * C₃) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) := by
      have h1' : C₃ * (Xtilde : ℝ) ≤ (2 * C₃) * (X : ℝ) := by nlinarith only [hXt_le_2X, hC₃]
      have h2' : (Real.log (X : ℝ)) ^ (20 : ℝ) ≤ (Real.log (Xtilde : ℝ)) ^ (20 : ℝ) :=
        Real.rpow_le_rpow hlogX_pos.le hlogXt_ge (by norm_num)
      exact div_le_div₀ (by positivity) h1' (Real.rpow_pos_of_pos hlogX_pos _) h2'
    have hsum_eq : C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) +
        C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) +
        (2 * C₃) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) =
      ((C₁ + C₂ + 2 * C₃) / (Real.log (X : ℝ)) ^ (18 : ℝ)) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      have hpow : (Real.log (X : ℝ)) ^ (20 : ℝ) = (Real.log (X : ℝ)) ^ (18 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_add hlogX_pos]; norm_num
      rw [hpow]; ring
    have hlt := mul_lt_mul_of_pos_right hbv_small (div_pos hX_pos (sq_pos_of_pos hlogX_pos))
    linarith only [h3_le, hsum_eq, hlt]
  -- Upper bound on chenBad + 3: < (c₀ / 2) * X / (log X)^2
  have hbad_lt : ((chenBad w X z z' y).card : ℝ) + 3 < (c₀ / 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have hz'_le : (z' : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
    have hy_le : (y : ℝ) ≤ ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hz_ge_half : (X : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (z : ℝ) := by
      have hz_sub : (X : ℝ) ^ (1 / 8 : ℝ) - 1 ≤ (z : ℝ) := by linarith only [Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 8 : ℝ))]
      have hz_pos : (10 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz10
      linarith only [hz_sub, hz_pos]
    have h320 : 320 * (X : ℝ) / (z : ℝ) ≤ 640 * (X : ℝ) ^ (7 / 8 : ℝ) := by
      have h1' : 320 * (X : ℝ) / (z : ℝ) ≤ 320 * (X : ℝ) / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hz_ge_half
      have h2' : 320 * (X : ℝ) / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) = 640 * (X : ℝ) ^ (7 / 8 : ℝ) := by
        have hsplit : (X : ℝ) = (X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hX_pos, show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num, Real.rpow_one]
        calc 320 * (X : ℝ) / ((X : ℝ) ^ (1 / 8 : ℝ) / 2)
            = 320 * ((X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ)) / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) := by rw [← hsplit]
          _ = 640 * (X : ℝ) ^ (7 / 8 : ℝ) := by
            field_simp [(Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ)).ne']; ring
      linarith only [h1', h2']
    have h200 : 200 * (y : ℝ) * Real.sqrt (X : ℝ) / (z : ℝ) ≤
        400 * ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) := by
      have h1' : 200 * (y : ℝ) * Real.sqrt (X : ℝ) / (z : ℝ) ≤
          200 * ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) * Real.sqrt (X : ℝ) / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le (by norm_num)) (Real.sqrt_nonneg _))
          (by positivity) hz_ge_half
      have h2' : 200 * ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) * Real.sqrt (X : ℝ) / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) =
          400 * ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) := by
        have hsplit : Real.sqrt (X : ℝ) = (X : ℝ) ^ (3 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_pos]; norm_num
        rw [hsplit]; field_simp [(Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ)).ne']; ring
      linarith only [h1', h2']
    linarith only [hbad, hz'_le, hy_le, h320, h200, hbad_small]
  -- Conclude 3 < P2, so at least one p has non-unit w - p!
  have hP2_gt3 : (3 : ℝ) < (((gPrimeBall X).filter (fun p => IsGaussianP2 (w - p))).card : ℝ) := by
    have hdist : (2 * (gPi X : ℝ)) * chenV w z * ((sieveConst / 8) * (Real.log 9 - 1 / 1000)) -
        (2 * (gPi X : ℝ)) * chenV w z * ((sieveConst / 8) * (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000)) -
        (2 * (gPi X : ℝ)) * chenV w z * ((sieveConst / 8) * ((1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 6 / 1000)) =
      (2 * (gPi X : ℝ)) * chenV w z * ((sieveConst / 8) *
        ((Real.log 9 - 1 / 1000) - (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000) -
          ((1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 6 / 1000))) := by ring
    dsimp only at hcomb h1 h2 h3
    linarith only [hcomb, h1, h2, h3, hdist, hmain_pos, hbv_tot_lt, hbad_lt]
  have hP2_card : 3 ≤ ((gPrimeBall X).filter (fun p => IsGaussianP2 (w - p))).card := by
    have hlt : (3 : ℕ) < ((gPrimeBall X).filter (fun p => IsGaussianP2 (w - p))).card := by
      exact_mod_cast hP2_gt3
    omega
  let badUnits : Finset ZInt := {w - 1, w + 1}
  have hbu_card : badUnits.card ≤ 2 := Finset.card_le_two
  have hdiff_ne : (((gPrimeBall X).filter (fun p => IsGaussianP2 (w - p))) \ badUnits).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub := Finset.sdiff_eq_empty_iff_subset.1 hemp
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨p, hp⟩ := hdiff_ne
  rcases Finset.mem_sdiff.1 hp with ⟨hpF, hpNotU⟩
  rcases Finset.mem_filter.1 hpF with ⟨hpB, hpP2⟩
  have hnot_unit : ¬ IsUnit (w - p) := by
    intro hu
    have hmem : w - p ∈ gUnits := (mem_gUnits_iff (w - p)).2 hu
    simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hmem
    apply hpNotU
    simp only [badUnits, Finset.mem_insert, Finset.mem_singleton]
    rcases hmem with h1 | h2
    · left; linear_combination -h1
    · right; linear_combination -h2
  rcases hpP2 with ⟨u, hu, hq_u | ⟨a, ha, hq_a⟩ | ⟨a, b, ha, hb, hq_ab⟩⟩
  · exact absurd (hq_u ▸ hu) hnot_unit
  · refine ⟨p, w - p, (mem_gPrimeBall.1 hpB).1, Or.inl ?_, by ring⟩
    rw [hq_a]
    rcases hu with ⟨v, rfl⟩
    exact (Associated.prime_iff ⟨v, mul_comm a (v : ZInt)⟩).1 ha
  · refine ⟨p, w - p, (mem_gPrimeBall.1 hpB).1, Or.inr ⟨u * a, b, ?_, hb, hq_ab⟩, by ring⟩
    rcases hu with ⟨v, rfl⟩
    exact (Associated.prime_iff ⟨v, mul_comm a (v : ZInt)⟩).1 ha
