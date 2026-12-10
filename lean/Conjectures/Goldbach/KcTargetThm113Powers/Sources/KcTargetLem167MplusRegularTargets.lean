import Mathlib
import Main
import Conjectures.Goldbach.ChowlaMajorArcRoughMoebius

-- Adapted from lean/Conjectures/Goldbach/KcTargetLem167MplusRegularTargets.lean
-- in the Goldbach Proofs project, Apache-2.0, revision ab23f51302aa74b43b4d5486768e6b49b2c6d06f.
-- The module paths have been adjusted for this proof package.

/-
Adapted from the public accepted proof of KcTargetLem25SmallCharacters by
@socralee, Goldbach CI commit 96bc6bf4ea1ea395a6c5d1894aef5dd088c2cfb1,
CI-Job job_1ad85d463f996eee7dead83a. The unchanged finite Abel and Rankin-tail
arguments are retained with attribution. This extension permits q <= N log^A0 N,
by replacing the polynomial budget 3+C0 with 4+C0 and choosing smaller epsilon.
Public source: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/96bc6bf4ea1ea395a6c5d1894aef5dd088c2cfb1/lean/Conjectures/Goldbach/KcTargetLem25SmallCharacters.lean
-/
open Filter Asymptotics


namespace KcLem167Core

/-- `log x ^ r ≤ c * x ^ s` eventually along naturals. -/
private theorem ev_logpow_le (r s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, Real.log (N:ℝ) ^ r ≤ c * (N:ℝ) ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop r hs).bound hc
  have h2 := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop (1:ℝ)))
  filter_upwards [h2] with N ⟨hN, hN1⟩
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg hN1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hN
  exact hN

private theorem ev_log_ge (B : ℝ) : ∀ᶠ N : ℕ in atTop, B ≤ Real.log (N:ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop B)

private theorem ev_rpow_ge (s B : ℝ) (hs : 0 < s) : ∀ᶠ N : ℕ in atTop, B ≤ (N:ℝ) ^ s :=
  ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop B)

private theorem ev_exp_logpow_ge (ζ B : ℝ) (hζ : 0 < ζ) :
    ∀ᶠ N : ℕ in atTop, B ≤ Real.exp (Real.log (N:ℝ) ^ ζ) :=
  ((Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hζ)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_ge_atTop B)

private theorem ev_tail (k b c ζ : ℝ) (hb : 0 < b) (hc : 0 < c) (hζ1 : ζ < 1) :
    ∀ᶠ N : ℕ in atTop, Real.log (N:ℝ) ^ k ≤ c * Real.exp (b * Real.log (N:ℝ) ^ (1 - ζ)) := by
  have h1ζ : 0 < 1 - ζ := by linarith
  have hO := ((isLittleO_rpow_exp_pos_mul_atTop (k / (1 - ζ)) hb).comp_tendsto
    (tendsto_rpow_atTop h1ζ)).bound hc
  have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hL.eventually (hO.and (eventually_ge_atTop (0:ℝ)))] with N ⟨hN, hN0⟩
  simp only [Function.comp] at hN
  have hpos : 0 ≤ Real.log (N:ℝ) ^ (1 - ζ) := Real.rpow_nonneg hN0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos _),
    abs_of_nonneg (Real.exp_pos _).le, ← Real.rpow_mul hN0,
    show (1 - ζ) * (k / (1 - ζ)) = k by field_simp] at hN
  exact hN

end KcLem167Core

namespace KcLem167Core

private theorem abel_aux (c : ℕ → ℂ) (f : ℕ → ℝ) (a : ℕ) (B : ℝ)
    (hanti : ∀ n, a ≤ n → f (n+1) ≤ f n) :
    ∀ j, a ≤ j → (∀ i, a ≤ i → i ≤ j → ‖∑ n ∈ Finset.Icc a i, c n‖ ≤ B) →
      ‖∑ n ∈ Finset.Icc a j, c n * (f n : ℂ) - (f j : ℂ) * ∑ n ∈ Finset.Icc a j, c n‖
        ≤ B * (f a - f j) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    simp only [Finset.Icc_self, Finset.sum_singleton, sub_self, mul_comm, norm_zero, mul_zero]
    exact le_rfl
  | succ j hj ih =>
    intro hB
    have ih' := ih (fun i hi hij => hB i hi (by omega))
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have hRj := hB j hj (by omega)
    have hfj := hanti j hj
    have key : (∑ n ∈ Finset.Icc a j, c n * (f n : ℂ) + c (j+1) * (f (j+1) : ℂ))
        - (f (j+1) : ℂ) * (∑ n ∈ Finset.Icc a j, c n + c (j+1))
        = (∑ n ∈ Finset.Icc a j, c n * (f n : ℂ) - (f j : ℂ) * ∑ n ∈ Finset.Icc a j, c n)
          + ((f j - f (j+1) : ℝ) : ℂ) * ∑ n ∈ Finset.Icc a j, c n := by
      push_cast; ring
    rw [key]
    calc _ ≤ ‖∑ n ∈ Finset.Icc a j, c n * (f n : ℂ) - (f j : ℂ) * ∑ n ∈ Finset.Icc a j, c n‖
            + ‖((f j - f (j+1) : ℝ) : ℂ) * ∑ n ∈ Finset.Icc a j, c n‖ := norm_add_le _ _
      _ ≤ B * (f a - f j) + (f j - f (j+1)) * B := by
        gcongr
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left hRj (by linarith)
      _ = B * (f a - f (j+1)) := by ring

private theorem abel_bound (c : ℕ → ℂ) (f : ℕ → ℝ) (a b : ℕ) (B : ℝ) (hB0 : 0 ≤ B)
    (hf0 : ∀ n, a ≤ n → 0 ≤ f n) (hf1 : f a ≤ 1) (hanti : ∀ n, a ≤ n → f (n+1) ≤ f n)
    (hB : ∀ i, a ≤ i → i ≤ b → ‖∑ n ∈ Finset.Icc a i, c n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc a b, c n * (f n : ℂ)‖ ≤ B := by
  rcases lt_or_ge b a with hba | hab
  · rw [Finset.Icc_eq_empty (by omega)]; simpa using hB0
  have h1 := abel_aux c f a B hanti b hab hB
  have h2 := hB b hab le_rfl
  have hfb := hf0 b hab
  calc ‖∑ n ∈ Finset.Icc a b, c n * (f n : ℂ)‖
      = ‖(∑ n ∈ Finset.Icc a b, c n * (f n : ℂ) - (f b : ℂ) * ∑ n ∈ Finset.Icc a b, c n)
          + (f b : ℂ) * ∑ n ∈ Finset.Icc a b, c n‖ := by ring_nf
    _ ≤ B * (f a - f b) + f b * B := by
        refine (norm_add_le _ _).trans (add_le_add h1 ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfb]
        exact mul_le_mul_of_nonneg_left h2 hfb
    _ = B * f a := by ring
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left hf1 hB0
    _ = B := mul_one B

private theorem Icc_split (c : ℕ → ℂ) (a i : ℕ) (ha : 1 ≤ a) (hai : a ≤ i + 1) :
    ∑ n ∈ Finset.Icc a i, c n = ∑ n ∈ Finset.Icc 1 i, c n - ∑ n ∈ Finset.Icc 1 (a-1), c n := by
  have h := Finset.sum_Ioc_consecutive c (show 0 ≤ a - 1 by omega) (show a - 1 ≤ i by omega)
  have e1 : Finset.Icc 1 i = Finset.Ioc 0 i := by ext n; simp; omega
  have e2 : Finset.Icc 1 (a-1) = Finset.Ioc 0 (a-1) := by ext n; simp; omega
  have e3 : Finset.Icc a i = Finset.Ioc (a-1) i := by ext n; simp; omega
  rw [e1, e2, e3, ← h]; ring

end KcLem167Core

namespace KcLem167Core

private theorem main_term (C eps δ C₀ A₁ N L M₁ Q Tr Xr : ℝ) (hC : 0 < C) (heps : 0 < eps)
    (heps1 : eps ≤ 1/16) (heps2 : eps * (4 + C₀) ≤ δ / 16) (hδ : 0 < δ) (hC₀ : 0 < C₀)
    (hN : 1 ≤ N) (hL : 0 < L) (hQ0 : 0 ≤ Q) (hQ : Q ≤ N ^ (4 + C₀))
    (hT0 : 0 ≤ Tr) (hT : Tr ≤ N ^ (δ/16)) (hX0 : 0 ≤ Xr) (hX : Xr ≤ 2 * M₁)
    (hM : N ^ δ ≤ M₁) (hCL : L ^ A₁ ≤ 1 / (8 * C) * N ^ (δ/16)) :
    C * Q ^ eps * Tr * Xr ^ (3/4 + eps) ≤ M₁ * L ^ (-A₁) / 4 := by
  set P := N ^ (δ/16) with hPdef
  have hN0 : 0 < N := by linarith
  have hP0 : 0 < P := Real.rpow_pos_of_pos hN0 _
  have hM0 : 0 < M₁ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hM
  have hLA : 0 < L ^ A₁ := Real.rpow_pos_of_pos hL _
  -- Q^eps ≤ P
  have hQe : Q ^ eps ≤ P := by
    calc Q ^ eps ≤ (N ^ (4 + C₀)) ^ eps := Real.rpow_le_rpow hQ0 hQ heps.le
      _ = N ^ ((4 + C₀) * eps) := by rw [← Real.rpow_mul hN0.le]
      _ ≤ N ^ (δ/16) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  -- X^(3/4+eps) ≤ 2 * M₁^(3/4+eps)
  set Y := M₁ ^ (3/4 + eps) with hYdef
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hM0 _
  have hXe : Xr ^ (3/4 + eps) ≤ 2 * Y := by
    calc Xr ^ (3/4 + eps) ≤ (2 * M₁) ^ (3/4 + eps) := Real.rpow_le_rpow hX0 hX (by linarith)
      _ = 2 ^ (3/4 + eps) * Y := Real.mul_rpow (by norm_num) hM0.le
      _ ≤ 2 ^ (1:ℝ) * Y := by
          gcongr
          · norm_num
          · linarith
      _ = 2 * Y := by rw [Real.rpow_one]
  -- M₁ = Y * W with P^3 ≤ W
  set W := M₁ ^ (1/4 - eps) with hWdef
  have hsplit : M₁ = Y * W := by
    rw [hYdef, hWdef, ← Real.rpow_add hM0]
    norm_num
  have hP3 : P ^ 3 ≤ W := by
    calc P ^ 3 = N ^ (δ/16 * 3) := by
            rw [hPdef, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
      _ ≤ N ^ (δ * (1/4 - eps)) := Real.rpow_le_rpow_of_exponent_le hN (by nlinarith)
      _ = (N ^ δ) ^ (1/4 - eps) := by rw [Real.rpow_mul hN0.le]
      _ ≤ W := Real.rpow_le_rpow (Real.rpow_nonneg hN0.le _) hM (by linarith)
  have h8 : 8 * C * L ^ A₁ ≤ P := by
    have := hCL
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at this
    linarith
  have hlhs : C * Q ^ eps * Tr * Xr ^ (3/4 + eps) ≤ C * P * P * (2 * Y) := by
    gcongr
  rw [Real.rpow_neg hL.le]
  calc C * Q ^ eps * Tr * Xr ^ (3/4 + eps) ≤ C * P * P * (2 * Y) := hlhs
    _ ≤ M₁ * (L ^ A₁)⁻¹ / 4 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4), hsplit]
      rw [← div_eq_mul_inv, le_div_iff₀ hLA]
      have h1 : 8 * C * L ^ A₁ * P ^ 2 * Y ≤ P * P ^ 2 * Y := by gcongr
      have h2 : P * P ^ 2 * Y ≤ W * Y := by
        have : P * P ^ 2 = P ^ 3 := by ring
        rw [this]; gcongr
      nlinarith

end KcLem167Core

namespace KcLem167Core

private theorem tail_term (K δ ζ A₁ L M₁ Xr Zr Tr : ℝ) (hK : 0 < K) (hδ : 0 < δ) (hζ0 : 0 < ζ)
    (hζ1 : ζ < 1) (hL1 : 1 ≤ L) (hZ8 : 8 ≤ Zr) (hZ : Zr ≤ Real.exp (L ^ ζ))
    (hT1 : 1 ≤ Tr) (hTlog : δ / 16 * L - Real.log 2 ≤ Real.log Tr)
    (hX0 : 0 ≤ Xr) (hX : Xr ≤ 2 * M₁) (hM0 : 0 < M₁)
    (htail : L ^ (6 + A₁) ≤ 1 / (16 * K) * Real.exp (δ / 16 * L ^ (1 - ζ))) :
    Xr * (K * Real.log Zr ^ 6 * Tr ^ (-(1 / Real.log Zr))) ≤ M₁ * L ^ (-A₁) / 4 := by
  have hL0 : 0 < L := by linarith
  have hlZ0 : 0 < Real.log Zr := Real.log_pos (by linarith)
  have hlZ : Real.log Zr ≤ L ^ ζ := by
    calc Real.log Zr ≤ Real.log (Real.exp (L ^ ζ)) := Real.log_le_log (by linarith) hZ
      _ = L ^ ζ := Real.log_exp _
  have hLz1 : 1 ≤ L ^ ζ := Real.one_le_rpow hL1 hζ0.le
  have hLzL : L ^ ζ ≤ L := by
    calc L ^ ζ ≤ L ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hζ1.le
      _ = L := Real.rpow_one L
  have hlZ6 : Real.log Zr ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ hlZ0.le (hlZ.trans hLzL) 6
  have hT0 : 0 < Tr := by linarith
  have hlogT : 0 ≤ Real.log Tr := Real.log_nonneg hT1
  set E := Real.exp (δ / 16 * L ^ (1 - ζ)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hsub : L ^ (1 - ζ) = L / L ^ ζ := by rw [Real.rpow_sub hL0, Real.rpow_one]
  have hexpo : δ / 16 * L ^ (1 - ζ) - Real.log 2 ≤ Real.log Tr / Real.log Zr := by
    have h1 : (δ / 16 * L - Real.log 2) / L ^ ζ ≤ Real.log Tr / L ^ ζ :=
      div_le_div_of_nonneg_right hTlog (by linarith)
    have h2 : Real.log Tr / L ^ ζ ≤ Real.log Tr / Real.log Zr :=
      div_le_div_of_nonneg_left hlogT hlZ0 hlZ
    have h3 : δ / 16 * L ^ (1 - ζ) - Real.log 2 ≤ (δ / 16 * L - Real.log 2) / L ^ ζ := by
      rw [hsub, sub_div]
      have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have : Real.log 2 / L ^ ζ ≤ Real.log 2 := div_le_self hl2 hLz1
      have : δ / 16 * (L / L ^ ζ) = δ / 16 * L / L ^ ζ := by ring
      linarith
    linarith
  have hTpow : Tr ^ (-(1 / Real.log Zr)) ≤ 2 / E := by
    rw [Real.rpow_def_of_pos hT0]
    have : Real.log Tr * -(1 / Real.log Zr) ≤ -(δ / 16 * L ^ (1 - ζ)) + Real.log 2 := by
      have : Real.log Tr * -(1 / Real.log Zr) = -(Real.log Tr / Real.log Zr) := by ring
      linarith
    calc Real.exp (Real.log Tr * -(1 / Real.log Zr))
        ≤ Real.exp (-(δ / 16 * L ^ (1 - ζ)) + Real.log 2) := Real.exp_le_exp.mpr this
      _ = 2 / E := by
        rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num), hE]; ring
  have hLA : 0 < L ^ A₁ := Real.rpow_pos_of_pos hL0 _
  have hsplit6 : L ^ (6 + A₁) = L ^ 6 * L ^ A₁ := by
    rw [Real.rpow_add hL0]; norm_num
  have hkey : 16 * K * (L ^ 6 * L ^ A₁) ≤ E := by
    rw [← hsplit6]
    have := htail
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at this
    linarith
  have hL6 : 0 ≤ L ^ 6 := by positivity
  calc Xr * (K * Real.log Zr ^ 6 * Tr ^ (-(1 / Real.log Zr)))
      ≤ (2 * M₁) * (K * L ^ 6 * (2 / E)) := by
        gcongr
    _ = 4 * K * M₁ * L ^ 6 / E := by ring
    _ ≤ M₁ * L ^ (-A₁) / 4 := by
        rw [Real.rpow_neg hL0.le, div_le_iff₀ hE0]
        have hM : 0 ≤ M₁ * (L ^ A₁)⁻¹ := by positivity
        have : M₁ * (L ^ A₁)⁻¹ / 4 * E ≥ M₁ * (L ^ A₁)⁻¹ / 4 * (16 * K * (L ^ 6 * L ^ A₁)) := by
          gcongr
        have h2 : M₁ * (L ^ A₁)⁻¹ / 4 * (16 * K * (L ^ 6 * L ^ A₁)) = 4 * K * M₁ * L ^ 6 := by
          field_simp
          norm_num
        linarith

end KcLem167Core

namespace KcLem167Core

private theorem cpow_split (m : ℕ) (hm : 1 ≤ m) (σ τ : ℝ) :
    (m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I)
      = (((m:ℝ) ^ (-σ) : ℝ) : ℂ) * (m : ℂ) ^ ((τ : ℂ) * Complex.I) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [Complex.cpow_add _ _ hm0, Complex.ofReal_cpow (Nat.cast_nonneg m)]
  push_cast
  ring

private theorem main_uncond :
∀ (δ C₀ A₀ A₁ ζ : ℝ), 0 < δ → 0 < C₀ → 0 < A₀ → 0 < A₁ → 0 < ζ → ζ < 1 →
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
    let L := Real.log (N : ℝ);
    let z := Real.exp (L ^ ζ);
    ∀ M₁ : ℝ, (N : ℝ) ^ δ ≤ M₁ → M₁ ≤ (N : ℝ) →
      ∀ u₁ v₁ : ℕ, M₁ < (u₁ : ℝ) → (v₁ : ℝ) ≤ 2 * M₁ → u₁ ≤ v₁ →
        ∀ v σ : ℝ, |v| ≤ (N : ℝ) ^ C₀ → 0 ≤ σ → σ ≤ 1 →
          ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) * L ^ A₀ → ∀ [NeZero q] (ξ : DirichletCharacter ℂ q),
            ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ u w : ℕ, u ≤ w → M₁ < (u : ℝ) → (w : ℝ) ≤ 2 * M₁ →
              ‖∑ m ∈ (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
                  ∀ p ∈ m.primeFactors, z < (p : ℝ)),
                ((ArithmeticFunction.moebius m : ℤ) : ℂ) * (ξ (m : ZMod q)) *
                  ((m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I))‖ ≤ M₁ * L ^ (-A₁) := by
  intro δ C₀ A₀ A₁ ζ hδ hC₀ hA₀ hA₁ hζ0 hζ1
  classical
  set eps : ℝ := min (1/16) (δ / (16 * (4 + C₀))) with heps_def
  have heps : 0 < eps := lt_min (by norm_num) (by positivity)
  have heps1 : eps ≤ 1/16 := min_le_left _ _
  have heps2 : eps * (4 + C₀) ≤ δ / 16 := by
    have h : eps ≤ δ / (16 * (4 + C₀)) := min_le_right _ _
    have h3 : 0 < 4 + C₀ := by linarith
    calc eps * (4 + C₀) ≤ δ / (16 * (4 + C₀)) * (4 + C₀) := mul_le_mul_of_nonneg_right h h3.le
      _ = δ / 16 := by field_simp
  obtain ⟨C, hC1, hdec⟩ := ChowlaMajorArcRM.cm_qdp (Θ := (1/2:ℝ)) (eps := eps)
    (by norm_num) (by norm_num) ChowlaMajorArcRM.cm_q7f heps
  obtain ⟨K, hK, hrk⟩ := ChowlaMajorArcRM.cm_rankin
  have hC0 : 0 < C := by linarith
  have hev := (ev_exp_logpow_ge ζ 8 hζ0).and ((ev_logpow_le A₀ 1 1 one_pos one_pos).and
     ((ev_logpow_le A₁ C₀ 1 hC₀ one_pos).and ((ev_rpow_ge C₀ 2 hC₀).and
     ((ev_rpow_ge (δ/16) 2 (by positivity)).and
     ((ev_logpow_le A₁ (δ/16) (1/(8*C)) (by positivity) (by positivity)).and
     ((ev_tail (6 + A₁) (δ/16) (1/(16*K)) ζ (by positivity) (by positivity) hζ1).and
      (ev_log_ge 1)))))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, ?_⟩
  intro N hN hN3 L z M₁ hM₁lo hM₁hi u₁ v₁ hu₁ hv₁ huv₁ v σ hv hσ0 hσ1 q hq1 hqL _ ξ t ht u w huw hu hw
  obtain ⟨hz8, hA₀N, hA₁N, h2C₀, h2δ, hmainN, htailN, hL1⟩ := hN₀ N hN
  have hNr : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN3
  have hN0 : (0:ℝ) < (N:ℝ) := by linarith
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by linarith
  haveI : NeZero N := ⟨by omega⟩
  have hL0 : 0 < L := by show 0 < Real.log (N:ℝ); linarith
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  set Z : ℕ := ⌊z⌋₊ with hZdef
  have hZ8 : 8 ≤ Z := Nat.le_floor (show ((8:ℕ):ℝ) ≤ z by norm_num; exact hz8)
  set T : ℕ := ⌊(N:ℝ) ^ (δ/16)⌋₊ with hTdef
  have hT1 : 1 ≤ T := Nat.le_floor (show ((1:ℕ):ℝ) ≤ (N:ℝ) ^ (δ/16) by norm_num; linarith)
  have hM0 : 0 < M₁ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hM₁lo
  let c : ℕ → ℂ := fun n => (ξ (n : ZMod q) * if n.Coprime N then (1:ℂ) else 0) *
      ((ArithmeticFunction.moebius n : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z n *
        (n : ℂ) ^ (((v + t : ℝ) : ℂ) * Complex.I)
  let f : ℕ → ℝ := fun n => (n : ℝ) ^ (-σ)
  have hkey : ∀ X : ℕ, ⌊(N:ℝ) ^ δ⌋₊ ≤ X → (X:ℝ) ≤ 2 * M₁ →
      ‖∑ n ∈ Finset.Icc 1 X, c n‖ ≤ M₁ * L ^ (-A₁) / 2 := by
    intro X hXlo hXhi
    have hNδ1 : (1:ℝ) ≤ (N:ℝ) ^ δ := Real.one_le_rpow hN1 hδ.le
    have hX1 : 1 ≤ X := le_trans (Nat.le_floor (show ((1:ℕ):ℝ) ≤ (N:ℝ) ^ δ by norm_num; exact hNδ1)) hXlo
    have hTX : T ≤ X :=
      le_trans (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))) hXlo
    have hR := hrk Z T X hZ8 hT1
    have hb := hdec q N X Z T hX1 hT1 hTX ξ (v + t) _ hR
    have hq0a : GoldbachQuasiRh.q0a (1/2) = 3/4 := by unfold GoldbachQuasiRh.q0a; norm_num
    rw [hq0a] at hb
    have hQ : (q:ℝ) * (N:ℝ) * (2 + |v + t|) ≤ (N:ℝ) ^ (4 + C₀) := by
      have hqN : (q:ℝ) ≤ (N:ℝ) * (N:ℝ) := by
        have hlog : L ^ A₀ ≤ (N:ℝ) := by
          simpa only [one_mul, Real.rpow_one] using hA₀N
        exact hqL.trans (mul_le_mul_of_nonneg_left hlog hN0.le)
      have hτb : |v + t| ≤ 2 * (N:ℝ) ^ C₀ := by
        have h1 : |v + t| ≤ |v| + |t| := abs_add_le v t
        have h2 : |t| ≤ (N:ℝ) ^ C₀ := by
          calc |t| ≤ L ^ A₁ := ht
            _ ≤ 1 * (N:ℝ) ^ C₀ := hA₁N
            _ = _ := one_mul _
        linarith
      have h2τ : 2 + |v + t| ≤ 3 * (N:ℝ) ^ C₀ := by linarith
      have hsplit : (N:ℝ) ^ (4 + C₀) = (N:ℝ) ^ 4 * (N:ℝ) ^ C₀ := by
        rw [Real.rpow_add hN0]; norm_num
      rw [hsplit]
      have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg q
      have hNC : 0 ≤ (N:ℝ) ^ C₀ := Real.rpow_nonneg hN0.le _
      calc (q:ℝ) * (N:ℝ) * (2 + |v + t|) ≤ ((N:ℝ) * (N:ℝ)) * (N:ℝ) * (3 * (N:ℝ) ^ C₀) := by
            gcongr
        _ ≤ ((N:ℝ) * (N:ℝ)) * (N:ℝ) * ((N:ℝ) * (N:ℝ) ^ C₀) := by
            gcongr
        _ = (N:ℝ) ^ 4 * (N:ℝ) ^ C₀ := by ring
    have hmain := main_term C eps δ C₀ A₁ (N:ℝ) L M₁ ((q:ℝ) * (N:ℝ) * (2 + |v + t|)) (T:ℝ) (X:ℝ)
      hC0 heps heps1 heps2 hδ hC₀ hN1 hL0 (by positivity) hQ (Nat.cast_nonneg _)
      (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) hXhi hM₁lo hmainN
    have hZr8 : (8:ℝ) ≤ (Z:ℝ) := by exact_mod_cast hZ8
    have hZz : (Z:ℝ) ≤ Real.exp (L ^ ζ) := Nat.floor_le hz0
    have hTr1 : (1:ℝ) ≤ (T:ℝ) := by exact_mod_cast hT1
    have hTlog : δ / 16 * L - Real.log 2 ≤ Real.log (T:ℝ) := by
      have hP2 : (2:ℝ) ≤ (N:ℝ) ^ (δ/16) := h2δ
      have hTge : (N:ℝ) ^ (δ/16) / 2 ≤ (T:ℝ) := by
        have := Nat.lt_floor_add_one ((N:ℝ) ^ (δ/16))
        linarith
      have hlog := Real.log_le_log (by positivity) hTge
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hN0] at hlog
      exact hlog
    have htail := tail_term K δ ζ A₁ L M₁ (X:ℝ) (Z:ℝ) (T:ℝ) hK hδ hζ0 hζ1 hL1 hZr8 hZz hTr1 hTlog
      (Nat.cast_nonneg _) hXhi hM0 htailN
    calc ‖∑ n ∈ Finset.Icc 1 X, c n‖ ≤ _ := hb
      _ ≤ M₁ * L ^ (-A₁) / 4 + M₁ * L ^ (-A₁) / 4 := add_le_add hmain htail
      _ = M₁ * L ^ (-A₁) / 2 := by ring
  set a : ℕ := max u u₁ with hadef
  set b : ℕ := min w v₁ with hbdef
  have hu1 : 1 ≤ u := by
    have h : (0:ℝ) < (u:ℝ) := lt_trans hM0 hu
    have : 0 < u := by exact_mod_cast h
    omega
  have hset : (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
                  ∀ p ∈ m.primeFactors, z < (p : ℝ)) =
      (Finset.Icc a b).filter (fun m : ℕ => Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, hadef, hbdef, max_le_iff, le_min_iff]
    tauto
  have hsum : (∑ m ∈ (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
                  ∀ p ∈ m.primeFactors, z < (p : ℝ)),
                ((ArithmeticFunction.moebius m : ℤ) : ℂ) * (ξ (m : ZMod q)) *
                  ((m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I)))
      = ∑ n ∈ Finset.Icc a b, c n * (f n : ℂ) := by
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm1 : 1 ≤ m := by
      have h1 := (Finset.mem_Icc.mp hm).1
      have h2 : u ≤ a := le_max_left u u₁
      omega
    rw [cpow_split m hm1 σ (v + t)]
    have hiff : (∀ p ∈ m.primeFactors, Z < p) ↔ (∀ p ∈ m.primeFactors, z < (p:ℝ)) := by
      constructor
      · intro h p hp; exact (Nat.floor_lt hz0).mp (h p hp)
      · intro h p hp; exact (Nat.floor_lt hz0).mpr (h p hp)
    simp only [c, f, GoldbachQuasiRh.q25]
    by_cases hc : m.Coprime N
    · by_cases hr : ∀ p ∈ m.primeFactors, z < (p:ℝ)
      · rw [if_pos ⟨hc, hr⟩, if_pos hc, if_pos (hiff.mpr hr)]; ring
      · rw [if_neg (fun h => hr h.2), if_pos hc, if_neg (fun h => hr (hiff.mp h))]; ring
    · rw [if_neg (fun h => hc h.1), if_neg hc]; ring
  rw [hsum]
  have hB0 : 0 ≤ M₁ * L ^ (-A₁) := mul_nonneg hM0.le (Real.rpow_nonneg hL0.le _)
  have ha1 : 1 ≤ a := le_trans hu1 (le_max_left _ _)
  apply abel_bound c f a b (M₁ * L ^ (-A₁)) hB0
  · intro n _; exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · show (a:ℝ) ^ (-σ) ≤ 1
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ha1) (by linarith)
  · intro n hn
    have hn1 : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    show ((n+1 : ℕ):ℝ) ^ (-σ) ≤ (n:ℝ) ^ (-σ)
    exact Real.rpow_le_rpow_of_nonpos hn1 (by push_cast; linarith) (by linarith)
  · intro i hai hib
    rw [Icc_split c a i ha1 (by omega)]
    have hfl : ⌊(N:ℝ) ^ δ⌋₊ ≤ a - 1 := by
      have hua : (u:ℝ) ≤ (a:ℝ) := by exact_mod_cast le_max_left u u₁
      have h1 : (N:ℝ) ^ δ < (a:ℝ) := lt_of_le_of_lt hM₁lo (lt_of_lt_of_le hu hua)
      have h2 : ⌊(N:ℝ) ^ δ⌋₊ < a := (Nat.floor_lt (by positivity)).mpr h1
      omega
    have hbw : b ≤ w := min_le_left _ _
    have hi2 : (i:ℝ) ≤ 2 * M₁ := le_trans (by exact_mod_cast le_trans hib hbw) hw
    have ha2 : ((a - 1 : ℕ):ℝ) ≤ 2 * M₁ :=
      le_trans (by exact_mod_cast (show a - 1 ≤ w by omega)) hw
    have h1 := hkey i (le_trans hfl (by omega)) hi2
    have h2 := hkey (a-1) hfl ha2
    calc ‖∑ n ∈ Finset.Icc 1 i, c n - ∑ n ∈ Finset.Icc 1 (a - 1), c n‖
        ≤ ‖∑ n ∈ Finset.Icc 1 i, c n‖ + ‖∑ n ∈ Finset.Icc 1 (a - 1), c n‖ := norm_sub_le _ _
      _ ≤ M₁ * L ^ (-A₁) / 2 + M₁ * L ^ (-A₁) / 2 := add_le_add h1 h2
      _ = M₁ * L ^ (-A₁) := by ring

end KcLem167Core

/-
Extension for the frozen Lemma 16.7 target. The core below is the verified
rebuild of Lemma 10.9 on `ChowlaMajorArcRoughMoebius`, with every helper kept
private. The wrapper at the end performs three steps:

* run the core with `C₀ = 1`, so the frequency condition `|v| ≤ L ^ G₀`
  is supplied by `log N ^ G₀ ≤ N` for all large `N`;
* replace the integer threshold of the core by a real `X₀`, using
  `N ∈ [X, 2X]`;
* insert the weight `M₁ ^ σ` by Abel summation over the filtered sum, with
  `f n = M₁ ^ σ * n ^ (-σ)`, `f u ≤ 1` because `u > M₁`, and the
  unweighted geometric sums bounded by the core at `σ = 0`.

The regularity premise of the target is never used.
-/

theorem Conjectures.Goldbach.KcTargetLem167MplusRegularTargets :
∀ (δ A₀ A₁ Υ G₀ ζ : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < A₀ → 0 < A₁ → 0 < Υ → 0 < G₀ →
  0 < ζ → ζ < 1 →
  ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 3 ≤ X →
    let ℓ := Real.log X;
    let D := 12 * (A₁ + 5) / δ ^ 2;
    let w₀ := D * Real.log ℓ / ℓ;
    let K := max (2 * A₁ + 9) G₀ + 1;
    ∀ (N : ℕ), X ≤ (N : ℝ) → (N : ℝ) ≤ 2 * X →
      let L := Real.log (N : ℝ);
      let z := Real.exp (L ^ ζ);
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ (ℓ + 1) ^ A₀ → q ∣ N * κ → ℓ ^ Υ < (q : ℝ) →
          ¬ (∃ ρ : ℂ, 1 - 2 * w₀ < ρ.re ∧ |ρ.im| ≤ ℓ ^ K ∧ DirichletCharacter.LFunction χ ρ = 0)) →
      ∀ M₁ : ℝ, (N : ℝ) ^ δ ≤ M₁ → M₁ ≤ (N : ℝ) →
        ∀ u₁ v₁ : ℕ, M₁ < (u₁ : ℝ) → (v₁ : ℝ) ≤ 2 * M₁ → u₁ ≤ v₁ →
          ∀ v σ : ℝ, |v| ≤ L ^ G₀ → 0 ≤ σ → σ ≤ 1 →
            ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ →
              ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)),
                ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ u w : ℕ, u ≤ w → M₁ < (u : ℝ) → (w : ℝ) ≤ 2 * M₁ →
                  ‖∑ m ∈ (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
                      ∀ p ∈ m.primeFactors, z < (p : ℝ)),
                    (((M₁ : ℝ) : ℂ) ^ ((σ : ℝ) : ℂ)) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
                      (χ (m : ZMod (N * κ))) *
                      ((m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I))‖ ≤ M₁ * L ^ (-A₁)
:= by
  intro δ A₀ A₁ Υ G₀ ζ hδ hδ2 hA₀ hA₁ hΥ hG₀ hζ0 hζ1
  classical
  obtain ⟨N₀, hN₀⟩ := KcLem167Core.main_uncond δ 1 A₀ A₁ ζ hδ one_pos hA₀ hA₁ hζ0 hζ1
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (KcLem167Core.ev_logpow_le G₀ 1 1 one_pos one_pos)
  refine ⟨((max N₀ N₁ : ℕ) : ℝ), ?_⟩
  intro X hX hX3 ℓ D w₀ K N hNX hN2X L z hreg M₁ hMlo hMhi
    u₁ v₁ hu₁ hv₁ huv₁ v σ hv hσ0 hσ1 κ hκ1 hκL _ χ t ht u w huw hu hw
  have hN'N : max N₀ N₁ ≤ N := by
    have h : ((max N₀ N₁ : ℕ) : ℝ) ≤ (N : ℝ) := le_trans hX hNX
    exact_mod_cast h
  have hN3 : 3 ≤ N := by
    have h : (3 : ℝ) ≤ (N : ℝ) := le_trans hX3 hNX
    exact_mod_cast h
  have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hL0 : 0 < L := by
    show 0 < Real.log (N : ℝ)
    exact Real.log_pos (by linarith)
  have hM0 : 0 < M₁ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 δ) hMlo
  have hLG : L ^ G₀ ≤ (N : ℝ) := by
    have h := hN₁ N (le_trans (Nat.le_max_right N₀ N₁) hN'N)
    simpa using h
  have hv1 : |v| ≤ (N : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact hv.trans hLG
  have hq1 : 1 ≤ N * κ := Nat.mul_pos (by omega) (by omega)
  have hqL : ((N * κ : ℕ) : ℝ) ≤ (N : ℝ) * L ^ A₀ := by
    push_cast
    exact mul_le_mul_of_nonneg_left hκL (Nat.cast_nonneg N)
  let c : ℕ → ℂ := fun n => if u₁ ≤ n ∧ n ≤ v₁ ∧ Nat.Coprime n N ∧
      (∀ p ∈ n.primeFactors, z < (p : ℝ))
      then ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (χ (n : ZMod (N * κ))) *
        (n : ℂ) ^ (((v + t : ℝ) : ℂ) * Complex.I) else 0
  let f : ℕ → ℝ := fun n => M₁ ^ σ * (n : ℝ) ^ (-σ)
  have hpartial : ∀ i : ℕ, u ≤ i → i ≤ w → ‖∑ n ∈ Finset.Icc u i, c n‖ ≤ M₁ * L ^ (-A₁) := by
    intro i hui hiw
    have hi2 : (i : ℝ) ≤ 2 * M₁ := le_trans (by exact_mod_cast hiw) hw
    have hb := hN₀ N (le_trans (Nat.le_max_left N₀ N₁) hN'N) hN3 M₁ hMlo hMhi
      u₁ v₁ hu₁ hv₁ huv₁ v 0 hv1 le_rfl (by norm_num)
      (N * κ) hq1 hqL χ t ht u i hui hu hi2
    have hEq : (∑ n ∈ Finset.Icc u i, c n)
        = ∑ m ∈ (Finset.Icc u i).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
            ∀ p ∈ m.primeFactors, z < (p : ℝ)),
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) * (χ (m : ZMod (N * κ))) *
            ((m : ℂ) ^ (((v + t : ℝ) : ℂ) * Complex.I)) := by
      rw [← Finset.sum_filter]
    rw [hEq]
    simpa using hb
  have hsum : (∑ m ∈ (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
                  ∀ p ∈ m.primeFactors, z < (p : ℝ)),
                (((M₁ : ℝ) : ℂ) ^ ((σ : ℝ) : ℂ)) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
                  (χ (m : ZMod (N * κ))) *
                  ((m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I)))
      = ∑ n ∈ Finset.Icc u w, c n * (f n : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm1 : 1 ≤ m := by
      have h1 : u ≤ m := (Finset.mem_Icc.mp hm).1
      have h2 : (0 : ℝ) < (u : ℝ) := lt_trans hM0 hu
      have h3 : 0 < u := by exact_mod_cast h2
      omega
    rw [KcLem167Core.cpow_split m hm1 σ (v + t)]
    rw [← Complex.ofReal_cpow hM0.le]
    simp only [f]
    by_cases hcond : (u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ))
    · have hcA : c m = ((ArithmeticFunction.moebius m : ℤ) : ℂ) * (χ (m : ZMod (N * κ))) *
          ((m : ℂ) ^ (((v + t : ℝ) : ℂ) * Complex.I)) := by
        simp only [c]
        exact if_pos hcond
      rw [hcA, if_pos hcond]
      push_cast
      ring
    · have hc0 : c m = 0 := by
        simp only [c]
        exact if_neg hcond
      rw [hc0, if_neg hcond]
      ring
  rw [hsum]
  refine KcLem167Core.abel_bound c f u w (M₁ * L ^ (-A₁)) ?_ ?_ ?_ ?_ hpartial
  · exact mul_nonneg hM0.le (Real.rpow_nonneg hL0.le _)
  · intro n _
    dsimp only [f]
    exact mul_nonneg (Real.rpow_nonneg hM0.le σ) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · dsimp only [f]
    have hle : (u : ℝ) ^ (-σ) ≤ M₁ ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hM0 hu.le (by linarith : -σ ≤ 0)
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hM0.le σ)
    have hone : M₁ ^ σ * M₁ ^ (-σ) = 1 := by
      rw [← Real.rpow_add hM0, add_neg_cancel, Real.rpow_zero]
    rw [← hone]
    exact hmul
  · intro n hn
    dsimp only [f]
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have hu0 : (0 : ℝ) < (u : ℝ) := lt_trans hM0 hu
      have hnu : (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hle : ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hn0 (by push_cast; linarith) (by linarith : -σ ≤ 0)
    exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hM0.le σ)
