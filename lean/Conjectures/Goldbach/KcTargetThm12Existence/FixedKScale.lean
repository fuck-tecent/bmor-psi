import Conjectures.Goldbach.KcTargetThm12Existence.FixedKRectangularDefs
import Conjectures.Goldbach.KcTargetThm12Existence.V26Assembly
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorRedMarks

open scoped BigOperators
open Finset Filter

namespace KcThm26.MinRed

open KcThm26

/-- Cauchy–Schwarz on the actual support of the cofactor of a mark product. -/
theorem cauchy_scale_mean_square
    (N k Y : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (I₁ I₂ : Finset ℕ)
    (α β c : ℕ → ℂ) (W σ : ℝ)
    (hW : 0 ≤ W) (hY : 0 < Y)
    (hU : (N : ℝ) ^ (1 / 2 : ℝ) ≤ ((N / Y : ℕ) : ℝ))
    (hc : CoeffMeanSquare N c W σ) :
    ‖∑ q ∈ Icc 1 N, c q * SY N k lam η I₁ I₂ α β Y q‖ ^ 2 ≤
      W * ((N : ℝ) / (Y : ℝ)) * (Real.log (N : ℝ)) ^ (-σ) *
        QY N k lam η I₁ I₂ α β Y := by
  classical
  let U := N / Y
  let T := Icc 1 U
  let S := SY N k lam η I₁ I₂ α β Y
  have hUN : U ≤ N := Nat.div_le_self _ _
  have hsubset : T ⊆ Icc 1 N := Icc_subset_Icc le_rfl hUN
  have hzero (q : ℕ) (hq : q ∈ Icc 1 N) (hqT : q ∉ T) : S q = 0 := by
    unfold S SY
    refine sum_eq_zero fun a ha => sum_eq_zero fun m _ => sum_eq_zero fun n hn => ?_
    exfalso
    have haY : Y ≤ a := (mem_Icc.mp (mem_filter.mp ha).1).1
    have hEq := (mem_filter.mp hn).2
    have hqBound : q * Y ≤ N := calc
      q * Y ≤ q * a := Nat.mul_le_mul_left _ haY
      _ = a * q := Nat.mul_comm _ _
      _ = N - m * n := hEq.symm
      _ ≤ N := Nat.sub_le _ _
    exact hqT (mem_Icc.mpr ⟨(mem_Icc.mp hq).1, (Nat.le_div_iff_mul_le hY).mpr hqBound⟩)
  have hrestrict : (∑ q ∈ Icc 1 N, c q * S q) = ∑ q ∈ T, c q * S q := by
    symm
    exact sum_subset hsubset (fun q hq hqT => by rw [hzero q hq hqT, mul_zero])
  have hnorm : ‖∑ q ∈ T, c q * S q‖ ≤ ∑ q ∈ T, ‖c q‖ * ‖S q‖ := by
    simpa only [norm_mul] using norm_sum_le T (fun q => c q * S q)
  have hSnorm : ∑ q ∈ T, ‖S q‖ ^ 2 ≤ QY N k lam η I₁ I₂ α β Y :=
    sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
  have hCnorm : ∑ q ∈ T, ‖c q‖ ^ 2 ≤ W * ((N : ℝ) / (Y : ℝ)) * (Real.log (N : ℝ)) ^ (-σ) := by
    refine (hc U hU hUN).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_div_le : (U : ℝ) ≤ (N : ℝ) / (Y : ℝ)) hW)
      (by positivity)
  change ‖∑ q ∈ Icc 1 N, c q * S q‖ ^ 2 ≤ _
  rw [hrestrict]
  calc
    _ ≤ (∑ q ∈ T, ‖c q‖ * ‖S q‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ q ∈ T, ‖c q‖ ^ 2) * (∑ q ∈ T, ‖S q‖ ^ 2) :=
      sum_mul_sq_le_sq_mul_sq T (fun q => ‖c q‖) (fun q => ‖S q‖)
    _ ≤ _ := mul_le_mul hCnorm hSnorm (sum_nonneg fun _ _ => by positivity) (by positivity)

/-- An admissible product is bounded by the exponential of twice the sum
of its mark scales, hence by the bound using the top mark. -/
theorem admissible_product_le_top
    {N k a : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hFam : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 3 ≤ N) (ha : InA N k lam a) :
    (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * lam k) := by
  obtain ⟨f, hf, hfa⟩ := (inA_iff_prod (fun _ _ h => markSet_disjoint hFam hB hN h) a).mp ha
  rw [hfa, Nat.cast_prod]
  calc
    _ ≤ ∏ _i : Fin k, Real.exp (2 * lam k) := by
      apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      intro i _
      have hi : lam (i.val + 1) ≤ lam k :=
        lam_mono hFam hB hN (i.val + 1) k (by omega) (by have := i.isLt; omega) le_rfl
      exact (mem_markSet.mp (hf i)).2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith only [hi]))
    _ = Real.exp (2 * (k : ℝ) * lam k) := by
      simp only [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      congr 1
      ring

/-- A fixed mark count with a sublinear logarithmic top scale eventually
has all admissible products below the fourth root of the target. -/
theorem eventually_scale_fourth_root (k : ℕ) {θ₂ : ℝ} (hθ₂ : θ₂ < 1) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → 100 ≤ N →
      Real.exp (2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ (1 - θ₂)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hθ₂)).comp hlog
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hpow.eventually_ge_atTop (8 * (k : ℝ)))
  refine ⟨N₀, fun N hN h100 => ?_⟩
  have hL : 0 < Real.log (N : ℝ) := by linarith [log_ge_three h100]
  have hNm : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmul := mul_le_mul_of_nonneg_right (hN₀ N hN)
    (Real.rpow_nonneg hL.le θ₂)
  change 8 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂ ≤
    Real.log (N : ℝ) ^ (1 - θ₂) * Real.log (N : ℝ) ^ θ₂ at hmul
  rw [← Real.rpow_add hL, sub_add_cancel, Real.rpow_one] at hmul
  rw [Real.rpow_def_of_pos hNm]
  exact Real.exp_le_exp.mpr (by linarith only [hmul])

/-- The floor of the cofactor scale is still at least the square root, even
after the integer division in the finite interval. -/
theorem div_scale_ge_sqrt {N Y : ℕ} (hN : 100 ≤ N) (hY : 0 < Y)
    (hscale : (Y : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ)) :
    (N : ℝ) ^ (1 / 2 : ℝ) ≤ ((N / Y : ℕ) : ℝ) := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hNr
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hquarter : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      _ = ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (show 2 ^ 4 ≤ N by omega)) (by norm_num)
  have hsqrt : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hNr (by norm_num)
  have hpower : (N : ℝ) ^ (1 / 2 : ℝ) + 1 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    rw [show (3 / 4 : ℝ) = 1 / 2 + 1 / 4 by norm_num, Real.rpow_add hNpos]
    have h := mul_le_mul_of_nonneg_left hquarter (by positivity : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ))
    linarith only [h, hsqrt]
  have hdiv : (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) / (Y : ℝ) := by
    have hEq : (N : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, Real.rpow_sub hNpos, Real.rpow_one]
    rw [← hEq]
    exact div_le_div_of_nonneg_left hNpos.le hYpos hscale
  have hfloor : (N : ℝ) / (Y : ℝ) < ((N / Y : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hYpos).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul hY).mp (show N / Y < N / Y + 1 by omega)
  linarith only [hpower, hdiv, hfloor]

/-- A bound on the largest mark counts only the active dyadic scales. -/
theorem card_active_dyadic_le
    {N k J : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ Alam ν : ℝ}
    (hN : 100 ≤ N) (hB : 0 < B₀) (hFam : Family N k lam B₀ θ₂)
    (hAlam : 0 < Alam) (hν : 0 ≤ ν)
    (hlam : lam k ≤ Alam * (Real.log (N : ℝ)) ^ ν) :
    (((range J).filter (fun j => (AY N k lam (2 ^ j)).Nonempty)).card : ℝ) ≤
      (4 * (k : ℝ) * Alam + 3) * (Real.log (N : ℝ)) ^ ν := by
  classical
  let L := Real.log (N : ℝ)
  let T := 2 * (k : ℝ) * Alam * L ^ ν
  let P := ⌈Real.exp T⌉₊
  have hL : 1 ≤ L := by linarith [log_ge_three hN]
  have hPpow : 1 ≤ L ^ ν := Real.one_le_rpow hL hν
  have hT : 0 ≤ T := by unfold T; positivity
  have hExp : 1 ≤ Real.exp T := Real.one_le_exp_iff.mpr hT
  have hceil : Real.exp T ≤ (P : ℝ) := Nat.le_ceil _
  have hP1 : 1 ≤ P := by exact_mod_cast hExp.trans hceil
  have hsub : (range J).filter (fun j => (AY N k lam (2 ^ j)).Nonempty) ⊆
      range (Nat.log 2 P + 1) := by
    intro j hj
    obtain ⟨a, ha⟩ := (mem_filter.mp hj).2
    have hjpow : (2 : ℕ) ^ j ≤ a := (mem_Icc.mp (mem_filter.mp ha).1).1
    have habound := admissible_product_le_top hFam hB (by omega) (mem_filter.mp ha).2
    have hExpBound : Real.exp (2 * (k : ℝ) * lam k) ≤ Real.exp T := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ 2 * (k : ℝ) * (Alam * L ^ ν) := mul_le_mul_of_nonneg_left hlam (by positivity)
        _ = T := by unfold T; ring
    have haP : a ≤ P := by exact_mod_cast habound.trans (hExpBound.trans hceil)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) (hjpow.trans haP)))
  have hPupper : (P : ℝ) ≤ 2 * Real.exp T := by
    have hlt : (P : ℝ) < Real.exp T + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hlt, hExp]
  have hlogP : Real.log (P : ℝ) ≤ T + 1 := by
    have h := Real.log_le_log (by exact_mod_cast (show 0 < P by omega)) hPupper
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at h
    have hlog2 : Real.log 2 ≤ 1 := by
      have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at htwo
      exact htwo
    linarith only [h, hlog2]
  have hcard : (((range J).filter (fun j => (AY N k lam (2 ^ j)).Nonempty)).card : ℝ) ≤
      (Nat.log 2 P : ℝ) + 1 := by
    have h := card_le_card hsub
    rw [card_range] at h
    exact_mod_cast h
  calc
    _ ≤ 2 * T + 3 := by linarith [natLog_le hP1]
    _ ≤ _ := by unfold T; linarith only [hPpow]

end KcThm26.MinRed
