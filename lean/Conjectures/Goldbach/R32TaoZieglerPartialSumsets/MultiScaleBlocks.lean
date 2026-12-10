import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.MultiScaleMarkov

open Finset BigOperators

namespace TZPS

/-!
Weighted Paley-Zygmund inequality, elementary `X^α / (log X)^E` domination,
and the main uniform multi-scale block measure theorem `exists_uniform_block_measure`.
-/

/-- Weighted Paley-Zygmund inequality via elementary double-sum Cauchy-Schwarz (no square roots). -/
private lemma paley_zygmund_finset (T : Finset ℕ) (w : ℕ → ℝ) (Z : ℕ → ℕ) {C : ℝ}
    (hw_nn : ∀ n ∈ T, 0 ≤ w n)
    (hC_nn : 0 ≤ C)
    (hE1 : 1 ≤ ∑ n ∈ T, w n * (Z n : ℝ))
    (hE2 : (∑ n ∈ T, w n * (Z n : ℝ) ^ 2) ≤
      (∑ n ∈ T, w n * (Z n : ℝ)) + C * (∑ n ∈ T, w n * (Z n : ℝ)) ^ 2) :
    1 / (1 + C) ≤ ∑ n ∈ T.filter (fun n => 1 ≤ Z n), w n := by
  set Tpos := T.filter (fun n => 1 ≤ Z n)
  set E1 := ∑ n ∈ T, w n * (Z n : ℝ)
  set E2 := ∑ n ∈ T, w n * (Z n : ℝ) ^ 2
  set P := ∑ n ∈ Tpos, w n
  have hP_nn : 0 ≤ P := Finset.sum_nonneg fun n hn => hw_nn n (mem_filter.mp hn).1
  have hE1_pos : E1 = ∑ n ∈ Tpos, w n * (Z n : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnp => ?_
    have hZ0 : Z n = 0 := by
      by_contra hne; exact hnp (mem_filter.mpr ⟨hn, by omega⟩)
    simp [hZ0]
  have hE2_pos : E2 = ∑ n ∈ Tpos, w n * (Z n : ℝ) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnp => ?_
    have hZ0 : Z n = 0 := by
      by_contra hne; exact hnp (mem_filter.mpr ⟨hn, by omega⟩)
    simp [hZ0]
  have hcs : E1 ^ 2 ≤ P * E2 := by
    have hnn : (0 : ℝ) ≤ ∑ n ∈ Tpos, ∑ m ∈ Tpos, w n * w m * ((Z n : ℝ) - (Z m : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun n hn => Finset.sum_nonneg fun m hm =>
        mul_nonneg (mul_nonneg (hw_nn n (mem_filter.mp hn).1) (hw_nn m (mem_filter.mp hm).1)) (sq_nonneg _)
    have hexp : (∑ n ∈ Tpos, ∑ m ∈ Tpos, w n * w m * ((Z n : ℝ) - (Z m : ℝ)) ^ 2) =
        2 * P * E2 - 2 * E1 ^ 2 := by
      have hpt : ∀ n ∈ Tpos, ∀ m ∈ Tpos,
          w n * w m * ((Z n : ℝ) - (Z m : ℝ)) ^ 2 =
          (w n * (Z n : ℝ) ^ 2) * w m + w n * (w m * (Z m : ℝ) ^ 2) -
            2 * (w n * (Z n : ℝ)) * (w m * (Z m : ℝ)) := fun _ _ _ _ => by ring
      rw [Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => hpt n hn m hm]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum, ← hE1_pos, ← hE2_pos]; ring
    linarith
  have hE1_le_sq : E1 ≤ E1 ^ 2 := by nlinarith
  have hE2_le : E2 ≤ (1 + C) * E1 ^ 2 := by nlinarith
  have h1 : E1 ^ 2 ≤ P * ((1 + C) * E1 ^ 2) := hcs.trans (mul_le_mul_of_nonneg_left hE2_le hP_nn)
  have hE1_sq_pos : 0 < E1 ^ 2 := by positivity
  have h1C_pos : 0 < 1 + C := by linarith
  rw [div_le_iff₀ h1C_pos]
  nlinarith

/-- Elementary asymptotic domination: `M * (log X)^E ≤ X^α` for all sufficiently large `X`. -/
private lemma exists_X_poly_log_le (M : ℝ) (α : ℝ) (hα : 0 < α) (E : ℕ) :
    ∃ X0 : ℕ, 100 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X → M * (Real.log (X : ℝ)) ^ E ≤ (X : ℝ) ^ α := by
  set t : ℝ := α / (2 * ((E + 1 : ℕ) : ℝ))
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  set B : ℝ := max 1 (|M| * (1 / t) ^ E)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  obtain ⟨N0, hN0⟩ := exists_nat_gt (B ^ (2 / α))
  refine ⟨max N0 100, le_max_right _ _, fun X hX => ?_⟩
  have hX100 : 100 ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have hlog_le : Real.log (X : ℝ) ≤ (1 / t) * (X : ℝ) ^ t := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos t)
    rw [Real.log_rpow hX_pos] at h1
    have h2 : t * Real.log (X : ℝ) ≤ (X : ℝ) ^ t := by linarith
    have hm := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ht_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul, ← one_div] at hm
    exact hm
  have hpow_le : (Real.log (X : ℝ)) ^ E ≤ (1 / t) ^ E * (X : ℝ) ^ (α / 2) := by
    have h1 := pow_le_pow_left₀ hlogX_nn hlog_le E
    rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ t) E, ← Real.rpow_mul hX_pos.le] at h1
    have hEt : t * (E : ℝ) ≤ α / 2 := by
      dsimp only [t]
      have hE_le : (E : ℝ) ≤ ((E + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ E
      have hE1_pos : (0 : ℝ) < ((E + 1 : ℕ) : ℝ) := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hrp : (X : ℝ) ^ (t * (E : ℝ)) ≤ (X : ℝ) ^ (α / 2) :=
      Real.rpow_le_rpow_of_exponent_le hX1 hEt
    exact h1.trans (mul_le_mul_of_nonneg_left hrp (by positivity))
  have hB_le_X : B ≤ (X : ℝ) ^ (α / 2) := by
    have hN_le : B ^ (2 / α) ≤ (X : ℝ) :=
      le_trans hN0.le (by exact_mod_cast le_trans (le_max_left _ _) hX)
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) hN_le (show 0 ≤ α / 2 by positivity)
    rw [← Real.rpow_mul hB_pos.le] at h1
    have hmul : (2 / α) * (α / 2) = 1 := by field_simp [hα.ne']
    rwa [hmul, Real.rpow_one] at h1
  have hM_le : M * (Real.log (X : ℝ)) ^ E ≤ |M| * (Real.log (X : ℝ)) ^ E :=
    mul_le_mul_of_nonneg_right (le_abs_self M) (pow_nonneg hlogX_nn E)
  have hstep : |M| * (Real.log (X : ℝ)) ^ E ≤ (X : ℝ) ^ (α / 2) * (X : ℝ) ^ (α / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg M)
    have h2 : |M| * ((1 / t) ^ E * (X : ℝ) ^ (α / 2)) = (|M| * (1 / t) ^ E) * (X : ℝ) ^ (α / 2) := by ring
    rw [h2] at h1
    have h3 : |M| * (1 / t) ^ E ≤ (X : ℝ) ^ (α / 2) := (le_max_right _ _).trans hB_le_X
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hX_pos.le _))
  rw [← Real.rpow_add hX_pos, show α / 2 + α / 2 = α by ring] at hstep
  exact hM_le.trans hstep

/-- Given a sufficiently large `X` satisfying the concrete sieve/error bounds, construct the
normalized weight `w` on `Icc X (2*X)` with uniform block hitting probability `≥ 1 / 157217`. -/
private lemma block_measure_at_X {R_blk K D X R_s Z v0 : ℕ}
    (e : (Σ r : Fin R_blk, Fin (blockK r.val)) ≃ Fin K)
    (h : (Σ r : Fin R_blk, Fin (blockK r.val)) → ℕ)
    (hinj : Function.Injective h)
    (hbd : ∀ x, h x ≤ D) (hhX : ∀ x, h x ≤ X)
    (hZ : 1 ≤ Z) (hZR : Z ≤ R_s) (hR2 : 2 ≤ R_s) (hRX : R_s < X) (hX3 : 3 ≤ X)
    (hD : 400 * 2 ^ (4 * K * K) ≤ D)
    (hv0_cop : ∀ x, Nat.Coprime (v0 + h x) (primorial D))
    {C_grh : ℝ} (hC_grh : 0 < C_grh)
    (hgrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {C0 : ℝ} (hC0 : 1 ≤ C0)
    (hsqf1 : ∀ u : ℕ, 1 ≤ u → sqfHarmonic 1 u ≤ Real.log (u : ℝ) + C0)
    (hdiv_tot : ∀ d : ℕ, 1 ≤ d → Squarefree d → (d : ℝ) / (d.totient : ℝ) ≤ Real.log (d : ℝ) + C0)
    (hlog_3X : Real.log (3 * (X : ℝ)) ≤ 11 * Real.log (R_s : ℝ))
    (hGZ_lo : (1 / 5 : ℝ) * (((primorial D).totient : ℝ) / (primorial D : ℝ)) * Real.log (R_s : ℝ) ≤
      sqfHarmonic (primorial D) Z)
    (hwt_bds : ∀ r : Fin R_blk,
      (((primorial D).totient : ℝ) / (primorial D : ℝ)) * Real.log (R_s : ℝ) / (2 * blockA r.val) ≤
        I1 (primorial D) (blockA r.val) R_s ∧
      I1 (primorial D) (blockA r.val) R_s ≤
        2 * (((primorial D).totient : ℝ) / (primorial D : ℝ)) * Real.log (R_s : ℝ) / blockA r.val ∧
      (((primorial D).totient : ℝ) / (primorial D : ℝ)) * Real.log (R_s : ℝ) * Real.log (1 + blockA r.val / 4) / (2 * blockA r.val) ≤
        J1 (primorial D) (blockA r.val) R_s ∧
      J1 (primorial D) (blockA r.val) R_s ≤
        2 * (((primorial D).totient : ℝ) / (primorial D : ℝ)) * Real.log (R_s : ℝ) * Real.log (1 + blockA r.val / 4) / blockA r.val)
    (herr1 : 3 * ((TupleBox K R_s (primorial D)).card : ℝ) ^ 2 *
        ((Real.log (R_s : ℝ) + C0) ^ (2 * K)) ^ 2 ≤
      (1 / 100 : ℝ) * ((X : ℝ) / (primorial D : ℝ)) *
        ∏ i : Fin K, I1 (primorial D) (blockA (e.symm i).1.val) R_s)
    (herr2 : ∀ m : Fin K,
      ((TupleBox K R_s (primorial D)).card : ℝ) ^ 2 *
        ((Real.log (R_s : ℝ) + C0) ^ (2 * K)) ^ 2 *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (primorial D : ℝ) * (R_s : ℝ) ^ 2 * (X : ℝ))) ^ 2 +
          4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) ≤
      (1 / 100 : ℝ) * ((X : ℝ) / ((primorial D).totient : ℝ)) *
        ((1 / 5 : ℝ) * (J1 (primorial D) (blockA (e.symm m).1.val) R_s) ^ 2 *
          ∏ ℓ ∈ Finset.univ.erase m, I1 (primorial D) (blockA (e.symm ℓ).1.val) R_s))
    (herr3 : ∀ i j : Fin K, i ≠ j →
      3 * (((Z : ℝ) ^ 2 * ((TupleBox K R_s (primorial D)).card : ℝ)) ^ 2) *
        (Real.log (R_s : ℝ) + C0) ^ (4 * K + 8) ≤
      (1 / 100 : ℝ) * ((X : ℝ) / (primorial D : ℝ)) *
        ((1 / (sqfHarmonic (primorial D) Z) ^ 2) *
          (J1 (primorial D) (blockA (e.symm i).1.val) R_s) ^ 2 *
          (J1 (primorial D) (blockA (e.symm j).1.val) R_s) ^ 2 *
          ∏ ℓ ∈ (Finset.univ.erase i).erase j, I1 (primorial D) (blockA (e.symm ℓ).1.val) R_s)) :
    ∃ w : ℕ → ℝ,
      (∀ n, 0 ≤ w n) ∧
      (∑ n ∈ Finset.Icc X (2 * X), w n) = 1 ∧
      ∀ r : Fin R_blk,
        (1 / 157217 : ℝ) ≤ ∑ n ∈ (Finset.Icc X (2 * X)).filter
          (fun n => ∃ j : Fin (blockK r.val), (n + h ⟨r, j⟩).Prime), w n := by
  set h' : Fin K → ℕ := h ∘ e.symm
  set A : Fin K → ℝ := fun i => blockA (e.symm i).1.val
  set W := primorial D
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  set L : ℝ := Real.log (R_s : ℝ)
  have hW_pos : 1 ≤ W := primorial_pos D
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  have hphiW_posR : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW_pos
  have hcW_pos : 0 < cW := div_pos hphiW_posR hW_posR
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R_s by omega))
  have hX_posR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hA_ge100 : ∀ i : Fin K, 100 ≤ A i := fun i => blockA_ge_100 (e.symm i).1.val
  have hA_nn : ∀ i : Fin K, 0 ≤ A i := fun i => le_trans (by norm_num) (hA_ge100 i)
  have hA_pos : ∀ i : Fin K, 0 < A i := fun i => lt_of_lt_of_le (by norm_num) (hA_ge100 i)
  have hinj' : Function.Injective h' := hinj.comp e.symm.injective
  have hbd' : ∀ i : Fin K, h' i ≤ D := fun i => hbd (e.symm i)
  have hhX' : ∀ i : Fin K, h' i ≤ X := fun i => hhX (e.symm i)
  have hI_pos : ∀ i : Fin K, 0 < I1 W (A i) R_s := fun i =>
    lt_of_lt_of_le (by have := hA_pos i; positivity) (hwt_bds (e.symm i).1).1
  set P_I : ℝ := ∏ i : Fin K, I1 W (A i) R_s
  have hPI_pos : 0 < P_I := Finset.prod_pos fun i _ => hI_pos i
  -- Verify `∑ i, M1(A_i)/I1(A_i) ≤ 1/8`
  have hratio : (∑ i : Fin K, M1 W (A i) R_s / I1 W (A i) R_s) ≤ 1 / 8 := by
    have hpt : ∀ i : Fin K, M1 W (A i) R_s / I1 W (A i) R_s ≤
        4 * Real.log (1 + A i / 4) / A i := by
      intro i
      have hM := M1_le_J1_div_A (W := W) (hA_pos i) hR2
      have hIlo := (hwt_bds (e.symm i).1).1
      have hJhi := (hwt_bds (e.symm i).1).2.2.2
      have hAi_pos := hA_pos i
      have hlog_pos : 0 < Real.log (1 + A i / 4) := by
        have h1 := (log_one_add_blockA_bounds (e.symm i).1.val).1
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (e.symm i).1.val := one_le_pow₀ (by norm_num)
        dsimp only [A]; linarith
      have h1 : M1 W (A i) R_s ≤ 2 * cW * L * Real.log (1 + A i / 4) / (A i) ^ 2 := by
        have h := div_le_div_of_nonneg_right hJhi (hA_nn i)
        exact hM.trans (h.trans_eq (by ring))
      have h2 := div_le_div₀ (by positivity) h1 (by positivity : 0 < cW * L / (2 * A i)) hIlo
      refine h2.trans_eq ?_
      field_simp [hcW_pos.ne', hL_pos.ne', hAi_pos.ne']; ring
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    have hre : (∑ i : Fin K, 4 * Real.log (1 + A i / 4) / A i) =
        ∑ r ∈ Finset.range R_blk, (blockK r : ℝ) * (4 * Real.log (1 + blockA r / 4) / blockA r) := by
      rw [← Equiv.sum_comp e (fun i => 4 * Real.log (1 + A i / 4) / A i)]
      simp only [A, Equiv.symm_apply_apply]
      rw [Fintype.sum_sigma]
      have hfin : (∑ r : Fin R_blk, ∑ _j : Fin (blockK r.val), 4 * Real.log (1 + blockA r.val / 4) / blockA r.val) =
          ∑ r : Fin R_blk, (blockK r.val : ℝ) * (4 * Real.log (1 + blockA r.val / 4) / blockA r.val) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hfin, Fin.sum_univ_eq_sum_range (fun r => (blockK r : ℝ) * (4 * Real.log (1 + blockA r / 4) / blockA r))]
    rw [hre] at h1
    exact h1.trans (sum_blockK_ratio_le R_blk)
  -- Setup sieve weight `y = yProd W A R_s`, `lam = lambdaOfY K R_s W y`
  set y := yProd W A R_s
  set lam := lambdaOfY K R_s W y
  have hy_supp : ∀ r, r ∉ TupleBox K R_s W → y r = 0 := fun _ hr => yProd_supp hr
  have hy_nn : ∀ r, 0 ≤ y r := fun r => yProd_nonneg hA_nn hR2 r
  have hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r :=
    fun r c hc => yProd_dec hA_nn hR2 r c hc
  have hy_le_prod : ∀ r, y r ≤ ∏ i : Fin K, wt1 W (A i) R_s (r i) := fun r => yProd_le_prod hA_nn hR2 r
  have hy_abs_le1 : ∀ r, |y r| ≤ 1 := fun r => by
    rw [abs_of_nonneg (hy_nn r)]
    exact (hy_le_prod r).trans (prod_le_one_nonneg (fun i _ => wt1_nonneg (hA_nn i) hR2) fun i _ => wt1_le_one (hA_nn i) hR2)
  set B : ℝ := (Real.log (R_s : ℝ) + C0) ^ (2 * K)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hB : ∀ d ∈ TupleBox K R_s W, |lam d| ≤ B := fun d _ =>
    abs_lambdaOfY_le (by omega) y hC0 hsqf1 hdiv_tot hy_abs_le1 d
  -- Define raw weight `wt n` on `Icc X (2*X)` and its total `S1_val`
  let wt : ℕ → ℝ := fun n =>
    if n % W = v0 % W then
      (∑ d ∈ SqfTupleBox K R_s W, if ∀ i : Fin K, d i ∣ n + h' i then lam d else 0) ^ 2
    else 0
  set S1_val : ℝ := ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W),
    (∑ d ∈ SqfTupleBox K R_s W, if ∀ i : Fin K, d i ∣ n + h' i then lam d else 0) ^ 2
  have hS1_eq_wt : (∑ n ∈ Finset.Icc X (2 * X), wt n) = S1_val := by
    dsimp only [wt, S1_val]; rw [← Finset.sum_filter]
  -- Bounds on `S1_val`: `(3/4) * (X/W) * P_I ≤ S1_val ≤ (102/100) * (X/W) * P_I`
  have hS1_bds : (3 / 4 : ℝ) * ((X : ℝ) / (W : ℝ)) * P_I ≤ S1_val ∧
      S1_val ≤ (102 / 100 : ℝ) * ((X : ℝ) / (W : ℝ)) * P_I := by
    have hSupp_sub : TupleBox K R_s W ⊆ SqfTupleBox K R_s W := Finset.filter_subset _ _
    have hSupp_zero : ∀ d ∈ SqfTupleBox K R_s W, d ∉ TupleBox K R_s W → lam d = 0 :=
      fun d _ hnd => lambdaOfY_eq_zero_of_not_TupleBox y hy_supp hnd
    have hS1 := S1_sum_approx (X := X) (v0 := v0) hinj' hbd' (by omega) lam (TupleBox K R_s W) hSupp_sub hSupp_zero hB_nn hB
    have hQ1 := Q1_bounds (by omega) hD y (fun r hr => hy_supp r (fun htb => hr (mem_filter.mp htb).1)) hy_nn hy_dec
    have hDsq := D_sqf_yProd_bounds hR2 hD A hA_nn hI_pos hratio
    rw [abs_le] at hS1
    have hXW_nn : 0 ≤ (X : ℝ) / (W : ℝ) := by positivity
    have hQ1_lo : (99 / 100 : ℝ) * ((4 / 5 : ℝ) * P_I) ≤ Q1 K R_s W lam :=
      (mul_le_mul_of_nonneg_left hDsq.1 (by norm_num)).trans hQ1.1
    have hQ1_hi : Q1 K R_s W lam ≤ (101 / 100 : ℝ) * P_I :=
      hQ1.2.trans (mul_le_mul_of_nonneg_left hDsq.2 (by norm_num))
    have hmul_lo := mul_le_mul_of_nonneg_left hQ1_lo hXW_nn
    have hmul_hi := mul_le_mul_of_nonneg_left hQ1_hi hXW_nn
    have hP_pos : 0 < ((X : ℝ) / (W : ℝ)) * P_I := mul_pos (div_pos hX_posR hW_posR) hPI_pos
    have herr1' : 3 * ((TupleBox K R_s W).card : ℝ) ^ 2 * B ^ 2 ≤ (1 / 100 : ℝ) * ((X : ℝ) / (W : ℝ)) * P_I := herr1
    constructor <;> nlinarith only [hS1.1, hS1.2, hmul_lo, hmul_hi, herr1', hP_pos]
  have hS1_pos : 0 < S1_val := lt_of_lt_of_le (by positivity) hS1_bds.1
  let w : ℕ → ℝ := fun n => if n ∈ Finset.Icc X (2 * X) then wt n / S1_val else 0
  refine ⟨w, fun n => ?_, ?_, fun r => ?_⟩
  · dsimp only [w, wt]
    split_ifs <;> positivity
  · have h1 : (∑ n ∈ Finset.Icc X (2 * X), w n) = (∑ n ∈ Finset.Icc X (2 * X), wt n) / S1_val := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => by simp only [w, hn, ↓reduceIte, div_eq_mul_inv]
    rw [h1, hS1_eq_wt, div_self hS1_pos.ne']
  · set Ar := blockA r.val
    set kr := blockK r.val
    set Tr : ℝ := (1 / (cW * L)) * ((J1 W Ar R_s) ^ 2 / I1 W Ar R_s)
    have hAr_pos : 0 < Ar := lt_of_lt_of_le (by norm_num) (blockA_ge_100 r.val)
    have hIr_pos : 0 < I1 W Ar R_s := lt_of_lt_of_le (by positivity) (hwt_bds r).1
    have hTr_lo : (Real.log (1 + Ar / 4)) ^ 2 / (8 * Ar) ≤ Tr := by
      have hlog_pos : 0 < Real.log (1 + Ar / 4) := by
        have h1 := (log_one_add_blockA_bounds r.val).1
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ r.val := one_le_pow₀ (by norm_num)
        linarith
      have hJsq : (cW * L * Real.log (1 + Ar / 4) / (2 * Ar)) ^ 2 ≤ (J1 W Ar R_s) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hwt_bds r).2.2.1 2
      have hdiv := div_le_div₀ (by positivity) hJsq hIr_pos (hwt_bds r).2.1
      have hm := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 1 / (cW * L))
      refine le_trans ?_ hm
      have : (Real.log (1 + Ar / 4)) ^ 2 / (8 * Ar) =
          1 / (cW * L) * ((cW * L * Real.log (1 + Ar / 4) / (2 * Ar)) ^ 2 / (2 * cW * L / Ar)) := by
        field_simp [hcW_pos.ne', hL_pos.ne', hAr_pos.ne']; ring
      exact le_of_eq this
    have hS2_ratio : ∀ j : Fin kr, (1 / 68 : ℝ) * Tr ≤
        ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => (n + h ⟨r, j⟩).Prime), w n := by
      intro j
      set m : Fin K := e ⟨r, j⟩
      have hm_A : A m = Ar := by simp [A, m, Ar]
      have hm_h : h' m = h ⟨r, j⟩ := by simp [h', m]
      have hS2 := S2_lower_bound hinj' hbd' (by omega) hRX hX3 hhX' hD m
        (by rw [hm_h]; exact hv0_cop ⟨r, j⟩) hC_grh hgrh y hy_supp hy_nn hy_dec hB_nn hB
      have hD2 := D2_diag_yProd_lower hR2 hD A hA_nn hI_pos hratio m
      set S2m : ℝ := ∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)).filter (fun n => (n + h' m).Prime),
        (∑ d ∈ SqfTupleBox K R_s W, if ∀ i : Fin K, d i ∣ n + h' i then lam d else 0) ^ 2
      have hS2m_nn : 0 ≤ S2m := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hS2_eq : (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => (n + h ⟨r, j⟩).Prime), w n) = S2m / S1_val := by
        rw [div_eq_mul_inv]
        have hfl : ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)).filter (fun n => (n + h' m).Prime) =
            ((Finset.Icc X (2 * X)).filter (fun n => (n + h ⟨r, j⟩).Prime)).filter (fun n => n % W = v0 % W) := by
          ext n; simp only [mem_filter, hm_h]; tauto
        change _ = (∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)).filter (fun n => (n + h' m).Prime),
          (∑ d ∈ SqfTupleBox K R_s W, if ∀ i : Fin K, d i ∣ n + h' i then lam d else 0) ^ 2) * S1_val⁻¹
        conv_rhs => rw [hfl, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnI := (mem_filter.mp hn).1
        dsimp only [w, wt]; simp only [hnI, ↓reduceIte]
        split_ifs <;> ring
      rw [hS2_eq]
      have hD2_mul := mul_le_mul_of_nonneg_left hD2 (by positivity : 0 ≤ (85 / 100 : ℝ) * ((X : ℝ) / (W.totient : ℝ)))
      have hcomb : (84 / 100 : ℝ) * ((X : ℝ) / (W.totient : ℝ)) *
            ((1 / 5 : ℝ) * (J1 W (A m) R_s) ^ 2 * ∏ ℓ ∈ Finset.univ.erase m, I1 W (A ℓ) R_s) ≤
          11 * L * S2m := by
        have h1 : Real.log (3 * (X : ℝ)) * S2m ≤ 11 * L * S2m := mul_le_mul_of_nonneg_right hlog_3X hS2m_nn
        have herr_m : ((TupleBox K R_s W).card : ℝ) ^ 2 * B ^ 2 *
            (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W : ℝ) * (R_s : ℝ) ^ 2 * (X : ℝ))) ^ 2 +
              4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) ≤
            (1 / 100 : ℝ) * ((X : ℝ) / (W.totient : ℝ)) *
              ((1 / 5 : ℝ) * (J1 W (A m) R_s) ^ 2 * ∏ ℓ ∈ Finset.univ.erase m, I1 W (A ℓ) R_s) := herr2 m
        linarith only [hS2, hD2_mul, herr_m, h1]
      have hPI_erase : ∏ ℓ ∈ Finset.univ.erase m, I1 W (A ℓ) R_s = P_I / I1 W Ar R_s := by
        have h1 := Finset.mul_prod_erase Finset.univ (fun ℓ => I1 W (A ℓ) R_s) (mem_univ m)
        rw [hm_A] at h1
        exact eq_div_of_mul_eq hIr_pos.ne' (by rw [mul_comm]; exact h1)
      rw [hm_A, hPI_erase] at hcomb
      have hnum : (84 / 500 : ℝ) * ((X : ℝ) / (W : ℝ)) * P_I * Tr ≤ 11 * S2m := by
        have h1 : (84 / 100 : ℝ) * ((X : ℝ) / (W.totient : ℝ)) * ((1 / 5 : ℝ) * J1 W Ar R_s ^ 2 * (P_I / I1 W Ar R_s)) =
            (84 / 500 : ℝ) * ((X : ℝ) / (W : ℝ)) * P_I * Tr * L := by
          dsimp only [Tr, cW]; field_simp [hW_posR.ne', hphiW_posR.ne', hL_pos.ne', hIr_pos.ne']; ring
        rw [h1] at hcomb
        have h2 : (84 / 500 : ℝ) * ((X : ℝ) / (W : ℝ)) * P_I * Tr * L ≤ (11 * S2m) * L := by linarith
        exact le_of_mul_le_mul_right h2 hL_pos
      rw [le_div_iff₀ hS1_pos]
      have h1 := mul_le_mul_of_nonneg_left hS1_bds.2 (by dsimp only [Tr]; positivity : 0 ≤ (1 / 68 : ℝ) * Tr)
      nlinarith only [h1, hnum, show (1 / 68 : ℝ) * (102 / 100 : ℝ) ≤ (84 / 5500 : ℝ) by norm_num,
        show (0 : ℝ) ≤ ((X : ℝ) / (W : ℝ)) * P_I * Tr by dsimp only [Tr]; positivity]
    have hS3_ratio : ∀ j1 j2 : Fin kr, j1 ≠ j2 →
        (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => (n + h ⟨r, j1⟩).Prime ∧ (n + h ⟨r, j2⟩).Prime), w n) ≤
          34 * Tr ^ 2 := by
      intro j1 j2 hne
      set i1 : Fin K := e ⟨r, j1⟩
      set i2 : Fin K := e ⟨r, j2⟩
      have hi_ne : i1 ≠ i2 := fun heq => hne (eq_of_heq (Sigma.mk.inj_iff.mp (e.injective heq)).2)
      have hi1_A : A i1 = Ar := by simp [A, i1, Ar]
      have hi2_A : A i2 = Ar := by simp [A, i2, Ar]
      have hi1_h : h' i1 = h ⟨r, j1⟩ := by simp [h', i1]
      have hi2_h : h' i2 = h ⟨r, j2⟩ := by simp [h', i2]
      have hS3 := S3_upper_bound (v0 := v0) hinj' hbd' hZ hZR hR2 hRX hD hi_ne A hA_nn hC0 hsqf1 hdiv_tot
        y hy_supp hy_nn hy_dec hy_le_prod
      set S3ij : ℝ := ∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)).filter
          (fun n => (n + h' i1).Prime ∧ (n + h' i2).Prime),
        (∑ d ∈ SqfTupleBox K R_s W, if ∀ ℓ : Fin K, d ℓ ∣ n + h' ℓ then lam d else 0) ^ 2
      have hS3_eq : (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => (n + h ⟨r, j1⟩).Prime ∧ (n + h ⟨r, j2⟩).Prime), w n) =
          S3ij / S1_val := by
        rw [div_eq_mul_inv]
        have hfl : ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)).filter
              (fun n => (n + h' i1).Prime ∧ (n + h' i2).Prime) =
            ((Finset.Icc X (2 * X)).filter (fun n => (n + h ⟨r, j1⟩).Prime ∧ (n + h ⟨r, j2⟩).Prime)).filter
              (fun n => n % W = v0 % W) := by
          ext n; simp only [mem_filter, hi1_h, hi2_h]; tauto
        change _ = (∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)).filter
            (fun n => (n + h' i1).Prime ∧ (n + h' i2).Prime),
          (∑ d ∈ SqfTupleBox K R_s W, if ∀ ℓ : Fin K, d ℓ ∣ n + h' ℓ then lam d else 0) ^ 2) * S1_val⁻¹
        conv_rhs => rw [hfl, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnI := (mem_filter.mp hn).1
        dsimp only [w, wt]; simp only [hnI, ↓reduceIte]
        split_ifs <;> ring
      rw [hS3_eq, div_le_iff₀ hS1_pos]
      have hcomb : S3ij ≤ (102 / 100 : ℝ) * ((X : ℝ) / (W : ℝ)) *
          ((1 / (sqfHarmonic W Z) ^ 2) * ((J1 W Ar R_s) ^ 2 * (J1 W Ar R_s) ^ 2 *
            ∏ ℓ ∈ (Finset.univ.erase i1).erase i2, I1 W (A ℓ) R_s)) := by
        have herr_ij : 3 * (((Z : ℝ) ^ 2 * ((TupleBox K R_s W).card : ℝ)) ^ 2) * (Real.log (R_s : ℝ) + C0) ^ (4 * K + 8) ≤
            (1 / 100 : ℝ) * ((X : ℝ) / (W : ℝ)) *
              ((1 / (sqfHarmonic W Z) ^ 2) * (J1 W (A i1) R_s) ^ 2 * (J1 W (A i2) R_s) ^ 2 *
                ∏ ℓ ∈ (Finset.univ.erase i1).erase i2, I1 W (A ℓ) R_s) := herr3 i1 i2 hi_ne
        rw [hi1_A, hi2_A] at hS3 herr_ij
        have hassoc : (102 / 100 : ℝ) * ((X : ℝ) / (W : ℝ)) *
              ((1 / (sqfHarmonic W Z) ^ 2) * ((J1 W Ar R_s) ^ 2 * (J1 W Ar R_s) ^ 2 *
                ∏ ℓ ∈ (Finset.univ.erase i1).erase i2, I1 W (A ℓ) R_s)) =
            (102 / 100 : ℝ) * ((X : ℝ) / (W : ℝ)) *
              ((1 / (sqfHarmonic W Z) ^ 2) * (J1 W Ar R_s) ^ 2 * (J1 W Ar R_s) ^ 2 *
                ∏ ℓ ∈ (Finset.univ.erase i1).erase i2, I1 W (A ℓ) R_s) := by ring
        linarith only [hS3, herr_ij, hassoc]
      have hPI_er2 : ∏ ℓ ∈ (Finset.univ.erase i1).erase i2, I1 W (A ℓ) R_s = P_I / (I1 W Ar R_s) ^ 2 := by
        have h1 := Finset.mul_prod_erase Finset.univ (fun ℓ => I1 W (A ℓ) R_s) (mem_univ i1)
        have h2 := Finset.mul_prod_erase (Finset.univ.erase i1) (fun ℓ => I1 W (A ℓ) R_s)
          (mem_erase.mpr ⟨hi_ne.symm, mem_univ i2⟩)
        rw [← h2, hi1_A, hi2_A] at h1
        exact eq_div_of_mul_eq (pow_ne_zero 2 hIr_pos.ne') (by linarith only [h1, show (I1 W Ar R_s) * (I1 W Ar R_s * ∏ ℓ ∈ (Finset.univ.erase i1).erase i2, I1 W (A ℓ) R_s) = (∏ ℓ ∈ (Finset.univ.erase i1).erase i2, I1 W (A ℓ) R_s) * I1 W Ar R_s ^ 2 by ring])
      rw [hPI_er2] at hcomb
      have hGsq : 1 / (sqfHarmonic W Z) ^ 2 ≤ 25 / (cW * L) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hGZ_lo 2
        have hGpos : 0 < sqfHarmonic W Z := lt_of_lt_of_le (by positivity) hGZ_lo
        rw [div_le_div_iff₀ (pow_pos hGpos 2) (by positivity)]
        nlinarith only [hsq]
      have hnum : S3ij ≤ (102 / 100 : ℝ) * 25 * ((X : ℝ) / (W : ℝ)) * P_I * Tr ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hGsq (by positivity : 0 ≤ J1 W Ar R_s ^ 2 * J1 W Ar R_s ^ 2 * (P_I / I1 W Ar R_s ^ 2))
        have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (102 / 100 : ℝ) * ((X : ℝ) / (W : ℝ)))
        refine hcomb.trans (hm2.trans_eq ?_)
        dsimp only [Tr]; field_simp [hcW_pos.ne', hL_pos.ne', hIr_pos.ne']
      have h1 := mul_le_mul_of_nonneg_left hS1_bds.1 (by positivity : 0 ≤ 34 * Tr ^ 2)
      nlinarith only [hnum, h1, show (102 / 100 : ℝ) * 25 = 34 * (3 / 4 : ℝ) by norm_num]
    let Zr : ℕ → ℕ := fun n => (Finset.univ.filter (fun j : Fin kr => (n + h ⟨r, j⟩).Prime)).card
    have hE1_eq : (∑ n ∈ Finset.Icc X (2 * X), w n * (Zr n : ℝ)) =
        ∑ j : Fin kr, ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => (n + h ⟨r, j⟩).Prime), w n := by
      have hpt : ∀ n ∈ Finset.Icc X (2 * X), w n * (Zr n : ℝ) =
          ∑ j : Fin kr, if (n + h ⟨r, j⟩).Prime then w n else 0 := fun n _ => by
        dsimp only [Zr]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter]
    have hE1_ge_kr : (kr : ℝ) * ((1 / 68 : ℝ) * Tr) ≤ ∑ n ∈ Finset.Icc X (2 * X), w n * (Zr n : ℝ) := by
      rw [hE1_eq]
      calc
        (kr : ℝ) * ((1 / 68 : ℝ) * Tr) = ∑ _j : Fin kr, ((1 / 68 : ℝ) * Tr) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun j _ => hS2_ratio j
    have hE1_ge1 : (1 : ℝ) ≤ ∑ n ∈ Finset.Icc X (2 * X), w n * (Zr n : ℝ) := by
      refine le_trans ?_ hE1_ge_kr
      have hlog_bounds := log_one_add_blockA_bounds r.val
      have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r.val := by positivity
      have hlog_pos : 0 < Real.log (1 + Ar / 4) := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ r.val := one_le_pow₀ (by norm_num); linarith [hlog_bounds.1]
      have hk_lo := (blockK_bounds r.val).1
      have hprod := mul_le_mul hk_lo (mul_le_mul_of_nonneg_left hTr_lo (by norm_num : (0 : ℝ) ≤ 1 / 68))
        (by positivity) (by positivity)
      have hre : Ar / (128 * (2 : ℝ) ^ r.val * Real.log (1 + Ar / 4)) * ((1 / 68 : ℝ) * (Real.log (1 + Ar / 4) ^ 2 / (8 * Ar))) =
          Real.log (1 + Ar / 4) / (69632 * (2 : ℝ) ^ r.val) := by
        field_simp [hAr_pos.ne', h2r_pos.ne', hlog_pos.ne']; ring
      rw [hre] at hprod
      have h1 : (1 : ℝ) ≤ Real.log (1 + Ar / 4) / (69632 * (2 : ℝ) ^ r.val) := by
        rw [one_le_div (by positivity)]; linarith [hlog_bounds.1]
      exact h1.trans hprod
    have hE2_le : (∑ n ∈ Finset.Icc X (2 * X), w n * (Zr n : ℝ) ^ 2) ≤
        (∑ n ∈ Finset.Icc X (2 * X), w n * (Zr n : ℝ)) +
          157216 * (∑ n ∈ Finset.Icc X (2 * X), w n * (Zr n : ℝ)) ^ 2 := by
      have hsq_exp : (∑ n ∈ Finset.Icc X (2 * X), w n * (Zr n : ℝ) ^ 2) =
          (∑ n ∈ Finset.Icc X (2 * X), w n * (Zr n : ℝ)) +
          ∑ j1 : Fin kr, ∑ j2 ∈ Finset.univ.erase j1,
            ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => (n + h ⟨r, j1⟩).Prime ∧ (n + h ⟨r, j2⟩).Prime), w n := by
        have hpt : ∀ n ∈ Finset.Icc X (2 * X),
            w n * (Zr n : ℝ) ^ 2 = w n * (Zr n : ℝ) +
              ∑ j1 : Fin kr, ∑ j2 ∈ Finset.univ.erase j1,
                if (n + h ⟨r, j1⟩).Prime ∧ (n + h ⟨r, j2⟩).Prime then w n else 0 := by
          intro n _
          have hZ_sum : (Zr n : ℝ) = ∑ j : Fin kr, if (n + h ⟨r, j⟩).Prime then (1 : ℝ) else 0 := by
            dsimp only [Zr]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have h1 : (Zr n : ℝ) ^ 2 = (Zr n : ℝ) +
              ∑ j1 : Fin kr, ∑ j2 ∈ Finset.univ.erase j1,
                if (n + h ⟨r, j1⟩).Prime ∧ (n + h ⟨r, j2⟩).Prime then (1 : ℝ) else 0 := by
            have hstep : (Zr n : ℝ) ^ 2 = ∑ j1 : Fin kr, (if (n + h ⟨r, j1⟩).Prime then (1 : ℝ) else 0) * (Zr n : ℝ) := by
              rw [sq]; conv_lhs => arg 1; rw [hZ_sum]
              rw [Finset.sum_mul]
            rw [hstep]
            have hinner : ∀ j1 : Fin kr,
                (if (n + h ⟨r, j1⟩).Prime then (1 : ℝ) else 0) * (Zr n : ℝ) =
                (if (n + h ⟨r, j1⟩).Prime then (1 : ℝ) else 0) +
                ∑ j2 ∈ Finset.univ.erase j1,
                  if (n + h ⟨r, j1⟩).Prime ∧ (n + h ⟨r, j2⟩).Prime then (1 : ℝ) else 0 := fun j1 => by
              rw [hZ_sum, Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (mem_univ j1)]
              congr 1
              · by_cases hp : (n + h ⟨r, j1⟩).Prime <;> simp [hp]
              · refine Finset.sum_congr rfl fun j2 _ => ?_
                by_cases hp1 : (n + h ⟨r, j1⟩).Prime <;> by_cases hp2 : (n + h ⟨r, j2⟩).Prime <;> simp [hp1, hp2]
            rw [Finset.sum_congr rfl fun j1 _ => hinner j1, Finset.sum_add_distrib, ← hZ_sum]
          rw [h1, mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j2 _ => by split_ifs <;> ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j2 _ => by rw [← Finset.sum_filter]
      rw [hsq_exp]
      have hoff_le : (∑ j1 : Fin kr, ∑ j2 ∈ Finset.univ.erase j1,
            ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => (n + h ⟨r, j1⟩).Prime ∧ (n + h ⟨r, j2⟩).Prime), w n) ≤
          (kr : ℝ) ^ 2 * (34 * Tr ^ 2) := by
        have h1 : (∑ j1 : Fin kr, ∑ j2 ∈ Finset.univ.erase j1,
              ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => (n + h ⟨r, j1⟩).Prime ∧ (n + h ⟨r, j2⟩).Prime), w n) ≤
            ∑ j1 : Fin kr, ∑ _j2 ∈ Finset.univ.erase j1, (34 * Tr ^ 2) :=
          Finset.sum_le_sum fun j1 _ => Finset.sum_le_sum fun j2 hj2 => hS3_ratio j1 j2 (mem_erase.mp hj2).1.symm
        refine h1.trans ?_
        have h2 : (∑ j1 : Fin kr, ∑ _j2 ∈ Finset.univ.erase j1, (34 * Tr ^ 2)) ≤
            ∑ _j1 : Fin kr, ∑ _j2 : Fin kr, (34 * Tr ^ 2) :=
          Finset.sum_le_sum fun j1 _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j1 Finset.univ) fun _ _ _ => by positivity
        exact h2.trans_eq (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      have hsq_E1 := pow_le_pow_left₀ (by dsimp only [Tr]; positivity) hE1_ge_kr 2
      have hre : (kr : ℝ) ^ 2 * (34 * Tr ^ 2) = 157216 * ((kr : ℝ) * ((1 / 68 : ℝ) * Tr)) ^ 2 := by ring
      linarith only [hoff_le, hre, mul_le_mul_of_nonneg_left hsq_E1 (by norm_num : (0 : ℝ) ≤ 157216)]
    have hpz := paley_zygmund_finset (Finset.Icc X (2 * X)) w Zr
      (fun n _ => by dsimp only [w, wt]; split_ifs <;> positivity) (by norm_num) hE1_ge1 hE2_le
    have hfl_eq : (Finset.Icc X (2 * X)).filter (fun n => 1 ≤ Zr n) =
        (Finset.Icc X (2 * X)).filter (fun n => ∃ j : Fin kr, (n + h ⟨r, j⟩).Prime) := by
      ext n; simp only [mem_filter]
      constructor
      · rintro ⟨hnI, hpos⟩
        dsimp only [Zr] at hpos
        have hpos' : 0 < (Finset.univ.filter (fun j : Fin kr => (n + h ⟨r, j⟩).Prime)).card := by omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos'
        exact ⟨hnI, j, (mem_filter.mp hj).2⟩
      · rintro ⟨hnI, j, hp⟩
        exact ⟨hnI, Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hp⟩⟩⟩
    rw [hfl_eq] at hpz
    exact (le_of_eq (by norm_num)).trans hpz

/-! ### Error-absorption helper lemmas for large `X` -/

private lemma err1_of_master {K W X R_s : ℕ} {C_grh C0 c_I : ℝ}
    (hW : 1 ≤ W) (hX : 3 ≤ X) (hC_grh : 0 < C_grh) (hC0 : 1 ≤ C0)
    (hc_I_pos : 0 < c_I) (hcI_le1 : c_I ≤ 1)
    (hlogX_ge1 : 1 ≤ Real.log (X : ℝ))
    (hTB_B_sq : ((TupleBox K R_s W).card : ℝ) ^ 2 * ((Real.log (R_s : ℝ) + C0) ^ (2 * K)) ^ 2 ≤
      (X : ℝ) ^ (2 / 10 : ℝ) * ((1 + C0 + Real.log (6 * (W : ℝ))) * Real.log (X : ℝ)) ^ (6 * K))
    (hM_mul_le : (1000 : ℝ) * (W : ℝ) * ((1 + 2 * C_grh + 4) * (1 + C0 + Real.log (6 * (W : ℝ))) ^ (6 * K + 12)) *
        (Real.log (X : ℝ)) ^ (6 * K + 14) ≤
      (c_I ^ (K + 2) / (5 * (1 + C0) ^ 2)) * (X : ℝ) ^ (1 / 10 : ℝ))
    {P_I : ℝ} (hPI_ge : c_I ^ K ≤ P_I) :
    3 * ((TupleBox K R_s W).card : ℝ) ^ 2 * ((Real.log (R_s : ℝ) + C0) ^ (2 * K)) ^ 2 ≤
      (1 / 100 : ℝ) * ((X : ℝ) / (W : ℝ)) * P_I := by
  set Pbase : ℝ := 1 + C0 + Real.log (6 * (W : ℝ))
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hW1R : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have h6W : 0 ≤ Real.log (6 * (W : ℝ)) := Real.log_nonneg (by linarith)
  have hPbase_ge1 : 1 ≤ Pbase := by dsimp only [Pbase]; linarith
  have hX_posR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have h1 : 3 * ((TupleBox K R_s W).card : ℝ) ^ 2 * ((Real.log (R_s : ℝ) + C0) ^ (2 * K)) ^ 2 ≤
      3 * (X : ℝ) ^ (2 / 10 : ℝ) * Pbase ^ (6 * K) * (Real.log (X : ℝ)) ^ (6 * K) := by
    have hm := mul_le_mul_of_nonneg_left hTB_B_sq (by norm_num : (0 : ℝ) ≤ 3)
    rw [mul_pow] at hm; linarith only [hm]
  have hX2_le : (X : ℝ) ^ (2 / 10 : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
  have hP_le : Pbase ^ (6 * K) ≤ Pbase ^ (6 * K + 12) := pow_le_pow_right₀ hPbase_ge1 (by omega)
  have hL_le : (Real.log (X : ℝ)) ^ (6 * K) ≤ (Real.log (X : ℝ)) ^ (6 * K + 14) := pow_le_pow_right₀ hlogX_ge1 (by omega)
  have hcoeff : 3 * Pbase ^ (6 * K) * (Real.log (X : ℝ)) ^ (6 * K) ≤
      (1 / 100 : ℝ) * (c_I ^ (K + 2) / (W : ℝ)) * (X : ℝ) ^ (1 / 10 : ℝ) := by
    have h100 : (100 : ℝ) * (W : ℝ) * (3 * Pbase ^ (6 * K) * (Real.log (X : ℝ)) ^ (6 * K)) ≤
        (1000 : ℝ) * (W : ℝ) * ((1 + 2 * C_grh + 4) * Pbase ^ (6 * K + 12)) * (Real.log (X : ℝ)) ^ (6 * K + 14) := by
      have hPL : Pbase ^ (6 * K) * (Real.log (X : ℝ)) ^ (6 * K) ≤ Pbase ^ (6 * K + 12) * (Real.log (X : ℝ)) ^ (6 * K + 14) :=
        mul_le_mul hP_le hL_le (by positivity) (by positivity)
      have hstep1 : 3 * Pbase ^ (6 * K) * (Real.log (X : ℝ)) ^ (6 * K) ≤
          10 * ((1 + 2 * C_grh + 4) * Pbase ^ (6 * K + 12)) * (Real.log (X : ℝ)) ^ (6 * K + 14) := by
        nlinarith [show (0 : ℝ) ≤ Pbase ^ (6 * K + 12) * (Real.log (X : ℝ)) ^ (6 * K + 14) by positivity]
      have hm := mul_le_mul_of_nonneg_left hstep1 (by positivity : 0 ≤ (100 : ℝ) * (W : ℝ))
      linarith only [hm]
    have h5 : c_I ^ (K + 2) / (5 * (1 + C0) ^ 2) ≤ c_I ^ (K + 2) := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ 5 * (1 + C0) ^ 2 := by nlinarith
      nlinarith [show (0 : ℝ) ≤ c_I ^ (K + 2) by positivity]
    have h2 := h100.trans (hM_mul_le.trans (mul_le_mul_of_nonneg_right h5 (by positivity)))
    rw [show (1 / 100 : ℝ) * (c_I ^ (K + 2) / (W : ℝ)) * (X : ℝ) ^ (1 / 10 : ℝ) =
      c_I ^ (K + 2) * (X : ℝ) ^ (1 / 10 : ℝ) / ((100 : ℝ) * (W : ℝ)) by ring]
    rw [le_div_iff₀ (by positivity)]; linarith
  have hmul := mul_le_mul hX2_le hcoeff (by positivity) (by positivity)
  have hXX : (X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) = (X : ℝ) := by
    rw [← Real.rpow_add hX_posR]; norm_num
  have hcIK_ge : c_I ^ (K + 2) ≤ c_I ^ K := pow_le_pow_of_le_one hc_I_pos.le hcI_le1 (by omega)
  have h3 : (1 / 100 : ℝ) * ((X : ℝ) / (W : ℝ)) * c_I ^ (K + 2) ≤ (1 / 100 : ℝ) * ((X : ℝ) / (W : ℝ)) * P_I :=
    mul_le_mul_of_nonneg_left (hcIK_ge.trans hPI_ge) (by positivity)
  have hre1 : (X : ℝ) ^ (9 / 10 : ℝ) * ((1 / 100 : ℝ) * (c_I ^ (K + 2) / (W : ℝ)) * (X : ℝ) ^ (1 / 10 : ℝ)) =
      (1 / 100 : ℝ) * ((X : ℝ) / (W : ℝ)) * c_I ^ (K + 2) := by
    calc
      _ = (1 / 100 : ℝ) * (((X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ)) / (W : ℝ)) * c_I ^ (K + 2) := by ring
      _ = _ := by rw [hXX]
  linarith only [h1, hmul, hre1, h3]

private lemma err2_of_master {K W X R_s : ℕ} {C_grh C0 c_I : ℝ}
    (hW : 1 ≤ W) (hR1 : 1 ≤ R_s) (hRs_le : R_s ≤ X) (hX : 3 ≤ X)
    (hC_grh : 0 < C_grh) (hC0 : 1 ≤ C0) (hc_I_pos : 0 < c_I)
    (hlogX_ge1 : 1 ≤ Real.log (X : ℝ))
    (hTB_B_sq : ((TupleBox K R_s W).card : ℝ) ^ 2 * ((Real.log (R_s : ℝ) + C0) ^ (2 * K)) ^ 2 ≤
      (X : ℝ) ^ (2 / 10 : ℝ) * ((1 + C0 + Real.log (6 * (W : ℝ))) * Real.log (X : ℝ)) ^ (6 * K))
    (hM_mul_le : (1000 : ℝ) * (W : ℝ) * ((1 + 2 * C_grh + 4) * (1 + C0 + Real.log (6 * (W : ℝ))) ^ (6 * K + 12)) *
        (Real.log (X : ℝ)) ^ (6 * K + 14) ≤
      (c_I ^ (K + 2) / (5 * (1 + C0) ^ 2)) * (X : ℝ) ^ (1 / 10 : ℝ))
    {M2 : ℝ} (hM2_ge : c_I ^ (K + 2) ≤ M2) :
    ((TupleBox K R_s W).card : ℝ) ^ 2 * ((Real.log (R_s : ℝ) + C0) ^ (2 * K)) ^ 2 *
      (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W : ℝ) * (R_s : ℝ) ^ 2 * (X : ℝ))) ^ 2 +
        4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) ≤
      (1 / 100 : ℝ) * ((X : ℝ) / (W.totient : ℝ)) * ((1 / 5 : ℝ) * M2) := by
  set Pbase : ℝ := 1 + C0 + Real.log (6 * (W : ℝ))
  have hW1R : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have hphiW_posR : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have h6W : 0 ≤ Real.log (6 * (W : ℝ)) := Real.log_nonneg (by linarith)
  have hPbase_ge1 : 1 ≤ Pbase := by dsimp only [Pbase]; linarith
  have hX_posR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hR1R : (1 : ℝ) ≤ (R_s : ℝ) := by exact_mod_cast hR1
  have hsqrt_le : Real.sqrt (3 * (X : ℝ)) ≤ 2 * (X : ℝ) ^ (5 / 10 : ℝ) := by
    have h1 : Real.sqrt (3 * (X : ℝ)) ≤ Real.sqrt (4 * (X : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (4 * (X : ℝ)) = 2 * (X : ℝ) ^ (5 / 10 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_eq_rpow, show (5 / 10 : ℝ) = 1 / 2 by norm_num]
    exact h1.trans_eq h2
  have hlog_big_le : Real.log (6 * (W : ℝ) * (R_s : ℝ) ^ 2 * (X : ℝ)) ≤ 4 * Pbase * Real.log (X : ℝ) := by
    have h1 : 6 * (W : ℝ) * (R_s : ℝ) ^ 2 * (X : ℝ) ≤ 6 * (W : ℝ) * (X : ℝ) ^ 3 := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg R_s) (show (R_s : ℝ) ≤ (X : ℝ) by exact_mod_cast hRs_le) 2
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 6 * (W : ℝ) * (X : ℝ))
      linarith only [hmul, show 6 * (W : ℝ) * (X : ℝ) * (R_s : ℝ) ^ 2 = 6 * (W : ℝ) * (R_s : ℝ) ^ 2 * (X : ℝ) by ring,
        show 6 * (W : ℝ) * (X : ℝ) * (X : ℝ) ^ 2 = 6 * (W : ℝ) * (X : ℝ) ^ 3 by ring]
    have h2 := Real.log_le_log (by positivity) h1
    have h2_rhs : Real.log (6 * (W : ℝ) * (X : ℝ) ^ 3) = Real.log (6 * (W : ℝ)) + 3 * Real.log (X : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; rfl
    rw [h2_rhs] at h2
    have hlog6W_le : Real.log (6 * (W : ℝ)) ≤ Pbase * Real.log (X : ℝ) := by
      have h0 : Real.log (6 * (W : ℝ)) ≤ Pbase := by dsimp only [Pbase]; linarith
      nlinarith only [h0, hlogX_ge1, hPbase_ge1]
    nlinarith only [h2, hlog6W_le, hPbase_ge1, hlogX_ge1]
  have hWR_ge1 : (1 : ℝ) ≤ (W : ℝ) * (R_s : ℝ) ^ 2 := by
    have hsq : (1 : ℝ) ≤ (R_s : ℝ) ^ 2 := one_le_pow₀ hR1R
    nlinarith only [hW1R, hsq]
  have hlog3X_le : Real.log (3 * (X : ℝ)) ≤ 4 * Pbase * Real.log (X : ℝ) := by
    have h1 : 3 * (X : ℝ) ≤ 6 * (W : ℝ) * (R_s : ℝ) ^ 2 * (X : ℝ) := by
      nlinarith only [hWR_ge1, hX_posR]
    exact (Real.log_le_log (by positivity) h1).trans hlog_big_le
  have hfac_le : 1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W : ℝ) * (R_s : ℝ) ^ 2 * (X : ℝ))) ^ 2 +
        4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2 ≤
      32 * (1 + 2 * C_grh + 4) * (X : ℝ) ^ (5 / 10 : ℝ) * Pbase ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
    have hsq1 := pow_le_pow_left₀ (Real.log_nonneg (by nlinarith only [hWR_ge1, hX1R])) hlog_big_le 2
    have hsq2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hX1R])) hlog3X_le 2
    have hX51 : (1 : ℝ) ≤ (X : ℝ) ^ (5 / 10 : ℝ) := Real.one_le_rpow hX1R (by norm_num)
    have hP1 : (1 : ℝ) ≤ Pbase ^ 2 := one_le_pow₀ hPbase_ge1
    have hL1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := one_le_pow₀ hlogX_ge1
    have hPL1 : (1 : ℝ) ≤ Pbase ^ 2 * (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hP1, hL1]
    have h1le : (1 : ℝ) ≤ 32 * (X : ℝ) ^ (5 / 10 : ℝ) * Pbase ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
      nlinarith only [hX51, hPL1]
    have hterm1 := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 2 * C_grh)) hsq1 (sq_nonneg _) (by positivity)
    have hterm2 := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 4)) hsq2 (sq_nonneg _) (by positivity)
    have hre : (4 * Pbase * Real.log (X : ℝ)) ^ 2 = 16 * Pbase ^ 2 * (Real.log (X : ℝ)) ^ 2 := by ring
    rw [hre] at hterm1 hterm2
    nlinarith only [h1le, hterm1, hterm2]
  have hlhs : ((TupleBox K R_s W).card : ℝ) ^ 2 * ((Real.log (R_s : ℝ) + C0) ^ (2 * K)) ^ 2 *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W : ℝ) * (R_s : ℝ) ^ 2 * (X : ℝ))) ^ 2 +
          4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) ≤
      (X : ℝ) ^ (9 / 10 : ℝ) * (32 * (1 + 2 * C_grh + 4) * Pbase ^ (6 * K + 2) * (Real.log (X : ℝ)) ^ (6 * K + 2)) := by
    have hm := mul_le_mul hTB_B_sq hfac_le (by positivity) (by positivity)
    have hX7 : (X : ℝ) ^ (2 / 10 : ℝ) * (X : ℝ) ^ (5 / 10 : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_add hX_posR]
      exact Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
    refine hm.trans ?_
    rw [mul_pow]
    have hre : (X : ℝ) ^ (2 / 10 : ℝ) * (Pbase ^ (6 * K) * Real.log (X : ℝ) ^ (6 * K)) *
          (32 * (1 + 2 * C_grh + 4) * (X : ℝ) ^ (5 / 10 : ℝ) * Pbase ^ 2 * Real.log (X : ℝ) ^ 2) =
        ((X : ℝ) ^ (2 / 10 : ℝ) * (X : ℝ) ^ (5 / 10 : ℝ)) *
          (32 * (1 + 2 * C_grh + 4) * Pbase ^ (6 * K + 2) * Real.log (X : ℝ) ^ (6 * K + 2)) := by
      rw [pow_add, pow_add]; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right hX7 (by positivity)
  have hcoeff : 32 * (1 + 2 * C_grh + 4) * Pbase ^ (6 * K + 2) * (Real.log (X : ℝ)) ^ (6 * K + 2) ≤
      (1 / 100 : ℝ) * ((1 / (W.totient : ℝ)) * ((1 / 5 : ℝ) * c_I ^ (K + 2))) * (X : ℝ) ^ (1 / 10 : ℝ) := by
    have hphi_le_W : (W.totient : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
    have hP_le : Pbase ^ (6 * K + 2) ≤ Pbase ^ (6 * K + 12) := pow_le_pow_right₀ hPbase_ge1 (by omega)
    have hL_le : (Real.log (X : ℝ)) ^ (6 * K + 2) ≤ (Real.log (X : ℝ)) ^ (6 * K + 14) := pow_le_pow_right₀ hlogX_ge1 (by omega)
    have hC04 : (4 : ℝ) ≤ (1 + C0) ^ 2 := by nlinarith only [hC0]
    have h2 : 100 * (W.totient : ℝ) * (32 * (1 + 2 * C_grh + 4) * Pbase ^ (6 * K + 2) * (Real.log (X : ℝ)) ^ (6 * K + 2)) ≤
        4 * (1000 * (W : ℝ) * ((1 + 2 * C_grh + 4) * Pbase ^ (6 * K + 12)) * (Real.log (X : ℝ)) ^ (6 * K + 14)) := by
      have hPL : Pbase ^ (6 * K + 2) * (Real.log (X : ℝ)) ^ (6 * K + 2) ≤
          Pbase ^ (6 * K + 12) * (Real.log (X : ℝ)) ^ (6 * K + 14) :=
        mul_le_mul hP_le hL_le (by positivity) (by positivity)
      have hm1 : 3200 * (W.totient : ℝ) ≤ 4000 * (W : ℝ) := by linarith
      have hm2 := mul_le_mul hm1 hPL (by positivity) (by positivity)
      have hm3 := mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ 1 + 2 * C_grh + 4)
      linarith only [hm3]
    have h3 : 4 * (c_I ^ (K + 2) / (5 * (1 + C0) ^ 2)) ≤ (1 / 5 : ℝ) * c_I ^ (K + 2) := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith only [hC04, show (0 : ℝ) ≤ c_I ^ (K + 2) by positivity]
    have h4 : 4 * (1000 * (W : ℝ) * ((1 + 2 * C_grh + 4) * Pbase ^ (6 * K + 12)) * (Real.log (X : ℝ)) ^ (6 * K + 14)) ≤
        (4 * (c_I ^ (K + 2) / (5 * (1 + C0) ^ 2))) * (X : ℝ) ^ (1 / 10 : ℝ) :=
      (mul_le_mul_of_nonneg_left hM_mul_le (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
    have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (X : ℝ) ^ (1 / 10 : ℝ))
    have hstep := h2.trans (h4.trans h5)
    rw [show (1 / 100 : ℝ) * (1 / (W.totient : ℝ) * ((1 / 5 : ℝ) * c_I ^ (K + 2))) * (X : ℝ) ^ (1 / 10 : ℝ) =
      ((1 / 5 : ℝ) * c_I ^ (K + 2) * (X : ℝ) ^ (1 / 10 : ℝ)) / (100 * (W.totient : ℝ)) by ring]
    rw [le_div_iff₀ (by positivity)]; linarith
  have hXX : (X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) = (X : ℝ) := by
    rw [← Real.rpow_add hX_posR]; norm_num
  have hcomb := hlhs.trans (mul_le_mul_of_nonneg_left hcoeff (by positivity))
  have hre : (X : ℝ) ^ (9 / 10 : ℝ) * ((1 / 100 : ℝ) * (1 / (W.totient : ℝ) * ((1 / 5 : ℝ) * c_I ^ (K + 2))) * (X : ℝ) ^ (1 / 10 : ℝ)) =
      (1 / 100 : ℝ) * ((X : ℝ) / (W.totient : ℝ)) * ((1 / 5 : ℝ) * c_I ^ (K + 2)) := by
    calc
      _ = (1 / 100 : ℝ) * (((X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ)) / (W.totient : ℝ)) * ((1 / 5 : ℝ) * c_I ^ (K + 2)) := by ring
      _ = _ := by rw [hXX]
  rw [hre] at hcomb
  exact hcomb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM2_ge (by norm_num)) (by positivity))

private lemma err3_of_master {K W X R_s Z : ℕ} {C_grh C0 c_I : ℝ}
    (hW : 1 ≤ W) (hZ : 1 ≤ Z) (hZR : Z ≤ R_s) (hRs_le : R_s ≤ X) (hX : 3 ≤ X)
    (hC_grh : 0 < C_grh) (hC0 : 1 ≤ C0) (hc_I_pos : 0 < c_I)
    (hsqf1 : ∀ u : ℕ, 1 ≤ u → sqfHarmonic 1 u ≤ Real.log (u : ℝ) + C0)
    (hZ_le_X20 : (Z : ℝ) ≤ (X : ℝ) ^ (1 / 20 : ℝ))
    (hlogX_ge1 : 1 ≤ Real.log (X : ℝ))
    (hlogRs_le_X : Real.log (R_s : ℝ) ≤ Real.log (X : ℝ))
    (hTB_B_sq : ((TupleBox K R_s W).card : ℝ) ^ 2 * ((Real.log (R_s : ℝ) + C0) ^ (2 * K)) ^ 2 ≤
      (X : ℝ) ^ (2 / 10 : ℝ) * ((1 + C0 + Real.log (6 * (W : ℝ))) * Real.log (X : ℝ)) ^ (6 * K))
    (hM_mul_le : (1000 : ℝ) * (W : ℝ) * ((1 + 2 * C_grh + 4) * (1 + C0 + Real.log (6 * (W : ℝ))) ^ (6 * K + 12)) *
        (Real.log (X : ℝ)) ^ (6 * K + 14) ≤
      (c_I ^ (K + 2) / (5 * (1 + C0) ^ 2)) * (X : ℝ) ^ (1 / 10 : ℝ))
    {M3 : ℝ} (hM3_ge : c_I ^ (K + 2) ≤ M3) :
    3 * (((Z : ℝ) ^ 2 * ((TupleBox K R_s W).card : ℝ)) ^ 2) * (Real.log (R_s : ℝ) + C0) ^ (4 * K + 8) ≤
      (1 / 100 : ℝ) * ((X : ℝ) / (W : ℝ)) * ((1 / (sqfHarmonic W Z) ^ 2) * M3) := by
  set Pbase : ℝ := 1 + C0 + Real.log (6 * (W : ℝ))
  have hW1R : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have h6W : 0 ≤ Real.log (6 * (W : ℝ)) := Real.log_nonneg (by linarith)
  have hPbase_ge1 : 1 ≤ Pbase := by dsimp only [Pbase]; linarith
  have hX_posR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogRs_nn : 0 ≤ Real.log (R_s : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ R_s by omega))
  have hG_hi : sqfHarmonic W Z ≤ (1 + C0) * Real.log (X : ℝ) := by
    have h1 : sqfHarmonic W Z ≤ sqfHarmonic 1 Z :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun d hd => mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1, Nat.coprime_one_right d⟩)
        fun _ _ _ => by positivity
    have h2 := hsqf1 Z hZ
    have hlogZ_X : Real.log (Z : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hZ) (by exact_mod_cast (hZR.trans hRs_le))
    nlinarith only [h1, h2, hlogZ_X, hC0, hlogX_ge1]
  have hG_pos : 0 < sqfHarmonic W Z := lt_of_lt_of_le zero_lt_one (sqfHarmonic_ge_one hZ)
  have hGinv_ge : 1 / ((1 + C0) ^ 2 * (Real.log (X : ℝ)) ^ 2) ≤ 1 / (sqfHarmonic W Z) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (pow_pos hG_pos 2)]
    have hsq := pow_le_pow_left₀ hG_pos.le hG_hi 2
    rw [mul_pow] at hsq; linarith
  have hlhs : 3 * (((Z : ℝ) ^ 2 * ((TupleBox K R_s W).card : ℝ)) ^ 2) * (Real.log (R_s : ℝ) + C0) ^ (4 * K + 8) ≤
      (X : ℝ) ^ (9 / 10 : ℝ) * (3 * Pbase ^ (6 * K + 8) * (Real.log (X : ℝ)) ^ (6 * K + 8)) := by
    have hZ4 : ((Z : ℝ) ^ 2) ^ 2 ≤ (X : ℝ) ^ (2 / 10 : ℝ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg Z) hZ_le_X20 4
      rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 20 : ℝ)) 4, ← Real.rpow_mul hX_posR.le] at h1
      have hre : (1 / 20 : ℝ) * ((4 : ℕ) : ℝ) = 2 / 10 := by push_cast; norm_num
      rw [hre] at h1
      have hsq4 : ((Z : ℝ) ^ 2) ^ 2 = (Z : ℝ) ^ 4 := by ring
      rwa [hsq4]
    have hbase_le : Real.log (R_s : ℝ) + C0 ≤ Pbase * Real.log (X : ℝ) := by
      dsimp only [Pbase]; nlinarith only [hlogRs_le_X, hC0, h6W, hlogX_ge1]
    have hlog8 : (Real.log (R_s : ℝ) + C0) ^ 8 ≤ (Pbase * Real.log (X : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by linarith) hbase_le 8
    have hpow_sp : (Real.log (R_s : ℝ) + C0) ^ (4 * K + 8) =
        ((Real.log (R_s : ℝ) + C0) ^ (2 * K)) ^ 2 * (Real.log (R_s : ℝ) + C0) ^ 8 := by
      rw [pow_add, ← pow_mul]; congr 2; ring
    rw [mul_pow, hpow_sp]
    have hstep := mul_le_mul (mul_le_mul hZ4 hTB_B_sq (by positivity) (by positivity)) hlog8 (by positivity) (by positivity)
    have hm := mul_le_mul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 3)
    have hX4 : (X : ℝ) ^ (2 / 10 : ℝ) * (X : ℝ) ^ (2 / 10 : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_add hX_posR]
      exact Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
    have hre_l : 3 * (((Z : ℝ) ^ 2) ^ 2 * ((TupleBox K R_s W).card : ℝ) ^ 2) *
          (((Real.log (R_s : ℝ) + C0) ^ (2 * K)) ^ 2 * (Real.log (R_s : ℝ) + C0) ^ 8) =
        3 * (((Z : ℝ) ^ 2) ^ 2 * (((TupleBox K R_s W).card : ℝ) ^ 2 * ((Real.log (R_s : ℝ) + C0) ^ (2 * K)) ^ 2) *
          (Real.log (R_s : ℝ) + C0) ^ 8) := by ring
    rw [hre_l]
    refine hm.trans ?_
    have hre_r : 3 * ((X : ℝ) ^ (2 / 10 : ℝ) * ((X : ℝ) ^ (2 / 10 : ℝ) * (Pbase * Real.log (X : ℝ)) ^ (6 * K)) *
          (Pbase * Real.log (X : ℝ)) ^ 8) =
        ((X : ℝ) ^ (2 / 10 : ℝ) * (X : ℝ) ^ (2 / 10 : ℝ)) *
          (3 * Pbase ^ (6 * K + 8) * Real.log (X : ℝ) ^ (6 * K + 8)) := by
      rw [mul_pow, mul_pow, pow_add, pow_add]; ring
    rw [hre_r]
    exact mul_le_mul_of_nonneg_right hX4 (by positivity)
  have hcoeff : 3 * Pbase ^ (6 * K + 8) * (Real.log (X : ℝ)) ^ (6 * K + 8) ≤
      (1 / 100 : ℝ) * ((1 / (W : ℝ)) * (c_I ^ (K + 2) / ((1 + C0) ^ 2 * (Real.log (X : ℝ)) ^ 2))) * (X : ℝ) ^ (1 / 10 : ℝ) := by
    have hP_le : Pbase ^ (6 * K + 8) ≤ Pbase ^ (6 * K + 12) := pow_le_pow_right₀ hPbase_ge1 (by omega)
    have hL_le : (Real.log (X : ℝ)) ^ (6 * K + 10) ≤ (Real.log (X : ℝ)) ^ (6 * K + 14) := pow_le_pow_right₀ hlogX_ge1 (by omega)
    have h1 : 100 * (W : ℝ) * (3 * Pbase ^ (6 * K + 8) * (Real.log (X : ℝ)) ^ (6 * K + 10)) ≤
        (1000 : ℝ) * (W : ℝ) * ((1 + 2 * C_grh + 4) * Pbase ^ (6 * K + 12)) * (Real.log (X : ℝ)) ^ (6 * K + 14) := by
      have hPL : Pbase ^ (6 * K + 8) * (Real.log (X : ℝ)) ^ (6 * K + 10) ≤
          Pbase ^ (6 * K + 12) * (Real.log (X : ℝ)) ^ (6 * K + 14) :=
        mul_le_mul hP_le hL_le (by positivity) (by positivity)
      have hc1 : (300 : ℝ) * (W : ℝ) ≤ (1000 : ℝ) * (W : ℝ) * (1 + 2 * C_grh + 4) := by
        nlinarith only [hW1R, hC_grh]
      calc
        100 * (W : ℝ) * (3 * Pbase ^ (6 * K + 8) * (Real.log (X : ℝ)) ^ (6 * K + 10))
            = (300 * (W : ℝ)) * (Pbase ^ (6 * K + 8) * (Real.log (X : ℝ)) ^ (6 * K + 10)) := by ring
        _ ≤ (1000 * (W : ℝ) * (1 + 2 * C_grh + 4)) * (Pbase ^ (6 * K + 12) * (Real.log (X : ℝ)) ^ (6 * K + 14)) :=
            mul_le_mul hc1 hPL (by positivity) (by positivity)
        _ = (1000 : ℝ) * (W : ℝ) * ((1 + 2 * C_grh + 4) * Pbase ^ (6 * K + 12)) * (Real.log (X : ℝ)) ^ (6 * K + 14) := by ring
    have h5 : c_I ^ (K + 2) / (5 * (1 + C0) ^ 2) ≤ c_I ^ (K + 2) / (1 + C0) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnn : 0 ≤ c_I ^ (K + 2) * (1 + C0) ^ 2 := by positivity
      rw [show c_I ^ (K + 2) * (5 * (1 + C0) ^ 2) = 5 * (c_I ^ (K + 2) * (1 + C0) ^ 2) by ring]
      linarith only [hnn]
    have h2 := h1.trans (hM_mul_le.trans (mul_le_mul_of_nonneg_right h5 (by positivity)))
    have hW_ne : (W : ℝ) ≠ 0 := by linarith
    have hC01_ne : (1 + C0) ≠ 0 := by linarith
    have hlogX_ne : Real.log (X : ℝ) ≠ 0 := by linarith
    have hre_div : (1 / 100 : ℝ) * (1 / (W : ℝ) * (c_I ^ (K + 2) / ((1 + C0) ^ 2 * Real.log (X : ℝ) ^ 2))) * (X : ℝ) ^ (1 / 10 : ℝ) =
        (c_I ^ (K + 2) / (1 + C0) ^ 2 * (X : ℝ) ^ (1 / 10 : ℝ)) / (100 * (W : ℝ) * Real.log (X : ℝ) ^ 2) := by
      field_simp [hW_ne, hC01_ne, hlogX_ne]
    rw [hre_div, le_div_iff₀ (by positivity)]
    have hpow10 : Real.log (X : ℝ) ^ (6 * K + 8) * Real.log (X : ℝ) ^ 2 = Real.log (X : ℝ) ^ (6 * K + 10) := by
      rw [← pow_add]
    have hre_lhs : 3 * Pbase ^ (6 * K + 8) * Real.log (X : ℝ) ^ (6 * K + 8) * (100 * (W : ℝ) * Real.log (X : ℝ) ^ 2) =
        100 * (W : ℝ) * (3 * Pbase ^ (6 * K + 8) * Real.log (X : ℝ) ^ (6 * K + 10)) := by
      rw [← hpow10]; ring
    linarith only [h2, hre_lhs]
  have hXX : (X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) = (X : ℝ) := by
    rw [← Real.rpow_add hX_posR]; norm_num
  have hcomb := hlhs.trans (mul_le_mul_of_nonneg_left hcoeff (by positivity))
  have hre : (X : ℝ) ^ (9 / 10 : ℝ) * ((1 / 100 : ℝ) * (1 / (W : ℝ) * (c_I ^ (K + 2) / ((1 + C0) ^ 2 * Real.log (X : ℝ) ^ 2))) * (X : ℝ) ^ (1 / 10 : ℝ)) =
      (1 / 100 : ℝ) * ((X : ℝ) / (W : ℝ)) * ((1 / ((1 + C0) ^ 2 * Real.log (X : ℝ) ^ 2)) * c_I ^ (K + 2)) := by
    calc
      _ = (1 / 100 : ℝ) * (((X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ)) / (W : ℝ)) *
            ((1 / ((1 + C0) ^ 2 * Real.log (X : ℝ) ^ 2)) * c_I ^ (K + 2)) := by ring
      _ = _ := by rw [hXX]
  rw [hre] at hcomb
  exact hcomb.trans (mul_le_mul_of_nonneg_left (mul_le_mul hGinv_ge hM3_ge (by positivity) (by positivity)) (by positivity))

/-- Main multi-scale Maynard-Selberg theorem: under GRH for primes in AP, there is a universal
constant `δ0 > 0` such that for any finite admissible block family `h` of sizes `blockK r`
and any cutoff `X0`, there exists `X ≥ X0` and a probability measure `w` on `Icc X (2*X)`
hitting every block with probability `≥ δ0`. -/
lemma exists_uniform_block_measure (hgrh : GrhProgHyp) :
    ∃ δ0 : ℝ, 0 < δ0 ∧
      ∀ (R_blk : ℕ), 1 ≤ R_blk →
        ∀ (h : (Σ r : Fin R_blk, Fin (blockK r.val)) → ℕ),
          Function.Injective h →
          Admissible (h ∘ (Fintype.equivFin _).symm) →
          ∀ X0 : ℕ, ∃ X : ℕ, X0 ≤ X ∧
            ∃ w : ℕ → ℝ,
              (∀ n, 0 ≤ w n) ∧
              (∑ n ∈ Finset.Icc X (2 * X), w n) = 1 ∧
              ∀ r : Fin R_blk,
                δ0 ≤ ∑ n ∈ (Finset.Icc X (2 * X)).filter
                  (fun n => ∃ j : Fin (blockK r.val), (n + h ⟨r, j⟩).Prime), w n := by
  refine ⟨1 / 157217, by norm_num, fun R_blk hR_blk h hinj hadm X0 => ?_⟩
  obtain ⟨C_grh, hC_grh, hgrh_ap⟩ := hgrh
  obtain ⟨C0, hC0, hsqf1, hdiv_tot⟩ := exists_sqf_div_totient_bound
  let K := Fintype.card (Σ r : Fin R_blk, Fin (blockK r.val))
  let e : (Σ r : Fin R_blk, Fin (blockK r.val)) ≃ Fin K := Fintype.equivFin _
  let h' : Fin K → ℕ := h ∘ e.symm
  let hmax : ℕ := Finset.univ.sup h'
  set D : ℕ := max (max hmax (400 * 2 ^ (4 * K * K))) 100
  set W : ℕ := primorial D
  have hW_pos : 1 ≤ W := primorial_pos D
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  have hW1R : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_pos
  have h6W_nn : 0 ≤ Real.log (6 * (W : ℝ)) := Real.log_nonneg (by linarith)
  have hphiW_posR : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW_pos
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW_pos : 0 < cW := div_pos hphiW_posR hW_posR
  have hD_400 : 400 * 2 ^ (4 * K * K) ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hbd : ∀ x, h x ≤ D := fun x => by
    have h1 : h' (e x) ≤ hmax := Finset.le_sup (f := h') (mem_univ (e x))
    have h2 : h' (e x) = h x := by simp [h']
    rw [h2] at h1
    exact h1.trans (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨v0, _, hv0_cop'⟩ := exists_good_v0 hadm D
  have hv0_cop : ∀ x, Nat.Coprime (v0 + h x) W := fun x => by
    have h1 := hv0_cop' (e x)
    have h2 : (h ∘ e.symm) (e x) = h x := by simp
    exact h2 ▸ h1
  obtain ⟨CW, hCW, hsqfW⟩ := sqfHarmonic_approx hW_pos
  have hex_R0 : ∀ r : Fin R_blk, ∃ R0 : ℕ, 100 ≤ R0 ∧ ∀ R : ℕ, R0 ≤ R →
      cW * Real.log (R : ℝ) / (2 * blockA r.val) ≤ I1 W (blockA r.val) R ∧
      I1 W (blockA r.val) R ≤ 2 * cW * Real.log (R : ℝ) / blockA r.val ∧
      cW * Real.log (R : ℝ) * Real.log (1 + blockA r.val / 4) / (2 * blockA r.val) ≤ J1 W (blockA r.val) R ∧
      J1 W (blockA r.val) R ≤ 2 * cW * Real.log (R : ℝ) * Real.log (1 + blockA r.val / 4) / blockA r.val :=
    fun r => exists_R0_wt1_bounds hW_pos (blockA_ge_100 r.val)
  choose R0f hR0f_100 hR0f using hex_R0
  set R0_max : ℕ := max (Finset.univ.sup R0f) 100
  set Amax : ℝ := blockA R_blk
  have hA_le_max : ∀ r : Fin R_blk, blockA r.val ≤ Amax := fun r => by
    unfold blockA Amax
    have h2le : (2 : ℝ) ^ r.val ≤ (2 : ℝ) ^ R_blk := pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt r.isLt)
    have h1 : (10 ^ 5 : ℝ) * (2 : ℝ) ^ r.val ≤ (10 ^ 5 : ℝ) * (2 : ℝ) ^ R_blk := by linarith only [h2le]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by norm_num)
  have hAmax_pos : 0 < Amax := lt_of_lt_of_le (by norm_num) (blockA_ge_100 R_blk)
  set c_I : ℝ := cW / (2 * Amax)
  have hc_I_pos : 0 < c_I := by dsimp only [c_I]; positivity
  set Pbase : ℝ := 1 + C0 + Real.log (6 * (W : ℝ))
  have hPbase_ge1 : (1 : ℝ) ≤ Pbase := by dsimp only [Pbase]; linarith
  set M_err : ℝ := (1000 : ℝ) * (W : ℝ) * ((1 + 2 * C_grh + 4) * Pbase ^ (6 * K + 12)) /
    (min 1 (c_I ^ (K + 2) / (5 * (1 + C0) ^ 2)))
  obtain ⟨X_asymp, hX_asymp_100, hX_asymp⟩ := exists_X_poly_log_le M_err (1 / 10 : ℝ) (by norm_num) (6 * K + 14)
  obtain ⟨X_thr, hX_thr⟩ := exists_nat_gt
    (max ((max (R0_max : ℝ) (Real.exp (max 20 (5 * CW / cW)) + 100)) ^ (20 : ℝ))
      (max (Real.exp (100 * (C0 + Real.log (6 * (W : ℝ)) + 2))) (6144 ^ (10 : ℝ))))
  set X : ℕ := max (max X0 (max (hmax + 10) X_asymp)) (max X_thr 1000)
  have hX_ge_X0 : X0 ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hX_ge_asymp : X_asymp ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hX_ge_hmax : hmax + 10 ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hX_ge_thr : X_thr ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hX1000 : 1000 ≤ X := le_trans (le_max_right _ _) (le_max_right _ _)
  have hX_posR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  set R_s : ℕ := ⌊(X : ℝ) ^ (1 / 10 : ℝ)⌋₊
  set Z : ℕ := ⌊(X : ℝ) ^ (1 / 20 : ℝ)⌋₊
  have hX20_gt : max (R0_max : ℝ) (Real.exp (max 20 (5 * CW / cW)) + 100) < (X : ℝ) ^ (1 / 20 : ℝ) := by
    have h1 : (max (R0_max : ℝ) (Real.exp (max 20 (5 * CW / cW)) + 100)) ^ (20 : ℝ) < (X : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hX_thr (by exact_mod_cast hX_ge_thr))
    have hbase_nn : 0 ≤ max (R0_max : ℝ) (Real.exp (max 20 (5 * CW / cW)) + 100) := by positivity
    have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_nn _) h1 (by norm_num : (0 : ℝ) < 1 / 20)
    rw [← Real.rpow_mul hbase_nn, show (20 : ℝ) * (1 / 20 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    exact h2
  have hX10_gt_6144 : (6144 : ℝ) < (X : ℝ) ^ (1 / 10 : ℝ) := by
    have h1 : (6144 : ℝ) ^ (10 : ℝ) < (X : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
        (lt_of_lt_of_le hX_thr (by exact_mod_cast hX_ge_thr))
    have h2 := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 1 / 10)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6144), show (10 : ℝ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    exact h2
  have hX20_le_X10 : (X : ℝ) ^ (1 / 20 : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
  have hZR : Z ≤ R_s := Nat.floor_mono hX20_le_X10
  have hZ_ge_exp : Real.exp (max 20 (5 * CW / cW)) ≤ (Z : ℝ) := by
    have h1 : (X : ℝ) ^ (1 / 20 : ℝ) - 1 < (Z : ℝ) := Nat.sub_one_lt_floor _
    have h2 : Real.exp (max 20 (5 * CW / cW)) + 100 < (X : ℝ) ^ (1 / 20 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hX20_gt
    linarith
  have hZ100 : 100 ≤ Z := by
    have h1 : (100 : ℝ) ≤ (R0_max : ℝ) := by exact_mod_cast le_max_right _ _
    have h2 : (100 : ℝ) < (X : ℝ) ^ (1 / 20 : ℝ) := lt_of_le_of_lt (h1.trans (le_max_left _ _)) hX20_gt
    exact Nat.le_floor h2.le
  have hRs_ge_R0 : R0_max ≤ R_s :=
    Nat.le_floor (lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hX20_gt) hX20_le_X10).le
  have hRs_le_X10 : (R_s : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
  have hZ_le_X20 : (Z : ℝ) ≤ (X : ℝ) ^ (1 / 20 : ℝ) := Nat.floor_le (by positivity)
  have hRs_lt_X : R_s < X := by
    have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
    have h1 : (X : ℝ) ^ (1 / 10 : ℝ) < (X : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hX_gt1 (by norm_num : (1 / 10 : ℝ) < 1)
    exact_mod_cast (lt_of_le_of_lt hRs_le_X10 h1)
  have hlogX_big : 100 * (C0 + Real.log (6 * (W : ℝ)) + 2) ≤ Real.log (X : ℝ) := by
    have hgt : Real.exp (100 * (C0 + Real.log (6 * (W : ℝ)) + 2)) < (X : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
        (lt_of_lt_of_le hX_thr (by exact_mod_cast hX_ge_thr))
    exact ((Real.lt_log_iff_exp_lt hX_posR).mpr hgt).le
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  have hlog_3X : Real.log (3 * (X : ℝ)) ≤ 11 * Real.log (R_s : ℝ) := by
    have hRs_ge_half : (X : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (R_s : ℝ) := by
      have h1 : (X : ℝ) ^ (1 / 10 : ℝ) - 1 < (R_s : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have h1 := Real.log_le_log (by positivity) hRs_ge_half
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hX_posR] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [Real.log_mul (by norm_num) hX_posR.ne']
    linarith
  have hGZ_lo : (1 / 5 : ℝ) * cW * Real.log (R_s : ℝ) ≤ sqfHarmonic W Z := by
    have hZ_ge_half : (X : ℝ) ^ (1 / 20 : ℝ) / 2 ≤ (Z : ℝ) := by
      have h1 : (X : ℝ) ^ (1 / 20 : ℝ) - 1 < (Z : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (100 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ100
      linarith
    have hlogZ_ge : max 20 (5 * CW / cW) ≤ Real.log (Z : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hZ_ge_exp
      rwa [Real.log_exp] at h
    have hlogZ_vs_Rs : (2 / 5 : ℝ) * Real.log (R_s : ℝ) ≤ Real.log (Z : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hZ_ge_half
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hX_posR] at h1
      have h2 : Real.log (R_s : ℝ) ≤ (1 / 10 : ℝ) * Real.log (X : ℝ) := by
        have h := Real.log_le_log (by exact_mod_cast (show 0 < R_s by omega)) hRs_le_X10
        rwa [Real.log_rpow hX_posR] at h
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlogZ20 : (20 : ℝ) ≤ Real.log (Z : ℝ) := (le_max_left _ _).trans hlogZ_ge
      linarith
    have hap := (abs_le.mp (hsqfW Z (by omega))).1
    have hCW_le : CW ≤ (1 / 5 : ℝ) * cW * Real.log (Z : ℝ) := by
      have h1 : 5 * CW / cW ≤ Real.log (Z : ℝ) := (le_max_right _ _).trans hlogZ_ge
      have h2 := (div_le_iff₀ hcW_pos).mp h1
      linarith
    have hlogZ_le_Rs : Real.log (Z : ℝ) ≤ Real.log (R_s : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < Z by omega)) (by exact_mod_cast hZR)
    nlinarith only [hap, hCW_le, hlogZ_vs_Rs, hlogZ_le_Rs, hcW_pos]
  have hwt_bds : ∀ r : Fin R_blk,
      cW * Real.log (R_s : ℝ) / (2 * blockA r.val) ≤ I1 W (blockA r.val) R_s ∧
      I1 W (blockA r.val) R_s ≤ 2 * cW * Real.log (R_s : ℝ) / blockA r.val ∧
      cW * Real.log (R_s : ℝ) * Real.log (1 + blockA r.val / 4) / (2 * blockA r.val) ≤ J1 W (blockA r.val) R_s ∧
      J1 W (blockA r.val) R_s ≤ 2 * cW * Real.log (R_s : ℝ) * Real.log (1 + blockA r.val / 4) / blockA r.val := fun r =>
    hR0f r R_s (le_trans (le_trans (Finset.le_sup (f := R0f) (mem_univ r)) (le_max_left _ _)) hRs_ge_R0)
  have hlogRs_ge1 : (1 : ℝ) ≤ Real.log (R_s : ℝ) := by
    have h1 : (20 : ℝ) ≤ Real.log (Z : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hZ_ge_exp
      rw [Real.log_exp] at h; exact (le_max_left _ _).trans h
    have h2 : Real.log (Z : ℝ) ≤ Real.log (R_s : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < Z by omega)) (by exact_mod_cast hZR)
    linarith
  have hlogRs_le_X : Real.log (R_s : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < R_s by omega)) (by exact_mod_cast hRs_lt_X.le)
  have hI_ge_cI : ∀ i : Fin K, c_I ≤ I1 W (blockA (e.symm i).1.val) R_s := fun i => by
    have h1 := (hwt_bds (e.symm i).1).1
    have hA_le := hA_le_max (e.symm i).1
    have hAi_pos : 0 < blockA (e.symm i).1.val := lt_of_lt_of_le (by norm_num) (blockA_ge_100 _)
    have h2 : cW * 1 / (2 * Amax) ≤ cW * Real.log (R_s : ℝ) / (2 * blockA (e.symm i).1.val) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlogRs_ge1 hcW_pos.le) (by positivity) (by linarith)
    rw [mul_one] at h2
    exact h2.trans h1
  have hJ_ge_cI : ∀ i : Fin K, c_I ≤ J1 W (blockA (e.symm i).1.val) R_s := fun i => by
    have h1 := (hwt_bds (e.symm i).1).2.2.1
    have hA_le := hA_le_max (e.symm i).1
    have hAi_pos : 0 < blockA (e.symm i).1.val := lt_of_lt_of_le (by norm_num) (blockA_ge_100 _)
    have hlogA1 : (1 : ℝ) ≤ Real.log (1 + blockA (e.symm i).1.val / 4) := by
      have hlo := (log_one_add_blockA_bounds (e.symm i).1.val).1
      have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ (e.symm i).1.val := one_le_pow₀ (by norm_num)
      linarith
    have h2 : cW * 1 / (2 * Amax) ≤ cW * Real.log (R_s : ℝ) * Real.log (1 + blockA (e.symm i).1.val / 4) / (2 * blockA (e.symm i).1.val) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith only [hA_le])
      have hmul : 1 ≤ Real.log (R_s : ℝ) * Real.log (1 + blockA (e.symm i).1.val / 4) := by
        nlinarith only [hlogRs_ge1, hlogA1]
      nlinarith only [hmul, hcW_pos]
    rw [mul_one] at h2
    exact h2.trans h1
  have hTB_B_sq : ((TupleBox K R_s W).card : ℝ) ^ 2 * ((Real.log (R_s : ℝ) + C0) ^ (2 * K)) ^ 2 ≤
      (X : ℝ) ^ (2 / 10 : ℝ) * (Pbase * Real.log (X : ℝ)) ^ (6 * K) := by
    have hTB_le : ((TupleBox K R_s W).card : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) * (Pbase * Real.log (X : ℝ)) ^ K := by
      have h1 := card_TupleBox_le (K := K) (W := W) (show 1 ≤ R_s by omega)
      have hbase1 : Real.log (R_s : ℝ) + 1 ≤ Pbase * Real.log (X : ℝ) := by
        dsimp only [Pbase]; nlinarith only [hlogRs_le_X, hC0, h6W_nn, hlogX_ge1]
      exact h1.trans (mul_le_mul hRs_le_X10 (pow_le_pow_left₀ (by linarith) hbase1 K) (by positivity) (by positivity))
    have h2 : Real.log (R_s : ℝ) + C0 ≤ Pbase * Real.log (X : ℝ) := by
      dsimp only [Pbase]; nlinarith only [hlogRs_le_X, hC0, h6W_nn, hlogX_ge1]
    have h1sq := pow_le_pow_left₀ (Nat.cast_nonneg _) hTB_le 2
    have h2pow := pow_le_pow_left₀ (by linarith) h2 (4 * K)
    rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul hX_posR.le] at h1sq
    have hexp : (1 / 10 : ℝ) * ((2 : ℕ) : ℝ) = 2 / 10 := by push_cast; norm_num
    rw [hexp] at h1sq
    have h3 : ((Real.log (R_s : ℝ) + C0) ^ (2 * K)) ^ 2 = (Real.log (R_s : ℝ) + C0) ^ (4 * K) := by
      rw [← pow_mul]; congr 1; ring
    rw [h3]
    exact (mul_le_mul h1sq h2pow (by positivity) (by positivity)).trans_eq (by rw [mul_assoc, ← pow_mul, ← pow_add]; congr 2; ring)
  have hcI_le1 : c_I ≤ 1 := by
    dsimp only [c_I]
    have hcW1 : cW ≤ 1 := by dsimp only [cW]; rw [div_le_one hW_posR]; exact_mod_cast Nat.totient_le W
    have hA100 : (100 : ℝ) ≤ Amax := blockA_ge_100 R_blk
    rw [div_le_one (by linarith)]; linarith
  have hM_mul_le : (1000 : ℝ) * (W : ℝ) * ((1 + 2 * C_grh + 4) * Pbase ^ (6 * K + 12)) * (Real.log (X : ℝ)) ^ (6 * K + 14) ≤
      (c_I ^ (K + 2) / (5 * (1 + C0) ^ 2)) * (X : ℝ) ^ (1 / 10 : ℝ) := by
    have hmin_pos : 0 < min 1 (c_I ^ (K + 2) / (5 * (1 + C0) ^ 2)) := lt_min zero_lt_one (by positivity)
    have h1 := mul_le_mul_of_nonneg_left (hX_asymp X hX_ge_asymp) hmin_pos.le
    have hre : min 1 (c_I ^ (K + 2) / (5 * (1 + C0) ^ 2)) * (M_err * (Real.log (X : ℝ)) ^ (6 * K + 14)) =
        (1000 : ℝ) * (W : ℝ) * ((1 + 2 * C_grh + 4) * Pbase ^ (6 * K + 12)) * (Real.log (X : ℝ)) ^ (6 * K + 14) := by
      dsimp only [M_err]; field_simp [hmin_pos.ne']
    rw [hre] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have herr1 : 3 * ((TupleBox K R_s W).card : ℝ) ^ 2 * ((Real.log (R_s : ℝ) + C0) ^ (2 * K)) ^ 2 ≤
      (1 / 100 : ℝ) * ((X : ℝ) / (W : ℝ)) * ∏ i : Fin K, I1 W (blockA (e.symm i).1.val) R_s :=
    err1_of_master hW_pos (by omega) hC_grh hC0 hc_I_pos hcI_le1 hlogX_ge1 hTB_B_sq hM_mul_le (by
      have h1 : c_I ^ K = ∏ _i : Fin K, c_I := by simp
      rw [h1]; exact prod_le_prod_nonneg (fun _ _ => hc_I_pos.le) fun i _ => hI_ge_cI i)
  have herr2 : ∀ m : Fin K,
      ((TupleBox K R_s W).card : ℝ) ^ 2 * ((Real.log (R_s : ℝ) + C0) ^ (2 * K)) ^ 2 *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W : ℝ) * (R_s : ℝ) ^ 2 * (X : ℝ))) ^ 2 +
          4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) ≤
      (1 / 100 : ℝ) * ((X : ℝ) / (W.totient : ℝ)) *
        ((1 / 5 : ℝ) * (J1 W (blockA (e.symm m).1.val) R_s) ^ 2 *
          ∏ ℓ ∈ Finset.univ.erase m, I1 W (blockA (e.symm ℓ).1.val) R_s) := fun m => by
    have hmain_ge : c_I ^ (K + 2) ≤ (J1 W (blockA (e.symm m).1.val) R_s) ^ 2 *
        ∏ ℓ ∈ Finset.univ.erase m, I1 W (blockA (e.symm ℓ).1.val) R_s := by
      have hJ2 : c_I ^ 2 ≤ (J1 W (blockA (e.symm m).1.val) R_s) ^ 2 := pow_le_pow_left₀ hc_I_pos.le (hJ_ge_cI m) 2
      have hcard : (Finset.univ.erase m).card = K - 1 := by
        rw [Finset.card_erase_of_mem (mem_univ m), Finset.card_univ, Fintype.card_fin]
      have hI_er : c_I ^ (K - 1) ≤ ∏ ℓ ∈ Finset.univ.erase m, I1 W (blockA (e.symm ℓ).1.val) R_s := by
        rw [show c_I ^ (K - 1) = ∏ _ℓ ∈ Finset.univ.erase m, c_I by rw [Finset.prod_const, hcard]]
        exact prod_le_prod_nonneg (fun _ _ => hc_I_pos.le) fun ℓ _ => hI_ge_cI ℓ
      have hle : c_I ^ (K + 2) ≤ c_I ^ 2 * c_I ^ (K - 1) := by
        rw [← pow_add]; exact pow_le_pow_of_le_one hc_I_pos.le hcI_le1 (by omega)
      exact hle.trans (mul_le_mul hJ2 hI_er (by positivity) (by positivity))
    have h := err2_of_master hW_pos (by omega) hRs_lt_X.le (by omega) hC_grh hC0 hc_I_pos hlogX_ge1 hTB_B_sq hM_mul_le hmain_ge
    exact h.trans_eq (by ring)
  have herr3 : ∀ i j : Fin K, i ≠ j →
      3 * (((Z : ℝ) ^ 2 * ((TupleBox K R_s W).card : ℝ)) ^ 2) * (Real.log (R_s : ℝ) + C0) ^ (4 * K + 8) ≤
      (1 / 100 : ℝ) * ((X : ℝ) / (W : ℝ)) *
        ((1 / (sqfHarmonic W Z) ^ 2) * (J1 W (blockA (e.symm i).1.val) R_s) ^ 2 *
          (J1 W (blockA (e.symm j).1.val) R_s) ^ 2 *
          ∏ ℓ ∈ (Finset.univ.erase i).erase j, I1 W (blockA (e.symm ℓ).1.val) R_s) := fun i j hij => by
    have hmain_ge : c_I ^ (K + 2) ≤ (J1 W (blockA (e.symm i).1.val) R_s) ^ 2 *
        (J1 W (blockA (e.symm j).1.val) R_s) ^ 2 *
        ∏ ℓ ∈ (Finset.univ.erase i).erase j, I1 W (blockA (e.symm ℓ).1.val) R_s := by
      have hJi : c_I ^ 2 ≤ (J1 W (blockA (e.symm i).1.val) R_s) ^ 2 := pow_le_pow_left₀ hc_I_pos.le (hJ_ge_cI i) 2
      have hJj : c_I ^ 2 ≤ (J1 W (blockA (e.symm j).1.val) R_s) ^ 2 := pow_le_pow_left₀ hc_I_pos.le (hJ_ge_cI j) 2
      have hcard : ((Finset.univ.erase i).erase j).card = K - 2 := by
        rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
            Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      have hI_er : c_I ^ (K - 2) ≤ ∏ ℓ ∈ (Finset.univ.erase i).erase j, I1 W (blockA (e.symm ℓ).1.val) R_s := by
        rw [show c_I ^ (K - 2) = ∏ _ℓ ∈ (Finset.univ.erase i).erase j, c_I by rw [Finset.prod_const, hcard]]
        exact prod_le_prod_nonneg (fun _ _ => hc_I_pos.le) fun ℓ _ => hI_ge_cI ℓ
      have hle : c_I ^ (K + 2) ≤ c_I ^ 2 * c_I ^ 2 * c_I ^ (K - 2) := by
        rw [← pow_add, ← pow_add]; exact pow_le_pow_of_le_one hc_I_pos.le hcI_le1 (by omega)
      exact hle.trans (mul_le_mul (mul_le_mul hJi hJj (by positivity) (by positivity)) hI_er (by positivity) (by positivity))
    have h := err3_of_master hW_pos (by omega) hZR hRs_lt_X.le (by omega) hC_grh hC0 hc_I_pos hsqf1 hZ_le_X20
      hlogX_ge1 hlogRs_le_X hTB_B_sq hM_mul_le hmain_ge
    exact h.trans_eq (by ring)
  refine ⟨X, hX_ge_X0, ?_⟩
  exact block_measure_at_X (v0 := v0) e h hinj hbd
    (fun x => (show h x ≤ hmax by
      have h1 := Finset.le_sup (f := h') (mem_univ (e x))
      simpa [h'] using h1).trans (by omega))
    (by omega) hZR (by omega) hRs_lt_X (by omega) hD_400 hv0_cop hC_grh hgrh_ap hC0 hsqf1 hdiv_tot
    hlog_3X hGZ_lo hwt_bds herr1 herr2 herr3

end TZPS
