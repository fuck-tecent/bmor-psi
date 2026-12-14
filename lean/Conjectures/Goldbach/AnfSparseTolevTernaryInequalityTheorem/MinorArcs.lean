import Conjectures.Goldbach.AnfSparseTolevTernaryInequalityTheorem.VanDerCorput
import Conjectures.Goldbach.AnfSparseTolevTernaryInequalityTheorem.VaughanDecomp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TolevTernary.Minor

open scoped BigOperators
open Real TolevTernary.VdC TolevTernary.Vaughan

/-! ### Part 1: Elementary summation helpers -/

lemma sum_inv_Icc_le {U : ℕ} (hU : 1 ≤ U) :
    ∑ d ∈ Finset.Icc 1 U, (1 / (d : ℝ)) ≤ Real.log (U : ℝ) + 1 := by
  induction U with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have ih' := ih hk1
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ) := div_pos hk1pos hkpos
        have h1 := Real.one_sub_inv_le_log_of_pos hpos
        rw [Real.log_div hk1pos.ne' hkpos.ne', inv_div] at h1
        have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp
          ring
        linarith
      linarith

lemma sum_inv_sqrt_Ioo_le (H : ℕ) :
    ∑ h ∈ Finset.Ioo 0 H, (1 / Real.sqrt (h : ℝ)) ≤ 2 * Real.sqrt (H : ℝ) := by
  have haux : ∀ m : ℕ, ∑ h ∈ Finset.Icc 1 m, (1 / Real.sqrt (h : ℝ)) ≤ 2 * Real.sqrt (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hsk1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1pos
      have hsk : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
      have hsum_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by linarith
      have hdiff : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        calc (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
              (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))
            = (Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 - (Real.sqrt (k : ℝ)) ^ 2 := by ring
          _ = ((k + 1 : ℕ) : ℝ) - (k : ℝ) := by
              rw [Real.sq_sqrt hk1pos.le, Real.sq_sqrt (Nat.cast_nonneg k)]
          _ = 1 := by push_cast; ring
      have hle : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        have : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
        linarith
      have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
          2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        have h1 : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 2 / (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := by
          rw [div_le_div_iff₀ hsk1 hsum_pos]; linarith
        have h2 : 2 / (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) =
            2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
          rw [div_eq_iff hsum_pos.ne']
          calc 2 = 2 * 1 := by ring
            _ = 2 * ((Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
                  (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))) := by rw [hdiff]
            _ = 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
                  (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := by ring
        linarith
      linarith
  cases H with
  | zero => simp
  | succ m =>
    have hset : Finset.Ioo 0 (m + 1) = Finset.Icc 1 m := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega
    rw [hset]
    calc ∑ h ∈ Finset.Icc 1 m, (1 / Real.sqrt (h : ℝ))
        ≤ 2 * Real.sqrt (m : ℝ) := haux m
      _ ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
          gcongr; exact_mod_cast Nat.le_succ m

lemma abel_sum_mono_bound {A B : ℕ} (hAB : A < B) (w : ℕ → ℝ) (g : ℕ → ℂ)
    (L M : ℝ) (hM : 0 ≤ M)
    (hw0 : ∀ n ∈ Finset.Ioc A B, 0 ≤ w n)
    (hwL : ∀ n ∈ Finset.Ioc A B, w n ≤ L)
    (hwmono : ∀ n, A < n → n < B → w n ≤ w (n + 1))
    (hS : ∀ k ∈ Finset.Ioc A B, ‖∑ j ∈ Finset.Ioc A k, g j‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc A B, (w n : ℂ) * g n‖ ≤ 2 * L * M := by
  let S : ℕ → ℂ := fun k => ∑ j ∈ Finset.Ioc A k, g j
  have habel : ∀ k, A < k →
      ∑ n ∈ Finset.Ioc A k, (w n : ℂ) * g n =
        (w k : ℂ) * S k - ∑ n ∈ Finset.Ioc A (k - 1), ((w (n + 1) - w n : ℝ) : ℂ) * S n := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = A
      · subst hm
        have h1 : Finset.Ioc m (m + 1) = {m + 1} := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        simp [S, h1]
      · have hmA : A < m := by omega
        have ih' := ih hmA
        have hIoc1 : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hIoc2 : Finset.Ioc A m = insert m (Finset.Ioc A (m - 1)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hSm1 : S (m + 1) = S m + g (m + 1) := by
          simp only [S, hIoc1, Finset.sum_insert (by simp : m + 1 ∉ Finset.Ioc A m)]
          ring
        rw [hIoc1, Finset.sum_insert (by simp : m + 1 ∉ Finset.Ioc A m), ih']
        have hsub : m + 1 - 1 = m := by omega
        have hm_not : m ∉ Finset.Ioc A (m - 1) := by simp only [Finset.mem_Ioc]; omega
        rw [hsub, hIoc2, Finset.sum_insert hm_not, hSm1]
        push_cast
        ring
  rw [habel B hAB]
  have htri : ‖(w B : ℂ) * S B - ∑ n ∈ Finset.Ioc A (B - 1), ((w (n + 1) - w n : ℝ) : ℂ) * S n‖ ≤
      ‖(w B : ℂ) * S B‖ + ∑ n ∈ Finset.Ioc A (B - 1), ‖((w (n + 1) - w n : ℝ) : ℂ) * S n‖ := by
    calc ‖(w B : ℂ) * S B - ∑ n ∈ Finset.Ioc A (B - 1), ((w (n + 1) - w n : ℝ) : ℂ) * S n‖
        ≤ ‖(w B : ℂ) * S B‖ + ‖∑ n ∈ Finset.Ioc A (B - 1), ((w (n + 1) - w n : ℝ) : ℂ) * S n‖ :=
          norm_sub_le _ _
      _ ≤ ‖(w B : ℂ) * S B‖ + ∑ n ∈ Finset.Ioc A (B - 1), ‖((w (n + 1) - w n : ℝ) : ℂ) * S n‖ := by
          gcongr; exact norm_sum_le _ _
  have hterm1 : ‖(w B : ℂ) * S B‖ ≤ w B * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 B (Finset.mem_Ioc.mpr ⟨hAB, le_rfl⟩))]
    exact mul_le_mul_of_nonneg_left (hS B (Finset.mem_Ioc.mpr ⟨hAB, le_rfl⟩))
      (hw0 B (Finset.mem_Ioc.mpr ⟨hAB, le_rfl⟩))
  have hterm2 : ∑ n ∈ Finset.Ioc A (B - 1), ‖((w (n + 1) - w n : ℝ) : ℂ) * S n‖ ≤
      (∑ n ∈ Finset.Ioc A (B - 1), (w (n + 1) - w n)) * M := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    have hdiff_nn : 0 ≤ w (n + 1) - w n := sub_nonneg.mpr (hwmono n hn.1 (by omega))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
    exact mul_le_mul_of_nonneg_left (hS n (Finset.mem_Ioc.mpr ⟨hn.1, by omega⟩)) hdiff_nn
  have htel : ∑ n ∈ Finset.Ioc A (B - 1), (w (n + 1) - w n) = w B - w (A + 1) := by
    have haux : ∀ k, A < k → ∑ n ∈ Finset.Ioc A (k - 1), (w (n + 1) - w n) = w k - w (A + 1) := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = A
        · subst hm; simp
        · have hmA : A < m := by omega
          have hsub : m + 1 - 1 = m := by omega
          have hIoc2 : Finset.Ioc A m = insert m (Finset.Ioc A (m - 1)) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hm_not : m ∉ Finset.Ioc A (m - 1) := by simp only [Finset.mem_Ioc]; omega
          rw [hsub, hIoc2, Finset.sum_insert hm_not, ih hmA]
          ring
    exact haux B hAB
  rw [htel] at hterm2
  have hwB : w B ≤ L := hwL B (Finset.mem_Ioc.mpr ⟨hAB, le_rfl⟩)
  have hwA1 : 0 ≤ w (A + 1) := hw0 (A + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  calc ‖(w B : ℂ) * S B - ∑ n ∈ Finset.Ioc A (B - 1), ((w (n + 1) - w n : ℝ) : ℂ) * S n‖
      ≤ w B * M + (w B - w (A + 1)) * M := by linarith
    _ = (2 * w B - w (A + 1)) * M := by ring
    _ ≤ (2 * L) * M := mul_le_mul_of_nonneg_right (by linarith) hM
    _ = 2 * L * M := by ring

lemma vdc_rpow_subinterval {A B k : ℕ} (hA : 1 ≤ A) (hAk : A < k) (hkB : k ≤ B) (hBA : B ≤ 4 * A)
    {c γ : ℝ} (hc1 : 1 < c) (hc2 : c < 2) (hγ : γ ≠ 0) :
    let lam : ℝ := |γ| * c * (c - 1) * (B : ℝ) ^ (c - 2)
    ‖∑ n ∈ Finset.Ioc A k, e (γ * (n : ℝ) ^ c)‖ ≤
      60 * ((B - A : ℕ) : ℝ) * Real.sqrt lam + 25 / Real.sqrt lam + 1 := by
  intro lam
  have hvdc := vdc_rpow_bound hA hAk (by omega : k ≤ 4 * A) hc1 hc2 hγ
  dsimp only at hvdc
  set lamk : ℝ := |γ| * c * (c - 1) * (k : ℝ) ^ (c - 2)
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hcc : 0 < |γ| * c * (c - 1) := by
    rw [mul_assoc]; exact mul_pos (abs_pos.mpr hγ) (by nlinarith)
  have hlam_pos : 0 < lam := mul_pos hcc (Real.rpow_pos_of_pos hBpos _)
  have hlam_le_lamk : lam ≤ lamk := by
    dsimp only [lam, lamk]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hkpos (by exact_mod_cast hkB) (by linarith)) hcc.le
  have hlamk_le_4lam : lamk ≤ 4 * lam := by
    dsimp only [lam, lamk]
    have hB4k : (B : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (by omega : B ≤ 4 * k)
    have hpow : (4 * (k : ℝ)) ^ (c - 2) ≤ (B : ℝ) ^ (c - 2) :=
      Real.rpow_le_rpow_of_nonpos hBpos hB4k (by linarith)
    have h4pow : (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (c - 2) := by
      calc (1 / 4 : ℝ) = (4 : ℝ) ^ (-1 : ℝ) := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div]
        _ ≤ (4 : ℝ) ^ (c - 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hmul : (4 * (k : ℝ)) ^ (c - 2) = (4 : ℝ) ^ (c - 2) * (k : ℝ) ^ (c - 2) :=
      Real.mul_rpow (by norm_num) hkpos.le
    have hk_le : (k : ℝ) ^ (c - 2) ≤ 4 * (B : ℝ) ^ (c - 2) := by
      have h1 : (1 / 4 : ℝ) * (k : ℝ) ^ (c - 2) ≤ (4 : ℝ) ^ (c - 2) * (k : ℝ) ^ (c - 2) :=
        mul_le_mul_of_nonneg_right h4pow (Real.rpow_nonneg hkpos.le _)
      linarith
    calc |γ| * c * (c - 1) * (k : ℝ) ^ (c - 2)
        ≤ |γ| * c * (c - 1) * (4 * (B : ℝ) ^ (c - 2)) := mul_le_mul_of_nonneg_left hk_le hcc.le
      _ = 4 * (|γ| * c * (c - 1) * (B : ℝ) ^ (c - 2)) := by ring
  have hsqrt_le : Real.sqrt lamk ≤ 2 * Real.sqrt lam := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc Real.sqrt lamk ≤ Real.sqrt (4 * lam) := Real.sqrt_le_sqrt hlamk_le_4lam
      _ = 2 * Real.sqrt lam := by rw [Real.sqrt_mul (by norm_num), h4]
  have hinv_le : 25 / Real.sqrt lamk ≤ 25 / Real.sqrt lam := by
    gcongr
  have hlen_le : ((k - A : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) := by exact_mod_cast (by omega : k - A ≤ B - A)
  have h1 : 30 * ((k - A : ℕ) : ℝ) * Real.sqrt lamk ≤ 60 * ((B - A : ℕ) : ℝ) * Real.sqrt lam := by
    calc 30 * ((k - A : ℕ) : ℝ) * Real.sqrt lamk
        ≤ 30 * ((B - A : ℕ) : ℝ) * (2 * Real.sqrt lam) := by
          gcongr
      _ = 60 * ((B - A : ℕ) : ℝ) * Real.sqrt lam := by ring
  linarith

/-! ### Part 2: Type I sum bound -/

lemma typeI_sum_bound {X U : ℕ} (hX : 1000 ≤ X) (hU1 : 1 ≤ U) (hUX : U * U ≤ X)
    (f w : ℕ → ℝ) (L W : ℝ) (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hf : ∀ d, |f d| ≤ L)
    (hw0 : ∀ n, 1 ≤ n → n ≤ X → 0 ≤ w n)
    (hwW : ∀ n, 1 ≤ n → n ≤ X → w n ≤ W)
    (hwmono : ∀ n, 1 ≤ n → n < X → w n ≤ w (n + 1))
    {c α : ℝ} (hc1 : 1 < c) (hc2 : c < 2) (hα : α ≠ 0) :
    ‖∑ d ∈ Finset.Icc 1 U, (f d : ℂ) *
        ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (w m : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c)‖ ≤
      2 * L * W * (60 * Real.sqrt (c * (c - 1)) * (U : ℝ) * Real.sqrt (|α| * (X : ℝ) ^ c) +
        (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) * (Real.log (U : ℝ) + 1) / Real.sqrt (|α| * (X : ℝ) ^ c) +
        (U : ℝ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hcc_pos : 0 < c * (c - 1) := by nlinarith
  have hαX_pos : 0 < |α| * (X : ℝ) ^ c := mul_pos (abs_pos.mpr hα) (Real.rpow_pos_of_pos hXpos _)
  -- Step 1: Bound each d ∈ Icc 1 U
  have hd_bound : ∀ d ∈ Finset.Icc 1 U,
      ‖(f d : ℂ) * ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (w m : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c)‖ ≤
        2 * L * W * (60 * Real.sqrt (c * (c - 1)) * Real.sqrt (|α| * (X : ℝ) ^ c) +
          (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) / Real.sqrt (|α| * (X : ℝ) ^ c) * (1 / (d : ℝ)) + 1) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hU_le : 10 * U ≤ X := by
      by_cases hU10 : U ≤ 10
      · omega
      · nlinarith
    have hd_pos : 0 < d := by omega
    have hA_ge : 5 ≤ X / (2 * d) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)]; nlinarith
    have hAB : X / (2 * d) < X / d := by
      have h1 : 2 * (X / (2 * d)) ≤ X / d := by
        rw [Nat.le_div_iff_mul_le hd_pos]
        have := Nat.div_mul_le_self X (2 * d)
        linarith
      omega
    have hBA : X / d ≤ 4 * (X / (2 * d)) := by
      have h1 : X / d ≤ 2 * (X / (2 * d)) + 1 := by
        have hlt := Nat.lt_div_mul_add (a := X) (by omega : 0 < 2 * d)
        have hle : (X / d) * d ≤ X := Nat.div_mul_le_self X d
        nlinarith
      omega
    have hB_le_X : X / d ≤ X := Nat.div_le_self X d
    set A := X / (2 * d)
    set B := X / d
    set γ : ℝ := α * (d : ℝ) ^ c
    have hdpos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hBpos_r : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hγ : γ ≠ 0 := mul_ne_zero hα (Real.rpow_pos_of_pos hdpos_r _).ne'
    set lam : ℝ := |γ| * c * (c - 1) * (B : ℝ) ^ (c - 2)
    have hlam_pos : 0 < lam := by
      dsimp only [lam]
      exact mul_pos (mul_pos (mul_pos (abs_pos.mpr hγ) (by linarith)) (by linarith))
        (Real.rpow_pos_of_pos hBpos_r _)
    have hphase : ∀ m : ℕ, e (α * ((d * m : ℕ) : ℝ) ^ c) = e (γ * (m : ℝ) ^ c) := by
      intro m
      congr 1
      push_cast
      rw [Real.mul_rpow hdpos_r.le (Nat.cast_nonneg m)]
      dsimp only [γ]; ring
    have hrewrite : ∑ m ∈ Finset.Ioc A B, (w m : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c) =
        ∑ m ∈ Finset.Ioc A B, (w m : ℂ) * e (γ * (m : ℝ) ^ c) :=
      Finset.sum_congr rfl fun m _ => by rw [hphase m]
    rw [norm_mul, Complex.norm_real, hrewrite]
    have hM_nn : 0 ≤ 60 * ((B - A : ℕ) : ℝ) * Real.sqrt lam + 25 / Real.sqrt lam + 1 := by positivity
    have habel := abel_sum_mono_bound hAB w (fun m => e (γ * (m : ℝ) ^ c)) W
      (60 * ((B - A : ℕ) : ℝ) * Real.sqrt lam + 25 / Real.sqrt lam + 1) hM_nn
      (fun m hm => hw0 m (by rw [Finset.mem_Ioc] at hm; omega) (by rw [Finset.mem_Ioc] at hm; omega))
      (fun m hm => hwW m (by rw [Finset.mem_Ioc] at hm; omega) (by rw [Finset.mem_Ioc] at hm; omega))
      (fun m hm1 hm2 => hwmono m (by omega) (by omega))
      (fun k hk => by
        rw [Finset.mem_Ioc] at hk
        exact vdc_rpow_subinterval (by omega) hk.1 hk.2 hBA hc1 hc2 hγ)
    -- Express √lam cleanly in terms of d * B and B
    have hdB_le : (d : ℝ) * (B : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.div_mul_le_self X d : d * B ≤ X)
    have hdB_ge : (X : ℝ) / 2 ≤ (d : ℝ) * (B : ℝ) := by
      have h1 : X < B * d + d := Nat.lt_div_mul_add (a := X) hd_pos
      have h2 : 2 * d ≤ X := by omega
      have h3 : X ≤ 2 * (d * B) := by nlinarith
      have h3r : (X : ℝ) ≤ 2 * ((d : ℝ) * (B : ℝ)) := by exact_mod_cast h3
      linarith
    have hlam_eq : lam = c * (c - 1) * (|α| * ((d : ℝ) * (B : ℝ)) ^ c) / (B : ℝ) ^ 2 := by
      dsimp only [lam, γ]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hdpos_r c), Real.mul_rpow hdpos_r.le hBpos_r.le,
        Real.rpow_sub hBpos_r, Real.rpow_two]
      field_simp
    have hsqrt_lam : Real.sqrt lam =
        Real.sqrt (c * (c - 1)) * Real.sqrt (|α| * ((d : ℝ) * (B : ℝ)) ^ c) / (B : ℝ) := by
      rw [hlam_eq, Real.sqrt_div (by positivity), Real.sqrt_mul hcc_pos.le, Real.sqrt_sq hBpos_r.le]
    have hterm1 : 60 * ((B - A : ℕ) : ℝ) * Real.sqrt lam ≤
        60 * Real.sqrt (c * (c - 1)) * Real.sqrt (|α| * (X : ℝ) ^ c) := by
      have hBA_le : ((B - A : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.sub_le B A
      have hpow_le : ((d : ℝ) * (B : ℝ)) ^ c ≤ (X : ℝ) ^ c :=
        Real.rpow_le_rpow (by positivity) hdB_le (by linarith)
      calc 60 * ((B - A : ℕ) : ℝ) * Real.sqrt lam
          ≤ 60 * (B : ℝ) * (Real.sqrt (c * (c - 1)) * Real.sqrt (|α| * ((d : ℝ) * (B : ℝ)) ^ c) / (B : ℝ)) := by
            rw [← hsqrt_lam]; gcongr
        _ = 60 * Real.sqrt (c * (c - 1)) * Real.sqrt (|α| * ((d : ℝ) * (B : ℝ)) ^ c) := by
            field_simp
        _ ≤ 60 * Real.sqrt (c * (c - 1)) * Real.sqrt (|α| * (X : ℝ) ^ c) := by
            gcongr
    have hterm2 : 25 / Real.sqrt lam ≤
        (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) / Real.sqrt (|α| * (X : ℝ) ^ c) * (1 / (d : ℝ)) := by
      have hB_le_Xd : (B : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hdpos_r]; linarith
      have hdBc_ge : (1 / 4 : ℝ) * (X : ℝ) ^ c ≤ ((d : ℝ) * (B : ℝ)) ^ c := by
        have h2c : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ c := by
          have h1 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [h1]
          exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hc2.le
        calc (1 / 4 : ℝ) * (X : ℝ) ^ c
            ≤ (1 / 2 : ℝ) ^ c * (X : ℝ) ^ c := by gcongr
          _ = ((1 / 2 : ℝ) * (X : ℝ)) ^ c := (Real.mul_rpow (by norm_num) hXpos.le).symm
          _ ≤ ((d : ℝ) * (B : ℝ)) ^ c := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      have hsq_ge : (1 / 2 : ℝ) * Real.sqrt (|α| * (X : ℝ) ^ c) ≤
          Real.sqrt (|α| * ((d : ℝ) * (B : ℝ)) ^ c) := by
        have hq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have h1 : (1 / 2 : ℝ) * Real.sqrt (|α| * (X : ℝ) ^ c) =
            Real.sqrt (|α| * ((1 / 4 : ℝ) * (X : ℝ) ^ c)) := by
          rw [show |α| * ((1 / 4 : ℝ) * (X : ℝ) ^ c) = (1 / 4 : ℝ) * (|α| * (X : ℝ) ^ c) by ring,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), hq]
        rw [h1]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdBc_ge (abs_nonneg α))
      rw [hsqrt_lam]
      have hpos1 : 0 < Real.sqrt (c * (c - 1)) := Real.sqrt_pos.mpr hcc_pos
      have hpos2 : 0 < Real.sqrt (|α| * ((d : ℝ) * (B : ℝ)) ^ c) :=
        Real.sqrt_pos.mpr (mul_pos (abs_pos.mpr hα) (Real.rpow_pos_of_pos (by positivity) _))
      have hpos3 : 0 < Real.sqrt (|α| * (X : ℝ) ^ c) := Real.sqrt_pos.mpr hαX_pos
      calc 25 / (Real.sqrt (c * (c - 1)) * Real.sqrt (|α| * ((d : ℝ) * (B : ℝ)) ^ c) / (B : ℝ))
          = 25 * (B : ℝ) / (Real.sqrt (c * (c - 1)) * Real.sqrt (|α| * ((d : ℝ) * (B : ℝ)) ^ c)) := by
            field_simp
        _ ≤ 25 * ((X : ℝ) / (d : ℝ)) / (Real.sqrt (c * (c - 1)) * ((1 / 2 : ℝ) * Real.sqrt (|α| * (X : ℝ) ^ c))) := by
            gcongr
        _ = (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) / Real.sqrt (|α| * (X : ℝ) ^ c) * (1 / (d : ℝ)) := by
            field_simp; ring
    have hinner : ‖∑ m ∈ Finset.Ioc A B, (w m : ℂ) * e (γ * (m : ℝ) ^ c)‖ ≤
        2 * W * (60 * Real.sqrt (c * (c - 1)) * Real.sqrt (|α| * (X : ℝ) ^ c) +
          (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) / Real.sqrt (|α| * (X : ℝ) ^ c) * (1 / (d : ℝ)) + 1) := by
      calc ‖∑ m ∈ Finset.Ioc A B, (w m : ℂ) * e (γ * (m : ℝ) ^ c)‖
          ≤ 2 * W * (60 * ((B - A : ℕ) : ℝ) * Real.sqrt lam + 25 / Real.sqrt lam + 1) := habel
        _ ≤ 2 * W * (60 * Real.sqrt (c * (c - 1)) * Real.sqrt (|α| * (X : ℝ) ^ c) +
              (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) / Real.sqrt (|α| * (X : ℝ) ^ c) * (1 / (d : ℝ)) + 1) := by
            gcongr
    have hfd : ‖f d‖ ≤ L := by rw [Real.norm_eq_abs]; exact hf d
    calc ‖f d‖ * ‖∑ m ∈ Finset.Ioc A B, (w m : ℂ) * e (γ * (m : ℝ) ^ c)‖
        ≤ L * (2 * W * (60 * Real.sqrt (c * (c - 1)) * Real.sqrt (|α| * (X : ℝ) ^ c) +
            (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) / Real.sqrt (|α| * (X : ℝ) ^ c) * (1 / (d : ℝ)) + 1)) := by
          exact mul_le_mul hfd hinner (norm_nonneg _) hL
      _ = 2 * L * W * (60 * Real.sqrt (c * (c - 1)) * Real.sqrt (|α| * (X : ℝ) ^ c) +
            (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) / Real.sqrt (|α| * (X : ℝ) ^ c) * (1 / (d : ℝ)) + 1) := by ring
  -- Step 2: Sum over d ∈ Icc 1 U
  calc ‖∑ d ∈ Finset.Icc 1 U, (f d : ℂ) *
          ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (w m : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c)‖
      ≤ ∑ d ∈ Finset.Icc 1 U,
          ‖(f d : ℂ) * ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (w m : ℂ) * e (α * ((d * m : ℕ) : ℝ) ^ c)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 U,
          2 * L * W * (60 * Real.sqrt (c * (c - 1)) * Real.sqrt (|α| * (X : ℝ) ^ c) +
            (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) / Real.sqrt (|α| * (X : ℝ) ^ c) * (1 / (d : ℝ)) + 1) :=
        Finset.sum_le_sum hd_bound
    _ = 2 * L * W * ((U : ℝ) * (60 * Real.sqrt (c * (c - 1)) * Real.sqrt (|α| * (X : ℝ) ^ c)) +
          ((50 / Real.sqrt (c * (c - 1))) * (X : ℝ) / Real.sqrt (|α| * (X : ℝ) ^ c)) *
            (∑ d ∈ Finset.Icc 1 U, (1 / (d : ℝ))) + (U : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1
        have hmid : ∑ x ∈ Finset.Icc 1 U,
            50 / Real.sqrt (c * (c - 1)) * (X : ℝ) / Real.sqrt (|α| * (X : ℝ) ^ c) * (1 / (x : ℝ)) =
            50 / Real.sqrt (c * (c - 1)) * (X : ℝ) / Real.sqrt (|α| * (X : ℝ) ^ c) *
              ∑ d ∈ Finset.Icc 1 U, (1 / (d : ℝ)) := (Finset.mul_sum _ _ _).symm
        rw [hmid]
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hUsub : U + 1 - 1 = U := by omega
        rw [hUsub]; ring
    _ ≤ 2 * L * W * (60 * Real.sqrt (c * (c - 1)) * (U : ℝ) * Real.sqrt (|α| * (X : ℝ) ^ c) +
          (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) * (Real.log (U : ℝ) + 1) / Real.sqrt (|α| * (X : ℝ) ^ c) +
          (U : ℝ)) := by
        have hsum_inv := sum_inv_Icc_le hU1
        have hcoeff : 0 ≤ (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) / Real.sqrt (|α| * (X : ℝ) ^ c) := by positivity
        have h2LW : 0 ≤ 2 * L * W := by positivity
        have hstep : ((50 / Real.sqrt (c * (c - 1))) * (X : ℝ) / Real.sqrt (|α| * (X : ℝ) ^ c)) *
            (∑ d ∈ Finset.Icc 1 U, (1 / (d : ℝ))) ≤
            (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) * (Real.log (U : ℝ) + 1) / Real.sqrt (|α| * (X : ℝ) ^ c) := by
          have := mul_le_mul_of_nonneg_left hsum_inv hcoeff
          linarith [show ((50 / Real.sqrt (c * (c - 1))) * (X : ℝ) / Real.sqrt (|α| * (X : ℝ) ^ c)) *
            (Real.log (U : ℝ) + 1) =
            (50 / Real.sqrt (c * (c - 1))) * (X : ℝ) * (Real.log (U : ℝ) + 1) / Real.sqrt (|α| * (X : ℝ) ^ c) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) h2LW

/-! ### Part 3: Type II bilinear dyadic block bound -/

lemma rpow_diff_bounds {n h : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) {c : ℝ} (hc1 : 1 < c) :
    c * (h : ℝ) * (n : ℝ) ^ (c - 1) ≤ ((n + h : ℕ) : ℝ) ^ c - (n : ℝ) ^ c ∧
    ((n + h : ℕ) : ℝ) ^ c - (n : ℝ) ^ c ≤ c * (h : ℝ) * ((n + h : ℕ) : ℝ) ^ (c - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlt : (n : ℝ) < ((n + h : ℕ) : ℝ) := by exact_mod_cast (by omega : n < n + h)
  have hd : ∀ t ∈ Set.Icc (n : ℝ) ((n + h : ℕ) : ℝ),
      HasDerivAt (fun x : ℝ => x ^ c) (c * t ^ (c - 1)) t := fun t ht =>
    Real.hasDerivAt_rpow_const (p := c) (Or.inl (lt_of_lt_of_le hn_pos ht.1).ne')
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ c) (fun t => c * t ^ (c - 1))
    hlt (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => hd t ⟨ht.1.le, ht.2.le⟩)
  have hsub : ((n + h : ℕ) : ℝ) - (n : ℝ) = (h : ℝ) := by push_cast; ring
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  rw [hsub, eq_div_iff hhpos.ne'] at hmv
  have hpow1 : (n : ℝ) ^ (c - 1) ≤ ξ ^ (c - 1) :=
    Real.rpow_le_rpow hn_pos.le hξ.1.le (by linarith)
  have hpow2 : ξ ^ (c - 1) ≤ ((n + h : ℕ) : ℝ) ^ (c - 1) :=
    Real.rpow_le_rpow (lt_trans hn_pos hξ.1).le hξ.2.le (by linarith)
  have hch : 0 ≤ c * (h : ℝ) := by positivity
  constructor
  · calc c * (h : ℝ) * (n : ℝ) ^ (c - 1)
        ≤ c * (h : ℝ) * ξ ^ (c - 1) := mul_le_mul_of_nonneg_left hpow1 hch
      _ = c * ξ ^ (c - 1) * (h : ℝ) := by ring
      _ = ((n + h : ℕ) : ℝ) ^ c - (n : ℝ) ^ c := hmv
  · calc ((n + h : ℕ) : ℝ) ^ c - (n : ℝ) ^ c
        = c * ξ ^ (c - 1) * (h : ℝ) := hmv.symm
      _ = c * (h : ℝ) * ξ ^ (c - 1) := by ring
      _ ≤ c * (h : ℝ) * ((n + h : ℕ) : ℝ) ^ (c - 1) := mul_le_mul_of_nonneg_left hpow2 hch

private noncomputable def bilinearTerm (X : ℕ) (f : ℕ → ℝ) (c α : ℝ) (m k : ℕ) : ℂ :=
  (if X / 2 < k * m ∧ k * m ≤ X then (f k : ℂ) else 0) * e (α * ((k : ℝ) * (m : ℝ)) ^ c)

lemma bilinear_off_diag_nh
    {X N₁ N₂ M₁ M₂ H h n : ℕ}
    (hN1 : 1 ≤ N₁) (hN2 : N₂ ≤ 4 * N₁)
    (hM1 : 1 ≤ M₁) (hM2 : M₂ ≤ 4 * M₁)
    (hh : h ∈ Finset.Ico 1 H) (hn : n ∈ Finset.Ioc N₁ (N₂ - h))
    (f : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hf : ∀ k, |f k| ≤ L)
    {c α : ℝ} (hc1 : 1 < c) (hc2 : c < 2) (hα : α ≠ 0) :
    let M : ℝ := ((M₂ - M₁ : ℕ) : ℝ)
    let lam₀ : ℝ := |α| * c ^ 2 * (c - 1) * (N₁ : ℝ) ^ (c - 1) * (M₁ : ℝ) ^ (c - 2)
    (∑ m ∈ Finset.Ioc M₁ M₂, bilinearTerm X f c α m (n + h) * star (bilinearTerm X f c α m n)).re ≤
      L ^ 2 * (60 * M * Real.sqrt ((H : ℝ) * lam₀) +
        50 / (Real.sqrt (h : ℝ) * Real.sqrt lam₀) + 1) := by
  intro M lam₀
  let F := bilinearTerm X f c α
  rw [Finset.mem_Ico] at hh
  rw [Finset.mem_Ioc] at hn
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hcc_pos : 0 < c ^ 2 * (c - 1) := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hlam0_pos : 0 < lam₀ := by
    dsimp only [lam₀]
    have h1 : 0 < |α| * c ^ 2 * (c - 1) := by rw [mul_assoc]; exact mul_pos (abs_pos.mpr hα) hcc_pos
    exact mul_pos (mul_pos h1 (Real.rpow_pos_of_pos hN1_pos _)) (Real.rpow_pos_of_pos hM1_pos _)
  set M₁' := max M₁ (X / (2 * n))
  set M₂' := min M₂ (X / (n + h))
  set γ : ℝ := α * (((n + h : ℕ) : ℝ) ^ c - (n : ℝ) ^ c)
  have hsum_eq : ∑ m ∈ Finset.Ioc M₁ M₂, F m (n + h) * star (F m n) =
      (f (n + h) : ℂ) * star (f n : ℂ) *
        ∑ m ∈ Finset.Ioc M₁' M₂', e (γ * (m : ℝ) ^ c) := by
    rw [Finset.mul_sum]
    have hterm : ∀ m ∈ Finset.Ioc M₁ M₂,
        F m (n + h) * star (F m n) =
          if m ∈ Finset.Ioc M₁' M₂' then
            (f (n + h) : ℂ) * star (f n : ℂ) * e (γ * (m : ℝ) ^ c)
          else 0 := by
      intro m hm
      rw [Finset.mem_Ioc] at hm
      have hcond : (X / 2 < (n + h) * m ∧ (n + h) * m ≤ X) ∧ (X / 2 < n * m ∧ n * m ≤ X) ↔
          m ∈ Finset.Ioc M₁' M₂' := by
        rw [Finset.mem_Ioc]
        dsimp only [M₁', M₂']
        simp only [max_lt_iff, le_min_iff]
        have h1 : X / (2 * n) < m ↔ X / 2 < n * m := by
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * n)]
          have : m * (2 * n) = 2 * (n * m) := by ring
          rw [this]; omega
        have h2 : m ≤ X / (n + h) ↔ (n + h) * m ≤ X := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < n + h), mul_comm]
        constructor
        · rintro ⟨⟨_, hle1⟩, ⟨hgt2, _⟩⟩
          exact ⟨⟨hm.1, h1.mpr hgt2⟩, ⟨hm.2, h2.mpr hle1⟩⟩
        · rintro ⟨⟨_, hgt2⟩, ⟨_, hle1⟩⟩
          have hnm_gt := h1.mp hgt2
          have hnhm_le := h2.mp hle1
          refine ⟨⟨?_, hnhm_le⟩, ⟨hnm_gt, ?_⟩⟩
          · exact lt_of_lt_of_le hnm_gt (Nat.mul_le_mul_right m (by omega : n ≤ n + h))
          · exact le_trans (Nat.mul_le_mul_right m (by omega : n ≤ n + h)) hnhm_le
      dsimp only [F, bilinearTerm]
      by_cases hmem : m ∈ Finset.Ioc M₁' M₂'
      · have ⟨hc1', hc2'⟩ := hcond.mpr hmem
        simp only [hmem, hc1', hc2', ↓reduceIte]
        rw [star_mul', ← e_neg]
        have hphase : e (α * (((n + h : ℕ) : ℝ) * (m : ℝ)) ^ c) *
            e (-(α * ((n : ℝ) * (m : ℝ)) ^ c)) = e (γ * (m : ℝ) ^ c) := by
          rw [← e_add]
          congr 1
          rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg m),
            Real.mul_rpow (Nat.cast_nonneg n) (Nat.cast_nonneg m)]
          dsimp only [γ]; ring
        calc (f (n + h) : ℂ) * e (α * (((n + h : ℕ) : ℝ) * (m : ℝ)) ^ c) *
              (star (f n : ℂ) * e (-(α * ((n : ℝ) * (m : ℝ)) ^ c)))
            = (f (n + h) : ℂ) * star (f n : ℂ) *
                (e (α * (((n + h : ℕ) : ℝ) * (m : ℝ)) ^ c) * e (-(α * ((n : ℝ) * (m : ℝ)) ^ c))) := by ring
          _ = (f (n + h) : ℂ) * star (f n : ℂ) * e (γ * (m : ℝ) ^ c) := by rw [hphase]
      · simp only [hmem, ↓reduceIte]
        by_cases hc1' : X / 2 < (n + h) * m ∧ (n + h) * m ≤ X
        · have hc2' : ¬(X / 2 < n * m ∧ n * m ≤ X) := fun h2' => hmem (hcond.mp ⟨hc1', h2'⟩)
          simp [hc1', hc2']
        · simp [hc1']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, M₁', M₂', max_lt_iff, le_min_iff]
    tauto
  rw [hsum_eq]
  calc ((f (n + h) : ℂ) * star (f n : ℂ) * ∑ m ∈ Finset.Ioc M₁' M₂', e (γ * (m : ℝ) ^ c)).re
      ≤ ‖(f (n + h) : ℂ) * star (f n : ℂ) * ∑ m ∈ Finset.Ioc M₁' M₂', e (γ * (m : ℝ) ^ c)‖ :=
        Complex.re_le_norm _
    _ = |f (n + h)| * |f n| * ‖∑ m ∈ Finset.Ioc M₁' M₂', e (γ * (m : ℝ) ^ c)‖ := by
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ L ^ 2 * (60 * M * Real.sqrt ((H : ℝ) * lam₀) +
          50 / (Real.sqrt (h : ℝ) * Real.sqrt lam₀) + 1) := by
        have hff : |f (n + h)| * |f n| ≤ L ^ 2 := by
          rw [sq]; exact mul_le_mul (hf (n + h)) (hf n) (abs_nonneg _) hL
        have hinner_le : ‖∑ m ∈ Finset.Ioc M₁' M₂', e (γ * (m : ℝ) ^ c)‖ ≤
            60 * M * Real.sqrt ((H : ℝ) * lam₀) +
              50 / (Real.sqrt (h : ℝ) * Real.sqrt lam₀) + 1 := by
          by_cases hlt : M₁' < M₂'
          · have hM1'_ge : 1 ≤ M₁' := le_trans hM1 (le_max_left _ _)
            have hM2'_le : M₂' ≤ 4 * M₁' :=
              le_trans (min_le_left _ _) (le_trans hM2 (Nat.mul_le_mul_left 4 (le_max_left _ _)))
            have hdiff := rpow_diff_bounds (by omega : 1 ≤ n) hh.1 hc1
            have hdiff_pos : 0 < ((n + h : ℕ) : ℝ) ^ c - (n : ℝ) ^ c :=
              lt_of_lt_of_le (mul_pos (mul_pos (by linarith) (by exact_mod_cast (by omega : 0 < h)))
                (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _)) hdiff.1
            have hγ_ne : γ ≠ 0 := mul_ne_zero hα hdiff_pos.ne'
            have hvdc := vdc_rpow_bound hM1'_ge hlt hM2'_le hc1 hc2 hγ_ne
            dsimp only at hvdc
            set lam := |γ| * c * (c - 1) * (M₂' : ℝ) ^ (c - 2)
            have hγ_lo : |α| * c * (h : ℝ) * (N₁ : ℝ) ^ (c - 1) ≤ |γ| := by
              dsimp only [γ]
              rw [abs_mul, abs_of_pos hdiff_pos]
              have hn_ge : (N₁ : ℝ) ^ (c - 1) ≤ (n : ℝ) ^ (c - 1) :=
                Real.rpow_le_rpow hN1_pos.le (by exact_mod_cast hn.1.le) (by linarith)
              have h1 : c * (h : ℝ) * (N₁ : ℝ) ^ (c - 1) ≤ ((n + h : ℕ) : ℝ) ^ c - (n : ℝ) ^ c :=
                le_trans (mul_le_mul_of_nonneg_left hn_ge (by positivity)) hdiff.1
              calc |α| * c * (h : ℝ) * (N₁ : ℝ) ^ (c - 1)
                  = |α| * (c * (h : ℝ) * (N₁ : ℝ) ^ (c - 1)) := by ring
                _ ≤ |α| * (((n + h : ℕ) : ℝ) ^ c - (n : ℝ) ^ c) :=
                    mul_le_mul_of_nonneg_left h1 (abs_nonneg α)
            have hγ_hi : |γ| ≤ 4 * (|α| * c * (h : ℝ) * (N₁ : ℝ) ^ (c - 1)) := by
              dsimp only [γ]
              rw [abs_mul, abs_of_pos hdiff_pos]
              have hnh_le : ((n + h : ℕ) : ℝ) ≤ 4 * (N₁ : ℝ) := by
                exact_mod_cast (by omega : n + h ≤ 4 * N₁)
              have h4c : (4 : ℝ) ^ (c - 1) ≤ 4 := by
                calc (4 : ℝ) ^ (c - 1) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                  _ = 4 := Real.rpow_one 4
              have hpow_hi : ((n + h : ℕ) : ℝ) ^ (c - 1) ≤ 4 * (N₁ : ℝ) ^ (c - 1) := by
                calc ((n + h : ℕ) : ℝ) ^ (c - 1)
                    ≤ (4 * (N₁ : ℝ)) ^ (c - 1) :=
                      Real.rpow_le_rpow (by positivity) hnh_le (by linarith)
                  _ = (4 : ℝ) ^ (c - 1) * (N₁ : ℝ) ^ (c - 1) :=
                      Real.mul_rpow (by norm_num) hN1_pos.le
                  _ ≤ 4 * (N₁ : ℝ) ^ (c - 1) :=
                      mul_le_mul_of_nonneg_right h4c (Real.rpow_nonneg hN1_pos.le _)
              have h1 : ((n + h : ℕ) : ℝ) ^ c - (n : ℝ) ^ c ≤ 4 * (c * (h : ℝ) * (N₁ : ℝ) ^ (c - 1)) := by
                calc ((n + h : ℕ) : ℝ) ^ c - (n : ℝ) ^ c
                    ≤ c * (h : ℝ) * ((n + h : ℕ) : ℝ) ^ (c - 1) := hdiff.2
                  _ ≤ c * (h : ℝ) * (4 * (N₁ : ℝ) ^ (c - 1)) :=
                      mul_le_mul_of_nonneg_left hpow_hi (by positivity)
                  _ = 4 * (c * (h : ℝ) * (N₁ : ℝ) ^ (c - 1)) := by ring
              calc |α| * (((n + h : ℕ) : ℝ) ^ c - (n : ℝ) ^ c)
                  ≤ |α| * (4 * (c * (h : ℝ) * (N₁ : ℝ) ^ (c - 1))) :=
                    mul_le_mul_of_nonneg_left h1 (abs_nonneg α)
                _ = 4 * (|α| * c * (h : ℝ) * (N₁ : ℝ) ^ (c - 1)) := by ring
            have hM2'_pos : (0 : ℝ) < (M₂' : ℝ) := by exact_mod_cast (by omega : 0 < M₂')
            have hMpow_lo : (1 / 4 : ℝ) * (M₁ : ℝ) ^ (c - 2) ≤ (M₂' : ℝ) ^ (c - 2) := by
              have hle4 : (M₂' : ℝ) ≤ 4 * (M₁ : ℝ) := by
                exact_mod_cast le_trans (min_le_left _ _) hM2
              have h4p : (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (c - 2) := by
                calc (1 / 4 : ℝ) = (4 : ℝ) ^ (-1 : ℝ) := by
                      rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div]
                  _ ≤ (4 : ℝ) ^ (c - 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              calc (1 / 4 : ℝ) * (M₁ : ℝ) ^ (c - 2)
                  ≤ (4 : ℝ) ^ (c - 2) * (M₁ : ℝ) ^ (c - 2) :=
                    mul_le_mul_of_nonneg_right h4p (Real.rpow_nonneg hM1_pos.le _)
                _ = (4 * (M₁ : ℝ)) ^ (c - 2) := (Real.mul_rpow (by norm_num) hM1_pos.le).symm
                _ ≤ (M₂' : ℝ) ^ (c - 2) := Real.rpow_le_rpow_of_nonpos hM2'_pos hle4 (by linarith)
            have hMpow_hi : (M₂' : ℝ) ^ (c - 2) ≤ (M₁ : ℝ) ^ (c - 2) :=
              Real.rpow_le_rpow_of_nonpos hM1_pos (by exact_mod_cast (by omega : M₁ ≤ M₂')) (by linarith)
            have hlam_lo : (1 / 4 : ℝ) * ((h : ℝ) * lam₀) ≤ lam := by
              dsimp only [lam, lam₀]
              have hcc1 : 0 ≤ c * (c - 1) := by nlinarith
              have hmul1 : |α| * c * (h : ℝ) * (N₁ : ℝ) ^ (c - 1) * (c * (c - 1)) ≤ |γ| * (c * (c - 1)) :=
                mul_le_mul_of_nonneg_right hγ_lo hcc1
              have h1 := mul_le_mul hmul1 hMpow_lo (by positivity) (by positivity)
              linarith
            have hlam_hi : lam ≤ 4 * ((H : ℝ) * lam₀) := by
              dsimp only [lam, lam₀]
              have hleH : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hh.2.le
              have hcc1 : 0 ≤ c * (c - 1) := by nlinarith
              have hγH : |γ| ≤ 4 * (|α| * c * (H : ℝ) * (N₁ : ℝ) ^ (c - 1)) := by
                calc |γ| ≤ 4 * (|α| * c * (h : ℝ) * (N₁ : ℝ) ^ (c - 1)) := hγ_hi
                  _ ≤ 4 * (|α| * c * (H : ℝ) * (N₁ : ℝ) ^ (c - 1)) := by gcongr
              have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hγH hcc1) hMpow_hi (by positivity) (by positivity)
              linarith
            have hsqrt_hi : Real.sqrt lam ≤ 2 * Real.sqrt ((H : ℝ) * lam₀) := by
              have h4 : Real.sqrt 4 = 2 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              calc Real.sqrt lam ≤ Real.sqrt (4 * ((H : ℝ) * lam₀)) := Real.sqrt_le_sqrt hlam_hi
                _ = 2 * Real.sqrt ((H : ℝ) * lam₀) := by rw [Real.sqrt_mul (by norm_num), h4]
            have hsqrt_lo : (1 / 2 : ℝ) * (Real.sqrt (h : ℝ) * Real.sqrt lam₀) ≤ Real.sqrt lam := by
              have hq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
                rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              calc (1 / 2 : ℝ) * (Real.sqrt (h : ℝ) * Real.sqrt lam₀)
                  = Real.sqrt ((1 / 4 : ℝ) * ((h : ℝ) * lam₀)) := by
                    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), Real.sqrt_mul (Nat.cast_nonneg h), hq]
                _ ≤ Real.sqrt lam := Real.sqrt_le_sqrt hlam_lo
            have hlen_le : ((M₂' - M₁' : ℕ) : ℝ) ≤ M := by
              dsimp only [M]; exact_mod_cast (by omega : M₂' - M₁' ≤ M₂ - M₁)
            have ht1 : 30 * ((M₂' - M₁' : ℕ) : ℝ) * Real.sqrt lam ≤
                60 * M * Real.sqrt ((H : ℝ) * lam₀) := by
              calc 30 * ((M₂' - M₁' : ℕ) : ℝ) * Real.sqrt lam
                  ≤ 30 * M * (2 * Real.sqrt ((H : ℝ) * lam₀)) := by gcongr
                _ = 60 * M * Real.sqrt ((H : ℝ) * lam₀) := by ring
            have ht2 : 25 / Real.sqrt lam ≤ 50 / (Real.sqrt (h : ℝ) * Real.sqrt lam₀) := by
              have hpos_h : 0 < Real.sqrt (h : ℝ) * Real.sqrt lam₀ :=
                mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < h))) (Real.sqrt_pos.mpr hlam0_pos)
              calc 25 / Real.sqrt lam
                  ≤ 25 / ((1 / 2 : ℝ) * (Real.sqrt (h : ℝ) * Real.sqrt lam₀)) := by gcongr
                _ = 50 / (Real.sqrt (h : ℝ) * Real.sqrt lam₀) := by field_simp; ring
            linarith
          · have hempty : Finset.Ioc M₁' M₂' = ∅ := Finset.Ioc_eq_empty hlt
            rw [hempty, Finset.sum_empty, norm_zero]
            positivity
        exact mul_le_mul hff hinner_le (norm_nonneg _) (sq_nonneg L)

lemma bilinear_dyadic_bound
    {X N₁ N₂ M₁ M₂ H : ℕ}
    (hN1 : 1 ≤ N₁) (hN12 : N₁ < N₂) (hN2 : N₂ ≤ 4 * N₁)
    (hM1 : 1 ≤ M₁) (hM12 : M₁ < M₂) (hM2 : M₂ ≤ 4 * M₁)
    (hH1 : 1 ≤ H) (hHN : H ≤ N₂ - N₁)
    (f g : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ n, |f n| ≤ L) (hg : ∀ m, |g m| ≤ L)
    {c α : ℝ} (hc1 : 1 < c) (hc2 : c < 2) (hα : α ≠ 0) :
    let N : ℝ := ((N₂ - N₁ : ℕ) : ℝ)
    let M : ℝ := ((M₂ - M₁ : ℕ) : ℝ)
    let lam₀ : ℝ := |α| * c ^ 2 * (c - 1) * (N₁ : ℝ) ^ (c - 1) * (M₁ : ℝ) ^ (c - 2)
    ‖∑ m ∈ Finset.Ioc M₁ M₂, (g m : ℂ) *
      ∑ n ∈ Finset.Ioc N₁ N₂,
        (if X / 2 < n * m ∧ n * m ≤ X then (f n : ℂ) else 0) *
          e (α * ((n : ℝ) * (m : ℝ)) ^ c)‖ ^ 2 ≤
      L ^ 4 * (M * N) ^ 2 *
        (2 / (H : ℝ) + 240 * Real.sqrt ((H : ℝ) * lam₀) +
          400 / (M * Real.sqrt ((H : ℝ) * lam₀)) + 4 / M) := by
  intro N M lam₀
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < N₂ - N₁)
  have hM_pos : 0 < M := by dsimp only [M]; exact_mod_cast (by omega : 0 < M₂ - M₁)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hcc_pos : 0 < c ^ 2 * (c - 1) := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hlam0_pos : 0 < lam₀ := by
    dsimp only [lam₀]
    have h1 : 0 < |α| * c ^ 2 * (c - 1) := by rw [mul_assoc]; exact mul_pos (abs_pos.mpr hα) hcc_pos
    exact mul_pos (mul_pos h1 (Real.rpow_pos_of_pos hN1_pos _)) (Real.rpow_pos_of_pos hM1_pos _)
  let F : ℕ → ℕ → ℂ := bilinearTerm X f c α
  have hF_norm : ∀ m n, ‖F m n‖ ≤ L := by
    intro m n
    dsimp only [F, bilinearTerm]
    rw [norm_mul, norm_e, mul_one]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hf n
    · simp [hL]
  have hCS : ‖∑ m ∈ Finset.Ioc M₁ M₂, (g m : ℂ) * ∑ n ∈ Finset.Ioc N₁ N₂, F m n‖ ^ 2 ≤
      M * L ^ 2 * ∑ m ∈ Finset.Ioc M₁ M₂, ‖∑ n ∈ Finset.Ioc N₁ N₂, F m n‖ ^ 2 := by
    have htri : ‖∑ m ∈ Finset.Ioc M₁ M₂, (g m : ℂ) * ∑ n ∈ Finset.Ioc N₁ N₂, F m n‖ ≤
        ∑ m ∈ Finset.Ioc M₁ M₂, L * ‖∑ n ∈ Finset.Ioc N₁ N₂, F m n‖ := by
      calc ‖∑ m ∈ Finset.Ioc M₁ M₂, (g m : ℂ) * ∑ n ∈ Finset.Ioc N₁ N₂, F m n‖
          ≤ ∑ m ∈ Finset.Ioc M₁ M₂, ‖(g m : ℂ) * ∑ n ∈ Finset.Ioc N₁ N₂, F m n‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.Ioc M₁ M₂, L * ‖∑ n ∈ Finset.Ioc N₁ N₂, F m n‖ := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hg m) (norm_nonneg _)
    have hsq := sq_le_sq' (by linarith [norm_nonneg (∑ m ∈ Finset.Ioc M₁ M₂, (g m : ℂ) * ∑ n ∈ Finset.Ioc N₁ N₂, F m n)]) htri
    rw [← Finset.mul_sum, mul_pow] at hsq
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc M₁ M₂)
      (fun _ => (1 : ℝ)) (fun m => ‖∑ n ∈ Finset.Ioc N₁ N₂, F m n‖)
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one] at hcs2
    calc ‖∑ m ∈ Finset.Ioc M₁ M₂, (g m : ℂ) * ∑ n ∈ Finset.Ioc N₁ N₂, F m n‖ ^ 2
        ≤ L ^ 2 * (∑ m ∈ Finset.Ioc M₁ M₂, ‖∑ n ∈ Finset.Ioc N₁ N₂, F m n‖) ^ 2 := hsq
      _ ≤ L ^ 2 * (M * ∑ m ∈ Finset.Ioc M₁ M₂, ‖∑ n ∈ Finset.Ioc N₁ N₂, F m n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg L)
      _ = M * L ^ 2 * ∑ m ∈ Finset.Ioc M₁ M₂, ‖∑ n ∈ Finset.Ioc N₁ N₂, F m n‖ ^ 2 := by ring
  have hNH : (((N₂ - N₁ + H : ℕ) : ℝ) / (H : ℝ)) ≤ 2 * N / (H : ℝ) := by
    have hHN_r : (H : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hHN
    push_cast
    gcongr; linarith
  have hw_each : ∀ m ∈ Finset.Ioc M₁ M₂,
      ‖∑ n ∈ Finset.Ioc N₁ N₂, F m n‖ ^ 2 ≤
        (2 * N / (H : ℝ)) * (∑ n ∈ Finset.Ioc N₁ N₂, ‖F m n‖ ^ 2 +
          2 * ∑ h ∈ Finset.Ico 1 H, (((H - h : ℕ) : ℝ) / (H : ℝ)) *
            (∑ n ∈ Finset.Ioc N₁ (N₂ - h), F m (n + h) * star (F m n)).re) := by
    intro m _
    have hv := weyl_vdc_ineq_re N₁ N₂ H hH1 (F m)
    have hnn : 0 ≤ ∑ n ∈ Finset.Ioc N₁ N₂, ‖F m n‖ ^ 2 +
        2 * ∑ h ∈ Finset.Ico 1 H, (((H - h : ℕ) : ℝ) / (H : ℝ)) *
          (∑ n ∈ Finset.Ioc N₁ (N₂ - h), F m (n + h) * star (F m n)).re := by
      have hpos_coef : 0 < (((N₂ - N₁ + H : ℕ) : ℝ) / (H : ℝ)) := by positivity
      exact nonneg_of_mul_nonneg_right (le_trans (sq_nonneg _) hv) hpos_coef
    exact le_trans hv (mul_le_mul_of_nonneg_right hNH hnn)
  have hdiag : ∑ m ∈ Finset.Ioc M₁ M₂, ∑ n ∈ Finset.Ioc N₁ N₂, ‖F m n‖ ^ 2 ≤ M * N * L ^ 2 := by
    calc ∑ m ∈ Finset.Ioc M₁ M₂, ∑ n ∈ Finset.Ioc N₁ N₂, ‖F m n‖ ^ 2
        ≤ ∑ m ∈ Finset.Ioc M₁ M₂, ∑ _n ∈ Finset.Ioc N₁ N₂, L ^ 2 := by
          refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
          exact sq_le_sq' (by linarith [norm_nonneg (F m n)]) (hF_norm m n)
      _ = M * N * L ^ 2 := by
          simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, M, N]; ring
  have hoff_sum : ∑ m ∈ Finset.Ioc M₁ M₂,
      ∑ h ∈ Finset.Ico 1 H, (((H - h : ℕ) : ℝ) / (H : ℝ)) *
        (∑ n ∈ Finset.Ioc N₁ (N₂ - h), F m (n + h) * star (F m n)).re ≤
      L ^ 2 * N * (60 * M * (H : ℝ) * Real.sqrt ((H : ℝ) * lam₀) +
        100 * Real.sqrt (H : ℝ) / Real.sqrt lam₀ + (H : ℝ)) := by
    rw [Finset.sum_comm]
    have hIco_eq : Finset.Ico 1 H = Finset.Ioo 0 H := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Ioo]; omega
    calc ∑ h ∈ Finset.Ico 1 H, ∑ m ∈ Finset.Ioc M₁ M₂,
            (((H - h : ℕ) : ℝ) / (H : ℝ)) *
              (∑ n ∈ Finset.Ioc N₁ (N₂ - h), F m (n + h) * star (F m n)).re
        = ∑ h ∈ Finset.Ico 1 H, (((H - h : ℕ) : ℝ) / (H : ℝ)) *
            ∑ n ∈ Finset.Ioc N₁ (N₂ - h),
              (∑ m ∈ Finset.Ioc M₁ M₂, F m (n + h) * star (F m n)).re := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [← Finset.mul_sum]
          refine congr_arg (fun x => (((H - h : ℕ) : ℝ) / (H : ℝ)) * x) ?_
          calc ∑ m ∈ Finset.Ioc M₁ M₂, (∑ n ∈ Finset.Ioc N₁ (N₂ - h), F m (n + h) * star (F m n)).re
              = ∑ m ∈ Finset.Ioc M₁ M₂, ∑ n ∈ Finset.Ioc N₁ (N₂ - h), (F m (n + h) * star (F m n)).re :=
                Finset.sum_congr rfl fun m _ => Complex.re_sum _ _
            _ = ∑ n ∈ Finset.Ioc N₁ (N₂ - h), ∑ m ∈ Finset.Ioc M₁ M₂, (F m (n + h) * star (F m n)).re :=
                Finset.sum_comm
            _ = ∑ n ∈ Finset.Ioc N₁ (N₂ - h), (∑ m ∈ Finset.Ioc M₁ M₂, F m (n + h) * star (F m n)).re :=
                Finset.sum_congr rfl fun n _ => (Complex.re_sum _ _).symm
      _ ≤ ∑ h ∈ Finset.Ico 1 H, 1 *
            ∑ _n ∈ Finset.Ioc N₁ (N₂ - h),
              L ^ 2 * (60 * M * Real.sqrt ((H : ℝ) * lam₀) +
                50 / (Real.sqrt (h : ℝ) * Real.sqrt lam₀) + 1) := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hw_nn : 0 ≤ ((H - h : ℕ) : ℝ) / (H : ℝ) := by positivity
          have hw_le : ((H - h : ℕ) : ℝ) / (H : ℝ) ≤ 1 := by
            rw [div_le_one hH_pos]; exact_mod_cast Nat.sub_le H h
          have hinner : ∑ n ∈ Finset.Ioc N₁ (N₂ - h),
              (∑ m ∈ Finset.Ioc M₁ M₂, F m (n + h) * star (F m n)).re ≤
              ∑ _n ∈ Finset.Ioc N₁ (N₂ - h),
                L ^ 2 * (60 * M * Real.sqrt ((H : ℝ) * lam₀) +
                  50 / (Real.sqrt (h : ℝ) * Real.sqrt lam₀) + 1) :=
            Finset.sum_le_sum fun n hn =>
              bilinear_off_diag_nh hN1 hN2 hM1 hM2 hh hn f L hL hf hc1 hc2 hα
          have hrhs_nn : 0 ≤ ∑ _n ∈ Finset.Ioc N₁ (N₂ - h),
              L ^ 2 * (60 * M * Real.sqrt ((H : ℝ) * lam₀) +
                50 / (Real.sqrt (h : ℝ) * Real.sqrt lam₀) + 1) :=
            Finset.sum_nonneg fun _ _ => by positivity
          calc (((H - h : ℕ) : ℝ) / (H : ℝ)) *
                ∑ n ∈ Finset.Ioc N₁ (N₂ - h), (∑ m ∈ Finset.Ioc M₁ M₂, F m (n + h) * star (F m n)).re
              ≤ (((H - h : ℕ) : ℝ) / (H : ℝ)) *
                  ∑ _n ∈ Finset.Ioc N₁ (N₂ - h),
                    L ^ 2 * (60 * M * Real.sqrt ((H : ℝ) * lam₀) +
                      50 / (Real.sqrt (h : ℝ) * Real.sqrt lam₀) + 1) :=
                mul_le_mul_of_nonneg_left hinner hw_nn
            _ ≤ 1 * ∑ _n ∈ Finset.Ioc N₁ (N₂ - h),
                    L ^ 2 * (60 * M * Real.sqrt ((H : ℝ) * lam₀) +
                      50 / (Real.sqrt (h : ℝ) * Real.sqrt lam₀) + 1) :=
                mul_le_mul_of_nonneg_right hw_le hrhs_nn
      _ ≤ ∑ h ∈ Finset.Ioo 0 H, N * (L ^ 2 * (60 * M * Real.sqrt ((H : ℝ) * lam₀) +
              50 / (Real.sqrt (h : ℝ) * Real.sqrt lam₀) + 1)) := by
          rw [hIco_eq]
          refine Finset.sum_le_sum fun h _ => ?_
          rw [one_mul, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
          have hlen : ((N₂ - h - N₁ : ℕ) : ℝ) ≤ N := by
            dsimp only [N]; exact_mod_cast (by omega : N₂ - h - N₁ ≤ N₂ - N₁)
          exact mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = L ^ 2 * N * (∑ _h ∈ Finset.Ioo 0 H, (60 * M * Real.sqrt ((H : ℝ) * lam₀) + 1) +
            (50 / Real.sqrt lam₀) * ∑ h ∈ Finset.Ioo 0 H, (1 / Real.sqrt (h : ℝ))) := by
          have hpull : ∀ h ∈ Finset.Ioo 0 H,
              N * (L ^ 2 * (60 * M * Real.sqrt ((H : ℝ) * lam₀) +
                50 / (Real.sqrt (h : ℝ) * Real.sqrt lam₀) + 1)) =
              L ^ 2 * N * ((60 * M * Real.sqrt ((H : ℝ) * lam₀) + 1) +
                (50 / Real.sqrt lam₀) * (1 / Real.sqrt (h : ℝ))) := by
            intro h _; ring
          rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ L ^ 2 * N * (60 * M * (H : ℝ) * Real.sqrt ((H : ℝ) * lam₀) +
            100 * Real.sqrt (H : ℝ) / Real.sqrt lam₀ + (H : ℝ)) := by
          have hcard : ((Finset.Ioo 0 H).card : ℝ) ≤ (H : ℝ) := by
            rw [Nat.card_Ioo]; exact_mod_cast (by omega : H - 1 ≤ H)
          have hsum1 : ∑ _h ∈ Finset.Ioo 0 H, (60 * M * Real.sqrt ((H : ℝ) * lam₀) + 1) ≤
              (H : ℝ) * (60 * M * Real.sqrt ((H : ℝ) * lam₀) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
          have hsum2 : (50 / Real.sqrt lam₀) * ∑ h ∈ Finset.Ioo 0 H, (1 / Real.sqrt (h : ℝ)) ≤
              100 * Real.sqrt (H : ℝ) / Real.sqrt lam₀ := by
            have := mul_le_mul_of_nonneg_left (sum_inv_sqrt_Ioo_le H) (by positivity : 0 ≤ 50 / Real.sqrt lam₀)
            linarith [show (50 / Real.sqrt lam₀) * (2 * Real.sqrt (H : ℝ)) =
              100 * Real.sqrt (H : ℝ) / Real.sqrt lam₀ by ring]
          have hLN : 0 ≤ L ^ 2 * N := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith) hLN
  have hsum_m : ∑ m ∈ Finset.Ioc M₁ M₂, ‖∑ n ∈ Finset.Ioc N₁ N₂, F m n‖ ^ 2 ≤
      (2 * N / (H : ℝ)) * (M * N * L ^ 2 +
        2 * (L ^ 2 * N * (60 * M * (H : ℝ) * Real.sqrt ((H : ℝ) * lam₀) +
          100 * Real.sqrt (H : ℝ) / Real.sqrt lam₀ + (H : ℝ)))) := by
    calc ∑ m ∈ Finset.Ioc M₁ M₂, ‖∑ n ∈ Finset.Ioc N₁ N₂, F m n‖ ^ 2
        ≤ ∑ m ∈ Finset.Ioc M₁ M₂, (2 * N / (H : ℝ)) * (∑ n ∈ Finset.Ioc N₁ N₂, ‖F m n‖ ^ 2 +
            2 * ∑ h ∈ Finset.Ico 1 H, (((H - h : ℕ) : ℝ) / (H : ℝ)) *
              (∑ n ∈ Finset.Ioc N₁ (N₂ - h), F m (n + h) * star (F m n)).re) :=
          Finset.sum_le_sum hw_each
      _ = (2 * N / (H : ℝ)) * ((∑ m ∈ Finset.Ioc M₁ M₂, ∑ n ∈ Finset.Ioc N₁ N₂, ‖F m n‖ ^ 2) +
            2 * ∑ m ∈ Finset.Ioc M₁ M₂, ∑ h ∈ Finset.Ico 1 H, (((H - h : ℕ) : ℝ) / (H : ℝ)) *
              (∑ n ∈ Finset.Ioc N₁ (N₂ - h), F m (n + h) * star (F m n)).re) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (2 * N / (H : ℝ)) * (M * N * L ^ 2 +
            2 * (L ^ 2 * N * (60 * M * (H : ℝ) * Real.sqrt ((H : ℝ) * lam₀) +
              100 * Real.sqrt (H : ℝ) / Real.sqrt lam₀ + (H : ℝ)))) := by
          gcongr
  have hsqrtH : Real.sqrt ((H : ℝ) * lam₀) = Real.sqrt (H : ℝ) * Real.sqrt lam₀ :=
    Real.sqrt_mul hH_pos.le lam₀
  calc ‖∑ m ∈ Finset.Ioc M₁ M₂, (g m : ℂ) * ∑ n ∈ Finset.Ioc N₁ N₂, F m n‖ ^ 2
      ≤ M * L ^ 2 * ∑ m ∈ Finset.Ioc M₁ M₂, ‖∑ n ∈ Finset.Ioc N₁ N₂, F m n‖ ^ 2 := hCS
    _ ≤ M * L ^ 2 * ((2 * N / (H : ℝ)) * (M * N * L ^ 2 +
          2 * (L ^ 2 * N * (60 * M * (H : ℝ) * Real.sqrt ((H : ℝ) * lam₀) +
            100 * Real.sqrt (H : ℝ) / Real.sqrt lam₀ + (H : ℝ))))) :=
        mul_le_mul_of_nonneg_left hsum_m (by positivity)
    _ = L ^ 4 * (M * N) ^ 2 *
          (2 / (H : ℝ) + 240 * Real.sqrt ((H : ℝ) * lam₀) +
            400 / (M * Real.sqrt ((H : ℝ) * lam₀)) + 4 / M) := by
        rw [hsqrtH]
        set sH := Real.sqrt (H : ℝ)
        have hsH_pos : 0 < sH := Real.sqrt_pos.mpr hH_pos
        have hsH_sq : (H : ℝ) = sH ^ 2 := (Real.sq_sqrt hH_pos.le).symm
        have h2 : Real.sqrt lam₀ ≠ 0 := (Real.sqrt_pos.mpr hlam0_pos).ne'
        rw [hsH_sq]
        field_simp
        ring

end TolevTernary.Minor
