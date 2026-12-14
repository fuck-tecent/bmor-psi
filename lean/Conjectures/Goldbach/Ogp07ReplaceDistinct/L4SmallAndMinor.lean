import Mathlib
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L1Interface
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Base
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Model

/-!
# PROB-L4 Module 2: Small-AP Branch and Minor-Arc Reduction (`L4SmallAndMinor`)

Proves:
1. `cal_small_fourier_bound`: Branch 1 (`calSmall X f`, where `g = 0` on `1..X`), combining
   `dirichlet_approx` (`R = Y^(1/4)`), `MvMinorArcHyp` (minor arcs), and residue-class splitting
   + discrete Abel summation + `calSmall` (major arcs).
2. `cal_nonsmall_minor_arc_bound`: Branch 2 (`¬ calSmall X f`) on minor arcs (`q₀ > Y^(1/2)`),
   applying `MvMinorArcHyp` to both `f` and `calModelMult` (`g = b * g₁`).
3. `cal_fourier_of_nonsmall_major`: cleanly isolates the single remaining major-arc obligation
   (`1 ≤ q₀ ≤ Y^(1/2) < 4 * Y`, `|β| ≤ 2 * Y / (q₀ * M)`).
-/

namespace Conjectures.Goldbach.Ogp07.L4

open Finset
open Conjectures.Goldbach.Ogp07.Common
open scoped BigOperators Classical

noncomputable section

private lemma eC4_eq_eC (x : ℝ) : eC4 x = eC x := rfl

/-- Partition `Finset.Icc 1 M` into `q` arithmetic progressions `r + i * q` (`1 ≤ r ≤ q`). -/
lemma sum_Icc_eq_sum_mod_ap (q M : ℕ) (hq : 1 ≤ q) (F : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 M, F n =
      ∑ r ∈ Finset.Icc 1 q,
        ∑ i ∈ Finset.range (if r ≤ M then (M - r) / q + 1 else 0), F (r + i * q) := by
  have hdisj : ∀ r₁ ∈ Finset.Icc 1 q, ∀ r₂ ∈ Finset.Icc 1 q, r₁ ≠ r₂ →
      Disjoint
        ((Finset.range (if r₁ ≤ M then (M - r₁) / q + 1 else 0)).image (fun i => r₁ + i * q))
        ((Finset.range (if r₂ ≤ M then (M - r₂) / q + 1 else 0)).image (fun i => r₂ + i * q)) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨i₂, _, heq⟩
    have h1 := Finset.mem_Icc.mp hr₁
    have h2 := Finset.mem_Icc.mp hr₂
    have hmod : (r₁ + i₁ * q) % q = (r₂ + i₂ * q) % q := congrArg (· % q) heq.symm
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hmod
    have hr1_lt : r₁ - 1 < q := by omega
    have hr2_lt : r₂ - 1 < q := by omega
    by_cases hq1 : r₁ = q
    · by_cases hq2 : r₂ = q
      · exact hne (hq1.trans hq2.symm)
      · rw [hq1, Nat.mod_self, Nat.mod_eq_of_lt (by omega : r₂ < q)] at hmod; omega
    · by_cases hq2 : r₂ = q
      · rw [hq2, Nat.mod_self, Nat.mod_eq_of_lt (by omega : r₁ < q)] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega : r₁ < q), Nat.mod_eq_of_lt (by omega : r₂ < q)] at hmod
        exact hne hmod
  have hbiu : (Finset.Icc 1 q).biUnion (fun r =>
      (Finset.range (if r ≤ M then (M - r) / q + 1 else 0)).image (fun i => r + i * q)) =
      Finset.Icc 1 M := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨r, ⟨hr1, hrq⟩, i, hi, rfl⟩
      split_ifs at hi with hrM
      · have hle : i ≤ (M - r) / q := by omega
        have hmul : i * q ≤ M - r := (Nat.mul_le_mul_right q hle).trans (Nat.div_mul_le_self (M - r) q)
        omega
      · omega
    · rintro ⟨hn1, hnM⟩
      set r := (n - 1) % q + 1
      set i := (n - 1) / q
      have hr1 : 1 ≤ r := by omega
      have hrq : r ≤ q := by
        have := Nat.mod_lt (n - 1) (by omega : 0 < q)
        omega
      have hneq : r + i * q = n := by
        have hdiv := Nat.mod_add_div (n - 1) q
        dsimp only [r, i]
        have hmul : (n - 1) / q * q = q * ((n - 1) / q) := mul_comm _ _
        omega
      have hrM : r ≤ M := by omega
      refine ⟨r, ⟨hr1, hrq⟩, i, ?_, hneq⟩
      simp only [hrM, ↓reduceIte]
      have hsub : M - r ≥ i * q := by omega
      have hdiv_le : i ≤ (M - r) / q := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr hsub
      omega
  rw [← hbiu, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_image]
  intro i₁ _ i₂ _ heq
  dsimp only at heq
  have hmul : i₁ * q = i₂ * q := Nat.add_left_cancel heq
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) hmul

/-- Branch 1 (`calSmall X f`): global Fourier bound `≤ M * C * (log M)^(-c)` on `Icc 1 (X / 2)`. -/
theorem cal_small_fourier_bound (hMV : MvMinorArcHyp) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ f g : ℕ → ℂ, IsBoundedMult f → f 1 = 1 → calSmall X f → calModel X f g →
        ∀ α : ℝ,
          ‖∑ n ∈ Finset.Icc 1 (X / 2), (f n - g n) * eC (α * (n : ℝ))‖ ≤
            ((X / 2 : ℕ) : ℝ) * C * (Real.log ((X / 2 : ℕ) : ℝ)) ^ (-c) := by
  obtain ⟨Cmv, cmv, hCmv_pos, hcmv_pos, Mmv, hMv⟩ := hMV
  let c₀ : ℝ := min (cmv / 4000000) (min cmv (3 / 4000000 : ℝ))
  have hc0_pos : 0 < c₀ := lt_min (by positivity) (lt_min hcmv_pos (by norm_num))
  -- Choose X₀ large enough so Y ≥ 16, M ≥ Mmv, M ≥ Y^2, and log X ≤ 2 * log M
  let X₀ : ℕ := max (2 * Mmv + 100) (⌈Real.exp (Real.exp 20000000)⌉₊ + 100)
  let C₀ : ℝ := max (4 * Cmv) (100 * (1 + 4 * Real.pi))
  have hC0_pos : 0 < C₀ := by positivity
  refine ⟨C₀, c₀, hC0_pos, hc0_pos, X₀, by omega, fun X hX f g hf hf1 hsmall hcal α => ?_⟩
  set M : ℕ := X / 2
  have hMmv : Mmv ≤ M := by
    have : 2 * Mmv + 100 ≤ X := (le_max_left _ _).trans hX
    omega
  have hX_big : Real.exp (Real.exp 20000000) ≤ (X : ℝ) := by
    have h1 : ⌈Real.exp (Real.exp 20000000)⌉₊ ≤ X := by
      have : ⌈Real.exp (Real.exp 20000000)⌉₊ + 100 ≤ X := (le_max_right _ _).trans hX
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX_big
  have hM_ge_X3 : (X : ℝ) / 3 ≤ (M : ℝ) := by
    have hX100 : 100 ≤ X := by have := (le_max_left _ _).trans hX; omega
    have h1 : X ≤ 3 * M := by omega
    have h2 : (X : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast h1
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_le_X : (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X 2
  have hlogX_ge : Real.exp 20000000 ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le hX_pos).mpr hX_big
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge
  have hlogM_ge_half : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (M : ℝ) := by
    have hlog3 : Real.log 3 ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) := by
      have h1 : Real.log 3 ≤ 2 := by
        have : (3 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (2 : ℝ); linarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
      have h2 : (4 : ℝ) ≤ Real.exp 20000000 := (by norm_num : (4 : ℝ) ≤ 20000000 + 1).trans
        (Real.add_one_le_exp 20000000)
      linarith
    have hdiv : Real.log (X : ℝ) - Real.log 3 = Real.log ((X : ℝ) / 3) :=
      (Real.log_div hX_pos.ne' (by norm_num)).symm
    have hle := Real.log_le_log (by positivity : (0 : ℝ) < (X : ℝ) / 3) hM_ge_X3
    linarith
  have hlogM_gt1 : 1 < Real.log (M : ℝ) := by
    have h2 : (4 : ℝ) ≤ Real.exp 20000000 := (by norm_num : (4 : ℝ) ≤ 20000000 + 1).trans
      (Real.add_one_le_exp 20000000)
    linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hlogM_le_logX : Real.log (M : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hM_pos hM_le_X
  set Y : ℝ := calY X
  have hY_ge_e20 : Real.exp 20 ≤ Y := by
    dsimp only [Y, calY]
    have h1 := Real.rpow_le_rpow (Real.exp_pos _).le hlogX_ge (by norm_num : (0 : ℝ) ≤ 1 / 1000000)
    rw [← Real.exp_mul] at h1
    norm_num at h1
    exact h1
  have hY_ge16 : 16 ≤ Y := by
    have : (16 : ℝ) ≤ Real.exp 20 := (by norm_num : (16 : ℝ) ≤ 20 + 1).trans (Real.add_one_le_exp 20)
    linarith
  have hY_pos : 0 < Y := by linarith
  -- Since calSmall X f holds, g n = 0 for all 1 ≤ n ≤ M ≤ X
  have hg0 : ∀ n ∈ Finset.Icc 1 M, g n = 0 := by
    intro n hn
    unfold calModel at hcal
    simp only [hsmall, ↓reduceIte] at hcal
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnM⟩
    exact hcal n hn1 (hnM.trans (Nat.div_le_self X 2))
  have hsum_eq : ∑ n ∈ Finset.Icc 1 M, (f n - g n) * eC (α * (n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 M, f n * eC (α * (n : ℝ)) := by
    refine Finset.sum_congr rfl fun n hn => by rw [hg0 n hn, sub_zero]
  rw [hsum_eq]
  -- Dirichlet approximation with R = Y^(1/4), Q = ⌊M / R⌋₊
  set R : ℝ := Y ^ (1 / 4 : ℝ)
  have hR_ge2 : 2 ≤ R := by
    dsimp only [R]
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ Y := by norm_num; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    exact h2
  have hR_pos : 0 < R := by linarith
  have hY_le_logX : Y ≤ Real.log (X : ℝ) := by
    dsimp only [Y, calY]
    have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by linarith
    calc (Real.log (X : ℝ)) ^ (1 / 1000000 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by norm_num)
      _ = Real.log (X : ℝ) := Real.rpow_one _
  have hR_le_Y : R ≤ Y := by
    dsimp only [R]
    calc Y ^ (1 / 4 : ℝ) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = Y := Real.rpow_one _
  have hRsq_le_M : R ^ 2 ≤ (M : ℝ) / 4 := by
    have hlog_le_sqrt : Real.log (X : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      -- log u = 4 * log (u^(1/4)) ≤ 4 * u^(1/4)? Better: log(u^(1/4)) ≤ u^(1/4)/4 for large u;
      -- actually log (X^(1/8)) ≤ X^(1/8) gives log X ≤ 8 * X^(1/8) ≤ X^(1/4) for X ≥ 8^8!
      have h1 : Real.log ((X : ℝ) ^ (1 / 8 : ℝ)) ≤ (X : ℝ) ^ (1 / 8 : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos _)).trans (by linarith)
      rw [Real.log_rpow hX_pos] at h1
      have h8 : (8 : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by
        have hX8 : (8 : ℝ) ^ (8 : ℝ) ≤ (X : ℝ) := by
          have : (8 : ℝ) ^ (8 : ℝ) ≤ Real.exp (Real.exp 20000000) := by
            have h20 : (20 : ℝ) ≤ Real.exp 20000000 :=
              (by norm_num : (20 : ℝ) ≤ 20000000 + 1).trans (Real.add_one_le_exp 20000000)
            have h18 : (8 : ℝ) ^ (8 : ℝ) ≤ Real.exp 20 := by
              norm_num
              have h5 : (20 : ℝ) ^ 4 / 24 ≤ Real.exp 20 := by
                have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 20) 5
                simp [Finset.sum_range_succ, Nat.factorial] at this
                linarith
              -- 8^8 = 16777216; use 10 terms or 2^24 < e^20 since e^1 > 2.7 ⇒ e^20 > 2.7^20 > 4*10^8!
              have he2 : (2.5 : ℝ) ≤ Real.exp 1 := by
                have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
                simp [Finset.sum_range_succ, Nat.factorial] at this
                linarith
              have he20 : (2.5 : ℝ) ^ 20 ≤ Real.exp 20 := by
                calc (2.5 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) he2 20
                  _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
              norm_num at he20
              linarith
            exact h18.trans (Real.exp_le_exp.mpr h20)
          exact this.trans hX_big
        have hpow := Real.rpow_le_rpow (by positivity) hX8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rwa [← Real.rpow_mul (by norm_num), show (8 : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at hpow
      have hmul : (X : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) = (X : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ)]
    have hR_le_X14 : R ≤ (X : ℝ) ^ (1 / 4 : ℝ) := hR_le_Y.trans (hY_le_logX.trans hlog_le_sqrt)
    have hRsq_le_X12 : R ^ 2 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      rw [← hsq]
      exact pow_le_pow_left₀ hR_pos.le hR_le_X14 2
    have hX12_le : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (X : ℝ) / 12 := by
      have h144 : (144 : ℝ) ≤ (X : ℝ) := by
        have h1 : (144 : ℝ) ≤ Real.exp 20000000 :=
          (by norm_num : (144 : ℝ) ≤ 20000000 + 1).trans (Real.add_one_le_exp 20000000)
        have h2 : Real.exp 20000000 ≤ Real.exp (Real.exp 20000000) :=
          (by linarith : Real.exp 20000000 ≤ Real.exp 20000000 + 1).trans (Real.add_one_le_exp _)
        linarith
      have hsqrt : (12 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hX_pos.le]
        have h12sq : (12 : ℝ) ^ 2 = 144 := by norm_num
        linarith
      have hmul : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hX_pos (1 / 2 : ℝ)]
    linarith
  set Q : ℕ := ⌊(M : ℝ) / R⌋₊
  have hQ_ge_R : R ≤ (Q : ℝ) := by
    have h1 : 2 * R ≤ (M : ℝ) / R := by
      rw [le_div_iff₀ hR_pos]
      nlinarith
    have h2 : (M : ℝ) / R < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hQ_pos : 1 ≤ Q := by
    have : (1 : ℝ) < (Q : ℝ) := by linarith
    exact_mod_cast this.le
  have hQ_le : (Q : ℝ) ≤ (M : ℝ) / R := Nat.floor_le (by positivity)
  have hQ_ge_half : (M : ℝ) / (2 * R) ≤ (Q : ℝ) := by
    have h1 : (M : ℝ) / R < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ (M : ℝ) / R := by rw [le_div_iff₀ hR_pos]; nlinarith
    have hdiv2 : (M : ℝ) / (2 * R) = ((M : ℝ) / R) / 2 := by ring
    linarith
  obtain ⟨q, a, hq1, hqQ, hcop, happrox⟩ := dirichlet_approx α hQ_pos
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  by_cases hminor : R ≤ (q : ℝ)
  · -- Minor arc: apply MvMinorArcHyp directly
    have hq_le_MR : (q : ℝ) ≤ (M : ℝ) / R := (Nat.cast_le.mpr hqQ).trans hQ_le
    have happrox_sq : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
      refine happrox.trans ?_
      rw [sq]
      exact one_div_le_one_div_of_le (mul_pos hqpos hqpos)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hqQ) hqpos.le)
    have hmv_bd := hMv M hMmv f hf hf1 α a q R (by linarith) hminor hq_le_MR hcop happrox_sq
    have hR_pow : R ^ (-cmv) ≤ (Real.log (M : ℝ)) ^ (-c₀) := by
      have hR_eq : R ^ (-cmv) = (Real.log (X : ℝ)) ^ (-(cmv / 4000000)) := by
        dsimp only [R, Y, calY]
        rw [← Real.rpow_mul hlogX_pos.le, ← Real.rpow_mul hlogX_pos.le]
        congr 1; ring
      rw [hR_eq]
      have h1 : (Real.log (X : ℝ)) ^ (-(cmv / 4000000)) ≤ (Real.log (M : ℝ)) ^ (-(cmv / 4000000)) := by
        rw [Real.rpow_neg hlogX_pos.le, Real.rpow_neg hlogM_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hlogM_pos _)
          (Real.rpow_le_rpow hlogM_pos.le hlogM_le_logX (by positivity))
      have h2 : (Real.log (M : ℝ)) ^ (-(cmv / 4000000)) ≤ (Real.log (M : ℝ)) ^ (-c₀) :=
        Real.rpow_le_rpow_of_exponent_le hlogM_gt1.le (by linarith [min_le_left (cmv / 4000000) (min cmv (3 / 4000000 : ℝ))])
      exact h1.trans h2
    have hlog_pow : (Real.log (M : ℝ)) ^ (-cmv) ≤ (Real.log (M : ℝ)) ^ (-c₀) :=
      Real.rpow_le_rpow_of_exponent_le hlogM_gt1.le
        (by
          have hc : c₀ ≤ cmv :=
            (min_le_right (cmv / 4000000) (min cmv (3 / 4000000 : ℝ))).trans (min_le_left _ _)
          linarith)
    calc ‖∑ n ∈ Finset.Icc 1 M, f n * eC (α * (n : ℝ))‖
        ≤ (M : ℝ) * Cmv * (R ^ (-cmv) + (Real.log (M : ℝ)) ^ (-cmv)) := hmv_bd
      _ ≤ (M : ℝ) * Cmv * ((Real.log (M : ℝ)) ^ (-c₀) + (Real.log (M : ℝ)) ^ (-c₀)) := by gcongr
      _ = (M : ℝ) * (2 * Cmv) * (Real.log (M : ℝ)) ^ (-c₀) := by ring
      _ ≤ (M : ℝ) * C₀ * (Real.log (M : ℝ)) ^ (-c₀) := by
          gcongr; exact (by linarith : 2 * Cmv ≤ 4 * Cmv).trans (le_max_left _ _)
  · -- Major arc: q < R, |β| ≤ 2 R / (q M); split into q APs and apply Abel + calSmall
    have hq_lt_R : (q : ℝ) < R := lt_of_not_ge hminor
    set β : ℝ := α - (a : ℝ) / (q : ℝ)
    have hβ_le : |β| ≤ 2 * R / ((q : ℝ) * (M : ℝ)) := by
      have h1 : 1 / ((q : ℝ) * (Q : ℝ)) ≤ 2 * R / ((q : ℝ) * (M : ℝ)) := by
        have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
        rw [div_le_div_iff₀ (mul_pos hqpos hQposR) (mul_pos hqpos hM_pos)]
        have h2 : (M : ℝ) ≤ 2 * R * (Q : ℝ) := by
          have := mul_le_mul_of_nonneg_left hQ_ge_half (by positivity : (0 : ℝ) ≤ 2 * R)
          have hne : (2 * R : ℝ) ≠ 0 := by positivity
          have heq : 2 * R * ((M : ℝ) / (2 * R)) = (M : ℝ) := by field_simp [hne]
          linarith
        nlinarith
      exact happrox.trans h1
    rw [sum_Icc_eq_sum_mod_ap q M hq1]
    have hterm_ap : ∀ r ∈ Finset.Icc 1 q,
        ‖∑ i ∈ Finset.range (if r ≤ M then (M - r) / q + 1 else 0),
            f (r + i * q) * eC (α * ((r + i * q : ℕ) : ℝ))‖ ≤
          ((X : ℝ) / Y) * (1 + 4 * Real.pi * R / (q : ℝ)) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      split_ifs with hrM
      · set k : ℕ := (M - r) / q + 1
        -- Factor out constant phase eC ((a / q) * r)
        have hphase : ∀ i : ℕ,
            eC (α * ((r + i * q : ℕ) : ℝ)) =
              eC (((a : ℝ) / (q : ℝ)) * (r : ℝ)) * eC4 (β * ((r + i * q : ℕ) : ℝ)) := by
          intro i
          rw [← eC4_eq_eC (α * _), ← eC4_eq_eC (((a : ℝ) / (q : ℝ)) * (r : ℝ)), ← eC4_add]
          have harg : α * ((r + i * q : ℕ) : ℝ) =
              (((a : ℝ) / (q : ℝ)) * (r : ℝ) + β * ((r + i * q : ℕ) : ℝ)) + ((a * (i : ℤ) : ℤ) : ℝ) := by
            dsimp only [β]; push_cast; field_simp [hqpos.ne']; ring
          rw [harg, eC4_periodic_int]
        have hpull : ∑ i ∈ Finset.range k, f (r + i * q) * eC (α * ((r + i * q : ℕ) : ℝ)) =
            eC (((a : ℝ) / (q : ℝ)) * (r : ℝ)) *
              ∑ i ∈ Finset.range k, f (r + i * q) * eC4 (β * ((r + i * q : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [hphase i]; ring
        rw [hpull, norm_mul, ← eC4_eq_eC, norm_eC4, one_mul]
        have hinit : ∀ m, 1 ≤ m → m ≤ k → ‖∑ i ∈ Finset.range m, f (r + i * q)‖ ≤ (X : ℝ) / Y := by
          intro m hm1 hmk
          have hbound : r + (m - 1) * q ≤ X := by
            have h1 : m - 1 ≤ (M - r) / q := by dsimp only [k] at hmk; omega
            have h2 : (m - 1) * q ≤ M - r := (Nat.mul_le_mul_right q h1).trans (Nat.div_mul_le_self _ q)
            have h3 : M ≤ X := Nat.div_le_self X 2
            omega
          exact hsmall r q m hr1 hq1 hm1 hbound
        have habel := norm_sum_mul_le_of_init_range (fun i => f (r + i * q))
          (fun i => eC4 (β * ((r + i * q : ℕ) : ℝ))) k (by positivity) hinit
        have hk_ne : k ≠ 0 := Nat.succ_ne_zero _
        simp only [hk_ne, ↓reduceIte] at habel
        refine habel.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [norm_eC4]
        have hstep : ∀ m ∈ Finset.range (k - 1),
            ‖eC4 (β * ((r + m * q : ℕ) : ℝ)) - eC4 (β * ((r + (m + 1) * q : ℕ) : ℝ))‖ ≤
              2 * Real.pi * |β| * (q : ℝ) := by
          intro m _
          refine (norm_eC4_sub_le _ _).trans ?_
          have hdiff : β * ((r + m * q : ℕ) : ℝ) - β * ((r + (m + 1) * q : ℕ) : ℝ) =
              -(β * (q : ℝ)) := by push_cast; ring
          rw [hdiff, abs_neg, abs_mul, abs_of_pos hqpos]
          linarith
        have hsum_step : ∑ m ∈ Finset.range (k - 1),
            ‖eC4 (β * ((r + m * q : ℕ) : ℝ)) - eC4 (β * ((r + (m + 1) * q : ℕ) : ℝ))‖ ≤
              4 * Real.pi * R / (q : ℝ) := by
          have hk1_le : ((k - 1 : ℕ) : ℝ) * (q : ℝ) ≤ (M : ℝ) := by
            have h1 : (k - 1) * q ≤ M := by
              have h2 : k - 1 = (M - r) / q := Nat.add_sub_cancel _ 1
              rw [h2]; exact (Nat.div_mul_le_self (M - r) q).trans (Nat.sub_le M r)
            exact_mod_cast h1
          have h1 : |β| * (((k - 1 : ℕ) : ℝ) * (q : ℝ)) ≤
              (2 * R / ((q : ℝ) * (M : ℝ))) * (M : ℝ) :=
            mul_le_mul hβ_le hk1_le (by positivity) (by positivity)
          calc ∑ m ∈ Finset.range (k - 1),
                ‖eC4 (β * ((r + m * q : ℕ) : ℝ)) - eC4 (β * ((r + (m + 1) * q : ℕ) : ℝ))‖
              ≤ ∑ _m ∈ Finset.range (k - 1), (2 * Real.pi * |β| * (q : ℝ)) := Finset.sum_le_sum hstep
            _ = ((k - 1 : ℕ) : ℝ) * (2 * Real.pi * |β| * (q : ℝ)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ = (2 * Real.pi) * (|β| * (((k - 1 : ℕ) : ℝ) * (q : ℝ))) := by ring
            _ ≤ (2 * Real.pi) * ((2 * R / ((q : ℝ) * (M : ℝ))) * (M : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 4 * Real.pi * R / (q : ℝ) := by field_simp [hqpos.ne', hM_pos.ne']; ring
        linarith
      · simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
        positivity
    have hsum_q : ‖∑ r ∈ Finset.Icc 1 q,
        ∑ i ∈ Finset.range (if r ≤ M then (M - r) / q + 1 else 0),
          f (r + i * q) * eC (α * ((r + i * q : ℕ) : ℝ))‖ ≤
        ((X : ℝ) / Y) * (R * (1 + 4 * Real.pi)) := by
      calc ‖∑ r ∈ Finset.Icc 1 q, _‖
          ≤ ∑ r ∈ Finset.Icc 1 q, ‖∑ i ∈ Finset.range _, _‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ Finset.Icc 1 q, (((X : ℝ) / Y) * (1 + 4 * Real.pi * R / (q : ℝ))) :=
            Finset.sum_le_sum hterm_ap
        _ = (q : ℝ) * (((X : ℝ) / Y) * (1 + 4 * Real.pi * R / (q : ℝ))) := by
            simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        _ = ((X : ℝ) / Y) * ((q : ℝ) + 4 * Real.pi * R) := by
            field_simp [hqpos.ne']
        _ ≤ ((X : ℝ) / Y) * (R + 4 * Real.pi * R) := by gcongr
        _ = ((X : ℝ) / Y) * (R * (1 + 4 * Real.pi)) := by ring
    -- Convert (X / Y) * R = X * Y^(-3/4) ≤ 3 M * (log M)^(-c₀)
    have hY34 : R / Y ≤ (Real.log (M : ℝ)) ^ (-c₀) := by
      have hRY : R / Y = (Real.log (X : ℝ)) ^ (-(3 / 4000000 : ℝ)) := by
        dsimp only [R]
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hY_pos]
        dsimp only [Y, calY]
        rw [← Real.rpow_mul hlogX_pos.le]
        congr 1; ring
      rw [hRY]
      have h1 : (Real.log (X : ℝ)) ^ (-(3 / 4000000 : ℝ)) ≤
          (Real.log (M : ℝ)) ^ (-(3 / 4000000 : ℝ)) := by
        rw [Real.rpow_neg hlogX_pos.le, Real.rpow_neg hlogM_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hlogM_pos _)
          (Real.rpow_le_rpow hlogM_pos.le hlogM_le_logX (by norm_num))
      have h2 : (Real.log (M : ℝ)) ^ (-(3 / 4000000 : ℝ)) ≤ (Real.log (M : ℝ)) ^ (-c₀) :=
        Real.rpow_le_rpow_of_exponent_le hlogM_gt1.le
          (by
            have hc : c₀ ≤ (3 / 4000000 : ℝ) :=
              (min_le_right (cmv / 4000000) (min cmv (3 / 4000000 : ℝ))).trans (min_le_right _ _)
            linarith)
      exact h1.trans h2
    calc ‖∑ r ∈ Finset.Icc 1 q, _‖
        ≤ ((X : ℝ) / Y) * (R * (1 + 4 * Real.pi)) := hsum_q
      _ = (X : ℝ) * (1 + 4 * Real.pi) * (R / Y) := by ring
      _ ≤ (3 * (M : ℝ)) * (1 + 4 * Real.pi) * (Real.log (M : ℝ)) ^ (-c₀) := by
          have hX3M : (X : ℝ) ≤ 3 * (M : ℝ) := by linarith
          have hpi : 0 ≤ 1 + 4 * Real.pi := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_right hX3M hpi) hY34 (by positivity) (by positivity)
      _ = (M : ℝ) * (3 * (1 + 4 * Real.pi)) * (Real.log (M : ℝ)) ^ (-c₀) := by ring
      _ ≤ (M : ℝ) * C₀ * (Real.log (M : ℝ)) ^ (-c₀) := by
          gcongr
          exact (by linarith [Real.pi_pos] : 3 * (1 + 4 * Real.pi) ≤ 100 * (1 + 4 * Real.pi)).trans
            (le_max_right _ _)

/-- Branch 2 (`¬ calSmall X f`) on minor arcs (`q₀ ≥ Y^(1/2)`): applies `MvMinorArcHyp` to
both `f` and `calModelMult` (`g = b * g₁`). -/
lemma cal_nonsmall_minor_arc_bound (hMV : MvMinorArcHyp) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ f g : ℕ → ℂ, IsBoundedMult f → f 1 = 1 → ¬ calSmall X f → calModel X f g →
        ∀ (α : ℝ) (a₀ : ℤ) (q₀ : ℕ),
          (calY X) ^ (1 / 2 : ℝ) ≤ (q₀ : ℝ) →
          (q₀ : ℝ) ≤ ((X / 2 : ℕ) : ℝ) / (calY X) ^ (1 / 2 : ℝ) →
          Nat.Coprime a₀.natAbs q₀ →
          |α - (a₀ : ℝ) / (q₀ : ℝ)| ≤ 1 / ((q₀ : ℝ) ^ 2) →
          ‖∑ n ∈ Finset.Icc 1 (X / 2), (f n - g n) * eC (α * (n : ℝ))‖ ≤
            ((X / 2 : ℕ) : ℝ) * C * (Real.log ((X / 2 : ℕ) : ℝ)) ^ (-c) := by
  obtain ⟨Cmv, cmv, hCmv_pos, hcmv_pos, Mmv, hMv⟩ := hMV
  let c₀ : ℝ := min (cmv / 2000000) cmv
  have hc0_pos : 0 < c₀ := lt_min (by positivity) hcmv_pos
  let X₀ : ℕ := max (2 * Mmv + 100) (⌈Real.exp (Real.exp 20000000)⌉₊ + 100)
  refine ⟨4 * Cmv, c₀, by positivity, hc0_pos, X₀, by omega,
    fun X hX f g hf hf1 hnsmall hcal α a₀ q₀ hq_lo hq_hi hcop happrox => ?_⟩
  set M : ℕ := X / 2
  have hMmv : Mmv ≤ M := by have := (le_max_left _ _).trans hX; omega
  have hX_big : Real.exp (Real.exp 20000000) ≤ (X : ℝ) := by
    have h1 : ⌈Real.exp (Real.exp 20000000)⌉₊ ≤ X := by
      have := (le_max_right _ _).trans hX; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX_big
  have hM_ge_X3 : (X : ℝ) / 3 ≤ (M : ℝ) := by
    have hX100 : 100 ≤ X := by have := (le_max_left _ _).trans hX; omega
    have h1 : X ≤ 3 * M := by omega
    have h2 : (X : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast h1
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_le_X : (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X 2
  have hlogX_ge : Real.exp 20000000 ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le hX_pos).mpr hX_big
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge
  have hlogM_gt1 : 1 < Real.log (M : ℝ) := by
    have h1 : Real.log 3 ≤ 2 := by
      have : (3 : ℝ) ≤ Real.exp 2 := (by norm_num : (3 : ℝ) ≤ 2 + 1).trans (Real.add_one_le_exp 2)
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
    have h2 : (10 : ℝ) ≤ Real.exp 20000000 :=
      (by norm_num : (10 : ℝ) ≤ 20000000 + 1).trans (Real.add_one_le_exp 20000000)
    have hdiv : Real.log (X : ℝ) - Real.log 3 = Real.log ((X : ℝ) / 3) :=
      (Real.log_div hX_pos.ne' (by norm_num)).symm
    have hle := Real.log_le_log (by positivity : (0 : ℝ) < (X : ℝ) / 3) hM_ge_X3
    linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hlogM_le_logX : Real.log (M : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hM_pos hM_le_X
  set R : ℝ := (calY X) ^ (1 / 2 : ℝ)
  have hY_ge_e20 : Real.exp 20 ≤ calY X := by
    unfold calY
    have h1 := Real.rpow_le_rpow (Real.exp_pos _).le hlogX_ge (by norm_num : (0 : ℝ) ≤ 1 / 1000000)
    rw [← Real.exp_mul] at h1; norm_num at h1; exact h1
  have hR_ge1 : 1 ≤ R := Real.one_le_rpow
    ((by norm_num : (1 : ℝ) ≤ 20 + 1).trans ((Real.add_one_le_exp 20).trans hY_ge_e20)) (by norm_num)
  -- Unpack calModel in the ¬ calSmall branch
  unfold calModel at hcal
  simp only [hnsmall, ↓reduceIte] at hcal
  rcases hcal with ⟨q, χ, s, t, _, _, _, _, _, _, hg_eq⟩
  have hg_sum : ∑ n ∈ Finset.Icc 1 M, g n * eC (α * (n : ℝ)) =
      calB X f q χ t * ∑ n ∈ Finset.Icc 1 M, calModelMult X f q χ t n * eC (α * (n : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnM⟩
    rw [calModel_eq_b_mul_mult hg_eq hn1 (hnM.trans (Nat.div_le_self X 2))]
    ring
  have hsplit : ∑ n ∈ Finset.Icc 1 M, (f n - g n) * eC (α * (n : ℝ)) =
      (∑ n ∈ Finset.Icc 1 M, f n * eC (α * (n : ℝ))) -
      calB X f q χ t * (∑ n ∈ Finset.Icc 1 M, calModelMult X f q χ t n * eC (α * (n : ℝ))) := by
    rw [← hg_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit]
  have hf_bd := hMv M hMmv f hf hf1 α a₀ q₀ R hR_ge1 hq_lo hq_hi hcop happrox
  have hg1_bd := hMv M hMmv (calModelMult X f q χ t) (isBoundedMult_calModelMult X hf q χ t)
    (calModelMult_one X hf1 q χ t) α a₀ q₀ R hR_ge1 hq_lo hq_hi hcop happrox
  have hb_le : ‖calB X f q χ t‖ ≤ 1 := norm_calB_le_one (by omega) hf χ t
  have hR_pow : R ^ (-cmv) ≤ (Real.log (M : ℝ)) ^ (-c₀) := by
    have hR_eq : R ^ (-cmv) = (Real.log (X : ℝ)) ^ (-(cmv / 2000000)) := by
      dsimp only [R, calY]
      rw [← Real.rpow_mul hlogX_pos.le, ← Real.rpow_mul hlogX_pos.le]
      congr 1; ring
    rw [hR_eq]
    have h1 : (Real.log (X : ℝ)) ^ (-(cmv / 2000000)) ≤
        (Real.log (M : ℝ)) ^ (-(cmv / 2000000)) := by
      rw [Real.rpow_neg hlogX_pos.le, Real.rpow_neg hlogM_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlogM_pos _)
        (Real.rpow_le_rpow hlogM_pos.le hlogM_le_logX (by positivity))
    have h2 : (Real.log (M : ℝ)) ^ (-(cmv / 2000000)) ≤ (Real.log (M : ℝ)) ^ (-c₀) :=
      Real.rpow_le_rpow_of_exponent_le hlogM_gt1.le (by linarith [min_le_left (cmv / 2000000) cmv])
    exact h1.trans h2
  have hlog_pow : (Real.log (M : ℝ)) ^ (-cmv) ≤ (Real.log (M : ℝ)) ^ (-c₀) :=
    Real.rpow_le_rpow_of_exponent_le hlogM_gt1.le (by linarith [min_le_right (cmv / 2000000) cmv])
  calc ‖(∑ n ∈ Finset.Icc 1 M, f n * eC (α * (n : ℝ))) -
        calB X f q χ t * (∑ n ∈ Finset.Icc 1 M, calModelMult X f q χ t n * eC (α * (n : ℝ)))‖
      ≤ ‖∑ n ∈ Finset.Icc 1 M, f n * eC (α * (n : ℝ))‖ +
        ‖calB X f q χ t‖ * ‖∑ n ∈ Finset.Icc 1 M, calModelMult X f q χ t n * eC (α * (n : ℝ))‖ := by
        calc _ ≤ ‖∑ n ∈ Finset.Icc 1 M, f n * eC (α * (n : ℝ))‖ +
              ‖calB X f q χ t * ∑ n ∈ Finset.Icc 1 M, calModelMult X f q χ t n * eC (α * (n : ℝ))‖ :=
              norm_sub_le _ _
          _ = _ := by rw [norm_mul]
    _ ≤ (M : ℝ) * Cmv * (R ^ (-cmv) + (Real.log (M : ℝ)) ^ (-cmv)) +
        1 * ((M : ℝ) * Cmv * (R ^ (-cmv) + (Real.log (M : ℝ)) ^ (-cmv))) := by
        gcongr
    _ ≤ (M : ℝ) * Cmv * ((Real.log (M : ℝ)) ^ (-c₀) + (Real.log (M : ℝ)) ^ (-c₀)) +
        (M : ℝ) * Cmv * ((Real.log (M : ℝ)) ^ (-c₀) + (Real.log (M : ℝ)) ^ (-c₀)) := by
        rw [one_mul]; gcongr
    _ = (M : ℝ) * (4 * Cmv) * (Real.log (M : ℝ)) ^ (-c₀) := by ring

/-- Remaining Branch 2 major-arc obligation (`1 ≤ q₀ ≤ Y^(1/2) < 4 Y`, `|β| ≤ 2 Y / (q₀ M)`). -/
def CalNonsmallMajorHyp : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    ∀ f g : ℕ → ℂ, IsBoundedMult f → f 1 = 1 → ¬ calSmall X f → calModel X f g →
      ∀ (α : ℝ) (a₀ : ℤ) (q₀ : ℕ),
        1 ≤ q₀ → (q₀ : ℝ) < (calY X) ^ (1 / 2 : ℝ) →
        Nat.Coprime a₀.natAbs q₀ →
        |α - (a₀ : ℝ) / (q₀ : ℝ)| ≤ 2 * calY X / ((q₀ : ℝ) * ((X / 2 : ℕ) : ℝ)) →
        ‖∑ n ∈ Finset.Icc 1 (X / 2), (f n - g n) * eC (α * (n : ℝ))‖ ≤
          ((X / 2 : ℕ) : ℝ) * C * (Real.log ((X / 2 : ℕ) : ℝ)) ^ (-c)

/-- Combines Branch 1 (`small`), Branch 2 minor arcs, and Branch 2 major arcs into `CalFourierHyp`. -/
theorem calFourier_of_mv_and_major (hMV : MvMinorArcHyp) (hMaj : CalNonsmallMajorHyp) :
    CalFourierHyp := by
  obtain ⟨Cs, cs, hCs_pos, hcs_pos, Xs, hXs16, hSmall⟩ := cal_small_fourier_bound hMV
  obtain ⟨Cm, cm, hCm_pos, hcm_pos, Xm, hXm16, hMinor⟩ := cal_nonsmall_minor_arc_bound hMV
  obtain ⟨Cj, cj, hCj_pos, hcj_pos, Xj, hXj16, hMajor⟩ := hMaj
  let C₀ : ℝ := max Cs (max Cm Cj)
  let c₀ : ℝ := min cs (min cm cj)
  have hC0_pos : 0 < C₀ := lt_of_lt_of_le hCs_pos (le_max_left _ _)
  have hc0_pos : 0 < c₀ := lt_min hcs_pos (lt_min hcm_pos hcj_pos)
  let X₀ : ℕ := max (max Xs Xm) (max Xj (⌈Real.exp (Real.exp 20000000)⌉₊ + 100))
  refine ⟨C₀, c₀, hC0_pos, hc0_pos, X₀, by omega, fun X hX f g hf hf1 hcal α => ?_⟩
  set M : ℕ := X / 2
  have hXs : Xs ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXm : Xm ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXj : Xj ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX_big : Real.exp (Real.exp 20000000) ≤ (X : ℝ) := by
    have h1 : ⌈Real.exp (Real.exp 20000000)⌉₊ ≤ X := by
      have := (le_max_right _ _).trans ((le_max_right _ _).trans hX); omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX_big
  have hM_ge_X3 : (X : ℝ) / 3 ≤ (M : ℝ) := by
    have hX100 : 100 ≤ X := by have := (le_max_right _ _).trans ((le_max_right _ _).trans hX); omega
    have h1 : X ≤ 3 * M := by omega
    have h2 : (X : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast h1
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlogX_ge : Real.exp 20000000 ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le hX_pos).mpr hX_big
  have hlogM_gt1 : 1 < Real.log (M : ℝ) := by
    have h1 : Real.log 3 ≤ 2 := by
      have : (3 : ℝ) ≤ Real.exp 2 := (by norm_num : (3 : ℝ) ≤ 2 + 1).trans (Real.add_one_le_exp 2)
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
    have h2 : (10 : ℝ) ≤ Real.exp 20000000 :=
      (by norm_num : (10 : ℝ) ≤ 20000000 + 1).trans (Real.add_one_le_exp 20000000)
    have hdiv : Real.log (X : ℝ) - Real.log 3 = Real.log ((X : ℝ) / 3) :=
      (Real.log_div hX_pos.ne' (by norm_num)).symm
    have hle := Real.log_le_log (by positivity : (0 : ℝ) < (X : ℝ) / 3) hM_ge_X3
    linarith
  by_cases hsm : calSmall X f
  · have hb := hSmall X hXs f g hf hf1 hsm hcal α
    refine hb.trans ?_
    gcongr
    · exact le_max_left _ _
    · exact hlogM_gt1.le
    · exact min_le_left cs (min cm cj)
  · -- Dirichlet approximation with Q₂ = ⌊M / Y⌋₊
    set Y : ℝ := calY X
    have hY_ge_e20 : Real.exp 20 ≤ Y := by
      dsimp only [Y, calY]
      have h1 := Real.rpow_le_rpow (Real.exp_pos _).le hlogX_ge (by norm_num : (0 : ℝ) ≤ 1 / 1000000)
      rw [← Real.exp_mul] at h1; norm_num at h1; exact h1
    have hY_ge16 : 16 ≤ Y := by
      have : (16 : ℝ) ≤ Real.exp 20 := (by norm_num : (16 : ℝ) ≤ 20 + 1).trans (Real.add_one_le_exp 20)
      linarith
    have hY_pos : 0 < Y := by linarith
    have hY_le_M4 : 4 * Y ≤ (M : ℝ) := by
      have hY_le_log : Y ≤ Real.log (X : ℝ) := by
        dsimp only [Y, calY]
        calc (Real.log (X : ℝ)) ^ (1 / 1000000 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp 20000000]) (by norm_num)
          _ = Real.log (X : ℝ) := Real.rpow_one _
      have hlog_le : Real.log (X : ℝ) ≤ (X : ℝ) / 100 := by
        have h1 : Real.log ((X : ℝ) / 100) ≤ (X : ℝ) / 100 :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        have hlog100 : Real.log 100 ≤ 10 := by
          have : (100 : ℝ) ≤ Real.exp 10 := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 4
            simp [Finset.sum_range_succ, Nat.factorial] at this
            linarith
          exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
        -- Actually log(X/100) = log X - log 100, so log X ≤ X/100 + 10; use X/200!
        have h2 : Real.log ((X : ℝ) / 200) ≤ (X : ℝ) / 200 :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        rw [Real.log_div hX_pos.ne' (by norm_num)] at h2
        have hlog200 : Real.log 200 ≤ 10 := by
          have : (200 : ℝ) ≤ Real.exp 10 := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 5
            simp [Finset.sum_range_succ, Nat.factorial] at this
            linarith
          exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
        have hX2000 : (2000 : ℝ) ≤ (X : ℝ) := by
          have h1' : (2000 : ℝ) ≤ Real.exp 20000000 :=
            (by norm_num : (2000 : ℝ) ≤ 20000000 + 1).trans (Real.add_one_le_exp 20000000)
          have h2' : Real.exp 20000000 ≤ Real.exp (Real.exp 20000000) :=
            (by linarith : Real.exp 20000000 ≤ Real.exp 20000000 + 1).trans (Real.add_one_le_exp _)
          linarith
        linarith
      linarith
    set Q₂ : ℕ := ⌊(M : ℝ) / Y⌋₊
    have hQ2_ge2 : (2 : ℝ) ≤ (Q₂ : ℝ) := by
      have h1 : (4 : ℝ) ≤ (M : ℝ) / Y := by rw [le_div_iff₀ hY_pos]; linarith
      have h2 : (M : ℝ) / Y < (Q₂ : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hQ2_pos : 1 ≤ Q₂ := by
      have : (1 : ℝ) ≤ (Q₂ : ℝ) := by linarith
      exact_mod_cast this
    have hQ2_le : (Q₂ : ℝ) ≤ (M : ℝ) / Y := Nat.floor_le (by positivity)
    have hQ2_ge_half : (M : ℝ) / (2 * Y) ≤ (Q₂ : ℝ) := by
      have h1 : (4 : ℝ) ≤ (M : ℝ) / Y := by rw [le_div_iff₀ hY_pos]; linarith
      have h2 : (M : ℝ) / Y < (Q₂ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiv2 : (M : ℝ) / (2 * Y) = ((M : ℝ) / Y) / 2 := by ring
      linarith
    obtain ⟨q₀, a₀, hq1, hqQ2, hcop, happrox⟩ := dirichlet_approx α hQ2_pos
    have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq1
    by_cases hmin : Y ^ (1 / 2 : ℝ) ≤ (q₀ : ℝ)
    · have hq_hi : (q₀ : ℝ) ≤ (M : ℝ) / Y ^ (1 / 2 : ℝ) := by
        have hY12_le_Y : Y ^ (1 / 2 : ℝ) ≤ Y := by
          calc Y ^ (1 / 2 : ℝ) ≤ Y ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = Y := Real.rpow_one _
        calc (q₀ : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast hqQ2
          _ ≤ (M : ℝ) / Y := hQ2_le
          _ ≤ (M : ℝ) / Y ^ (1 / 2 : ℝ) :=
              div_le_div_of_nonneg_left hM_pos.le (by positivity) hY12_le_Y
      have happrox_sq : |α - (a₀ : ℝ) / (q₀ : ℝ)| ≤ 1 / ((q₀ : ℝ) ^ 2) := by
        refine happrox.trans ?_
        rw [sq]
        exact one_div_le_one_div_of_le (mul_pos hq0_pos hq0_pos)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hqQ2) hq0_pos.le)
      have hb := hMinor X hXm f g hf hf1 hsm hcal α a₀ q₀ hmin hq_hi hcop happrox_sq
      refine hb.trans ?_
      gcongr
      · exact (le_max_left Cm Cj).trans (le_max_right Cs _)
      · exact hlogM_gt1.le
      · exact (min_le_right cs _).trans (min_le_left cm cj)
    · have hq_lt : (q₀ : ℝ) < Y ^ (1 / 2 : ℝ) := lt_of_not_ge hmin
      have happrox_maj : |α - (a₀ : ℝ) / (q₀ : ℝ)| ≤ 2 * Y / ((q₀ : ℝ) * (M : ℝ)) := by
        refine happrox.trans ?_
        have hQ2posR : (0 : ℝ) < (Q₂ : ℝ) := by exact_mod_cast hQ2_pos
        rw [div_le_div_iff₀ (mul_pos hq0_pos hQ2posR) (mul_pos hq0_pos hM_pos)]
        have h2 : (M : ℝ) ≤ 2 * Y * (Q₂ : ℝ) := by
          have := mul_le_mul_of_nonneg_left hQ2_ge_half (by positivity : (0 : ℝ) ≤ 2 * Y)
          have hne : (2 * Y : ℝ) ≠ 0 := by positivity
          have heq : 2 * Y * ((M : ℝ) / (2 * Y)) = (M : ℝ) := by field_simp [hne]
          linarith
        nlinarith
      have hb := hMajor X hXj f g hf hf1 hsm hcal α a₀ q₀ hq1 hq_lt hcop happrox_maj
      refine hb.trans ?_
      gcongr
      · exact (le_max_right Cm Cj).trans (le_max_right Cs _)
      · exact hlogM_gt1.le
      · exact (min_le_right cs _).trans (min_le_right cm cj)

end

end Conjectures.Goldbach.Ogp07.L4
