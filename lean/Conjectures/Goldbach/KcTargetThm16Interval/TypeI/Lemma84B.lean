import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.TypeI.Lemma84A

namespace KcThm16.TypeI

open Finset Filter Topology ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

noncomputable section

/-! ### Step B: Discrete Abel summation uniform in `sigma in (0, 1]` -/

/-- Exact discrete Abel summation identity on `(y, M]`. -/
lemma abel_sum_Ioc (a w : ℕ → ℝ) (y M : ℕ) (hyM : y < M) :
    ∑ d ∈ Finset.Ioc y M, a d * w d =
      (∑ d ∈ Finset.Icc 1 M, a d) * w M -
      (∑ d ∈ Finset.Icc 1 y, a d) * w (y + 1) +
      ∑ u ∈ Finset.Icc (y + 1) (M - 1),
        (∑ d ∈ Finset.Icc 1 u, a d) * (w u - w (u + 1)) := by
  have hM : y + 1 ≤ M := hyM
  induction M, hM using Nat.le_induction with
  | base =>
    have hIoc : Finset.Ioc y (y + 1) = {y + 1} := by
      ext d; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    have hIcc_emp : Finset.Icc (y + 1) (y + 1 - 1) = ∅ := by
      ext u; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    have hsplit : Finset.Icc 1 (y + 1) = insert (y + 1) (Finset.Icc 1 y) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : y + 1 ∉ Finset.Icc 1 y := by simp
    rw [hIoc, Finset.sum_singleton, hIcc_emp, Finset.sum_empty, add_zero, hsplit,
      Finset.sum_insert hnot]
    ring
  | succ k hk ih =>
    have hIoc_split : Finset.Ioc y (k + 1) = insert (k + 1) (Finset.Ioc y k) := by
      ext d; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot_Ioc : k + 1 ∉ Finset.Ioc y k := by simp
    have hIcc_split : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_Icc : k + 1 ∉ Finset.Icc 1 k := by simp
    have hmid_split : Finset.Icc (y + 1) (k + 1 - 1) = insert k (Finset.Icc (y + 1) (k - 1)) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_mid : k ∉ Finset.Icc (y + 1) (k - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIoc_split, Finset.sum_insert hnot_Ioc, ih (by omega), hIcc_split, Finset.sum_insert hnot_Icc,
      hmid_split, Finset.sum_insert hnot_mid]
    ring

/-- Triangle-inequality form of discrete Abel summation for non-negative decreasing `w`. -/
lemma abel_sum_Ioc_abs_le (a w : ℕ → ℝ) (y M : ℕ) (hyM : y < M)
    (hwnn : ∀ u, 0 ≤ w u) (hanti : ∀ u ∈ Finset.Icc (y + 1) (M - 1), w (u + 1) ≤ w u) :
    |∑ d ∈ Finset.Ioc y M, a d * w d| ≤
      |∑ d ∈ Finset.Icc 1 M, a d| * w M +
      |∑ d ∈ Finset.Icc 1 y, a d| * w (y + 1) +
      ∑ u ∈ Finset.Icc (y + 1) (M - 1),
        |∑ d ∈ Finset.Icc 1 u, a d| * (w u - w (u + 1)) := by
  rw [abel_sum_Ioc a w y M hyM]
  have h1 : |(∑ d ∈ Finset.Icc 1 M, a d) * w M - (∑ d ∈ Finset.Icc 1 y, a d) * w (y + 1) +
      ∑ u ∈ Finset.Icc (y + 1) (M - 1), (∑ d ∈ Finset.Icc 1 u, a d) * (w u - w (u + 1))| ≤
      |(∑ d ∈ Finset.Icc 1 M, a d) * w M - (∑ d ∈ Finset.Icc 1 y, a d) * w (y + 1)| +
      |∑ u ∈ Finset.Icc (y + 1) (M - 1), (∑ d ∈ Finset.Icc 1 u, a d) * (w u - w (u + 1))| :=
    abs_add_le _ _
  have h2 : |(∑ d ∈ Finset.Icc 1 M, a d) * w M - (∑ d ∈ Finset.Icc 1 y, a d) * w (y + 1)| ≤
      |∑ d ∈ Finset.Icc 1 M, a d| * w M + |∑ d ∈ Finset.Icc 1 y, a d| * w (y + 1) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hwnn M), abs_of_nonneg (hwnn (y + 1))]
  have h3 : |∑ u ∈ Finset.Icc (y + 1) (M - 1), (∑ d ∈ Finset.Icc 1 u, a d) * (w u - w (u + 1))| ≤
      ∑ u ∈ Finset.Icc (y + 1) (M - 1), |∑ d ∈ Finset.Icc 1 u, a d| * (w u - w (u + 1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hanti u hu))]
  linarith

/-- Difference bound for `w(u) = u^(-(1 + sigma))` uniform in `sigma in (0, 1]`. -/
lemma rpow_diff_uniform {u : ℕ} (hu : 1 ≤ u) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    ((u + 1 : ℕ) : ℝ) ^ (-(1 + σ)) ≤ (u : ℝ) ^ (-(1 + σ)) ∧
    (u : ℝ) ^ (-(1 + σ)) - ((u + 1 : ℕ) : ℝ) ^ (-(1 + σ)) ≤ 2 * (u : ℝ) ^ (-2 : ℝ) := by
  have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
  constructor
  · exact Real.rpow_le_rpow_of_nonpos hu_pos (by exact_mod_cast Nat.le_succ u) (by linarith)
  · have hmvt := (mvt_rpow_step hu1 (show 0 < 1 + σ by linarith)).2
    have hmul : (u : ℝ) ^ (-(1 + σ)) - ((u : ℝ) + 1) ^ (-(1 + σ)) ≤
        (1 + σ) * (u : ℝ) ^ (-(1 + (1 + σ))) := by
      rwa [div_le_iff₀ (show 0 < 1 + σ by linarith), mul_comm] at hmvt
    have hpow : (u : ℝ) ^ (-(1 + (1 + σ))) ≤ (u : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [Nat.cast_add, Nat.cast_one]
    calc (u : ℝ) ^ (-(1 + σ)) - ((u : ℝ) + 1) ^ (-(1 + σ))
        ≤ (1 + σ) * (u : ℝ) ^ (-(1 + (1 + σ))) := hmul
      _ ≤ 2 * (u : ℝ) ^ (-2 : ℝ) :=
          mul_le_mul (by linarith) hpow (by positivity) (by norm_num)

/-- Difference bound for `w(u) = log u * u^(-(1 + sigma))` uniform in `sigma in (0, 1]` for `u >= 3`. -/
lemma log_rpow_diff_uniform {u : ℕ} (hu : 3 ≤ u) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    Real.log ((u + 1 : ℕ) : ℝ) * ((u + 1 : ℕ) : ℝ) ^ (-(1 + σ)) ≤
      Real.log (u : ℝ) * (u : ℝ) ^ (-(1 + σ)) ∧
    Real.log (u : ℝ) * (u : ℝ) ^ (-(1 + σ)) -
      Real.log ((u + 1 : ℕ) : ℝ) * ((u + 1 : ℕ) : ℝ) ^ (-(1 + σ)) ≤
      4 * Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ) := by
  have hu3 : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
  let g : ℝ → ℝ := fun x => Real.log x * x ^ (-(1 + σ))
  let g' : ℝ → ℝ := fun x => (1 - (1 + σ) * Real.log x) * x ^ (-(2 + σ))
  have hderiv : ∀ x ∈ Set.Icc (u : ℝ) ((u : ℝ) + 1), HasDerivAt g (g' x) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
    have h2 : HasDerivAt (fun y => y ^ (-(1 + σ))) (-(1 + σ) * x ^ (-(1 + σ) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [g']
    have hexp1 : x⁻¹ * x ^ (-(1 + σ)) = x ^ (-(2 + σ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx0]; congr 1; ring
    have hexp2 : -(1 + σ) - 1 = -(2 + σ) := by ring
    rw [hexp1, hexp2]; ring
  have hcont : ContinuousOn g (Set.Icc (u : ℝ) ((u : ℝ) + 1)) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g'
    (by linarith : (u : ℝ) < (u : ℝ) + 1) hcont
    (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
  have hdiff_eq : g (u : ℝ) - g ((u : ℝ) + 1) = -g' c := by
    have : (g ((u : ℝ) + 1) - g (u : ℝ)) / ((u : ℝ) + 1 - (u : ℝ)) = g' c := hslope.symm
    have hden : (u : ℝ) + 1 - (u : ℝ) = 1 := by ring
    rw [hden, div_one] at this
    linarith
  have hc3 : (3 : ℝ) ≤ c := by linarith [hc.1]
  have hc_pos : 0 < c := by linarith
  have hlog3_gt1 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogc_gt1 : 1 < Real.log c := hlog3_gt1.trans_le (Real.log_le_log (by norm_num) hc3)
  have hneg_g' : 0 ≤ -g' c := by
    dsimp only [g']
    have hfac : 0 ≤ (1 + σ) * Real.log c - 1 := by nlinarith
    have hrew : -((1 - (1 + σ) * Real.log c) * c ^ (-(2 + σ))) =
        ((1 + σ) * Real.log c - 1) * c ^ (-(2 + σ)) := by ring
    rw [hrew]
    exact mul_nonneg hfac (by positivity)
  rw [Nat.cast_add, Nat.cast_one]
  constructor
  · change g ((u : ℝ) + 1) ≤ g (u : ℝ)
    linarith
  · change g (u : ℝ) - g ((u : ℝ) + 1) ≤ 4 * Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ)
    rw [hdiff_eq]
    dsimp only [g']
    have hlogc_le : Real.log c ≤ 2 * Real.log (u : ℝ) := by
      have hcu2 : c ≤ (u : ℝ) ^ 2 := by nlinarith [hc.2]
      calc Real.log c ≤ Real.log ((u : ℝ) ^ 2) := Real.log_le_log hc_pos hcu2
        _ = 2 * Real.log (u : ℝ) := by rw [Real.log_pow]; norm_num
    have hcpow : c ^ (-(2 + σ)) ≤ (u : ℝ) ^ (-2 : ℝ) := by
      calc c ^ (-(2 + σ)) ≤ (u : ℝ) ^ (-(2 + σ)) :=
            Real.rpow_le_rpow_of_nonpos hu_pos hc.1.le (by linarith)
        _ ≤ (u : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hlog_u_nn : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by linarith)
    have hlin : (1 + σ) * Real.log c - 1 ≤ 4 * Real.log (u : ℝ) := by nlinarith
    have hrew : -((1 - (1 + σ) * Real.log c) * c ^ (-(2 + σ))) =
        ((1 + σ) * Real.log c - 1) * c ^ (-(2 + σ)) := by ring
    rw [hrew]
    exact mul_le_mul hlin hcpow (by positivity) (by linarith)

/-- Telescoping bound `sum_{u = y+1}^M u^(-11/10) <= 10 * y^(-1/10)`. -/
lemma sum_rpow_neg_110_le {y M : ℕ} (hy : 1 ≤ y) (hyM : y < M) :
    ∑ u ∈ Finset.Icc (y + 1) M, (u : ℝ) ^ (-(11 / 10 : ℝ)) ≤
      10 * (y : ℝ) ^ (-(1 / 10 : ℝ)) := by
  have hshift : Finset.Icc (y + 1) M = (Finset.Icc y (M - 1)).image (fun k => k + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; omega
  rw [hshift, Finset.sum_image (fun _ _ _ _ h => by omega)]
  have hstep : ∀ k ∈ Finset.Icc y (M - 1),
      ((k + 1 : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) ≤
        ((k : ℝ) ^ (-(1 / 10 : ℝ)) - ((k + 1 : ℕ) : ℝ) ^ (-(1 / 10 : ℝ))) / (1 / 10 : ℝ) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans hy (Finset.mem_Icc.mp hk).1)
    have hm := (mvt_rpow_step hk1 (show (0 : ℝ) < 1 / 10 by norm_num)).1
    rw [show -(1 + (1 / 10 : ℝ)) = -(11 / 10 : ℝ) by norm_num] at hm
    simpa only [Nat.cast_add, Nat.cast_one] using hm
  have hsum := Finset.sum_le_sum hstep
  have htele : ∑ k ∈ Finset.Icc y (M - 1),
      (((k : ℝ) ^ (-(1 / 10 : ℝ)) - ((k + 1 : ℕ) : ℝ) ^ (-(1 / 10 : ℝ))) / (1 / 10 : ℝ)) =
      10 * ((y : ℝ) ^ (-(1 / 10 : ℝ)) - (M : ℝ) ^ (-(1 / 10 : ℝ))) := by
    rw [← Finset.sum_div]
    have hIcc : Finset.Icc y (M - 1) = (Finset.range (M - y)).image (fun j => j + y) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨x - y, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
    have hts := Finset.sum_range_sub' (fun j : ℕ => ((j + y : ℕ) : ℝ) ^ (-(1 / 10 : ℝ))) (M - y)
    have hMy : M - y + y = M := by omega
    rw [hMy] at hts
    simp only [Nat.zero_add] at hts
    have hrew : ∑ x ∈ Finset.range (M - y),
        (((x + y : ℕ) : ℝ) ^ (-(1 / 10 : ℝ)) - ((x + y + 1 : ℕ) : ℝ) ^ (-(1 / 10 : ℝ))) =
        (y : ℝ) ^ (-(1 / 10 : ℝ)) - (M : ℝ) ^ (-(1 / 10 : ℝ)) := by
      rw [← hts]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 2; push_cast; ring
    rw [hrew]; ring
  rw [htele] at hsum
  have hMnn : 0 ≤ (M : ℝ) ^ (-(1 / 10 : ℝ)) := by positivity
  linarith

/-- Telescoping bound `sum_{u = y+1}^M (log u) * u^(-(1 + delta)) <= (delta * log y + 1) * y^(-delta) / delta^2`. -/
lemma sum_log_rpow_tail_le {y M : ℕ} (hy : 3 ≤ y) (hyM : y < M) {δ : ℝ} (hδ : 0 < δ) :
    ∑ u ∈ Finset.Icc (y + 1) M, Real.log (u : ℝ) * (u : ℝ) ^ (-(1 + δ)) ≤
      ((δ * Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ)) / δ ^ 2 := by
  have hshift : Finset.Icc (y + 1) M = (Finset.Icc y (M - 1)).image (fun k => k + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; omega
  rw [hshift, Finset.sum_image (fun _ _ _ _ h => by omega)]
  have hstep : ∀ k ∈ Finset.Icc y (M - 1),
      Real.log ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(1 + δ)) ≤
        ((δ * Real.log (k : ℝ) + 1) * (k : ℝ) ^ (-δ) -
          (δ * Real.log ((k + 1 : ℕ) : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) ^ (-δ)) / δ ^ 2 := by
    intro k hk
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans hy (Finset.mem_Icc.mp hk).1)
    simpa only [Nat.cast_add, Nat.cast_one] using (mvt_log_rpow_step hk3 hδ).1
  have hsum := Finset.sum_le_sum hstep
  have htele : ∑ k ∈ Finset.Icc y (M - 1),
      (((δ * Real.log (k : ℝ) + 1) * (k : ℝ) ^ (-δ) -
        (δ * Real.log ((k + 1 : ℕ) : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) ^ (-δ)) / δ ^ 2) =
      ((δ * Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ) -
        (δ * Real.log (M : ℝ) + 1) * (M : ℝ) ^ (-δ)) / δ ^ 2 := by
    rw [← Finset.sum_div]
    congr 1
    have hIcc : Finset.Icc y (M - 1) = (Finset.range (M - y)).image (fun j => j + y) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨x - y, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
    have hts := Finset.sum_range_sub'
      (fun j : ℕ => (δ * Real.log ((j + y : ℕ) : ℝ) + 1) * ((j + y : ℕ) : ℝ) ^ (-δ)) (M - y)
    have hMy : M - y + y = M := by omega
    rw [hMy] at hts
    simp only [Nat.zero_add] at hts
    rw [← hts]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcast : ((x + y + 1 : ℕ) : ℝ) = ((x + 1 + y : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
  rw [htele] at hsum
  have hMnn : 0 ≤ (δ * Real.log (M : ℝ) + 1) * (M : ℝ) ^ (-δ) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    exact mul_nonneg (by nlinarith [Real.log_nonneg hM1]) (by positivity)
  exact hsum.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- Step B: Uniform tail bound for both `sum_{d > y} fH(d) d^(-sigma)` and
    `sum_{d > y} fH(d) (log d) d^(-sigma)`, independent of `M` and `sigma in (0, 1]`. -/
theorem tail_fH_uniform (hQ7f : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) :
    ∃ B₁ B₂ : ℝ, 0 < B₁ ∧ 0 < B₂ ∧
      ∀ (N H Z y M : ℕ) (σ : ℝ),
        2 ≤ N → 1 ≤ H → H ≤ N ^ 2 → 8 ≤ Z →
        (N : ℝ) ^ ((1 : ℝ) / 20) ≤ (y : ℝ) → (100 : ℝ) ≤ (y : ℝ) →
        y < M → 0 < σ → σ ≤ 1 →
        let δ := (1 : ℝ) / (32 * Real.log (Z : ℝ))
        let err := B₁ * (y : ℝ) ^ (-(1 / 10 : ℝ)) +
          B₂ * (Real.log (Z : ℝ)) ^ 8 * (Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ)
        |∑ d ∈ Finset.Ioc y M, fH H Z d * (d : ℝ) ^ (-σ)| ≤
          |Mf H Z M| * (M : ℝ) ^ (-(1 + σ)) + err ∧
        |∑ d ∈ Finset.Ioc y M, fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ)| ≤
          |Mf H Z M| * (Real.log (M : ℝ) * (M : ℝ) ^ (-(1 + σ))) + err := by
  obtain ⟨C₁, K₁, hC₁, hK₁, hMf⟩ := Mf_bound_of_q7f hQ7f
  refine ⟨820 * C₁, 4100 * K₁, by positivity, by positivity, ?_⟩
  intro N H Z y M σ hN hH1 hHN2 hZ8 hyN hy100 hyM hσ0 hσ1
  dsimp only
  set δ : ℝ := 1 / (32 * Real.log (Z : ℝ))
  have hlogZ_gt2 : 2 < Real.log (Z : ℝ) := by
    have he2 : Real.exp 2 < 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have h2 : 2 < Real.log 8 := by
      rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) he2
    exact h2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hZ8))
  have hlogZ_pos : 0 < Real.log (Z : ℝ) := by linarith
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]
    rw [div_le_one (by positivity)]; linarith
  have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
  have hy3 : 3 ≤ y := by
    have : (3 : ℝ) ≤ (y : ℝ) := by linarith
    exact_mod_cast this
  have hlogy_gt1 : 1 < Real.log (y : ℝ) := by
    have h3 : 1 < Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    exact h3.trans_le (Real.log_le_log (by norm_num) (by linarith))
  -- Common bound on |Mf(u)| * (log u) * u^(-2) for all u >= y
  have hMf_simp : ∀ u : ℕ, y ≤ u →
      |Mf H Z u| ≤ C₁ * (u : ℝ) ^ ((85 : ℝ) / 100) +
        K₁ * (u : ℝ) * (Real.log (Z : ℝ)) ^ 6 * (u : ℝ) ^ (-δ) := by
    intro u hu
    have hu_r : (y : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
    have hb := hMf N H Z u hN hH1 hHN2 hZ8 (hyN.trans hu_r) (hy100.trans hu_r)
    have hrpow_eq : ((u : ℝ) ^ ((1 : ℝ) / 32)) ^ (-(1 / Real.log (Z : ℝ))) = (u : ℝ) ^ (-δ) := by
      rw [← Real.rpow_mul hu_pos.le]
      congr 1; dsimp only [δ]; ring
    rwa [hrpow_eq] at hb
  -- Bound on boundary term |Mf(y)| * (log y) / y
  have hbdry : |Mf H Z y| * (Real.log (y : ℝ) / (y : ℝ)) ≤
      20 * C₁ * (y : ℝ) ^ (-(1 / 10 : ℝ)) +
        K₁ * (Real.log (Z : ℝ)) ^ 8 * (Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ) := by
    have hMfy := hMf_simp y le_rfl
    have hlog_pow : Real.log (y : ℝ) ≤ 20 * (y : ℝ) ^ ((1 : ℝ) / 20) := by
      have h := Real.log_le_rpow_div hy_pos.le (show (0 : ℝ) < 1 / 20 by norm_num)
      linarith
    have h1 : C₁ * (y : ℝ) ^ ((85 : ℝ) / 100) * (Real.log (y : ℝ) / (y : ℝ)) ≤
        20 * C₁ * (y : ℝ) ^ (-(1 / 10 : ℝ)) := by
      calc C₁ * (y : ℝ) ^ ((85 : ℝ) / 100) * (Real.log (y : ℝ) / (y : ℝ))
          ≤ C₁ * (y : ℝ) ^ ((85 : ℝ) / 100) * ((20 * (y : ℝ) ^ ((1 : ℝ) / 20)) / (y : ℝ)) := by
            gcongr
        _ = 20 * C₁ * ((y : ℝ) ^ ((85 : ℝ) / 100) * (y : ℝ) ^ ((1 : ℝ) / 20) * (y : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; ring
        _ = 20 * C₁ * (y : ℝ) ^ (-(1 / 10 : ℝ)) := by
            rw [← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos]; norm_num
    have h2 : K₁ * (y : ℝ) * (Real.log (Z : ℝ)) ^ 6 * (y : ℝ) ^ (-δ) *
          (Real.log (y : ℝ) / (y : ℝ)) ≤
        K₁ * (Real.log (Z : ℝ)) ^ 8 * (Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ) := by
      have hcancel : K₁ * (y : ℝ) * (Real.log (Z : ℝ)) ^ 6 * (y : ℝ) ^ (-δ) *
            (Real.log (y : ℝ) / (y : ℝ)) =
          K₁ * (Real.log (Z : ℝ)) ^ 6 * Real.log (y : ℝ) * (y : ℝ) ^ (-δ) := by
        field_simp [hy_pos.ne']
      rw [hcancel]
      have hZ2 : (Real.log (Z : ℝ)) ^ 6 ≤ (Real.log (Z : ℝ)) ^ 8 := by
        have h1 : (1 : ℝ) ≤ (Real.log (Z : ℝ)) ^ 2 := by nlinarith
        nlinarith [pow_nonneg hlogZ_pos.le 6]
      have hly : Real.log (y : ℝ) ≤ Real.log (y : ℝ) + 1 := by linarith
      have hprod : (Real.log (Z : ℝ)) ^ 6 * Real.log (y : ℝ) ≤
          (Real.log (Z : ℝ)) ^ 8 * (Real.log (y : ℝ) + 1) :=
        mul_le_mul hZ2 hly (by linarith) (by positivity)
      calc K₁ * (Real.log (Z : ℝ)) ^ 6 * Real.log (y : ℝ) * (y : ℝ) ^ (-δ)
          = K₁ * ((Real.log (Z : ℝ)) ^ 6 * Real.log (y : ℝ)) * (y : ℝ) ^ (-δ) := by ring
        _ ≤ K₁ * ((Real.log (Z : ℝ)) ^ 8 * (Real.log (y : ℝ) + 1)) * (y : ℝ) ^ (-δ) := by gcongr
        _ = K₁ * (Real.log (Z : ℝ)) ^ 8 * (Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ) := by ring
    calc |Mf H Z y| * (Real.log (y : ℝ) / (y : ℝ))
        ≤ (C₁ * (y : ℝ) ^ ((85 : ℝ) / 100) +
            K₁ * (y : ℝ) * (Real.log (Z : ℝ)) ^ 6 * (y : ℝ) ^ (-δ)) *
            (Real.log (y : ℝ) / (y : ℝ)) :=
          mul_le_mul_of_nonneg_right hMfy (by positivity)
      _ = C₁ * (y : ℝ) ^ ((85 : ℝ) / 100) * (Real.log (y : ℝ) / (y : ℝ)) +
            K₁ * (y : ℝ) * (Real.log (Z : ℝ)) ^ 6 * (y : ℝ) ^ (-δ) *
              (Real.log (y : ℝ) / (y : ℝ)) := by ring
      _ ≤ _ := add_le_add h1 h2
  -- Bound on interior sum 4 * sum_{u = y+1}^{M-1} |Mf(u)| * (log u) * u^(-2)
  have hinter : 4 * ∑ u ∈ Finset.Icc (y + 1) (M - 1),
        |Mf H Z u| * (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ)) ≤
      800 * C₁ * (y : ℝ) ^ (-(1 / 10 : ℝ)) +
        4096 * K₁ * (Real.log (Z : ℝ)) ^ 8 * (Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ) := by
    have hterm : ∀ u ∈ Finset.Icc (y + 1) (M - 1),
        |Mf H Z u| * (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ)) ≤
          20 * C₁ * (u : ℝ) ^ (-(11 / 10 : ℝ)) +
          K₁ * (Real.log (Z : ℝ)) ^ 6 * (Real.log (u : ℝ) * (u : ℝ) ^ (-(1 + δ))) := by
      intro u hu
      have hu_ge : y ≤ u := by have := (Finset.mem_Icc.mp hu).1; omega
      have hu_pos : (0 : ℝ) < (u : ℝ) := by
        have : (y : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge
        linarith
      have hyu : (y : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr hu_ge
      have hlu_nn : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by linarith)
      have hMfu := hMf_simp u hu_ge
      have hlog_pow : Real.log (u : ℝ) ≤ 20 * (u : ℝ) ^ ((1 : ℝ) / 20) := by
        have h := Real.log_le_rpow_div hu_pos.le (show (0 : ℝ) < 1 / 20 by norm_num)
        linarith
      have h1 : C₁ * (u : ℝ) ^ ((85 : ℝ) / 100) * (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ)) ≤
          20 * C₁ * (u : ℝ) ^ (-(11 / 10 : ℝ)) := by
        calc C₁ * (u : ℝ) ^ ((85 : ℝ) / 100) * (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ))
            ≤ C₁ * (u : ℝ) ^ ((85 : ℝ) / 100) *
                ((20 * (u : ℝ) ^ ((1 : ℝ) / 20)) * (u : ℝ) ^ (-2 : ℝ)) := by gcongr
          _ = 20 * C₁ * ((u : ℝ) ^ ((85 : ℝ) / 100) * (u : ℝ) ^ ((1 : ℝ) / 20) * (u : ℝ) ^ (-2 : ℝ)) := by ring
          _ = 20 * C₁ * (u : ℝ) ^ (-(11 / 10 : ℝ)) := by
              rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]; norm_num
      have h2 : K₁ * (u : ℝ) * (Real.log (Z : ℝ)) ^ 6 * (u : ℝ) ^ (-δ) *
            (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ)) =
          K₁ * (Real.log (Z : ℝ)) ^ 6 * (Real.log (u : ℝ) * (u : ℝ) ^ (-(1 + δ))) := by
        have hexp : (u : ℝ) * (u : ℝ) ^ (-δ) * (u : ℝ) ^ (-2 : ℝ) = (u : ℝ) ^ (-(1 + δ)) := by
          conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (u : ℝ)]
          rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
          congr 1; ring
        calc K₁ * (u : ℝ) * (Real.log (Z : ℝ)) ^ 6 * (u : ℝ) ^ (-δ) *
              (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ))
            = K₁ * (Real.log (Z : ℝ)) ^ 6 * (Real.log (u : ℝ) * ((u : ℝ) * (u : ℝ) ^ (-δ) * (u : ℝ) ^ (-2 : ℝ))) := by ring
          _ = K₁ * (Real.log (Z : ℝ)) ^ 6 * (Real.log (u : ℝ) * (u : ℝ) ^ (-(1 + δ))) := by rw [hexp]
      calc |Mf H Z u| * (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ))
          ≤ (C₁ * (u : ℝ) ^ ((85 : ℝ) / 100) +
              K₁ * (u : ℝ) * (Real.log (Z : ℝ)) ^ 6 * (u : ℝ) ^ (-δ)) *
              (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hMfu (by positivity)
        _ = C₁ * (u : ℝ) ^ ((85 : ℝ) / 100) * (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ)) +
              K₁ * (u : ℝ) * (Real.log (Z : ℝ)) ^ 6 * (u : ℝ) ^ (-δ) *
                (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ)) := by ring
        _ ≤ _ := by linarith
    have hsum_le : ∑ u ∈ Finset.Icc (y + 1) (M - 1),
          |Mf H Z u| * (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ)) ≤
        20 * C₁ * ∑ u ∈ Finset.Icc (y + 1) (M - 1), (u : ℝ) ^ (-(11 / 10 : ℝ)) +
        K₁ * (Real.log (Z : ℝ)) ^ 6 *
          ∑ u ∈ Finset.Icc (y + 1) (M - 1), Real.log (u : ℝ) * (u : ℝ) ^ (-(1 + δ)) := by
      calc _ ≤ ∑ u ∈ Finset.Icc (y + 1) (M - 1),
            (20 * C₁ * (u : ℝ) ^ (-(11 / 10 : ℝ)) +
              K₁ * (Real.log (Z : ℝ)) ^ 6 * (Real.log (u : ℝ) * (u : ℝ) ^ (-(1 + δ)))) :=
            Finset.sum_le_sum hterm
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hs1 : ∑ u ∈ Finset.Icc (y + 1) (M - 1), (u : ℝ) ^ (-(11 / 10 : ℝ)) ≤
        10 * (y : ℝ) ^ (-(1 / 10 : ℝ)) := by
      by_cases hM2 : y < M - 1
      · exact sum_rpow_neg_110_le (by omega) hM2
      · have hemp : Finset.Icc (y + 1) (M - 1) = ∅ := by
          ext u; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty]; positivity
    have hs2 : ∑ u ∈ Finset.Icc (y + 1) (M - 1), Real.log (u : ℝ) * (u : ℝ) ^ (-(1 + δ)) ≤
        1024 * (Real.log (Z : ℝ)) ^ 2 * (Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ) := by
      by_cases hM2 : y < M - 1
      · have h := sum_log_rpow_tail_le hy3 hM2 hδ_pos
        have hinv : 1 / δ ^ 2 = 1024 * (Real.log (Z : ℝ)) ^ 2 := by
          dsimp only [δ]; field_simp [hlogZ_pos.ne']; ring
        have hlin : δ * Real.log (y : ℝ) + 1 ≤ Real.log (y : ℝ) + 1 := by
          nlinarith [hlogy_gt1]
        calc ∑ u ∈ Finset.Icc (y + 1) (M - 1), Real.log (u : ℝ) * (u : ℝ) ^ (-(1 + δ))
            ≤ ((δ * Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ)) / δ ^ 2 := h
          _ = (1 / δ ^ 2) * ((δ * Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ)) := by ring
          _ = 1024 * (Real.log (Z : ℝ)) ^ 2 * ((δ * Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ)) := by
              rw [hinv]
          _ ≤ 1024 * (Real.log (Z : ℝ)) ^ 2 * ((Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ)) := by
              gcongr
          _ = 1024 * (Real.log (Z : ℝ)) ^ 2 * (Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ) := by ring
      · have hemp : Finset.Icc (y + 1) (M - 1) = ∅ := by
          ext u; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty]; positivity
    have hcomb : 20 * C₁ * ∑ u ∈ Finset.Icc (y + 1) (M - 1), (u : ℝ) ^ (-(11 / 10 : ℝ)) +
          K₁ * (Real.log (Z : ℝ)) ^ 6 *
            ∑ u ∈ Finset.Icc (y + 1) (M - 1), Real.log (u : ℝ) * (u : ℝ) ^ (-(1 + δ)) ≤
        200 * C₁ * (y : ℝ) ^ (-(1 / 10 : ℝ)) +
          1024 * K₁ * (Real.log (Z : ℝ)) ^ 8 * (Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ) := by
      have ha : 20 * C₁ * ∑ u ∈ Finset.Icc (y + 1) (M - 1), (u : ℝ) ^ (-(11 / 10 : ℝ)) ≤
          200 * C₁ * (y : ℝ) ^ (-(1 / 10 : ℝ)) := by
        calc _ ≤ 20 * C₁ * (10 * (y : ℝ) ^ (-(1 / 10 : ℝ))) :=
              mul_le_mul_of_nonneg_left hs1 (by positivity)
          _ = _ := by ring
      have hb : K₁ * (Real.log (Z : ℝ)) ^ 6 *
            ∑ u ∈ Finset.Icc (y + 1) (M - 1), Real.log (u : ℝ) * (u : ℝ) ^ (-(1 + δ)) ≤
          1024 * K₁ * (Real.log (Z : ℝ)) ^ 8 * (Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ) := by
        calc _ ≤ K₁ * (Real.log (Z : ℝ)) ^ 6 *
                (1024 * (Real.log (Z : ℝ)) ^ 2 * (Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ)) :=
              mul_le_mul_of_nonneg_left hs2 (by positivity)
          _ = _ := by ring
      linarith
    linarith
  have hcombine : |Mf H Z y| * (Real.log (y : ℝ) / (y : ℝ)) +
      4 * ∑ u ∈ Finset.Icc (y + 1) (M - 1),
        |Mf H Z u| * (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ)) ≤
      820 * C₁ * (y : ℝ) ^ (-(1 / 10 : ℝ)) +
        4100 * K₁ * (Real.log (Z : ℝ)) ^ 8 * (Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ) := by
    have hnn : 0 ≤ K₁ * (Real.log (Z : ℝ)) ^ 8 * (Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ) := by
      positivity
    linarith
  -- Apply Abel summation to both weights
  constructor
  · let w₁ : ℕ → ℝ := fun u => (u : ℝ) ^ (-(1 + σ))
    have hrew : ∑ d ∈ Finset.Ioc y M, fH H Z d * (d : ℝ) ^ (-σ) =
        ∑ d ∈ Finset.Ioc y M, ((d : ℝ) * fH H Z d) * w₁ d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        have := (Finset.mem_Ioc.mp hd).1; exact_mod_cast (by omega : 0 < d)
      dsimp only [w₁]
      have hr : (d : ℝ) * (d : ℝ) ^ (-(1 + σ)) = (d : ℝ) ^ (-σ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hd_pos]; congr 1; ring
      calc fH H Z d * (d : ℝ) ^ (-σ)
          = fH H Z d * ((d : ℝ) * (d : ℝ) ^ (-(1 + σ))) := by rw [hr]
        _ = (d : ℝ) * fH H Z d * (d : ℝ) ^ (-(1 + σ)) := by ring
    rw [hrew]
    have hab := abel_sum_Ioc_abs_le (fun d => (d : ℝ) * fH H Z d) w₁ y M hyM
      (fun u => by dsimp only [w₁]; positivity)
      (fun u hu => (rpow_diff_uniform (by have := (Finset.mem_Icc.mp hu).1; omega) hσ0 hσ1).1)
    change |∑ d ∈ Finset.Ioc y M, ((d : ℝ) * fH H Z d) * w₁ d| ≤
      |Mf H Z M| * w₁ M + _
    have hw1_y : w₁ (y + 1) ≤ Real.log (y : ℝ) / (y : ℝ) := by
      dsimp only [w₁]
      have h1 : ((y + 1 : ℕ) : ℝ) ^ (-(1 + σ)) ≤ (y : ℝ) ^ (-1 : ℝ) := by
        calc ((y + 1 : ℕ) : ℝ) ^ (-(1 + σ))
            ≤ (y : ℝ) ^ (-(1 + σ)) :=
              Real.rpow_le_rpow_of_nonpos hy_pos (by exact_mod_cast Nat.le_succ y) (by linarith)
          _ ≤ (y : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [Real.rpow_neg_one] at h1
      calc ((y + 1 : ℕ) : ℝ) ^ (-(1 + σ)) ≤ 1 / (y : ℝ) := by simpa [one_div] using h1
        _ ≤ Real.log (y : ℝ) / (y : ℝ) := div_le_div_of_nonneg_right hlogy_gt1.le hy_pos.le
    have hw1_diff : ∑ u ∈ Finset.Icc (y + 1) (M - 1),
          |Mf H Z u| * (w₁ u - w₁ (u + 1)) ≤
        4 * ∑ u ∈ Finset.Icc (y + 1) (M - 1),
          |Mf H Z u| * (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      have hu_ge : y + 1 ≤ u := (Finset.mem_Icc.mp hu).1
      have hlu_gt1 : 1 < Real.log (u : ℝ) :=
        hlogy_gt1.trans_le (Real.log_le_log hy_pos (by exact_mod_cast (by omega : y ≤ u)))
      have hd := (rpow_diff_uniform (u := u) (by omega) hσ0 hσ1).2
      have hle : w₁ u - w₁ (u + 1) ≤ 4 * (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ)) := by
        dsimp only [w₁]
        have hu2nn : 0 ≤ (u : ℝ) ^ (-2 : ℝ) := by positivity
        nlinarith
      calc |Mf H Z u| * (w₁ u - w₁ (u + 1))
          ≤ |Mf H Z u| * (4 * (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hle (abs_nonneg _)
        _ = 4 * (|Mf H Z u| * (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ))) := by ring
    have hbd1 : |Mf H Z y| * w₁ (y + 1) ≤ |Mf H Z y| * (Real.log (y : ℝ) / (y : ℝ)) :=
      mul_le_mul_of_nonneg_left hw1_y (abs_nonneg _)
    change |∑ d ∈ Finset.Ioc y M, ((d : ℝ) * fH H Z d) * w₁ d| ≤
      |Mf H Z M| * w₁ M + |Mf H Z y| * w₁ (y + 1) +
        ∑ u ∈ Finset.Icc (y + 1) (M - 1), |Mf H Z u| * (w₁ u - w₁ (u + 1)) at hab
    linarith
  · let w₂ : ℕ → ℝ := fun u => Real.log (u : ℝ) * (u : ℝ) ^ (-(1 + σ))
    have hrew : ∑ d ∈ Finset.Ioc y M, fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ) =
        ∑ d ∈ Finset.Ioc y M, ((d : ℝ) * fH H Z d) * w₂ d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        have := (Finset.mem_Ioc.mp hd).1; exact_mod_cast (by omega : 0 < d)
      dsimp only [w₂]
      have hr : (d : ℝ) * (d : ℝ) ^ (-(1 + σ)) = (d : ℝ) ^ (-σ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hd_pos]; congr 1; ring
      calc fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ)
          = fH H Z d * Real.log (d : ℝ) * ((d : ℝ) * (d : ℝ) ^ (-(1 + σ))) := by rw [hr]
        _ = (d : ℝ) * fH H Z d * (Real.log (d : ℝ) * (d : ℝ) ^ (-(1 + σ))) := by ring
    rw [hrew]
    have hab := abel_sum_Ioc_abs_le (fun d => (d : ℝ) * fH H Z d) w₂ y M hyM
      (fun u => by
        dsimp only [w₂]
        by_cases hu0 : u = 0
        · subst hu0; simp
        · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ u))) (by positivity))
      (fun u hu => (log_rpow_diff_uniform (by have := (Finset.mem_Icc.mp hu).1; omega) hσ0 hσ1).1)
    have hw2_y : w₂ (y + 1) ≤ Real.log (y : ℝ) / (y : ℝ) := by
      dsimp only [w₂]
      have h1 := (log_rpow_diff_uniform hy3 hσ0 hσ1).1
      have h2 : Real.log (y : ℝ) * (y : ℝ) ^ (-(1 + σ)) ≤ Real.log (y : ℝ) / (y : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by linarith)
      exact h1.trans h2
    have hw2_diff : ∑ u ∈ Finset.Icc (y + 1) (M - 1),
          |Mf H Z u| * (w₂ u - w₂ (u + 1)) ≤
        4 * ∑ u ∈ Finset.Icc (y + 1) (M - 1),
          |Mf H Z u| * (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      have hd := (log_rpow_diff_uniform (u := u) (by have := (Finset.mem_Icc.mp hu).1; omega) hσ0 hσ1).2
      calc |Mf H Z u| * (w₂ u - w₂ (u + 1))
          ≤ |Mf H Z u| * (4 * Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hd (abs_nonneg _)
        _ = 4 * (|Mf H Z u| * (Real.log (u : ℝ) * (u : ℝ) ^ (-2 : ℝ))) := by ring
    have hbd2 : |Mf H Z y| * w₂ (y + 1) ≤ |Mf H Z y| * (Real.log (y : ℝ) / (y : ℝ)) :=
      mul_le_mul_of_nonneg_left hw2_y (abs_nonneg _)
    change |∑ d ∈ Finset.Ioc y M, ((d : ℝ) * fH H Z d) * w₂ d| ≤
      |Mf H Z M| * w₂ M + |Mf H Z y| * w₂ (y + 1) +
        ∑ u ∈ Finset.Icc (y + 1) (M - 1), |Mf H Z u| * (w₂ u - w₂ (u + 1)) at hab
    linarith


end

end KcThm16.TypeI
