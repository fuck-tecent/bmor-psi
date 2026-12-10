import Mathlib
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.AssemblyPrep
import Conjectures.Goldbach.KcOmegaVeryShortV2.TransferSub
import Conjectures.Goldbach.KcOmegaVeryShortV2.MertensGrh

/-!
# Main Term Evaluation for `KcOmegaVeryShortV2`

Proves:
1. `bsum_bounds_grh`: Mertens bounds on `bsum` and `betaZ` for `Z ∈ [L^(2B), exp(L/L2)]`
   and near-1 lower bound at `Z = Y_sm = X^(1 / (200 * L2))`.
2. `main_term_hit_eval`: Asymptotic evaluation of
   `S_hit = ∑_{m < N, Ω(m) = j, (sqfree → Squarefree m), hasHitPrime (L^B) Z' m} rfun N m`
   for `Z' ∈ [L^(2B), Y_sm]` via exact inclusion-exclusion, `KcOmegaSelbergDelangeCoeff`,
   and `grh_prime_count_vs_inv_log`.
-/

namespace KcOmegaVeryShortV2.MainTermHit

open Finset Real Filter Topology
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.MajorArcs
open KcOmegaVeryShortAsymptotic.Assembly
open KcOmegaVeryShortV2.TransferSub KcOmegaVeryShortV2.MertensGrh
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Definitions and elementary properties of `bsum`, `betaZ`, and `rfun` -/

/-- Mertens sum `bsum L B Z = ∑_{r ≤ Z, r prime, L^B < r} 1 / r`. -/
def bsumDef (L B Z : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (Nat.floor Z + 1),
    if Nat.Prime r ∧ L ^ B < (r : ℝ) ∧ (r : ℝ) ≤ Z then 1 / (r : ℝ) else 0

/-- Inclusion-exclusion factor `betaZ = 1 - (1 - bsum / L2)^(j - 1)`. -/
def betaZDef (j : ℕ) (L L2 B Z : ℝ) : ℝ :=
  1 - (1 - bsumDef L B Z / L2) ^ (j - 1)

lemma bsumDef_nonneg (L B Z : ℝ) : 0 ≤ bsumDef L B Z := by
  unfold bsumDef
  exact Finset.sum_nonneg fun r _ => by split_ifs <;> positivity

lemma bsumDef_mono {L B Z₁ Z₂ : ℝ} (hZ : Z₁ ≤ Z₂) :
    bsumDef L B Z₁ ≤ bsumDef L B Z₂ := by
  unfold bsumDef
  have hfl : Nat.floor Z₁ ≤ Nat.floor Z₂ := Nat.floor_mono hZ
  have hsub : Finset.range (Nat.floor Z₁ + 1) ⊆ Finset.range (Nat.floor Z₂ + 1) :=
    Finset.range_mono (by omega)
  calc ∑ r ∈ Finset.range (Nat.floor Z₁ + 1),
          (if Nat.Prime r ∧ L ^ B < (r : ℝ) ∧ (r : ℝ) ≤ Z₁ then 1 / (r : ℝ) else 0)
      ≤ ∑ r ∈ Finset.range (Nat.floor Z₁ + 1),
          (if Nat.Prime r ∧ L ^ B < (r : ℝ) ∧ (r : ℝ) ≤ Z₂ then 1 / (r : ℝ) else 0) := by
        refine Finset.sum_le_sum fun r _ => ?_
        by_cases h1 : Nat.Prime r ∧ L ^ B < (r : ℝ) ∧ (r : ℝ) ≤ Z₁
        · rw [if_pos h1, if_pos ⟨h1.1, h1.2.1, h1.2.2.trans hZ⟩]
        · rw [if_neg h1]; split_ifs <;> positivity
    _ ≤ ∑ r ∈ Finset.range (Nat.floor Z₂ + 1),
          (if Nat.Prime r ∧ L ^ B < (r : ℝ) ∧ (r : ℝ) ≤ Z₂ then 1 / (r : ℝ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity

lemma bsumDef_eq_Icc_sum {L B Z : ℝ} (hLB : 0 ≤ L ^ B) (hZ : L ^ B ≤ Z) :
    bsumDef L B Z =
      ∑ p ∈ (Finset.Icc (Nat.floor (L ^ B) + 1) (Nat.floor Z)).filter Nat.Prime, 1 / (p : ℝ) := by
  unfold bsumDef
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨_, hrp, hrLB, hrZ⟩
    have hlo : Nat.floor (L ^ B) + 1 ≤ r := by
      have := (Nat.floor_lt hLB).mpr hrLB; omega
    have hhi : r ≤ Nat.floor Z := Nat.le_floor hrZ
    exact ⟨⟨hlo, hhi⟩, hrp⟩
  · rintro ⟨⟨hlo, hhi⟩, hrp⟩
    have hrLB : L ^ B < (r : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one (L ^ B)) (by exact_mod_cast hlo)
    have hrZ : (r : ℝ) ≤ Z := (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by linarith))
    exact ⟨by omega, hrp, hrLB, hrZ⟩

/-- For `0 ≤ x ≤ 1` and `r ≥ 1`, `x ≤ 1 - (1 - x)^r ≤ 1`. -/
lemma beta_elem_bounds {x : ℝ} {r : ℕ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hr : 1 ≤ r) :
    x ≤ 1 - (1 - x) ^ r ∧ 1 - (1 - x) ^ r ≤ 1 := by
  have h1 : 0 ≤ 1 - x := by linarith
  have h2 : 1 - x ≤ 1 := by linarith
  have hpow_le : (1 - x) ^ r ≤ 1 - x := by
    calc (1 - x) ^ r ≤ (1 - x) ^ 1 := pow_le_pow_of_le_one h1 h2 hr
      _ = 1 - x := pow_one _
  have hpow_nn : 0 ≤ (1 - x) ^ r := pow_nonneg h1 r
  exact ⟨by linarith, by linarith⟩

/-- Monotonicity of `x ↦ 1 - (1 - x)^r` on `[0, 1]`. -/
lemma beta_mono {x y : ℝ} {r : ℕ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    1 - (1 - x) ^ r ≤ 1 - (1 - y) ^ r := by
  have h1 : (1 - y) ^ r ≤ (1 - x) ^ r := pow_le_pow_left₀ (by linarith) (by linarith) r
  linarith

/-- Binomial identity: `∑_{t = 1}^r (-1)^(t - 1) * C(r, t) * x^t = 1 - (1 - x)^r`. -/
lemma binomial_beta_identity (r : ℕ) (x : ℝ) :
    ∑ t ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (t - 1) * (Nat.choose r t : ℝ) * x ^ t =
      1 - (1 - x) ^ r := by
  have hbin : (1 - x) ^ r = ∑ t ∈ Finset.range (r + 1), (-x) ^ t * (Nat.choose r t : ℝ) := by
    rw [show 1 - x = (-x) + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun t _ => by rw [one_pow, mul_one]
  have hrange : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
    ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hnot0 : 0 ∉ Finset.Icc 1 r := by simp only [Finset.mem_Icc, not_and]; omega
  rw [hrange, Finset.sum_insert hnot0, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin
  have hneg : ∑ t ∈ Finset.Icc 1 r, (-x) ^ t * (Nat.choose r t : ℝ) =
      -(∑ t ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (t - 1) * (Nat.choose r t : ℝ) * x ^ t) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hpow : (-1 : ℝ) ^ t = -((-1 : ℝ) ^ (t - 1)) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega]
      rw [pow_succ]; ring
    rw [show -x = (-1 : ℝ) * x by ring, mul_pow, hpow]
    ring
  linarith

/-- Perturbation bound `|a^k - b^k| ≤ k * M^(k-1) * |a - b|` for `|a|, |b| ≤ M`. -/
lemma abs_pow_sub_pow_le {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hM : 0 ≤ M) :
    ∀ k : ℕ, |a ^ k - b ^ k| ≤ (k : ℝ) * M ^ (k - 1) * |a - b| := by
  intro k
  induction k with
  | zero => simp only [pow_zero, sub_self, abs_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
    have hsplit : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [hsplit]
    have h1 := abs_add_le (a * (a ^ n - b ^ n)) ((a - b) * b ^ n)
    rw [abs_mul, abs_mul, abs_pow] at h1
    have hbn : |b| ^ n ≤ M ^ n := pow_le_pow_left₀ (abs_nonneg b) hb n
    have hA : |a| * |a ^ n - b ^ n| ≤ (n : ℝ) * M ^ n * |a - b| := by
      cases n with
      | zero => simp only [pow_zero, sub_self, abs_zero, mul_zero, Nat.cast_zero, zero_mul, le_refl]
      | succ m =>
        have hm1 : m + 1 - 1 = m := by omega
        rw [hm1] at ih
        have hstep := mul_le_mul ha ih (abs_nonneg _) hM
        have hrew : M * (((m + 1 : ℕ) : ℝ) * M ^ m * |a - b|) =
            ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * |a - b| := by rw [pow_succ]; ring
        linarith
    have hB : |a - b| * |b| ^ n ≤ M ^ n * |a - b| := by
      have := mul_le_mul_of_nonneg_left hbn (abs_nonneg (a - b))
      linarith
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub, Nat.cast_succ]
    linarith

/-! ### 2. GRH Mertens bounds on `bsum` and `betaZ` -/

set_option maxHeartbeats 800000 in
/-- Uniform GRH Mertens bounds on `bsumDef` and `betaZDef` for `Z ∈ [L^(2B), exp(L/L2)]`
and at `Y_sm = X^(1 / (200 * L2))`. -/
theorem bsum_bounds_grh
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {j : ℕ} (hj : 2 ≤ j) {B ε : ℝ} (hB : 100 ≤ B) (hε : 0 < ε) :
    ∃ X_mert : ℕ, ∀ X : ℕ, X_mert ≤ X →
      let L : ℝ := Real.log (X : ℝ)
      let L2 : ℝ := Real.log (Real.log (X : ℝ))
      let Y_sm : ℝ := (X : ℝ) ^ (1 / (200 * L2))
      (10000 : ℝ) ≤ L ^ B ∧ L ^ (2 * B) ≤ Y_sm ∧ Y_sm ≤ Real.exp (L / L2) ∧
      (∀ Z : ℝ, L ^ (2 * B) ≤ Z → Z ≤ Real.exp (L / L2) →
        1 / 4 ≤ bsumDef L B Z ∧ bsumDef L B Z ≤ L2 ∧
        bsumDef L B Z / L2 ≤ betaZDef j L L2 B Z ∧
        1 / (4 * L2) ≤ betaZDef j L L2 B Z ∧ betaZDef j L L2 B Z ≤ 1) ∧
      1 - ε / 10 ≤ betaZDef j L L2 B Y_sm := by
  obtain ⟨C_Mert, hCMert, hMert⟩ := mertens_interval_grh hGRH
  have hL_atTop : Filter.Tendsto (fun x : ℝ => Real.log x) Filter.atTop Filter.atTop := Real.tendsto_log_atTop
  have hL2_atTop : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL2_sq_div_L : Filter.Tendsto (fun x : ℝ => (Real.log (Real.log x)) ^ 2 / Real.log x) Filter.atTop (nhds 0) := by
    have h0 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    have h1 := h0.comp hL_atTop
    refine h1.congr' ?_
    filter_upwards [hL_atTop.eventually_ge_atTop (2 : ℝ)] with x _
    simp only [Function.comp_apply, Real.rpow_one, Real.rpow_two]
  have hL3_div_L2 : Filter.Tendsto (fun x : ℝ => Real.log (Real.log (Real.log x)) / Real.log (Real.log x)) Filter.atTop (nhds 0) := by
    have h0 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    have h1 := h0.comp hL2_atTop
    refine h1.congr' ?_
    filter_upwards [hL2_atTop.eventually_ge_atTop (2 : ℝ)] with x _
    simp only [Function.comp_apply, Real.rpow_one, Real.rpow_two]
  let c_eps : ℝ := min (1 / 10 : ℝ) (ε / (100 * (j : ℝ)))
  have hc_eps_pos : 0 < c_eps := lt_min (by norm_num) (by positivity)
  have hEv : ∀ᶠ x : ℝ in Filter.atTop,
      (100000 : ℝ) ≤ x ∧
      (10000 : ℝ) ≤ Real.log x ∧
      max 1000 (max (100 * (C_Mert + 10)) (100 * (Real.log (800 * B) + 10) / c_eps)) ≤ Real.log (Real.log x) ∧
      ((Real.log (Real.log x)) ^ 2 / Real.log x < 1 / (800 * B)) ∧
      (Real.log (Real.log (Real.log x)) / Real.log (Real.log x) < c_eps / 10) := by
    filter_upwards [Filter.eventually_ge_atTop (100000 : ℝ),
      hL_atTop.eventually_ge_atTop (10000 : ℝ),
      hL2_atTop.eventually_ge_atTop (max 1000 (max (100 * (C_Mert + 10)) (100 * (Real.log (800 * B) + 10) / c_eps))),
      hL2_sq_div_L.eventually (Iio_mem_nhds (show 0 < 1 / (800 * B) by positivity)),
      hL3_div_L2.eventually (Iio_mem_nhds (show 0 < c_eps / 10 by positivity))] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨X_thr, hX_thr⟩ := Filter.eventually_atTop.mp hEv
  refine ⟨max 100000 (⌈X_thr⌉₊ + 1), ?_⟩
  intro X hX L L2 Y_sm
  have hX_ge : X_thr ≤ (X : ℝ) := (Nat.le_ceil X_thr).trans (by exact_mod_cast (show ⌈X_thr⌉₊ ≤ X by omega))
  obtain ⟨hX100, hL1e4, hL2_big, hL2sq_L, hL3_L2⟩ := hX_thr (X : ℝ) hX_ge
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hL2_ge1000 : (1000 : ℝ) ≤ L2 := le_trans (le_max_left _ _) hL2_big
  have hL2pos : 0 < L2 := by linarith
  have hLB_ge : (10000 : ℝ) ≤ L ^ B := by
    have h1 : L ≤ L ^ B := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by linarith : (1 : ℝ) ≤ B)
    linarith
  have hY_eq : Y_sm = Real.exp (L / (200 * L2)) := by
    dsimp [Y_sm, L]; rw [Real.rpow_def_of_pos hXpos]; congr 1; ring
  have h2BL2_le : 2 * B * L2 ≤ L / (400 * L2) := by
    have h1 : L2 ^ 2 < L / (800 * B) := by
      have := (div_lt_iff₀ hLpos).mp hL2sq_L
      calc L2 ^ 2 < (1 / (800 * B)) * L := by dsimp [L, L2] at this ⊢; linarith
        _ = L / (800 * B) := by ring
    rw [le_div_iff₀ (by positivity)]
    have h2 : (2 * B * L2) * (400 * L2) = (800 * B) * L2 ^ 2 := by ring
    rw [h2]
    have h3 : (800 * B) * L2 ^ 2 < (800 * B) * (L / (800 * B)) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    have h4 : (800 * B) * (L / (800 * B)) = L := by field_simp [(show 800 * B ≠ 0 by positivity)]
    linarith
  have hL2B_le_Y : L ^ (2 * B) ≤ Y_sm := by
    rw [hY_eq, Real.rpow_def_of_pos hLpos]
    have h2x : L / (200 * L2) = 2 * (L / (400 * L2)) := by ring
    exact Real.exp_le_exp.mpr (by change L2 * (2 * B) ≤ L / (200 * L2); linarith [show 0 < L / (400 * L2) by positivity])
  have hY_le_exp : Y_sm ≤ Real.exp (L / L2) := by
    rw [hY_eq]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hLpos.le hL2pos (by linarith))
  let A_lo : ℕ := Nat.floor (L ^ B) + 1
  have hA_lo16 : 16 ≤ A_lo := by
    have : 10000 ≤ Nat.floor (L ^ B) := Nat.le_floor hLB_ge
    dsimp [A_lo]; omega
  have hA_lo_ge : L ^ B < (A_lo : ℝ) := by
    dsimp [A_lo]; push_cast; exact Nat.lt_floor_add_one (L ^ B)
  have hA_lo_le : (A_lo : ℝ) ≤ 2 * L ^ B := by
    have h1 : (Nat.floor (L ^ B) : ℝ) ≤ L ^ B := Nat.floor_le (by positivity)
    dsimp [A_lo]; push_cast; linarith
  have herr_small : C_Mert / (A_lo : ℝ) ^ (1 / 4 : ℝ) ≤ 1 / 10 := by
    have hCM_le : 100 * (C_Mert + 10) ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2_big
    have hL2_le_A14 : L2 ≤ (A_lo : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : L2 ≤ L := (Real.log_le_sub_one_of_pos hLpos).trans (by linarith)
      have h2 : L ^ (1 : ℝ) ≤ L ^ (B / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h3 : L ^ (B / 4) = (L ^ B) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hLpos.le]; congr 1; ring
      have h4 : (L ^ B) ^ (1 / 4 : ℝ) ≤ (A_lo : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hA_lo_ge.le (by norm_num)
      rw [Real.rpow_one] at h2
      linarith
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    nlinarith
  have hlogA_lo : B * L2 ≤ Real.log (A_lo : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hA_lo_ge.le
    rw [Real.log_rpow hLpos] at h1
    dsimp [L2]; linarith
  have hlogA_hi : Real.log (A_lo : ℝ) ≤ 2 * B * L2 := by
    have h1 := Real.log_le_log (by positivity) hA_lo_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hLpos] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    dsimp [L2]; nlinarith
  have hLL_A_lo : Real.log (B * L2) ≤ Real.log (Real.log (A_lo : ℝ)) :=
    Real.log_le_log (by positivity) hlogA_lo
  have hLL_A_hi : Real.log (Real.log (A_lo : ℝ)) ≤ Real.log (2 * B * L2) :=
    Real.log_le_log (by linarith [show (0 : ℝ) < B * L2 by positivity]) hlogA_hi
  have hZ_bounds : ∀ Z : ℝ, L ^ (2 * B) ≤ Z → Z ≤ Real.exp (L / L2) →
      1 / 4 ≤ bsumDef L B Z ∧ bsumDef L B Z ≤ L2 ∧
      bsumDef L B Z / L2 ≤ betaZDef j L L2 B Z ∧
      1 / (4 * L2) ≤ betaZDef j L L2 B Z ∧ betaZDef j L L2 B Z ≤ 1 := by
    intro Z hZ_lo hZ_hi
    have hLB_le_Z : L ^ B ≤ Z :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : B ≤ 2 * B)).trans hZ_lo
    have hflZ_ge : A_lo ≤ Nat.floor Z := by
      have h1 : 2 * L ^ B ≤ L ^ (2 * B) := by
        rw [show 2 * B = B + B by ring, Real.rpow_add hLpos]; nlinarith
      exact Nat.le_floor (by linarith)
    have hM := hMert A_lo (Nat.floor Z) hA_lo16 hflZ_ge
    rw [← bsumDef_eq_Icc_sum (by positivity) hLB_le_Z] at hM
    have hlogZ_hi : Real.log (Nat.floor Z : ℝ) ≤ L / L2 := by
      have h1 : (Nat.floor Z : ℝ) ≤ Real.exp (L / L2) := (Nat.floor_le (by linarith)).trans hZ_hi
      have hpos : (0 : ℝ) < (Nat.floor Z : ℝ) := by exact_mod_cast (show 0 < Nat.floor Z by omega)
      simpa [Real.log_exp] using Real.log_le_log hpos h1
    have hLL_Z_hi : Real.log (Real.log (Nat.floor Z : ℝ)) ≤ L2 := by
      have hflZ16 : (16 : ℝ) ≤ (Nat.floor Z : ℝ) := by exact_mod_cast (show 16 ≤ Nat.floor Z by omega)
      have hpos : 0 < Real.log (Nat.floor Z : ℝ) := Real.log_pos (by linarith)
      exact Real.log_le_log hpos (hlogZ_hi.trans (div_le_self hLpos.le (by linarith)))
    have hLL_A_ge1 : (1 : ℝ) ≤ Real.log (Real.log (A_lo : ℝ)) := by
      have h1 : Real.exp 1 ≤ B * L2 := by linarith [Real.exp_one_lt_d9, show (100000 : ℝ) ≤ B * L2 by nlinarith]
      have h2 : (1 : ℝ) ≤ Real.log (B * L2) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
      exact h2.trans hLL_A_lo
    have hbsum_hi : bsumDef L B Z ≤ L2 := by
      have h2 := (abs_le.mp hM).2; linarith
    have hflZ_ge_half : L ^ (2 * B) / 2 ≤ (Nat.floor Z : ℝ) := by
      have hlt := Nat.lt_floor_add_one Z
      have h4 : (4 : ℝ) ≤ L ^ (2 * B) := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by linarith : B ≤ 2 * B)
        linarith
      linarith
    have hlogA_tight : Real.log (A_lo : ℝ) ≤ (11 / 10 : ℝ) * B * L2 := by
      have h2 := Real.log_le_log (by positivity) hA_lo_le
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hLpos] at h2
      have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      dsimp [L2]; nlinarith
    have hlogZ_tight : (19 / 10 : ℝ) * B * L2 ≤ Real.log (Nat.floor Z : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hflZ_ge_half
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hLpos] at h1
      have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      dsimp [L2]; nlinarith
    have hLL_diff_ge : (1 / 2 : ℝ) ≤ Real.log (Real.log (Nat.floor Z : ℝ)) - Real.log (Real.log (A_lo : ℝ)) := by
      have h1 : Real.log ((19 / 10 : ℝ) * B * L2) ≤ Real.log (Real.log (Nat.floor Z : ℝ)) :=
        Real.log_le_log (by positivity) hlogZ_tight
      have h2 : Real.log (Real.log (A_lo : ℝ)) ≤ Real.log ((11 / 10 : ℝ) * B * L2) :=
        Real.log_le_log (by linarith [show (0 : ℝ) < B * L2 by positivity]) hlogA_tight
      have hsub : Real.log ((19 / 10 : ℝ) * B * L2) - Real.log ((11 / 10 : ℝ) * B * L2) =
          Real.log ((19 / 11 : ℝ)) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp [(show B ≠ 0 by linarith), hL2pos.ne']
      have h19_11 : (1 / 2 : ℝ) ≤ Real.log (19 / 11 : ℝ) := by
        have h1' : Real.exp (1 / 2 : ℝ) ≤ 19 / 11 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          have he : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have hnum : (272 / 100 : ℝ) ≤ (19 / 11 : ℝ) ^ 2 := by norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1'
      linarith
    have hbsum_lo : 1 / 4 ≤ bsumDef L B Z := by
      have h1 := (abs_le.mp hM).1; linarith
    have hx0 : 0 ≤ bsumDef L B Z / L2 := div_nonneg (by linarith) hL2pos.le
    have hx1 : bsumDef L B Z / L2 ≤ 1 := (div_le_one hL2pos).mpr hbsum_hi
    have hbb := beta_elem_bounds hx0 hx1 (show 1 ≤ j - 1 by omega)
    have hdiv_ge : 1 / (4 * L2) ≤ bsumDef L B Z / L2 := by
      rw [div_le_div_iff₀ (by positivity) hL2pos]; nlinarith
    exact ⟨hbsum_lo, hbsum_hi, hbb.1, hdiv_ge.trans hbb.1, hbb.2⟩
  have hY_beta : 1 - ε / 10 ≤ betaZDef j L L2 B Y_sm := by
    have hLB_le_Y : L ^ B ≤ Y_sm :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : B ≤ 2 * B)).trans hL2B_le_Y
    have hflY_ge : A_lo ≤ Nat.floor Y_sm := by
      have h1 : 2 * L ^ B ≤ L ^ (2 * B) := by
        rw [show 2 * B = B + B by ring, Real.rpow_add hLpos]; nlinarith
      exact Nat.le_floor (by linarith)
    have hM := hMert A_lo (Nat.floor Y_sm) hA_lo16 hflY_ge
    rw [← bsumDef_eq_Icc_sum (by positivity) hLB_le_Y] at hM
    have hflY_half : Y_sm / 2 ≤ (Nat.floor Y_sm : ℝ) := by
      have hlt := Nat.lt_floor_add_one Y_sm
      have h4 : (4 : ℝ) ≤ Y_sm := by linarith
      linarith
    have hlogY_lo : L / (400 * L2) ≤ Real.log (Nat.floor Y_sm : ℝ) := by
      have h1 := Real.log_le_log (by dsimp [Y_sm]; positivity) hflY_half
      rw [Real.log_div (by dsimp [Y_sm]; positivity) (by norm_num)] at h1
      have hlogY_eq : Real.log Y_sm = L / (200 * L2) := by rw [hY_eq, Real.log_exp]
      rw [hlogY_eq] at h1
      have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have hL_400 : (4 : ℝ) ≤ L / (400 * L2) := by
        have : (4 : ℝ) ≤ 2 * B * L2 := by nlinarith
        linarith
      have h2x : L / (200 * L2) = 2 * (L / (400 * L2)) := by ring
      linarith
    have hLL_Y_lo : L2 - Real.log (400 * L2) ≤ Real.log (Real.log (Nat.floor Y_sm : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) hlogY_lo
      rw [Real.log_div hLpos.ne' (by positivity)] at h1
      exact h1
    have hbsumY_lo : L2 - (Real.log (800 * B) + 2 * Real.log L2 + 1) ≤ bsumDef L B Y_sm := by
      have h1 := (abs_le.mp hM).1
      have hlog_add : Real.log (400 * L2) + Real.log (2 * B * L2) = Real.log (800 * B) + 2 * Real.log L2 := by
        rw [Real.log_mul (by norm_num) hL2pos.ne', Real.log_mul (by positivity) hL2pos.ne',
            Real.log_mul (by norm_num) (by linarith)]
        have h800 : Real.log (800 * B) = Real.log 400 + Real.log 2 + Real.log B := by
          rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by linarith)]
          congr 1; ring
        linarith
      linarith
    have h1sub_le : 1 - bsumDef L B Y_sm / L2 ≤ c_eps := by
      have hnum : L2 - bsumDef L B Y_sm ≤ Real.log (800 * B) + 2 * Real.log L2 + 1 := by linarith
      have hdiv : 1 - bsumDef L B Y_sm / L2 ≤ (Real.log (800 * B) + 2 * Real.log L2 + 1) / L2 := by
        rw [show (1 : ℝ) - bsumDef L B Y_sm / L2 = (L2 - bsumDef L B Y_sm) / L2 by field_simp [hL2pos.ne']]
        exact div_le_div_of_nonneg_right hnum hL2pos.le
      have hpart1 : (Real.log (800 * B) + 1) / L2 ≤ c_eps / 2 := by
        have hM1 : 100 * (Real.log (800 * B) + 10) / c_eps ≤ L2 :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2_big
        have hlog800_nn : 0 ≤ Real.log (800 * B) := Real.log_nonneg (by linarith)
        rw [div_le_iff₀ hL2pos]
        have h2 := (div_le_iff₀ hc_eps_pos).mp hM1
        nlinarith
      have hpart2 : 2 * Real.log L2 / L2 ≤ c_eps / 2 := by
        have : Real.log L2 / L2 < c_eps / 10 := hL3_L2
        have hrew : 2 * Real.log L2 / L2 = 2 * (Real.log L2 / L2) := by ring
        linarith
      have hsplit : (Real.log (800 * B) + 2 * Real.log L2 + 1) / L2 =
          (Real.log (800 * B) + 1) / L2 + 2 * Real.log L2 / L2 := by ring
      linarith
    have h1sub_nn : 0 ≤ 1 - bsumDef L B Y_sm / L2 := by
      have := (hZ_bounds Y_sm hL2B_le_Y hY_le_exp).2.1
      have : bsumDef L B Y_sm / L2 ≤ 1 := (div_le_one hL2pos).mpr this
      linarith
    have hpow_le : (1 - bsumDef L B Y_sm / L2) ^ (j - 1) ≤ c_eps := by
      have h1 : (1 - bsumDef L B Y_sm / L2) ^ (j - 1) ≤ (1 - bsumDef L B Y_sm / L2) ^ 1 :=
        pow_le_pow_of_le_one h1sub_nn (h1sub_le.trans (le_trans (min_le_left _ _) (by norm_num))) (by omega)
      rw [pow_one] at h1
      exact h1.trans h1sub_le
    have hc_le_eps : c_eps ≤ ε / 10 := by
      have h1 : c_eps ≤ ε / (100 * (j : ℝ)) := min_le_right _ _
      have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      exact h1.trans (div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith))
    unfold betaZDef
    linarith
  exact ⟨hLB_ge, hL2B_le_Y, hY_le_exp, hZ_bounds, hY_beta⟩

/-! ### 3. Multiplicativity of `rfun` and elementary tail bounds -/

lemma rfun_nonneg (N m : ℕ) : 0 ≤ rfun N m := by
  unfold rfun; split_ifs
  · exact le_trans zero_le_one (rho_ge_one m)
  · exact le_rfl

lemma rfun_mul_of_coprime {N d k : ℕ} (hEvN : Even N) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hcop_dk : Nat.Coprime d k) (hcop_dN : Nat.Coprime d N) :
    rfun N (d * k) = rfun N d * rfun N k := by
  unfold rfun
  have hEv_d : Even (N * d) := hEvN.mul_right d
  have hEv_k : Even (N * k) := hEvN.mul_right k
  have hEv_dk : Even (N * (d * k)) := hEvN.mul_right (d * k)
  by_cases hcop_kN : Nat.Coprime k N
  · have hcop_dkN : Nat.Coprime (d * k) N := hcop_dN.mul_left hcop_kN
    rw [if_pos ⟨hcop_dkN, hEv_dk⟩, if_pos ⟨hcop_dN, hEv_d⟩, if_pos ⟨hcop_kN, hEv_k⟩]
    unfold rho
    have hpf : (d * k).primeFactors = d.primeFactors ∪ k.primeFactors :=
      Nat.primeFactors_mul (by omega) (by omega)
    have hdisj : Disjoint d.primeFactors k.primeFactors := by
      rw [Finset.disjoint_left]
      intro p hpd hpk
      have hpp := Nat.prime_of_mem_primeFactors hpd
      have h1 : p ∣ Nat.gcd d k := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpd) (Nat.dvd_of_mem_primeFactors hpk)
      rw [hcop_dk.gcd_eq_one] at h1
      exact hpp.not_dvd_one h1
    rw [hpf, Finset.filter_union, Finset.prod_union (Finset.disjoint_filter_filter hdisj)]
  · have hnot : ¬ Nat.Coprime (d * k) N := fun hc => hcop_kN (Nat.coprime_mul_iff_left.mp hc).2
    rw [if_neg (fun h => hnot h.1), if_pos ⟨hcop_dN, hEv_d⟩, if_neg (fun h => hcop_kN h.1), mul_zero]

lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {T : Finset ℕ} (h : p ∣ ∏ r ∈ T, r) :
    ∃ r ∈ T, p ∣ r := by
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at h; exact (hp.not_dvd_one h).elim
  | @insert a S haS ih =>
    rw [Finset.prod_insert haS] at h
    rcases hp.dvd_mul.mp h with hpa | hpS
    · exact ⟨a, Finset.mem_insert_self a S, hpa⟩
    · obtain ⟨r, hrS, hpr⟩ := ih hpS
      exact ⟨r, Finset.mem_insert_of_mem hrS, hpr⟩

lemma prod_le_pow_of_le {T : Finset ℕ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ r ∈ T, (r : ℝ) ≤ M) :
    ((∏ r ∈ T, r : ℕ) : ℝ) ≤ M ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Nat.cast_one, Finset.card_empty, pow_zero, le_refl]
  | @insert a S haS ih =>
    rw [Finset.prod_insert haS, Nat.cast_mul, Finset.card_insert_of_notMem haS, pow_succ']
    exact mul_le_mul (h a (Finset.mem_insert_self a S))
      (ih fun r hr => h r (Finset.mem_insert_of_mem hr)) (by positivity) hM

lemma prod_primes_props {T : Finset ℕ} {N : ℕ} (hEvN : Even N)
    (hT_prime : ∀ r ∈ T, r.Prime) (hT_gt2 : ∀ r ∈ T, 2 < r) (hT_ndvd : ∀ r ∈ T, ¬ (r ∣ N)) :
    1 ≤ ∏ r ∈ T, r ∧ Squarefree (∏ r ∈ T, r) ∧
    ArithmeticFunction.cardFactors (∏ r ∈ T, r) = T.card ∧
    Nat.Coprime (∏ r ∈ T, r) N ∧
    rfun N (∏ r ∈ T, r) = ∏ r ∈ T, rfun N r := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨by simp only [Finset.prod_empty, le_refl], squarefree_one,
      by simp only [Finset.prod_empty, ArithmeticFunction.cardFactors_one, Finset.card_empty],
      by rw [Finset.prod_empty]; exact Nat.coprime_one_left N, ?_⟩
    simp only [Finset.prod_empty]
    unfold rfun rho
    have hEv1 : Even (N * 1) := hEvN.mul_right 1
    rw [if_pos ⟨Nat.coprime_one_left N, hEv1⟩]
    simp only [Nat.primeFactors_one, Finset.filter_empty, Finset.prod_empty]
  | @insert r S hrS ih =>
    have hS_p : ∀ x ∈ S, x.Prime := fun x hx => hT_prime x (Finset.mem_insert_of_mem hx)
    have hS_2 : ∀ x ∈ S, 2 < x := fun x hx => hT_gt2 x (Finset.mem_insert_of_mem hx)
    have hS_n : ∀ x ∈ S, ¬ (x ∣ N) := fun x hx => hT_ndvd x (Finset.mem_insert_of_mem hx)
    obtain ⟨hS1, hSsf, hSΩ, hScopN, hSrfun⟩ := ih hS_p hS_2 hS_n
    have hrp : r.Prime := hT_prime r (Finset.mem_insert_self r S)
    have hrndvdN : ¬ (r ∣ N) := hT_ndvd r (Finset.mem_insert_self r S)
    have hrcopN : Nat.Coprime r N := hrp.coprime_iff_not_dvd.mpr hrndvdN
    have hrcopS : Nat.Coprime r (∏ x ∈ S, x) :=
      Nat.coprime_prod_right_iff.mpr fun x hxS =>
        hrp.coprime_iff_not_dvd.mpr fun hdx =>
          hrS (((Nat.prime_dvd_prime_iff_eq hrp (hS_p x hxS)).mp hdx) ▸ hxS)
    rw [Finset.prod_insert hrS, Finset.card_insert_of_notMem hrS, Finset.prod_insert hrS]
    refine ⟨by nlinarith [hrp.pos], (Nat.squarefree_mul hrcopS).mpr ⟨hrp.squarefree, hSsf⟩, ?_,
      hrcopN.mul_left hScopN, ?_⟩
    · rw [ArithmeticFunction.cardFactors_mul hrp.ne_zero (by omega),
          ArithmeticFunction.cardFactors_apply_prime hrp, hSΩ]; omega
    · rw [rfun_mul_of_coprime hEvN hrp.pos hS1 hrcopS hrcopN, hSrfun]

lemma rfun_prime_eq {N r : ℕ} (hEvN : Even N) (hrp : r.Prime) (hr2 : 2 < r) (hrndvd : ¬ (r ∣ N)) :
    rfun N r = ((r : ℝ) - 1) / ((r : ℝ) - 2) := by
  unfold rfun rho
  have hcop : Nat.Coprime r N := hrp.coprime_iff_not_dvd.mpr hrndvd
  have hEv : Even (N * r) := hEvN.mul_right r
  rw [if_pos ⟨hcop, hEv⟩, hrp.primeFactors, Finset.filter_singleton, if_pos hr2, Finset.prod_singleton]

lemma sum_inv_sq_tail_le {a : ℕ} (ha : 2 ≤ a) (S : Finset ℕ) (hS : ∀ r ∈ S, a < r) :
    ∑ r ∈ S, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  by_cases hne : S.Nonempty
  · let M := S.max' hne
    have hsub : S ⊆ Finset.Icc (a + 1) M := by
      intro r hr
      exact Finset.mem_Icc.mpr ⟨by have := hS r hr; omega, Finset.le_max' S r hr⟩
    have htele : ∀ m : ℕ, a ≤ m →
        ∑ n ∈ Finset.Icc (a + 1) m, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) = 1 / (a : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
      | succ k hk ih =>
        have hI : Finset.Icc (a + 1) (k + 1) = insert (k + 1) (Finset.Icc (a + 1) k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Icc (a + 1) k := by simp only [Finset.mem_Icc, not_and, not_le]; omega
        rw [hI, Finset.sum_insert hnot, ih]; push_cast; ring
    have haM : a ≤ M := by have := hS M (Finset.max'_mem S hne); omega
    calc ∑ r ∈ S, (1 : ℝ) / (r : ℝ) ^ 2
        ≤ ∑ r ∈ S, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 3 ≤ r by have := hS r hr; omega)
          have heq : 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) = 1 / (((r : ℝ) - 1) * (r : ℝ)) := by
            field_simp [(show (r : ℝ) - 1 ≠ 0 by linarith), (show (r : ℝ) ≠ 0 by linarith)]; ring
          rw [heq]; exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
      _ ≤ ∑ n ∈ Finset.Icc (a + 1) M, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => by
            have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by have := (Finset.mem_Icc.mp hn).1; omega)
            have := one_div_le_one_div_of_le (show 0 < (n : ℝ) - 1 by linarith) (by linarith : (n : ℝ) - 1 ≤ (n : ℝ))
            linarith
      _ = 1 / (a : ℝ) - 1 / (M : ℝ) := htele M haM
      _ ≤ 1 / (a : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity

lemma card_multiples_Icc_le (N m : ℕ) (hm : 1 ≤ m) :
    ((Finset.Icc 1 N).filter (fun k => m ∣ k)).card ≤ N / m := by
  have hsub : (Finset.Icc 1 N).filter (fun k => m ∣ k) ⊆ (Finset.Icc 1 (N / m)).image (fun q => m * q) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk.2 with ⟨q, rfl⟩
    refine Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra h0
      push Not at h0
      have hq0 : q = 0 := by omega
      subst hq0; omega
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by rw [Nat.card_Icc]; exact le_of_eq (Nat.add_sub_cancel _ 1)))

lemma primeFactors_card_le_cardFactors {k : ℕ} (hk : 1 ≤ k) :
    k.primeFactors.card ≤ ArithmeticFunction.cardFactors k := by
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp only [Nat.primeFactors_one, Finset.card_empty, Nat.zero_le]
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hm1
      let q := m / p
      have hmul : p * q = m := Nat.mul_div_cancel' hpd
      have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
      have hq_lt : q < m := Nat.div_lt_self (by omega) hp.one_lt
      have hcf : ArithmeticFunction.cardFactors m = 1 + ArithmeticFunction.cardFactors q := by
        rw [← hmul, ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega), ArithmeticFunction.cardFactors_apply_prime hp]
      have hpf : m.primeFactors.card ≤ 1 + q.primeFactors.card := by
        rw [← hmul, Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors, Finset.singleton_union]
        exact (Finset.card_insert_le p q.primeFactors).trans (by omega)
      have := ih q hq_lt hq1
      omega

/-! ### 4. Helper evaluations for `Ksum` (prime case `t = r'` and Selberg-Delange case `t < r'`) -/

set_option maxHeartbeats 1600000 in
lemma ksum_eval_prime_case
    {C_4 C_sd L L2 δ_main η : ℝ} {X N d j : ℕ} {sqfree : Bool}
    (hC4 : 0 < C_4) (hCsd : 0 < C_sd) (hδm_pos : 0 < δ_main) (hδm_le10 : δ_main ≤ 1 / 10)
    (hη_pos : 0 < η) (hη_le_δ : η ≤ δ_main / 40) (hj : 2 ≤ j)
    (hPC : ∀ A B : ℕ, 3 ≤ A → A ≤ B →
      |(((Finset.Icc A B).filter Nat.Prime).card : ℝ) - ∑ n ∈ Finset.Icc A B, 1 / Real.log (n : ℝ)| ≤
        C_4 * Real.sqrt (B : ℝ) * (Real.log (2 * (B : ℝ) + 2)) ^ 2)
    (hX1e6 : (1000000 : ℝ) ≤ (X : ℝ)) (hXpos : (0 : ℝ) < (X : ℝ))
    (hEvN : Even N) (hXN : X ≤ N) (hN2X : N ≤ 2 * X) (hNpos : (0 : ℝ) < (N : ℝ))
    (hd1 : 1 ≤ d) (hd_pos : (0 : ℝ) < (d : ℝ))
    (hL_def : L = Real.log (X : ℝ)) (hL_ge : (100000000 : ℝ) ≤ L) (hLpos : 0 < L)
    (hL2_ge : 1000 * (j : ℝ) ≤ L2) (hL2pos : 0 < L2)
    (hL2_le_sqL : L2 ≤ Real.sqrt L)
    (hL20_x10 : L ^ (20 : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ))
    (hC4_δ_L : 1000 * (C_4 + C_sd + 100) / δ_main ≤ L)
    (hC4_δ_sqL : 1000 * (C_4 + C_sd + 100) / δ_main ≤ Real.sqrt L)
    (hlogN_ge : L ≤ Real.log (N : ℝ)) (hlogN_le_L1 : Real.log (N : ℝ) ≤ L + 1) (hlogN_pos : 0 < Real.log (N : ℝ))
    (hL2N_le : Real.log (Real.log (N : ℝ)) ≤ L2 + 1 / L)
    (hX'_ge_x34 : (X : ℝ) ^ (3 / 4 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / (d : ℝ))
    (hX'_ge1e5 : (100000 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / (d : ℝ))
    (hlogX'_le : Real.log (((N - 1 : ℕ) : ℝ) / (d : ℝ)) ≤ Real.log (N : ℝ))
    (hlogX'_ge : (1 - (j : ℝ) / (100 * L2)) * Real.log (N : ℝ) ≤ Real.log (((N - 1 : ℕ) : ℝ) / (d : ℝ)))
    (hj_L2_η : (j : ℝ) / (50 * L2) ≤ η / 10) :
    let K1 : ℝ := ∑ k ∈ (Finset.Icc 1 ((N - 1) / d)).filter (fun k =>
      ArithmeticFunction.cardFactors k = 1 ∧ (sqfree = true → Squarefree k)), rfun N k
    let target : ℝ := (N : ℝ) / ((d : ℝ) * Real.log (N : ℝ))
    |K1 - target| ≤ δ_main * target := by
  intro K1 target
  let X' : ℝ := ((N - 1 : ℕ) : ℝ) / (d : ℝ)
  have hflX' : Nat.floor X' = (N - 1) / d := Nat.floor_div_eq_div (N - 1) d
  have hX'_pos : 0 < X' := by linarith
  have hX'_le_N : X' ≤ (N : ℝ) := by
    dsimp [X']
    exact (div_le_self (by positivity) (by exact_mod_cast hd1 : (1 : ℝ) ≤ (d : ℝ))).trans
      (by exact_mod_cast Nat.sub_le N 1)
  let M : ℕ := (N - 1) / d
  have hM_eq : M = Nat.floor X' := hflX'.symm
  have hM_ge : 10000 ≤ M := by
    rw [hM_eq]; exact Nat.le_floor (by push_cast; linarith)
  have hK_eq : K1 = ∑ q ∈ (Finset.Icc 1 M).filter Nat.Prime, rfun N q := by
    dsimp [K1, M]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, hkM⟩, hΩ, _⟩
      have hk_p : k.Prime := by
        by_contra hnp
        by_cases hk_eq1 : k = 1
        · subst hk_eq1; simp only [ArithmeticFunction.cardFactors_one, zero_ne_one] at hΩ
        · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hk_eq1
          let q := k / p
          have hmul : p * q = k := Nat.mul_div_cancel' hpd
          have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
          have hq_ne1 : q ≠ 1 := fun h => by rw [h, mul_one] at hmul; exact hnp (hmul ▸ hp)
          obtain ⟨p₂, hp₂, hp₂d⟩ := Nat.exists_prime_and_dvd hq_ne1
          have hqΩ : 1 ≤ ArithmeticFunction.cardFactors q := by
            let q₂ := q / p₂
            have hmul2 : p₂ * q₂ = q := Nat.mul_div_cancel' hp₂d
            have hq₂1 : 1 ≤ q₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hp₂d) hp₂.pos
            rw [← hmul2, ArithmeticFunction.cardFactors_mul hp₂.ne_zero (by omega),
                ArithmeticFunction.cardFactors_apply_prime hp₂]; omega
          rw [← hmul, ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega),
              ArithmeticFunction.cardFactors_apply_prime hp] at hΩ
          omega
      exact ⟨⟨hk1, hkM⟩, hk_p⟩
    · rintro ⟨⟨hk1, hkM⟩, hk_p⟩
      exact ⟨⟨hk1, hkM⟩, ArithmeticFunction.cardFactors_apply_prime hk_p, fun _ => hk_p.squarefree⟩
  have hK_vs_pi : |K1 - (((Finset.Icc 3 M).filter Nat.Prime).card : ℝ)| ≤ 10 * L := by
    rw [hK_eq]
    have hsplit2 : (Finset.Icc 1 M).filter Nat.Prime =
        insert 2 ((Finset.Icc 3 M).filter Nat.Prime) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨_, hqM⟩, hqp⟩
        have hq2 := hqp.two_le; by_cases h2 : q = 2
        · left; exact h2
        · right; exact ⟨⟨by omega, hqM⟩, hqp⟩
      · rintro (rfl | ⟨⟨hq3, hqM⟩, hqp⟩)
        · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
        · exact ⟨⟨by omega, hqM⟩, hqp⟩
    have h2not : 2 ∉ (Finset.Icc 3 M).filter Nat.Prime := by simp only [Finset.mem_filter, Finset.mem_Icc, not_and]; omega
    have hrf2 : rfun N 2 = 0 := by
      unfold rfun; rw [if_neg]; intro ⟨hcop, _⟩
      rcases hEvN with ⟨k, hk⟩
      have h2N : 2 ∣ N := ⟨k, by omega⟩
      have : 2 ∣ Nat.gcd 2 N := Nat.dvd_gcd dvd_rfl h2N
      rw [hcop.gcd_eq_one] at this; omega
    rw [hsplit2, Finset.sum_insert h2not, hrf2, zero_add]
    have hcard_eq : (((Finset.Icc 3 M).filter Nat.Prime).card : ℝ) =
        ∑ _q ∈ (Finset.Icc 3 M).filter Nat.Prime, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_eq, ← Finset.sum_sub_distrib]
    calc |∑ q ∈ (Finset.Icc 3 M).filter Nat.Prime, (rfun N q - 1)|
        ≤ ∑ q ∈ (Finset.Icc 3 M).filter Nat.Prime, |rfun N q - 1| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ q ∈ ((Finset.Icc 3 M).filter Nat.Prime).filter (fun q => q ∣ N), |rfun N q - 1| +
          ∑ q ∈ ((Finset.Icc 3 M).filter Nat.Prime).filter (fun q => ¬ (q ∣ N)), |rfun N q - 1| :=
          (Finset.sum_filter_add_sum_filter_not _ (fun q => q ∣ N) _).symm
      _ ≤ 4 * L + 6 * L := by
          have hA : ∑ q ∈ ((Finset.Icc 3 M).filter Nat.Prime).filter (fun q => q ∣ N), |rfun N q - 1| ≤ 4 * L := by
            have h1 : ∑ q ∈ ((Finset.Icc 3 M).filter Nat.Prime).filter (fun q => q ∣ N), |rfun N q - 1| =
                ((((Finset.Icc 3 M).filter Nat.Prime).filter (fun q => q ∣ N)).card : ℝ) := by
              have heq : ∀ q ∈ ((Finset.Icc 3 M).filter Nat.Prime).filter (fun q => q ∣ N), |rfun N q - 1| = 1 := by
                intro q hq
                have hqp := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
                have hqd := (Finset.mem_filter.mp hq).2
                have hr0 : rfun N q = 0 := by
                  unfold rfun; rw [if_neg]; intro ⟨hcop, _⟩
                  have : q ∣ Nat.gcd q N := Nat.dvd_gcd dvd_rfl hqd
                  rw [hcop.gcd_eq_one] at this; exact hqp.not_dvd_one this
                rw [hr0]; norm_num
              rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [h1]
            have hsub : ((Finset.Icc 3 M).filter Nat.Prime).filter (fun q => q ∣ N) ⊆ N.primeFactors := by
              intro q hq; rw [Finset.mem_filter, Finset.mem_filter] at hq
              have hN0 : N ≠ 0 := (Nat.cast_pos.mp hNpos).ne'
              exact Nat.mem_primeFactors.mpr ⟨hq.1.2, hq.2, hN0⟩
            have hN2 : 2 ≤ N := by
              have : (1000000 : ℝ) ≤ (N : ℝ) := by linarith [show (X : ℝ) ≤ (N : ℝ) by exact_mod_cast hXN]
              have hN1e6 : 1000000 ≤ N := by exact_mod_cast this
              omega
            exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
              ((omega_le_two_log hN2).trans (by linarith))
          have hB : ∑ q ∈ ((Finset.Icc 3 M).filter Nat.Prime).filter (fun q => ¬ (q ∣ N)), |rfun N q - 1| ≤ 6 * L := by
            calc _ ≤ ∑ q ∈ Finset.Icc 3 M, 3 / (q : ℝ) := by
                  have hpt : ∀ q ∈ ((Finset.Icc 3 M).filter Nat.Prime).filter (fun q => ¬ (q ∣ N)),
                      |rfun N q - 1| ≤ 3 / (q : ℝ) := by
                    intro q hq
                    have hq1 := Finset.mem_filter.mp hq
                    have hq2 := Finset.mem_filter.mp hq1.1
                    have hq3 : 3 ≤ q := (Finset.mem_Icc.mp hq2.1).1
                    rw [rfun_prime_eq hEvN hq2.2 (by omega) hq1.2]
                    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
                    have hrew : ((q : ℝ) - 1) / ((q : ℝ) - 2) - 1 = 1 / ((q : ℝ) - 2) := by
                      field_simp [(show (q : ℝ) - 2 ≠ 0 by linarith)]; ring
                    rw [hrew, abs_of_nonneg (div_nonneg zero_le_one (by linarith)), div_le_div_iff₀ (by linarith) (by linarith)]
                    linarith
                  exact (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg
                    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) (fun _ _ _ => by positivity))
              _ = 3 * ∑ q ∈ Finset.Icc 3 M, 1 / (q : ℝ) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              _ ≤ 3 * ∑ q ∈ Finset.Icc 1 M, 1 / (q : ℝ) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.Icc_subset_Icc_left (by omega)) (fun _ _ _ => by positivity)) (by norm_num)
              _ ≤ 3 * (1 + Real.log (M : ℝ)) :=
                  mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log M (by omega)) (by norm_num)
              _ ≤ 6 * L := by
                  have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.div_le_self (N - 1) d).trans (Nat.sub_le N 1)
                  have hlogM : Real.log (M : ℝ) ≤ L + 1 :=
                    (Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hMN).trans hlogN_le_L1
                  linarith
          linarith
      _ = 10 * L := by ring
  have hpc := hPC 3 M le_rfl (by omega)
  have hsum_log := sum_inv_log_vs_div_log hM_ge
  have hMR_lo : X' - 1 ≤ (M : ℝ) := by rw [hM_eq]; linarith [Nat.lt_floor_add_one X']
  have hMR_hi : (M : ℝ) ≤ X' := by rw [hM_eq]; exact Nat.floor_le hX'_pos.le
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) := (Real.log_le_log hM_pos hMR_hi).trans hlogX'_le
  have hlogM_lo2 : (1 - (j : ℝ) / (50 * L2)) * Real.log (N : ℝ) ≤ Real.log (M : ℝ) := by
    have h1' : Real.log X' - 2 / X' ≤ Real.log (M : ℝ) := by
      have hX'M : X' / (M : ℝ) ≤ 1 + 2 / X' := by
        rw [div_le_iff₀ hM_pos]
        have h2M : 1 ≤ 2 * (M : ℝ) / X' := by rw [one_le_div hX'_pos]; linarith [hMR_lo, hX'_ge1e5]
        linarith [show (1 + 2 / X') * (M : ℝ) = (M : ℝ) + 2 * (M : ℝ) / X' by ring]
      have hl := Real.log_le_log (by positivity) hX'M
      rw [Real.log_div hX'_pos.ne' hM_pos.ne'] at hl
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 2 / X' by positivity)]
    have h2X' : 2 / X' ≤ (j : ℝ) / (100 * L2) * Real.log (N : ℝ) := by
      have ha : 2 / X' ≤ 1 := by rw [div_le_one hX'_pos]; linarith
      have hb : (1 : ℝ) ≤ (j : ℝ) / (100 * L2) * Real.log (N : ℝ) := by
        have : L2 ≤ L / 1000 := by
          have hsq : Real.sqrt L ≤ L / 10000 := by
            have : (10000 : ℝ) ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by norm_num; linarith)
            nlinarith [Real.mul_self_sqrt hLpos.le, Real.sqrt_nonneg L]
          linarith [hL2_le_sqL]
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
        rw [div_mul_eq_mul_div, one_le_div (by positivity)]; nlinarith [hlogN_ge]
      linarith
    linarith [show (1 - (j : ℝ) / (50 * L2)) * Real.log (N : ℝ) =
      (1 - (j : ℝ) / (100 * L2)) * Real.log (N : ℝ) - (j : ℝ) / (100 * L2) * Real.log (N : ℝ) by ring]
  have hM_vs_target : |(M : ℝ) / Real.log (M : ℝ) - target| ≤ (δ_main / 3) * target := by
    dsimp [target]
    have hN1 : 1 ≤ N := by
      have : (1000000 : ℝ) ≤ (N : ℝ) := by linarith [show (X : ℝ) ≤ (N : ℝ) by exact_mod_cast hXN]
      have hN1e6 : 1000000 ≤ N := by exact_mod_cast this
      omega
    have h1 : (N : ℝ) / (d : ℝ) - 2 ≤ (M : ℝ) := by
      have : ((N - 1 : ℕ) : ℝ) / (d : ℝ) - 1 ≤ (M : ℝ) := hMR_lo
      rw [Nat.cast_sub hN1, Nat.cast_one] at this
      have hdiv1 : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd1) hd_pos.le
      linarith [show ((N : ℝ) - 1) / (d : ℝ) = (N : ℝ) / (d : ℝ) - 1 / (d : ℝ) by ring]
    have h2 : (M : ℝ) ≤ (N : ℝ) / (d : ℝ) := hMR_hi.trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.sub_le N 1) hd_pos.le)
    have h2d : 2 ≤ (δ_main / 3) * ((N : ℝ) / (d : ℝ)) := by
      have h6δ : 6 / δ_main ≤ L := by
        have : 6 / δ_main ≤ 1000 * (C_4 + C_sd + 100) / δ_main :=
          div_le_div_of_nonneg_right (by linarith) hδm_pos.le
        exact this.trans hC4_δ_L
      have hL_le_Nd : L ≤ (N : ℝ) / (d : ℝ) := by
        have hL1 : L ≤ L ^ (20 : ℝ) := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num : (1 : ℝ) ≤ 20)
        have hx10 : (X : ℝ) ^ (1 / 10 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hX'Nd : X' ≤ (N : ℝ) / (d : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) hd_pos.le
        linarith [hL1, hL20_x10, hx10, hX'_ge_x34, hX'Nd]
      have : 6 / δ_main ≤ (N : ℝ) / (d : ℝ) := h6δ.trans hL_le_Nd
      have := (div_le_iff₀ hδm_pos).mp this
      linarith
    have hlo : (1 - δ_main / 3) * ((N : ℝ) / ((d : ℝ) * Real.log (N : ℝ))) ≤ (M : ℝ) / Real.log (M : ℝ) := by
      have hnum_ge : (1 - δ_main / 3) * ((N : ℝ) / (d : ℝ)) ≤ (M : ℝ) := by linarith
      calc (1 - δ_main / 3) * ((N : ℝ) / ((d : ℝ) * Real.log (N : ℝ)))
          = ((1 - δ_main / 3) * ((N : ℝ) / (d : ℝ))) / Real.log (N : ℝ) := by ring
        _ ≤ (M : ℝ) / Real.log (N : ℝ) := div_le_div_of_nonneg_right hnum_ge hlogN_pos.le
        _ ≤ (M : ℝ) / Real.log (M : ℝ) := div_le_div_of_nonneg_left hM_pos.le hlogM_pos hlogM_le
    have hhi : (M : ℝ) / Real.log (M : ℝ) ≤ (1 + δ_main / 3) * ((N : ℝ) / ((d : ℝ) * Real.log (N : ℝ))) := by
      have hj50_δ : (j : ℝ) / (50 * L2) ≤ δ_main / 12 := by linarith [hj_L2_η]
      have hinv : 1 / Real.log (M : ℝ) ≤ (1 + δ_main / 3) / Real.log (N : ℝ) := by
        rw [div_le_div_iff₀ hlogM_pos hlogN_pos, one_mul]
        have h1' : (1 - δ_main / 12) * Real.log (N : ℝ) ≤ Real.log (M : ℝ) := by nlinarith
        nlinarith
      calc (M : ℝ) / Real.log (M : ℝ) = (M : ℝ) * (1 / Real.log (M : ℝ)) := by ring
        _ ≤ ((N : ℝ) / (d : ℝ)) * ((1 + δ_main / 3) / Real.log (N : ℝ)) :=
            mul_le_mul h2 hinv (by positivity) (by positivity)
        _ = (1 + δ_main / 3) * ((N : ℝ) / ((d : ℝ) * Real.log (N : ℝ))) := by ring
    rw [abs_le]; constructor <;> linarith
  have htarget_ge_X' : X' / (2 * L) ≤ target := by
    dsimp [target]
    have h1 : X' ≤ (N : ℝ) / (d : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) hd_pos.le
    calc X' / (2 * L) ≤ ((N : ℝ) / (d : ℝ)) / Real.log (N : ℝ) :=
          div_le_div₀ (by positivity) h1 hlogN_pos (by linarith)
      _ = (N : ℝ) / ((d : ℝ) * Real.log (N : ℝ)) := by ring
  have herr1 : 10 * L ≤ (δ_main / 6) * target := by
    have h1 : 120 * L ^ 2 / δ_main ≤ X' := by
      have h120 : 120 / δ_main ≤ L :=
        (div_le_div_of_nonneg_right (by linarith : (120 : ℝ) ≤ 1000 * (C_4 + C_sd + 100)) hδm_pos.le).trans hC4_δ_L
      have hL3 : L ^ 3 ≤ L ^ (20 : ℝ) := by
        rw [← Real.rpow_natCast L 3]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hx10 : (X : ℝ) ^ (1 / 10 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hstep : 120 * L ^ 2 / δ_main ≤ L ^ 3 := by
        rw [show 120 * L ^ 2 / δ_main = (120 / δ_main) * L ^ 2 by ring]
        nlinarith [sq_nonneg L]
      linarith
    have h2 := (div_le_iff₀ hδm_pos).mp h1
    have h3 : 10 * L ≤ (δ_main / 6) * (X' / (2 * L)) := by
      rw [show (δ_main / 6) * (X' / (2 * L)) = (δ_main * X') / (12 * L) by ring, le_div_iff₀ (by positivity)]
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_left htarget_ge_X' (by positivity))
  have herr2 : C_4 * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ) + 2)) ^ 2 ≤ (δ_main / 6) * target := by
    have hsqM : Real.sqrt (M : ℝ) ≤ Real.sqrt X' := Real.sqrt_le_sqrt hMR_hi
    have hlog2M : Real.log (2 * (M : ℝ) + 2) ≤ 2 * L := by
      have h1 : 2 * (M : ℝ) + 2 ≤ (X : ℝ) ^ 2 := by
        have : (M : ℝ) ≤ 2 * (X : ℝ) := hMR_hi.trans (hX'_le_N.trans (by exact_mod_cast hN2X))
        nlinarith [hX1e6]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2; simpa [hL_def] using h2
    have hC4L : 48 * C_4 * L ^ 3 / δ_main ≤ Real.sqrt X' := by
      have h48 : 48 * C_4 / δ_main ≤ L :=
        (div_le_div_of_nonneg_right (by linarith : 48 * C_4 ≤ 1000 * (C_4 + C_sd + 100)) hδm_pos.le).trans hC4_δ_L
      have hL4 : L ^ 4 ≤ L ^ (20 : ℝ) := by
        rw [← Real.rpow_natCast L 4]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hsqX' : (X : ℝ) ^ (1 / 10 : ℝ) ≤ Real.sqrt X' := by
        have h1 : (X : ℝ) ^ (1 / 10 : ℝ) ≤ (X : ℝ) ^ (3 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h2 : (X : ℝ) ^ (3 / 8 : ℝ) = Real.sqrt ((X : ℝ) ^ (3 / 4 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]; norm_num
        exact h1.trans (h2 ▸ Real.sqrt_le_sqrt hX'_ge_x34)
      have hstep : 48 * C_4 * L ^ 3 / δ_main ≤ L ^ 4 := by
        rw [show 48 * C_4 * L ^ 3 / δ_main = (48 * C_4 / δ_main) * L ^ 3 by ring]
        nlinarith [pow_nonneg hLpos.le 3]
      linarith
    have h1 : C_4 * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ) + 2)) ^ 2 ≤
        (4 * C_4 * L ^ 2) * Real.sqrt X' := by
      have hlg2 : (Real.log (2 * (M : ℝ) + 2)) ^ 2 ≤ 4 * L ^ 2 := by
        have := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2M 2; linarith
      have ha := mul_le_mul (mul_le_mul_of_nonneg_left hsqM hC4.le) hlg2 (sq_nonneg _) (by positivity)
      linarith
    have h2 : (4 * C_4 * L ^ 2) * Real.sqrt X' ≤ (δ_main / 6) * (X' / (2 * L)) := by
      have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδm_pos).mp hC4L) (Real.sqrt_nonneg X')
      rw [show Real.sqrt X' * δ_main * Real.sqrt X' = δ_main * (Real.sqrt X' * Real.sqrt X') by ring,
          Real.mul_self_sqrt hX'_pos.le] at hmul
      rw [show (δ_main / 6) * (X' / (2 * L)) = (δ_main * X') / (12 * L) by ring, le_div_iff₀ (by positivity)]
      linarith
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left htarget_ge_X' (by positivity))
  have herr3 : 20 * (M : ℝ) * Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2 ≤ (δ_main / 6) * target := by
    dsimp [target]
    have hM_le : (M : ℝ) ≤ (N : ℝ) / (d : ℝ) := hMR_hi.trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.sub_le N 1) hd_pos.le)
    have hL2M_le : Real.log (Real.log (M : ℝ)) ≤ 2 * L2 := by
      have h1 := Real.log_le_log hlogM_pos hlogM_le
      have hinvL : 1 / L ≤ 1 := by rw [div_le_one hLpos]; linarith
      have hj2R : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith [hL2_ge, hL2N_le]
    have hlogM_half : Real.log (N : ℝ) / 2 ≤ Real.log (M : ℝ) := by
      have : (j : ℝ) / (50 * L2) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith [hL2_ge]
      nlinarith
    have hlogM_sq : (Real.log (N : ℝ)) ^ 2 / 4 ≤ (Real.log (M : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlogM_half 2; linarith
    have hstep : 20 * (M : ℝ) * Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2 ≤
        (160 * L2 / Real.log (N : ℝ)) * ((N : ℝ) / ((d : ℝ) * Real.log (N : ℝ))) := by
      have hnum : 20 * (M : ℝ) * Real.log (Real.log (M : ℝ)) ≤ 40 * ((N : ℝ) / (d : ℝ)) * L2 := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left hM_le (by norm_num : (0 : ℝ) ≤ 20)) hL2M_le
          (Real.log_nonneg (by linarith [hlogM_half, hlogN_ge, hL_ge])) (by positivity)
        linarith
      calc 20 * (M : ℝ) * Real.log (Real.log (M : ℝ)) / (Real.log (M : ℝ)) ^ 2
          ≤ (40 * ((N : ℝ) / (d : ℝ)) * L2) / ((Real.log (N : ℝ)) ^ 2 / 4) :=
            div_le_div₀ (by positivity) hnum (by positivity) hlogM_sq
        _ = (160 * L2 / Real.log (N : ℝ)) * ((N : ℝ) / ((d : ℝ) * Real.log (N : ℝ))) := by
            field_simp [hd_pos.ne', hlogN_pos.ne']; ring
    have h160 : 160 * L2 / Real.log (N : ℝ) ≤ δ_main / 6 := by
      have h1 : 160 * L2 / Real.log (N : ℝ) ≤ 160 / Real.sqrt L := by
        calc 160 * L2 / Real.log (N : ℝ) ≤ 160 * Real.sqrt L / L :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hL2_le_sqL (by norm_num)) hLpos hlogN_ge
          _ = 160 / Real.sqrt L := by
              rw [div_eq_div_iff hLpos.ne' (Real.sqrt_pos.mpr hLpos).ne']
              nlinarith [Real.mul_self_sqrt hLpos.le]
      have h2 : 160 / Real.sqrt L ≤ δ_main / 6 := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hLpos) (by norm_num)]
        have h3 : 960 / δ_main ≤ Real.sqrt L :=
          (div_le_div_of_nonneg_right (by linarith : (960 : ℝ) ≤ 1000 * (C_4 + C_sd + 100)) hδm_pos.le).trans hC4_δ_sqL
        have := (div_le_iff₀ hδm_pos).mp h3
        linarith
      exact h1.trans h2
    exact hstep.trans (mul_le_mul_of_nonneg_right h160 (by positivity))
  have htri1 := abs_sub_le K1 (((Finset.Icc 3 M).filter Nat.Prime).card : ℝ) target
  have htri2 := abs_sub_le (((Finset.Icc 3 M).filter Nat.Prime).card : ℝ) (∑ n ∈ Finset.Icc 3 M, 1 / Real.log (n : ℝ)) target
  have htri3 := abs_sub_le (∑ n ∈ Finset.Icc 3 M, 1 / Real.log (n : ℝ)) ((M : ℝ) / Real.log (M : ℝ)) target
  linarith

set_option maxHeartbeats 2400000 in
lemma ksum_eval_sd_case
    {C_sd X0_sd L L2 δ_main η δ_Γ c_small : ℝ} {X N d j t : ℕ} {sqfree : Bool}
    (hCsd : 0 < C_sd) (hδm_pos : 0 < δ_main)
    (hη_pos : 0 < η) (hη_le40 : η ≤ 1 / 40) (hη_le_δ : η ≤ δ_main / 40)
    (hδΓ_pos : 0 < δ_Γ) (hδΓ : ∀ x : ℝ, dist x 0 < δ_Γ → |Real.Gamma (1 + x) - 1| < η)
    (hj : 2 ≤ j) (ht1 : 1 ≤ t) (ht_lt : t < j - 1)
    (hSD_1 : ∀ X : ℝ, X0_sd ≤ X →
      let pR : ℕ := sInf {p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)}
      let Rp : ℝ := ((1 : ℝ) + (pR : ℝ)) / 2
      let R1g : ℝ := ((1 : ℝ) + Rp) / 2
      let R1f : ℝ := ((1 : ℝ) + ((1 : ℝ) + 1)) / 2
      ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ X ^ 2 →
        let varpi : ℕ := if Even b then 0 else 1
        let sb : ℝ := ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)
        let mX : ℝ := Real.log (Real.log X) - sb
        let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)) then rho d else 0
        (∀ r : ℕ, (r : ℝ) ≤ R1g * mX →
          (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ 1 → (p : ℤ) ∣ b) →
          let xi : ℝ := (r : ℝ) / mX
          let main : ℝ := X / Real.log X * mX ^ r / (Nat.factorial r : ℝ)
          ∃ G_val : ℝ,
            Filter.Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range y).filter Nat.Prime,
              Real.exp (xi * Real.log (1 - 1 / (p : ℝ))) *
              (if 2 < p ∧ ¬ ((p : ℤ) ∣ b) then 1 + ((p : ℝ) - 1) * xi / (((p : ℝ) - 2) * ((p : ℝ) - xi))
                else if p = 2 then (if Even b then 1 else 1 / (2 - xi)) else 1)) Filter.atTop (nhds G_val) ∧
            |(∑ d ∈ Finset.Icc 1 (Nat.floor X), if ArithmeticFunction.cardFactors d = r + 1 + varpi then rfun d else 0) -
              main * (Real.exp (sb * xi) * G_val / Real.Gamma (1 + xi))| ≤
              C_sd * main * ((r : ℝ) + 1) / mX ^ 2) ∧
        (∀ r : ℕ, (r : ℝ) ≤ R1f * mX →
          let xi : ℝ := (r : ℝ) / mX
          let main : ℝ := X / Real.log X * mX ^ r / (Nat.factorial r : ℝ)
          ∃ Gb_val : ℝ,
            Filter.Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range y).filter Nat.Prime,
              Real.exp (xi * Real.log (1 - 1 / (p : ℝ))) *
              (if 2 < p ∧ ¬ ((p : ℤ) ∣ b) then 1 + ((p : ℝ) - 1) * xi / (((p : ℝ) - 2) * (p : ℝ))
                else if p = 2 then (if Even b then 1 else 1 / 2) else 1)) Filter.atTop (nhds Gb_val) ∧
            |(∑ d ∈ Finset.Icc 1 (Nat.floor X), if ArithmeticFunction.cardFactors d = r + 1 + varpi then
              (if Squarefree d then (1 : ℝ) else 0) * rfun d else 0) -
              main * (Real.exp (sb * xi) * Gb_val / Real.Gamma (1 + xi))| ≤
              C_sd * main * ((r : ℝ) + 1) / mX ^ 2))
    (hXpos : (0 : ℝ) < (X : ℝ)) (hEvN : Even N) (hXN : X ≤ N) (hN2X : N ≤ 2 * X) (hNpos : (0 : ℝ) < (N : ℝ))
    (hd1 : 1 ≤ d) (hd_pos : (0 : ℝ) < (d : ℝ))
    (hL_def : L = Real.log (X : ℝ)) (hL_ge : (100000000 : ℝ) ≤ L) (hLpos : 0 < L)
    (hL2_ge : 1000 * (j : ℝ) ≤ L2) (hL2_ge1000 : (1000 : ℝ) ≤ L2) (hL2pos : 0 < L2)
    (hc_def : c_small = min (1 / 10 : ℝ) (η / (200 * (((j - 1 : ℕ) : ℝ) + 1))))
    (hc_pos : 0 < c_small)
    (hL_j_η : 1000 * (j : ℝ) / η ≤ L)
    (hL2_δΓ : 4 * ((j - 1 : ℕ) : ℝ) / δ_Γ ≤ L2)
    (hL2_η : 200 * (((j - 1 : ℕ) : ℝ) + 1) / η ≤ L2)
    (hL2_Csd : 100 * (4 * C_sd + 100) * (((j - 1 : ℕ) : ℝ) + 1) / δ_main ≤ L2)
    (hL2_jη : 1000 * (j : ℝ) * (((j - 1 : ℕ) : ℝ) + 1) / η ≤ L2)
    (hsN_csmall : 12 * Real.log (Real.log (Real.log (X : ℝ))) + 34 ≤ c_small * L2)
    (hlogN_pos : 0 < Real.log (N : ℝ))
    (hL2N_ge : L2 ≤ Real.log (Real.log (N : ℝ))) (hL2N_le : Real.log (Real.log (N : ℝ)) ≤ L2 + 1 / L)
    (hX'_ge_X0 : X0_sd ≤ ((N - 1 : ℕ) : ℝ) / (d : ℝ))
    (hX'_ge1e5 : (100000 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / (d : ℝ))
    (hN_le_X'2 : (N : ℝ) ≤ (((N - 1 : ℕ) : ℝ) / (d : ℝ)) ^ 2)
    (hlogX'_le : Real.log (((N - 1 : ℕ) : ℝ) / (d : ℝ)) ≤ Real.log (N : ℝ))
    (hlogX'_ge : (1 - (j : ℝ) / (100 * L2)) * Real.log (N : ℝ) ≤ Real.log (((N - 1 : ℕ) : ℝ) / (d : ℝ)))
    (hlogX'_pos : 0 < Real.log (((N - 1 : ℕ) : ℝ) / (d : ℝ)))
    (hj_L2_η : (j : ℝ) / (50 * L2) ≤ η / 10) :
    let r' : ℕ := j - 1
    let K_td : ℝ := ∑ k ∈ (Finset.Icc 1 ((N - 1) / d)).filter (fun k =>
      ArithmeticFunction.cardFactors k = j - t ∧ (sqfree = true → Squarefree k)), rfun N k
    let target : ℝ := (N : ℝ) / ((d : ℝ) * Real.log (N : ℝ)) * L2 ^ (r' - t) / (Nat.factorial (r' - t) : ℝ)
    |K_td - target| ≤ δ_main * target := by
  intro r' K_td target
  let X' : ℝ := ((N - 1 : ℕ) : ℝ) / (d : ℝ)
  have hflX' : Nat.floor X' = (N - 1) / d := Nat.floor_div_eq_div (N - 1) d
  have hX'_pos : 0 < X' := by linarith
  have hEvZ : Even (N : ℤ) := by rcases hEvN with ⟨k, hk⟩; exact ⟨(k : ℤ), by exact_mod_cast hk⟩
  have hr'_pos : 1 ≤ r' := by dsimp [r']; omega
  have hr'_R : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'_pos
  have hj2R : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) < (N : ℝ) := hNpos
    have : 0 < N := by exact_mod_cast this
    omega
  have htarget_pos : 0 < target := by dsimp [target]; positivity
  let pR : ℕ := sInf {p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)}
  have hpR_ne : ({p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)}).Nonempty := ⟨2, Nat.prime_two, by norm_num⟩
  have hpR_mem : pR.Prime ∧ (1 : ℝ) < (pR : ℝ) := Nat.sInf_mem hpR_ne
  let R1g : ℝ := ((1 : ℝ) + ((1 : ℝ) + (pR : ℝ)) / 2) / 2
  have h1_lt_R1g : (1 : ℝ) < R1g := by dsimp [R1g]; linarith [hpR_mem.2]
  let r'_t : ℕ := r' - t
  have hrt_pos : 1 ≤ r'_t := by dsimp [r'_t, r']; omega
  have hrt_le : r'_t ≤ r' := Nat.sub_le r' t
  have hjt_eq : r'_t + 1 + (if Even (N : ℤ) then 0 else 1) = j - t := by
    rw [if_pos hEvZ]; dsimp [r'_t, r']; omega
  have hb_ne : (N : ℤ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hb_le : (Int.natAbs (N : ℤ) : ℝ) ≤ X' ^ 2 := by rw [Int.natAbs_natCast]; exact hN_le_X'2
  obtain ⟨hSD_J, hSD_Jb⟩ := hSD_1 X' hX'_ge_X0 (N : ℤ) hb_ne hb_le
  have hL2X'_le : Real.log (Real.log X') ≤ L2 + 1 / L :=
    (Real.log_le_log hlogX'_pos hlogX'_le).trans hL2N_le
  have hL2X'_ge : L2 - (j : ℝ) / (50 * L2) ≤ Real.log (Real.log X') := by
    have h1 := Real.log_le_log (by
      have : (j : ℝ) / (100 * L2) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith [hL2_ge]
      nlinarith) hlogX'_ge
    rw [Real.log_mul (by
      have : (j : ℝ) / (100 * L2) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith [hL2_ge]
      linarith) hlogN_pos.ne'] at h1
    have hlb := (log_one_sub_bounds (u := (j : ℝ) / (100 * L2)) (by positivity) (by
      rw [div_le_iff₀ (by positivity)]; linarith [hL2_ge])).1
    have hu_le : 2 * ((j : ℝ) / (100 * L2)) ^ 2 ≤ (j : ℝ) / (100 * L2) := by
      have hu12 : (j : ℝ) / (100 * L2) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith [hL2_ge]
      nlinarith [show (0 : ℝ) ≤ (j : ℝ) / (100 * L2) by positivity]
    dsimp [X']
    linarith [hL2N_ge, show -((j : ℝ) / (100 * L2)) - (j : ℝ) / (100 * L2) = -((j : ℝ) / (50 * L2)) by ring]
  have hsN_nn : 0 ≤ sN N := Finset.sum_nonneg fun _ _ => by positivity
  have hX1000 : 1000 ≤ X := by
    have h1 : (1000 : ℝ) ≤ (X : ℝ) := by
      have : Real.exp 1000 ≤ (X : ℝ) := by
        have hL1000 : (1000 : ℝ) ≤ Real.log (X : ℝ) := by linarith [hL_def, hL_ge]
        simpa [Real.exp_log hXpos] using Real.exp_le_exp.mpr hL1000
      linarith [Real.add_one_le_exp (1000 : ℝ)]
    exact_mod_cast h1
  have hsN_le : sN N ≤ c_small * L2 :=
    (sN_le_mertens_log3 hX1000 (by linarith [hL_def, hL_ge]) (by omega) hN2X).trans hsN_csmall
  let mX' : ℝ := Real.log (Real.log X') - sN N
  let ξ' : ℝ := (r'_t : ℝ) / mX'
  have hmX'_vs_L2 : |mX' - L2| ≤ 2 * c_small * L2 := by
    have h1 : (j : ℝ) / (50 * L2) ≤ (c_small / 2) * L2 := by
      have hdiv : 1000 * (j : ℝ) * ((r' : ℝ) + 1) ≤ L2 * η := (div_le_iff₀ hη_pos).mp hL2_jη
      have hB1 : (j : ℝ) / (50 * L2) ≤ (1 / 20 : ℝ) * L2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hL2_ge, hj2R, hL2_ge1000]
      have hB2 : (j : ℝ) / (50 * L2) ≤ (η / (400 * ((r' : ℝ) + 1))) * L2 := by
        rw [div_le_iff₀ (by positivity)]
        have h3 : (j : ℝ) * (400 * ((r' : ℝ) + 1)) ≤ η * L2 := by nlinarith only [hdiv, hr'_R, hj2R]
        have h4 : η * L2 ≤ η * (50 * L2 * L2) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hL2_ge1000]) hη_pos.le
        have h5 : (j : ℝ) ≤ (η / (400 * ((r' : ℝ) + 1))) * (50 * L2 * L2) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith only [h3, h4, hr'_R]
        linarith only [h5, show (η / (400 * ((r' : ℝ) + 1))) * L2 * (50 * L2) =
          (η / (400 * ((r' : ℝ) + 1))) * (50 * L2 * L2) by ring]
      rw [hc_def]
      change (j : ℝ) / (50 * L2) ≤ min (1 / 10 : ℝ) (η / (200 * ((r' : ℝ) + 1))) / 2 * L2
      rcases min_cases (1 / 10 : ℝ) (η / (200 * ((r' : ℝ) + 1))) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith only [hB1, show (1 / 10 : ℝ) / 2 * L2 = (1 / 20 : ℝ) * L2 by ring]
      · rw [h]; linarith only [hB2, show η / (200 * ((r' : ℝ) + 1)) / 2 * L2 = (η / (400 * ((r' : ℝ) + 1))) * L2 by
          field_simp [(show (r' : ℝ) + 1 ≠ 0 by positivity)]; ring]
    have h2 : 1 / L ≤ (c_small / 2) * L2 := by
      have hinv : 1 / L ≤ η / (1000 * (j : ℝ)) := by
        rw [div_le_div_iff₀ hLpos (by positivity), one_mul]
        linarith only [(div_le_iff₀ hη_pos).mp hL_j_η]
      have hB1 : 1 / L ≤ (1 / 20 : ℝ) * L2 := by
        have h1L : 1 / L ≤ 1 := by rw [div_le_one hLpos]; linarith only [hL_ge]
        linarith only [h1L, hL2_ge1000]
      have hB2 : 1 / L ≤ (η / (400 * ((r' : ℝ) + 1))) * L2 := by
        have hjr : (r' : ℝ) + 1 = (j : ℝ) := by
          have : r' + 1 = j := by dsimp [r']; omega
          exact_mod_cast this
        have h3 : η / (1000 * (j : ℝ)) ≤ (η / (400 * ((r' : ℝ) + 1))) * L2 := by
          rw [hjr, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have h400 : 400 * (j : ℝ) ≤ L2 * (1000 * (j : ℝ)) := by nlinarith only [hj2R, hL2_ge1000]
          have := mul_le_mul_of_nonneg_left h400 hη_pos.le
          linarith only [this, show η * (L2 * (1000 * (j : ℝ))) = η * L2 * (1000 * (j : ℝ)) by ring]
        exact hinv.trans h3
      rw [hc_def]
      change 1 / L ≤ min (1 / 10 : ℝ) (η / (200 * ((r' : ℝ) + 1))) / 2 * L2
      rcases min_cases (1 / 10 : ℝ) (η / (200 * ((r' : ℝ) + 1))) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith only [hB1, show (1 / 10 : ℝ) / 2 * L2 = (1 / 20 : ℝ) * L2 by ring]
      · rw [h]; linarith only [hB2, show η / (200 * ((r' : ℝ) + 1)) / 2 * L2 = (η / (400 * ((r' : ℝ) + 1))) * L2 by
          field_simp [(show (r' : ℝ) + 1 ≠ 0 by positivity)]; ring]
    rw [abs_le]; dsimp [mX']; constructor <;> linarith only [hL2X'_le, hL2X'_ge, hsN_nn, hsN_le, h1, h2]
  have hmX'_ge_half : L2 / 2 ≤ mX' := by
    have hc10 : c_small ≤ 1 / 10 := hc_def ▸ min_le_left _ _
    have h1 := (abs_le.mp hmX'_vs_L2).1
    nlinarith only [hc10, h1, hL2pos]
  have hmX'_pos : 0 < mX' := by linarith only [hmX'_ge_half, hL2pos]
  have hξ'_nn : 0 ≤ ξ' := div_nonneg (Nat.cast_nonneg _) hmX'_pos.le
  have hξ'_le : ξ' ≤ 2 * (r' : ℝ) / L2 := by
    dsimp [ξ']
    have hrt_R : (r'_t : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hrt_le
    calc (r'_t : ℝ) / mX' ≤ (r' : ℝ) / (L2 / 2) := div_le_div₀ (Nat.cast_nonneg r') hrt_R (by positivity) hmX'_ge_half
      _ = 2 * (r' : ℝ) / L2 := by ring
  have hξ'_lt_δΓ : ξ' < δ_Γ := by
    have h1 : 2 * (r' : ℝ) / L2 ≤ δ_Γ / 2 := by
      rw [div_le_iff₀ hL2pos]; linarith [(div_le_iff₀ hδΓ_pos).mp hL2_δΓ]
    linarith
  have hξ'_le_η : ξ' ≤ η / 100 := by
    have h1 : 2 * (r' : ℝ) / L2 ≤ η / 100 := by
      rw [div_le_iff₀ hL2pos]; have := (div_le_iff₀ hη_pos).mp hL2_η; nlinarith
    exact hξ'_le.trans h1
  have hξ'_14 : ξ' ≤ 1 / 4 := by linarith
  have hrt_le_R1g : (r'_t : ℝ) ≤ R1g * mX' := by
    have h1 : (r'_t : ℝ) ≤ L2 / 2 := by
      have : (r'_t : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show r'_t ≤ j by omega)
      linarith [hL2_ge]
    nlinarith [h1_lt_R1g, hmX'_ge_half]
  have hrt_le_R1f : (r'_t : ℝ) ≤ ((1 : ℝ) + ((1 : ℝ) + 1)) / 2 * mX' := by
    have h1 : (r'_t : ℝ) ≤ L2 / 2 := by
      have : (r'_t : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show r'_t ≤ j by omega)
      linarith [hL2_ge]
    nlinarith [hmX'_ge_half]
  have heuler_small : 2 * (13 + 2 * sN N) * ξ' ≤ η := by
    have hsξ : sN N * ξ' ≤ η / 20 := by
      have h1 : sN N * ξ' ≤ (c_small * L2) * (2 * (r' : ℝ) / L2) :=
        mul_le_mul hsN_le hξ'_le hξ'_nn (by positivity)
      have h2 : (c_small * L2) * (2 * (r' : ℝ) / L2) = 2 * c_small * (r' : ℝ) := by field_simp [hL2pos.ne']
      have hc_η : c_small ≤ η / (200 * ((r' : ℝ) + 1)) := hc_def ▸ min_le_right _ _
      have h3 : 2 * c_small * (r' : ℝ) ≤ η / 20 := by
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_η (by norm_num : (0 : ℝ) ≤ 2)) (Nat.cast_nonneg r')
        have h4 : 2 * (η / (200 * ((r' : ℝ) + 1))) * (r' : ℝ) ≤ η / 20 := by
          rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hη_pos, hr'_R]
        exact hmul.trans h4
      linarith
    linarith
  let main_t : ℝ := X' / Real.log X' * mX' ^ r'_t / (Nat.factorial r'_t : ℝ)
  have hSD_both : ∃ G_val : ℝ, |G_val - 1| ≤ η ∧
      |K_td - main_t * (Real.exp (sN N * ξ') * G_val / Real.Gamma (1 + ξ'))| ≤
        C_sd * main_t * ((r'_t : ℝ) + 1) / mX' ^ 2 := by
    have hK_eq_sd : K_td = ∑ k ∈ Finset.Icc 1 (Nat.floor X'),
        if ArithmeticFunction.cardFactors k = r'_t + 1 + (if Even (N : ℤ) then 0 else 1) then
          (if sqfree = true then (if Squarefree k then (1 : ℝ) else 0) else 1) *
          (if Nat.Coprime k (Int.natAbs (N : ℤ)) ∧ Even ((N : ℤ) * (k : ℤ)) then rho k else 0)
        else 0 := by
      dsimp [K_td]
      rw [hflX', hjt_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold rfun
      have hEvNk : Even (N * k) := hEvN.mul_right k
      have hEvNkZ : Even ((N : ℤ) * (k : ℤ)) := hEvZ.mul_right (k : ℤ)
      simp only [Int.natAbs_natCast, hEvNk, hEvNkZ, and_true]
      cases sqfree
      · simp only [Bool.false_eq_true, ↓reduceIte, false_implies, and_true, one_mul]
      · simp only [↓reduceIte, true_implies]
        by_cases h1 : ArithmeticFunction.cardFactors k = j - t <;> by_cases h2 : Squarefree k <;> simp [h1, h2]
    have hsN_eq : ∑ p ∈ (Int.natAbs (N : ℤ)).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ) = sN N := by
      unfold sN; rw [Int.natAbs_natCast]
    cases sqfree
    · have hvac : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ 1 → (p : ℤ) ∣ (N : ℤ) := fun p hp hle => by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        linarith
      obtain ⟨G_val, hG_tend, hG_bd⟩ := hSD_J r'_t (by rw [hsN_eq]; exact hrt_le_R1g) hvac
      have hG_near : |G_val - 1| ≤ η := by
        have hclosed : ∀ y : ℕ, G N ξ' y ∈ Set.Icc (1 - η) (1 + η) := fun y => by
          have h := (euler_Gb_G_near_one hEvN (by omega) hξ'_nn hξ'_14 (by linarith) y).2
          rw [Set.mem_Icc]; constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
        have hmatch : (fun y : ℕ => ∏ p ∈ (Finset.range y).filter Nat.Prime,
            Real.exp (ξ' * Real.log (1 - 1 / (p : ℝ))) *
            (if 2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ)) then 1 + ((p : ℝ) - 1) * ξ' / (((p : ℝ) - 2) * ((p : ℝ) - ξ'))
              else if p = 2 then (if Even (N : ℤ) then 1 else 1 / (2 - ξ')) else 1)) = G N ξ' := by
          funext y; unfold G Phi
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2
          congr 1
          by_cases h1 : 2 < p ∧ ¬ (p ∣ N)
          · have h1z : 2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ)) := ⟨h1.1, fun hd => h1.2 (Int.ofNat_dvd.mp hd)⟩
            have h1p : p.Prime ∧ 2 < p ∧ ¬ (p ∣ N) := ⟨hpp, h1.1, h1.2⟩
            simp [h1z, h1p]
          · have h1z : ¬ (2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ))) := fun h => h1 ⟨h.1, fun hd => h.2 (Int.ofNat_dvd.mpr hd)⟩
            have h1p : ¬ (p.Prime ∧ 2 < p ∧ ¬ (p ∣ N)) := fun h => h1 ⟨h.2.1, h.2.2⟩
            simp [h1z, h1p, hEvZ, hEvN]
        have hG_tend' : Filter.Tendsto (G N ξ') Filter.atTop (nhds G_val) := by
          dsimp only [mX', ξ'] at hmatch
          rw [← hmatch]
          rw [hsN_eq] at hG_tend
          exact hG_tend
        have hmem := isClosed_Icc.mem_of_tendsto hG_tend' (Filter.Eventually.of_forall hclosed)
        rw [abs_le]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      refine ⟨G_val, hG_near, ?_⟩
      rw [hK_eq_sd]
      dsimp only [main_t, mX', ξ', rho]
      rw [hsN_eq] at hG_bd
      simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using hG_bd
    · obtain ⟨Gb_val, hGb_tend, hGb_bd⟩ := hSD_Jb r'_t (by rw [hsN_eq]; exact hrt_le_R1f)
      have hGb_near : |Gb_val - 1| ≤ η := by
        have hclosed : ∀ y : ℕ, Gb N ξ' y ∈ Set.Icc (1 - η) (1 + η) := fun y => by
          have h := (euler_Gb_G_near_one hEvN (by omega) hξ'_nn hξ'_14 (by linarith) y).1
          rw [Set.mem_Icc]; constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
        have hmatch : (fun y : ℕ => ∏ p ∈ (Finset.range y).filter Nat.Prime,
            Real.exp (ξ' * Real.log (1 - 1 / (p : ℝ))) *
            (if 2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ)) then 1 + ((p : ℝ) - 1) * ξ' / (((p : ℝ) - 2) * (p : ℝ))
              else if p = 2 then (if Even (N : ℤ) then 1 else 1 / 2) else 1)) = Gb N ξ' := by
          funext y; unfold Gb Phib
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2
          congr 1
          by_cases h1 : 2 < p ∧ ¬ (p ∣ N)
          · have h1z : 2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ)) := ⟨h1.1, fun hd => h1.2 (Int.ofNat_dvd.mp hd)⟩
            have h1p : p.Prime ∧ 2 < p ∧ ¬ (p ∣ N) := ⟨hpp, h1.1, h1.2⟩
            simp [h1z, h1p]
          · have h1z : ¬ (2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ))) := fun h => h1 ⟨h.1, fun hd => h.2 (Int.ofNat_dvd.mpr hd)⟩
            have h1p : ¬ (p.Prime ∧ 2 < p ∧ ¬ (p ∣ N)) := fun h => h1 ⟨h.2.1, h.2.2⟩
            simp [h1z, h1p, hEvZ, hEvN]
        have hGb_tend' : Filter.Tendsto (Gb N ξ') Filter.atTop (nhds Gb_val) := by
          dsimp only [mX', ξ'] at hmatch
          rw [← hmatch]
          rw [hsN_eq] at hGb_tend
          exact hGb_tend
        have hmem := isClosed_Icc.mem_of_tendsto hGb_tend' (Filter.Eventually.of_forall hclosed)
        rw [abs_le]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      refine ⟨Gb_val, hGb_near, ?_⟩
      rw [hK_eq_sd]
      dsimp only [main_t, mX', ξ', rho]
      rw [hsN_eq] at hGb_bd
      simpa only [↓reduceIte] using hGb_bd
  obtain ⟨G_val, hG_near, hSD_bd⟩ := hSD_both
  have hfactor_eq : main_t * (Real.exp (sN N * ξ') * G_val / Real.Gamma (1 + ξ')) =
      target * (((((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (Real.log (N : ℝ) / Real.log X')) *
        ((mX' / L2) ^ r'_t * (Real.exp (sN N * ξ') * G_val / Real.Gamma (1 + ξ')))) := by
    dsimp [main_t, target, X', r'_t]
    rw [div_pow]
    field_simp [hNpos.ne', hd_pos.ne', hlogN_pos.ne', hlogX'_pos.ne', hL2pos.ne',
      (show (Nat.factorial (r' - t) : ℝ) ≠ 0 by positivity)]
  have hFA_lo : 1 - η ≤ (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (Real.log (N : ℝ) / Real.log X') := by
    have h1 : 1 - η ≤ ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by
      rw [Nat.cast_sub hN1, Nat.cast_one, sub_div, div_self hNpos.ne']
      have h1N : 1 / (N : ℝ) ≤ η := by
        have hLη : 1 / L ≤ η := by
          rw [div_le_iff₀ hLpos]
          have := (div_le_iff₀ hη_pos).mp hL_j_η
          nlinarith
        have hLN : L ≤ (N : ℝ) := by
          rw [hL_def]
          have hXN_R : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXN
          exact (Real.log_le_sub_one_of_pos hXpos).trans (by linarith only [hXN_R])
        exact (one_div_le_one_div_of_le hLpos hLN).trans hLη
      linarith only [h1N]
    have h2 : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log X' := (one_le_div hlogX'_pos).mpr hlogX'_le
    exact h1.trans (le_mul_of_one_le_right (by linarith only [h1, hη_le40]) h2)
  have hFA_hi : (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (Real.log (N : ℝ) / Real.log X') ≤ 1 + η := by
    have h1 : ((N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hNpos).mpr (by exact_mod_cast Nat.sub_le N 1)
    have h2 : Real.log (N : ℝ) / Real.log X' ≤ 1 + η := by
      rw [div_le_iff₀ hlogX'_pos]
      have h3 : (1 - η / 10) * Real.log (N : ℝ) ≤ Real.log X' := by
        have h100 : (j : ℝ) / (100 * L2) ≤ η / 10 := by
          have hnn : (0 : ℝ) ≤ (j : ℝ) / (100 * L2) := by positivity
          linarith only [hj_L2_η, hnn, show (j : ℝ) / (50 * L2) = 2 * ((j : ℝ) / (100 * L2)) by ring]
        dsimp [X']
        nlinarith only [h100, hlogX'_ge, hlogN_pos]
      dsimp [X'] at h3 ⊢
      have hprod1 : (1 : ℝ) ≤ (1 + η) * (1 - η / 10) := by nlinarith only [hη_pos, hη_le40]
      have hmul := mul_le_mul_of_nonneg_left h3 (by linarith only [hη_pos] : 0 ≤ 1 + η)
      have h1N : Real.log (N : ℝ) ≤ ((1 + η) * (1 - η / 10)) * Real.log (N : ℝ) :=
        le_mul_of_one_le_left hlogN_pos.le hprod1
      linarith only [h1N, hmul, show (1 + η) * ((1 - η / 10) * Real.log (N : ℝ)) =
        ((1 + η) * (1 - η / 10)) * Real.log (N : ℝ) by ring]
    exact (mul_le_of_le_one_left (div_nonneg hlogN_pos.le hlogX'_pos.le) h1).trans h2
  have hFB : |(mX' / L2) ^ r'_t - 1| ≤ η := by
    have hratio : |mX' / L2 - 1| ≤ 2 * c_small := by
      rw [show mX' / L2 - 1 = (mX' - L2) / L2 by field_simp [hL2pos.ne'], abs_div, abs_of_pos hL2pos,
          div_le_iff₀ hL2pos]
      exact hmX'_vs_L2
    have h1_le : mX' / L2 ≤ 1 + 2 * c_small := by linarith [(abs_le.mp hratio).2]
    have h0_le : 0 ≤ mX' / L2 := div_nonneg hmX'_pos.le hL2pos.le
    have hpow_sub := abs_pow_sub_pow_le (a := mX' / L2) (b := 1) (M := 1 + 2 * c_small)
      (by rw [abs_of_nonneg h0_le]; exact h1_le) (by rw [abs_one]; linarith) (by linarith) r'_t
    rw [one_pow] at hpow_sub
    have hMpow : (1 + 2 * c_small) ^ (r'_t - 1) ≤ 2 := by
      have h1 : 1 + 2 * c_small ≤ Real.exp (2 * c_small) := by linarith [Real.add_one_le_exp (2 * c_small)]
      have h2 : (1 + 2 * c_small) ^ (r'_t - 1) ≤ Real.exp (((r'_t - 1 : ℕ) : ℝ) * (2 * c_small)) := by
        rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) h1 (r'_t - 1)
      have h3 : ((r'_t - 1 : ℕ) : ℝ) * (2 * c_small) ≤ 1 / 2 := by
        have hrt_le_r : ((r'_t - 1 : ℕ) : ℝ) ≤ (r' : ℝ) := by exact_mod_cast (show r'_t - 1 ≤ r' by omega)
        have hc_η : c_small ≤ η / (200 * ((r' : ℝ) + 1)) := hc_def ▸ min_le_right _ _
        have hstep : ((r'_t - 1 : ℕ) : ℝ) * (2 * c_small) ≤ 2 * (r' : ℝ) * (η / (200 * ((r' : ℝ) + 1))) := by
          have := mul_le_mul hrt_le_r (mul_le_mul_of_nonneg_left hc_η (by norm_num : (0 : ℝ) ≤ 2)) (by positivity) (Nat.cast_nonneg r')
          linarith only [this]
        have h4 : 2 * (r' : ℝ) * (η / (200 * ((r' : ℝ) + 1))) ≤ η / 100 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hη_pos, hr'_R]
        linarith only [hstep, h4, hη_le40]
      have h4 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith only [hsq, he, Real.exp_pos (1 / 2 : ℝ)]
      exact h2.trans ((Real.exp_le_exp.mpr h3).trans h4)
    have hstep1 : (r'_t : ℝ) * (1 + 2 * c_small) ^ (r'_t - 1) * |mX' / L2 - 1| ≤
        4 * (r' : ℝ) * c_small := by
      have hrt_R : (r'_t : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hrt_le
      have ha := mul_le_mul hrt_R hMpow (by positivity) (Nat.cast_nonneg r')
      have hb := mul_le_mul ha hratio (abs_nonneg _) (by positivity)
      linarith only [hb]
    have hstep2 : 4 * (r' : ℝ) * c_small ≤ η := by
      have hc_η : c_small ≤ η / (200 * ((r' : ℝ) + 1)) := hc_def ▸ min_le_right _ _
      have h1 := mul_le_mul_of_nonneg_left hc_η (show 0 ≤ 4 * (r' : ℝ) by positivity)
      have h2 : 4 * (r' : ℝ) * (η / (200 * ((r' : ℝ) + 1))) ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith only [hη_pos, hr'_R]
      exact h1.trans h2
    exact hpow_sub.trans (hstep1.trans hstep2)
  have hFC_lo : 1 ≤ Real.exp (sN N * ξ') := Real.one_le_exp (mul_nonneg hsN_nn hξ'_nn)
  have hFC_hi : Real.exp (sN N * ξ') ≤ 1 + η := by
    have hsξ : sN N * ξ' ≤ η / 2 := by
      have h1 : sN N * ξ' ≤ (c_small * L2) * (2 * (r' : ℝ) / L2) :=
        mul_le_mul hsN_le hξ'_le hξ'_nn (by positivity)
      have h2 : (c_small * L2) * (2 * (r' : ℝ) / L2) = 2 * c_small * (r' : ℝ) := by field_simp [hL2pos.ne']
      have hc_η : c_small ≤ η / (200 * ((r' : ℝ) + 1)) := hc_def ▸ min_le_right _ _
      have h3 : 2 * c_small * (r' : ℝ) ≤ η / 2 := by
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_η (by norm_num : (0 : ℝ) ≤ 2)) (Nat.cast_nonneg r')
        have h4 : 2 * (η / (200 * ((r' : ℝ) + 1))) * (r' : ℝ) ≤ η / 2 := by
          rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hη_pos, hr'_R]
        exact hmul.trans h4
      linarith only [h1, h2, h3]
    have habs := Real.abs_exp_sub_one_le (x := sN N * ξ') (by rw [abs_of_nonneg (mul_nonneg hsN_nn hξ'_nn)]; linarith only [hsξ, hη_le40])
    rw [abs_of_nonneg (by linarith only [hFC_lo] : 0 ≤ Real.exp (sN N * ξ') - 1), abs_of_nonneg (mul_nonneg hsN_nn hξ'_nn)] at habs
    linarith only [habs, hsξ]
  have hGam_near : |Real.Gamma (1 + ξ') - 1| < η := by
    apply hδΓ; rw [Real.dist_eq, sub_zero, abs_of_nonneg hξ'_nn]; exact hξ'_lt_δΓ
  have hFD_lo : 1 - η ≤ Real.Gamma (1 + ξ') := by linarith only [(abs_lt.mp hGam_near).1]
  have hFD_hi : Real.Gamma (1 + ξ') ≤ 1 + η := by linarith only [(abs_lt.mp hGam_near).2]
  have hFD_pos : 0 < Real.Gamma (1 + ξ') := by linarith only [hFD_lo, hη_le40]
  have hprod_near : |((((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (Real.log (N : ℝ) / Real.log X')) *
      ((mX' / L2) ^ r'_t * (Real.exp (sN N * ξ') * G_val / Real.Gamma (1 + ξ'))) - 1| ≤ δ_main / 2 := by
    have hB_lo : 1 - η ≤ (mX' / L2) ^ r'_t := by linarith only [(abs_le.mp hFB).1]
    have hB_hi : (mX' / L2) ^ r'_t ≤ 1 + η := by linarith only [(abs_le.mp hFB).2]
    have hG_lo : 1 - η ≤ G_val := by linarith only [(abs_le.mp hG_near).1]
    have hG_hi : G_val ≤ 1 + η := by linarith only [(abs_le.mp hG_near).2]
    have hCG_hi : Real.exp (sN N * ξ') * G_val / Real.Gamma (1 + ξ') ≤ (1 + η) ^ 2 / (1 - η) := by
      rw [sq]
      exact div_le_div₀ (by positivity)
        (mul_le_mul hFC_hi hG_hi (by linarith only [hG_lo, hη_le40]) (by linarith only [hη_pos]))
        (by linarith only [hη_le40]) hFD_lo
    have hCG_lo : (1 - η) / (1 + η) ≤ Real.exp (sN N * ξ') * G_val / Real.Gamma (1 + ξ') :=
      div_le_div₀ (mul_nonneg (by linarith only [hFC_lo]) (by linarith only [hG_lo, hη_le40]))
        (by nlinarith only [hFC_lo, hG_lo, hη_le40]) hFD_pos hFD_hi
    have hhi : ((((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (Real.log (N : ℝ) / Real.log X')) *
        ((mX' / L2) ^ r'_t * (Real.exp (sN N * ξ') * G_val / Real.Gamma (1 + ξ'))) ≤ 1 + 16 * η := by
      have h1 : (mX' / L2) ^ r'_t * (Real.exp (sN N * ξ') * G_val / Real.Gamma (1 + ξ')) ≤
          (1 + η) * ((1 + η) ^ 2 / (1 - η)) :=
        mul_le_mul hB_hi hCG_hi (div_nonneg (mul_nonneg (by linarith only [hFC_lo]) (by linarith only [hG_lo, hη_le40])) hFD_pos.le) (by linarith only [hη_pos])
      have h2 : ((((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (Real.log (N : ℝ) / Real.log X')) *
          ((mX' / L2) ^ r'_t * (Real.exp (sN N * ξ') * G_val / Real.Gamma (1 + ξ'))) ≤
          (1 + η) ^ 4 / (1 - η) := by
        have ha := mul_le_mul hFA_hi h1 (mul_nonneg (by linarith only [hB_lo, hη_le40]) (div_nonneg (mul_nonneg (by linarith only [hFC_lo]) (by linarith only [hG_lo, hη_le40])) hFD_pos.le)) (by linarith only [hη_pos])
        linarith only [ha, show (1 + η) * ((1 + η) * ((1 + η) ^ 2 / (1 - η))) = (1 + η) ^ 4 / (1 - η) by ring]
      have h3 : (1 + η) ^ 4 / (1 - η) ≤ 1 + 16 * η := by
        rw [div_le_iff₀ (by linarith only [hη_le40])]
        have h4 : (1 + η) ^ 4 ≤ 1 + 5 * η := by
          have hsq : (1 + η) ^ 2 ≤ 1 + 21 / 10 * η := by nlinarith only [hη_pos, hη_le40]
          nlinarith only [hsq, hη_pos, hη_le40]
        nlinarith only [h4, hη_pos, hη_le40]
      exact h2.trans h3
    have hlo : 1 - 16 * η ≤ ((((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (Real.log (N : ℝ) / Real.log X')) *
        ((mX' / L2) ^ r'_t * (Real.exp (sN N * ξ') * G_val / Real.Gamma (1 + ξ'))) := by
      have h1 : (1 - η) * ((1 - η) / (1 + η)) ≤
          (mX' / L2) ^ r'_t * (Real.exp (sN N * ξ') * G_val / Real.Gamma (1 + ξ')) :=
        mul_le_mul hB_lo hCG_lo (div_nonneg (by linarith only [hη_le40]) (by linarith only [hη_pos])) (by linarith only [hB_lo, hη_le40])
      have h2 : (1 - η) ^ 3 / (1 + η) ≤
          ((((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (Real.log (N : ℝ) / Real.log X')) *
            ((mX' / L2) ^ r'_t * (Real.exp (sN N * ξ') * G_val / Real.Gamma (1 + ξ'))) := by
        have ha := mul_le_mul hFA_lo h1 (mul_nonneg (by linarith only [hη_le40]) (div_nonneg (by linarith only [hη_le40]) (by linarith only [hη_pos]))) (by linarith only [hFA_lo, hη_le40])
        linarith only [ha, show (1 - η) * ((1 - η) * ((1 - η) / (1 + η))) = (1 - η) ^ 3 / (1 + η) by ring]
      have h3 : 1 - 16 * η ≤ (1 - η) ^ 3 / (1 + η) := by
        rw [le_div_iff₀ (by linarith only [hη_pos])]
        have h4 : 1 - 3 * η ≤ (1 - η) ^ 3 := by
          nlinarith only [hη_pos, hη_le40, sq_nonneg η, show (1 - η) ^ 3 = 1 - 3 * η + η ^ 2 * (3 - η) by ring]
        nlinarith only [h4, hη_pos, hη_le40]
      exact h3.trans h2
    have h16η : 16 * η ≤ δ_main / 2 := by linarith only [hη_le_δ, hδm_pos]
    rw [abs_le]; constructor <;> linarith only [hhi, hlo, h16η]
  have hmain_t_le : main_t ≤ 2 * target := by
    have h1 : main_t = target * (((((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (Real.log (N : ℝ) / Real.log X')) * (mX' / L2) ^ r'_t) := by
      dsimp [main_t, target, X', r'_t]; rw [div_pow]
      field_simp [hNpos.ne', hd_pos.ne', hlogN_pos.ne', hlogX'_pos.ne', hL2pos.ne',
        (show (Nat.factorial (r' - t) : ℝ) ≠ 0 by positivity)]
    rw [h1]
    have hB_hi : (mX' / L2) ^ r'_t ≤ 1 + η := by linarith only [(abs_le.mp hFB).2]
    have hprod2 : ((((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (Real.log (N : ℝ) / Real.log X')) * (mX' / L2) ^ r'_t ≤ 2 := by
      have hm := mul_le_mul hFA_hi hB_hi (pow_nonneg (div_nonneg hmX'_pos.le hL2pos.le) _) (by linarith only [hη_pos])
      nlinarith only [hm, hη_pos, hη_le40]
    calc target * _ ≤ target * 2 := mul_le_mul_of_nonneg_left hprod2 htarget_pos.le
      _ = 2 * target := by ring
  have hSD_err : C_sd * main_t * ((r'_t : ℝ) + 1) / mX' ^ 2 ≤ (δ_main / 2) * target := by
    have hm2 : L2 ^ 2 / 4 ≤ mX' ^ 2 := by
      have hp := pow_le_pow_left₀ (by positivity) hmX'_ge_half 2
      linarith only [hp, show (L2 / 2) ^ 2 = L2 ^ 2 / 4 by ring]
    have h1 : C_sd * main_t * ((r'_t : ℝ) + 1) / mX' ^ 2 ≤
        (8 * C_sd * ((r' : ℝ) + 1) / L2 ^ 2) * target := by
      have hrt1 : (r'_t : ℝ) + 1 ≤ (r' : ℝ) + 1 := by exact_mod_cast (show r'_t + 1 ≤ r' + 1 by omega)
      have hnum : C_sd * main_t * ((r'_t : ℝ) + 1) ≤ C_sd * (2 * target) * ((r' : ℝ) + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmain_t_le hCsd.le) hrt1 (by positivity) (by positivity)
      calc _ ≤ (C_sd * (2 * target) * ((r' : ℝ) + 1)) / (L2 ^ 2 / 4) :=
            div_le_div₀ (by positivity) hnum (by positivity) hm2
        _ = (8 * C_sd * ((r' : ℝ) + 1) / L2 ^ 2) * target := by ring
    have h2 : 8 * C_sd * ((r' : ℝ) + 1) / L2 ^ 2 ≤ δ_main / 2 := by
      have hL2sq : L2 ≤ L2 ^ 2 := by nlinarith only [hL2_ge1000]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hdiv : 100 * (4 * C_sd + 100) * ((r' : ℝ) + 1) ≤ L2 ^ 2 * δ_main :=
        (div_le_iff₀ hδm_pos).mp (hL2_Csd.trans hL2sq)
      nlinarith only [hdiv, hCsd, hr'_R]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 htarget_pos.le)
  have hmain_near : |main_t * (Real.exp (sN N * ξ') * G_val / Real.Gamma (1 + ξ')) - target| ≤ (δ_main / 2) * target := by
    let P_fac : ℝ := ((((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (Real.log (N : ℝ) / Real.log X')) *
      ((mX' / L2) ^ r'_t * (Real.exp (sN N * ξ') * G_val / Real.Gamma (1 + ξ')))
    have hfac_sub : target * P_fac - target = target * (P_fac - 1) := by ring
    change |main_t * (Real.exp (sN N * ξ') * G_val / Real.Gamma (1 + ξ')) - target| ≤ (δ_main / 2) * target
    rw [hfactor_eq]
    change |target * P_fac - target| ≤ (δ_main / 2) * target
    rw [hfac_sub, abs_mul, abs_of_pos htarget_pos]
    calc target * |P_fac - 1| ≤ target * (δ_main / 2) := mul_le_mul_of_nonneg_left hprod_near htarget_pos.le
      _ = (δ_main / 2) * target := by ring
  have htri := abs_sub_le K_td (main_t * (Real.exp (sN N * ξ') * G_val / Real.Gamma (1 + ξ'))) target
  linarith


end
end KcOmegaVeryShortV2.MainTermHit
