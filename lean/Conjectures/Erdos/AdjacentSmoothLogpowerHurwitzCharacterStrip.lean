import Mathlib

open Complex Filter Set
open scoped Topology

private noncomputable def squareSum : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ)

private lemma summable_reciprocalSquares :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) :=
  Real.summable_nat_rpow.mpr (by norm_num)

private lemma squareSum_nonneg : 0 ≤ squareSum :=
  tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma norm_natCast_cpow_neg_le {s : ℂ} {r : ℝ} (hr : 0 < r) (hs : r ≤ s.re)
    (n : ℕ) : ‖(n : ℂ) ^ (-s)‖ ≤ (n : ℝ) ^ (-r) := by
  have hs₀ : 0 < s.re := hr.trans_le hs
  rw [Complex.norm_natCast_cpow_of_re_ne_zero n (by simpa using hs₀.ne'), Complex.neg_re]
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow, hs₀.ne', hr.ne']
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      (neg_le_neg hs)

private lemma sum_residue_inv_le {q : ℕ} [NeZero q] :
    (∑ j : ZMod q, (j.val : ℝ)⁻¹) ≤ 1 + Real.log (q : ℝ) := by
  classical
  calc
    (∑ j : ZMod q, (j.val : ℝ)⁻¹) = ∑ j ∈ Finset.range q, (j : ℝ)⁻¹ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_equiv (ZMod.finEquiv q).symm _ _ fun j ↦ ?_
      cases q with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ q => rfl
    _ ≤ ∑ j ∈ Finset.range (q + 1), (j : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ q))
        (fun j _ _ ↦ by positivity)
    _ = (harmonic q : ℝ) := by
      rw [Finset.sum_range_succ', harmonic, Rat.cast_sum]
      simp only [Nat.cast_zero, inv_zero, add_zero, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 1 + Real.log (q : ℝ) := harmonic_le_one_add_log q

private lemma residue_mem_Ioc {q : ℕ} [NeZero q] {j : ZMod q} (hj : j ≠ 0) :
    (j.val / q : ℝ) ∈ Ioc (0 : ℝ) 1 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hj₀ : 0 < j.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero j).not.mpr hj)
  exact ⟨div_pos (by exact_mod_cast hj₀) hq,
    (div_le_one hq).mpr (by exact_mod_cast (ZMod.val_lt j).le)⟩

-- Isolate the first term of each Hurwitz series before estimating the remainder.
private lemma norm_LFunction_le_of_hurwitz {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 2 ≤ q) {s : ℂ} (hs : 1 ≤ s.re)
    (b : ℂ) {B : ℝ} (hB : 0 ≤ B) (hcancel : ∑ j : ZMod q, χ j * b = 0)
    (h : ∀ j : ZMod q, j ≠ 0 →
      ‖HurwitzZeta.hurwitzZeta ((j.val / q : ℝ) : UnitAddCircle) s - b -
        ((j.val / q : ℝ) : ℂ) ^ (-s)‖ ≤ B) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 1 + Real.log (q : ℝ) + B := by
  classical
  let Q : ℂ := (q : ℂ) ^ (-s)
  let R (j : ZMod q) : ℂ :=
    HurwitzZeta.hurwitzZeta ((j.val / q : ℝ) : UnitAddCircle) s - b -
      ((j.val / q : ℝ) : ℂ) ^ (-s)
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hQ : ‖Q‖ ≤ (q : ℝ)⁻¹ := by
    simpa only [Q, Real.rpow_neg_one] using norm_natCast_cpow_neg_le zero_lt_one hs q
  have hfirst (j : ZMod q) :
      Q * ((j.val / q : ℝ) : ℂ) ^ (-s) = (j.val : ℂ) ^ (-s) := by
    dsimp only [Q]
    rw [← Complex.ofReal_natCast q,
      ← Complex.mul_cpow_ofReal_nonneg hq₀.le (by positivity),
      ← Complex.ofReal_mul, mul_div_cancel₀ _ hq₀.ne', Complex.ofReal_natCast]
  have hexpand :
      DirichletCharacter.LFunction χ s =
        ∑ j : ZMod q, χ j * ((j.val : ℂ) ^ (-s) + Q * R j) := by
    change Q * (∑ j : ZMod q, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s) = _
    calc
      _ = Q * (∑ j : ZMod q, χ j *
          (HurwitzZeta.hurwitzZeta ((j.val / q : ℝ) : UnitAddCircle) s - b)) := by
        simp only [ZMod.toAddCircle_apply, mul_sub, Finset.sum_sub_distrib, hcancel, sub_zero]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hfirst j]
        dsimp only [R]
        ring
  have hterm (j : ZMod q) :
      ‖χ j * ((j.val : ℂ) ^ (-s) + Q * R j)‖ ≤ (j.val : ℝ)⁻¹ + (q : ℝ)⁻¹ * B := by
    by_cases hj : j = 0
    · rw [hj, χ.map_zero' (by omega), zero_mul, norm_zero]
      positivity
    · have hval : ‖(j.val : ℂ) ^ (-s)‖ ≤ (j.val : ℝ)⁻¹ := by
        simpa only [Real.rpow_neg_one] using norm_natCast_cpow_neg_le zero_lt_one hs j.val
      calc
        _ ≤ ‖(j.val : ℂ) ^ (-s) + Q * R j‖ := by
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one j)
        _ ≤ ‖(j.val : ℂ) ^ (-s)‖ + ‖Q‖ * ‖R j‖ := by
          simpa only [norm_mul] using norm_add_le ((j.val : ℂ) ^ (-s)) (Q * R j)
        _ ≤ _ := add_le_add hval (mul_le_mul hQ (h j hj) (norm_nonneg _) (by positivity))
  calc
    ‖DirichletCharacter.LFunction χ s‖
        ≤ ∑ j : ZMod q, ‖χ j * ((j.val : ℂ) ^ (-s) + Q * R j)‖ := by
      rw [hexpand]
      exact norm_sum_le _ _
    _ ≤ ∑ j : ZMod q, ((j.val : ℝ)⁻¹ + (q : ℝ)⁻¹ * B) :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (∑ j : ZMod q, (j.val : ℝ)⁻¹) + B := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hq₀.ne', one_mul]
    _ ≤ _ := add_le_add_left (sum_residue_inv_le (q := q)) B

private lemma norm_cpow_shift_sub_le {s : ℂ} (hs : 1 ≤ s.re) {x a : ℝ}
    (hx : 1 ≤ x) (ha : a ∈ Icc (0 : ℝ) 1) :
    ‖((x + a : ℝ) : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-2 : ℝ) := by
  have hs₀ : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hx₀ : 0 < x := by linarith
  have hbound :
      ‖((x + a : ℝ) : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-2 : ℝ) * ‖x + a - x‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y : ℝ ↦ (y : ℂ) ^ (-s)) (f' := fun y : ℝ ↦ -s * (y : ℂ) ^ (-s - 1))
      ?_ ?_ (convex_Ici x) (le_refl x) (show x ≤ x + a from le_add_of_nonneg_right ha.1)
    · intro y hy
      exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (hx₀.trans_le hy))
        (neg_ne_zero.mpr hs₀)).hasDerivWithinAt
    · intro y hy
      have hy₀ : 0 < y := hx₀.trans_le hy
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hy₀]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc
        _ ≤ y ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (hx.trans hy) (by
          simp only [sub_re, neg_re, one_re]
          linarith)
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos hx₀ hy (by norm_num)
  refine hbound.trans (mul_le_of_le_one_right (by positivity) ?_)
  simpa only [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg ha.1] using ha.2

-- Pair shifted and unshifted terms after removing the initial term of the series.
private lemma norm_hurwitz_sub_base_sub_first_le {s : ℂ} (hs : 1 < s.re)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ‖HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s - HurwitzZeta.hurwitzZeta 0 s -
      (a : ℂ) ^ (-s)‖ ≤ ‖s‖ * squareSum := by
  have hs₀ : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  let f (n : ℕ) : ℂ := ((n : ℂ) + (a : ℂ)) ^ (-s) - (n : ℂ) ^ (-s)
  have hshifted : HasSum (fun n : ℕ ↦ ((n : ℂ) + (a : ℂ)) ^ (-s))
      (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s) := by
    simpa only [Complex.cpow_neg, one_div] using HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha hs
  have hbase : HasSum (fun n : ℕ ↦ (n : ℂ) ^ (-s)) (HurwitzZeta.hurwitzZeta 0 s) := by
    simpa only [Complex.ofReal_zero, add_zero, Complex.cpow_neg, one_div, QuotientAddGroup.mk_zero]
      using HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := 0) (by simp) hs
  have hsum : HasSum f (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s - HurwitzZeta.hurwitzZeta 0 s) :=
    hshifted.sub hbase
  have hf₀ : f 0 = (a : ℂ) ^ (-s) := by
    simp [f, Complex.zero_cpow (neg_ne_zero.mpr hs₀)]
  have htail :
      ∑' n : ℕ, f (n + 1) = HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s -
        HurwitzZeta.hurwitzZeta 0 s - (a : ℂ) ^ (-s) := by
    have heq := hsum.summable.tsum_eq_zero_add
    rw [hsum.tsum_eq, hf₀] at heq
    rw [heq, add_sub_cancel_left]
  have hpoint (n : ℕ) : ‖f (n + 1)‖ ≤ ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
    simpa only [f, Complex.ofReal_add, Complex.ofReal_natCast] using
      norm_cpow_shift_sub_le hs.le (x := ((n + 1 : ℕ) : ℝ)) (by exact_mod_cast Nat.succ_pos n) ha
  have hsquares : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) :=
    (summable_nat_add_iff 1).mpr summable_reciprocalSquares
  have hmajor := hsquares.mul_left ‖s‖
  have hnorm := Summable.of_nonneg_of_le (fun n : ℕ ↦ norm_nonneg (f (n + 1))) hpoint hmajor
  rw [← htail]
  calc
    _ ≤ ∑' n : ℕ, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := hnorm.tsum_le_tsum hpoint hmajor
    _ = _ := by
      rw [tsum_mul_left, squareSum, summable_reciprocalSquares.tsum_eq_zero_add]
      simp

private lemma norm_LFunction_le_linear {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 2 ≤ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 1 + Real.log (q : ℝ) + ‖s‖ * squareSum := by
  have hclosure : s ∈ closure (Complex.re ⁻¹' Ioi (1 : ℝ)) := by
    rw [Complex.closure_preimage_re, closure_Ioi]
    exact hs
  have hL := (DirichletCharacter.differentiable_LFunction hχ).continuous
  have hbound : Continuous (fun z : ℂ ↦ 1 + Real.log (q : ℝ) + ‖z‖ * squareSum) := by
    fun_prop
  refine ContinuousWithinAt.closure_le hclosure hL.norm.continuousWithinAt
    hbound.continuousWithinAt fun z hz ↦ ?_
  refine norm_LFunction_le_of_hurwitz χ hq hz.le (HurwitzZeta.hurwitzZeta 0 z)
    (mul_nonneg (norm_nonneg _) squareSum_nonneg) ?_ ?_
  · rw [← Finset.sum_mul, χ.sum_eq_zero_of_ne_one hχ, zero_mul]
  · intro j hj
    exact norm_hurwitz_sub_base_sub_first_le hz
      ⟨(residue_mem_Ioc hj).1.le, (residue_mem_Ioc hj).2⟩

private lemma norm_LFunction_le_squareSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 2 ≤ q) {s : ℂ} (hs : 2 ≤ s.re) : ‖DirichletCharacter.LFunction χ s‖ ≤ squareSum := by
  have hs' : 1 < s.re := by linarith
  have hterm (n : ℕ) :
      ‖LSeries.term (fun k : ℕ ↦ χ k) s n‖ ≤ (n : ℝ) ^ (-2 : ℝ) := by
    rw [LSeries.term_def₀ (by simpa only [Nat.cast_zero] using χ.map_zero' (by omega)), norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one n)).trans
      (norm_natCast_cpow_neg_le (by norm_num) hs n)
  have hnorm := Summable.of_nonneg_of_le (fun n : ℕ ↦ norm_nonneg (LSeries.term (fun k : ℕ ↦ χ k) s n))
    hterm summable_reciprocalSquares
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs', LSeries]
  exact (norm_tsum_le_tsum_norm hnorm).trans
    (hnorm.tsum_le_tsum hterm summable_reciprocalSquares)

private noncomputable def heightPower (t : ℝ) : ℝ :=
  (Real.log (3 + |t|)) ^ (2 / 3 : ℝ)

private noncomputable def heightWeight (q : ℕ) (t : ℝ) : ℝ :=
  1 + Real.log (q : ℝ) + heightPower t

private lemma heightPower_nonneg (t : ℝ) : 0 ≤ heightPower t :=
  Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) _

private lemma one_le_heightWeight {q : ℕ} (hq : 1 ≤ q) (t : ℝ) : 1 ≤ heightWeight q t := by
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  unfold heightWeight
  linarith [heightPower_nonneg t]

private lemma heightWeight_shift_le {q : ℕ} (hq : 1 ≤ q) (t u : ℝ) :
    heightWeight q u ≤ heightWeight q t * (1 + |u - t|) := by
  let d := |u - t|
  have hd : 0 ≤ d := abs_nonneg _
  have hu : |u| ≤ |t| + d := by
    calc
      |u| = |u - t + t| := by rw [sub_add_cancel]
      _ ≤ |u - t| + |t| := abs_add_le _ _
      _ = _ := add_comm _ _
  have ht₀ : 0 < 3 + |t| := by positivity
  have hd₁ : 1 ≤ 1 + d := by linarith
  have ht₁ : 1 ≤ Real.log (3 + |t|) :=
    (by linarith [Real.log_three_gt_d9] : (1 : ℝ) ≤ Real.log 3).trans
      (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  have hlog : Real.log (3 + |u|) ≤ Real.log (3 + |t|) * (1 + d) := by
    calc
      _ ≤ Real.log ((3 + |t|) * (1 + d)) := by
        apply Real.log_le_log (by positivity)
        nlinarith [mul_nonneg (abs_nonneg t) hd]
      _ = Real.log (3 + |t|) + Real.log (1 + d) :=
        Real.log_mul ht₀.ne' (by linarith)
      _ ≤ _ := by
        linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + d by linarith),
          mul_le_mul_of_nonneg_right ht₁ hd]
  have hpow : heightPower u ≤ heightPower t * (1 + d) := by
    unfold heightPower
    have hl : 0 ≤ Real.log (3 + |t|) := by linarith
    calc
      _ ≤ (Real.log (3 + |t|) * (1 + d)) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (Real.log_nonneg (by linarith [abs_nonneg u])) hlog (by norm_num)
      _ = _ * (1 + d) ^ (2 / 3 : ℝ) := Real.mul_rpow hl (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hd₁ (by norm_num))
        (Real.rpow_nonneg hl _)
  have hq₀ : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  calc
    heightWeight q u ≤ (1 + Real.log (q : ℝ)) * (1 + d) + heightPower t * (1 + d) := by
      exact add_le_add (le_mul_of_one_le_right (by positivity) hd₁) hpow
    _ = _ := by unfold heightWeight; ring

theorem Conjectures.Erdos.AdjacentSmoothLogpowerHurwitzCharacterStrip : (by
  classical
  exact ∃ K : ℝ, 0 < K ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (C : ℝ),
    2 ≤ q → χ ≠ 1 → 1 ≤ C →
    (∀ t : ℝ, 3 ≤ |t| → ∀ a ∈ Set.Ioc (0 : ℝ) 1,
      let s : ℂ := 1 + (t : ℂ) * Complex.I
      ‖HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s - (a : ℂ) ^ (-s)‖ ≤
        C * (Real.log (3 + |t|)) ^ (2 / 3 : ℝ)) →
    ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ,
      ‖DirichletCharacter.LFunction χ (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        K * C * (1 + Real.log (q : ℝ) + (Real.log (3 + |t|)) ^ (2 / 3 : ℝ))) := by
  classical
  let B : ℝ := 1 + 4 * squareSum
  have hB : 1 ≤ B := by dsimp [B]; linarith [squareSum_nonneg]
  refine ⟨4 * B, by positivity, ?_⟩
  intro q _ χ C hq hχ hC hFord σ hσ t
  have hq₁ : 1 ≤ q := by omega
  have hqlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq₁)
  have hC₀ : 0 ≤ C := by linarith
  have hleft (u : ℝ) :
      ‖DirichletCharacter.LFunction χ (1 + (u : ℂ) * I)‖ ≤ B * C * heightWeight q u := by
    have huRe : (1 + (u : ℂ) * I).re = 1 := by simp [Complex.mul_re]
    have hweight : 1 ≤ heightWeight q u := one_le_heightWeight hq₁ u
    by_cases hu : 3 ≤ |u|
    · have hlarge := norm_LFunction_le_of_hurwitz χ hq huRe.ge 0
        (mul_nonneg hC₀ (heightPower_nonneg u)) (by simp)
        (fun j hj ↦ by simpa only [sub_zero, heightPower] using hFord u hu _ (residue_mem_Ioc hj))
      calc
        _ ≤ 1 + Real.log (q : ℝ) + C * heightPower u := hlarge
        _ ≤ C * heightWeight q u := by
          unfold heightWeight
          nlinarith only [mul_le_mul_of_nonneg_right hC (show 0 ≤ 1 + Real.log (q : ℝ) by positivity)]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hC₀ hB) (by linarith)
    · have huNorm : ‖1 + (u : ℂ) * I‖ ≤ 4 := by
        have hadd := norm_add_le (1 : ℂ) ((u : ℂ) * I)
        simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
          mul_one] at hadd
        linarith
      have hsmall := norm_LFunction_le_linear χ hq hχ huRe.ge
      have hBC : B ≤ B * C := le_mul_of_one_le_right (by linarith) hC
      calc
        _ ≤ 1 + Real.log (q : ℝ) + ‖1 + (u : ℂ) * I‖ * squareSum := hsmall
        _ ≤ heightWeight q u + 4 * squareSum := by
          unfold heightWeight
          linarith only [mul_le_mul_of_nonneg_right huNorm squareSum_nonneg, heightPower_nonneg u]
        _ ≤ B * heightWeight q u := by
          unfold B
          nlinarith only [mul_le_mul_of_nonneg_left hweight squareSum_nonneg]
        _ ≤ _ := mul_le_mul_of_nonneg_right hBC (by linarith)
  let d (z : ℂ) := z - (t : ℂ) * I
  let f (z : ℂ) := DirichletCharacter.LFunction χ z / d z
  have hdre (z : ℂ) : (d z).re = z.re := by simp [d, Complex.mul_re]
  have hdim (z : ℂ) : (d z).im = z.im - t := by simp [d, Complex.mul_im]
  have hd (z : ℂ) (hz : 1 ≤ z.re) : 1 ≤ ‖d z‖ :=
    hz.trans (hdre z ▸ Complex.re_le_norm (d z))
  have hdpos (z : ℂ) (hz : 1 ≤ z.re) : 0 < ‖d z‖ := zero_lt_one.trans_le (hd z hz)
  have hdiff : DiffContOnCl ℂ f (Complex.re ⁻¹' Ioo 1 2) := by
    apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_preimage_re, closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]
    exact (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.div
      (differentiable_id.sub_const _).differentiableOn
      (fun z hz ↦ norm_pos_iff.mp (hdpos z hz.1))
  have hbounded (z : ℂ) (hz : 1 ≤ z.re) :
      ‖f z‖ ≤ 1 + Real.log (q : ℝ) + (1 + |t|) * squareSum := by
    have hzNorm : ‖z‖ ≤ ‖d z‖ + |t| := calc
      ‖z‖ = ‖d z + (t : ℂ) * I‖ := by
        change ‖z‖ = ‖z - (t : ℂ) * I + (t : ℂ) * I‖
        rw [sub_add_cancel]
      _ ≤ _ := by simpa [Complex.norm_real, Real.norm_eq_abs] using norm_add_le (d z) ((t : ℂ) * I)
    change ‖DirichletCharacter.LFunction χ z / d z‖ ≤ _
    rw [norm_div, div_le_iff₀ (hdpos z hz)]
    calc
      _ ≤ 1 + Real.log (q : ℝ) + ‖z‖ * squareSum := norm_LFunction_le_linear χ hq hχ hz
      _ ≤ 1 + Real.log (q : ℝ) + (‖d z‖ + |t|) * squareSum := by
        exact add_le_add_right (mul_le_mul_of_nonneg_right hzNorm squareSum_nonneg) _
      _ ≤ _ := by
        have hlog := le_mul_of_one_le_right (show 0 ≤ 1 + Real.log (q : ℝ) by positivity) (hd z hz)
        have ht := le_mul_of_one_le_right (abs_nonneg t) (hd z hz)
        nlinarith only [hlog, mul_le_mul_of_nonneg_right ht squareSum_nonneg]
  have hleft' (z : ℂ) (hz : z.re = 1) : ‖f z‖ ≤ 2 * B * C * heightWeight q t := by
    have hrepr : z = 1 + (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz]
    have hdist : |z.im - t| ≤ ‖d z‖ := by
      simpa only [hdim] using Complex.abs_im_le_norm (d z)
    have hweight := one_le_heightWeight hq₁ t
    have hcoef : 0 ≤ B * C * heightWeight q t := by positivity
    change ‖DirichletCharacter.LFunction χ z / d z‖ ≤ _
    rw [norm_div, div_le_iff₀ (hdpos z hz.ge)]
    calc
      _ ≤ B * C * heightWeight q z.im := by simpa only [← hrepr] using hleft z.im
      _ ≤ B * C * (heightWeight q t * (1 + |z.im - t|)) :=
        mul_le_mul_of_nonneg_left (heightWeight_shift_le hq₁ t z.im) (by positivity)
      _ ≤ _ := by
        calc
          _ = (B * C * heightWeight q t) * (1 + |z.im - t|) := by ring
          _ ≤ (B * C * heightWeight q t) * (2 * ‖d z‖) :=
            mul_le_mul_of_nonneg_left (by linarith [hd z hz.ge]) hcoef
          _ = _ := by ring
  have hweight := one_le_heightWeight hq₁ t
  have hcoef : 0 ≤ 2 * B * C * heightWeight q t := by positivity
  have hright' (z : ℂ) (hz : z.re = 2) : ‖f z‖ ≤ 2 * B * C * heightWeight q t := by
    have hz₁ : 1 ≤ z.re := by linarith
    have hBC : B ≤ B * C := le_mul_of_one_le_right (by linarith) hC
    have hBCW : B * C ≤ B * C * heightWeight q t :=
      le_mul_of_one_le_right (by positivity) hweight
    change ‖DirichletCharacter.LFunction χ z / d z‖ ≤ _
    rw [norm_div, div_le_iff₀ (hdpos z hz₁)]
    calc
      _ ≤ squareSum := norm_LFunction_le_squareSum χ hq hz.ge
      _ ≤ 2 * B * C * heightWeight q t := by
        dsimp only [B] at hBC hBCW ⊢
        linarith only [hBC, hBCW, squareSum_nonneg]
      _ ≤ _ := le_mul_of_one_le_right hcoef (hd z hz₁)
  let z : ℂ := 1 + (σ : ℂ) + (t : ℂ) * I
  have hzre : z.re = 1 + σ := by simp [z, Complex.mul_re]
  have hz₁ : 1 ≤ z.re := by linarith [hσ.1]
  have hz₂ : z.re ≤ 2 := by linarith [hσ.2]
  -- Dividing by the shifted coordinate gives bounded growth on the full strip.
  have hfz : ‖f z‖ ≤ 2 * B * C * heightWeight q t := by
    refine PhragmenLindelof.vertical_strip hdiff ?_ hleft' hright' hz₁ hz₂
    refine ⟨0, by simpa using Real.pi_pos, 0, ?_⟩
    apply Asymptotics.IsBigO.of_bound (1 + Real.log (q : ℝ) + (1 + |t|) * squareSum)
    filter_upwards [mem_inf_of_right (mem_principal_self (Complex.re ⁻¹' Ioo (1 : ℝ) 2))]
      with w hw
    simpa using hbounded w hw.1.le
  have hdz : ‖d z‖ ≤ 2 := by
    have hdval : d z = ((1 + σ : ℝ) : ℂ) := by
      simp [d, z, Complex.ofReal_add]
    rw [hdval, Complex.norm_of_nonneg (by linarith [hσ.1])]
    linarith [hσ.2]
  change ‖DirichletCharacter.LFunction χ z‖ ≤ (4 * B) * C * heightWeight q t
  change ‖DirichletCharacter.LFunction χ z / d z‖ ≤ _ at hfz
  rw [norm_div, div_le_iff₀ (hdpos z hz₁)] at hfz
  exact hfz.trans (by
    calc
      _ ≤ (2 * B * C * heightWeight q t) * 2 := mul_le_mul_of_nonneg_left hdz hcoef
      _ = _ := by ring)
