import Mathlib
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.Core
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ExceptionalModuli
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.SmallCore
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.GrhPrimeAP
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ShortConvBVAux

open scoped BigOperators Classical
open Finset Filter CaiChenCore CaiSmallCore CaiGrhPrimeAP

namespace CaiShortConvBV

/-! ### 4. Geometric Hyperbola Partition and Combined Short-Interval Convolution BV Theorem -/

/-- Geometric refinement step `ηBox N = 1 / ((log N)^4 * N^(1/20))`. -/
noncomputable def ηBox (N : ℕ) : ℝ :=
  1 / ((Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ ((1 : ℝ) / 20))

lemma ηBox_pos {N : ℕ} (hN : 2 ≤ N) : 0 < ηBox N := by
  unfold ηBox
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  positivity

lemma ηBox_le_one {N : ℕ} (hN : 1048576 ≤ N) : ηBox N ≤ 1 := by
  unfold ηBox
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans (by exact_mod_cast (by omega : 4 ≤ N))))
  have hrpow1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := Real.one_le_rpow hN1 (by norm_num)
  have hden : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ ((1 : ℝ) / 20) := by
    have : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := one_le_pow₀ hlog1
    nlinarith
  exact div_le_one_of_le₀ hden (by positivity)

/-- `j`-th geometric grid point `U_lo * (1 + ηBox N)^j`. -/
noncomputable def geomPt (N : ℕ) (U_lo : ℝ) (j : ℕ) : ℝ :=
  U_lo * (1 + ηBox N) ^ j

/-- Number of geometric intervals covering `[U_lo, U_hi]`. -/
noncomputable def geomCount (N : ℕ) (U_lo U_hi : ℝ) : ℕ :=
  Nat.ceil (Real.log (U_hi / U_lo) / Real.log (1 + ηBox N)) + 1

/-- Left integer endpoint `⌈geomPt N U_lo j⌉₊ - 1` of the `j`-th `u`-interval. -/
noncomputable def uLoNat (N : ℕ) (U_lo : ℝ) (j : ℕ) : ℕ :=
  Nat.ceil (geomPt N U_lo j) - 1

/-- Right integer endpoint `⌈geomPt N U_lo (j + 1)⌉₊ - 1` of the `j`-th `u`-interval. -/
noncomputable def uHiNat (N : ℕ) (U_lo : ℝ) (j : ℕ) : ℕ :=
  Nat.ceil (geomPt N U_lo (j + 1)) - 1

/-- `j`-th `u`-interval `I_j = (uLoNat, uHiNat]`. -/
noncomputable def uInterval (N : ℕ) (U_lo : ℝ) (j : ℕ) : Finset ℕ :=
  Finset.Ioc (uLoNat N U_lo j) (uHiNat N U_lo j)

/-- Left integer endpoint of the `j`-th prime interval `J_j` for bin `[P_lo, P_hi)`. -/
noncomputable def pLoNat (N : ℕ) (U_lo P_lo : ℝ) (j : ℕ) : ℕ :=
  max (Nat.ceil P_lo - 1) (Nat.floor (((N - XNat N : ℕ) : ℝ) / geomPt N U_lo (j + 1)))

/-- Right integer endpoint of the `j`-th prime interval `J_j` for bin `[P_lo, P_hi)`. -/
noncomputable def pHiNat (N : ℕ) (U_lo P_hi : ℝ) (j : ℕ) : ℕ :=
  min (Nat.floor P_hi) (Nat.floor ((N : ℝ) / geomPt N U_lo j))

/-- `j`-th prime interval `J_j = (pLoNat, pHiNat]`. -/
noncomputable def pInterval (N : ℕ) (U_lo P_lo P_hi : ℝ) (j : ℕ) : Finset ℕ :=
  Finset.Ioc (pLoNat N U_lo P_lo j) (pHiNat N U_lo P_hi j)

lemma geomPt_pos {N : ℕ} {U_lo : ℝ} (hN : 2 ≤ N) (hU : 0 < U_lo) (j : ℕ) :
    0 < geomPt N U_lo j := by
  unfold geomPt
  have := ηBox_pos hN
  positivity

lemma geomPt_mono {N : ℕ} {U_lo : ℝ} (hN : 2 ≤ N) (hU : 0 < U_lo) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    geomPt N U_lo j₁ ≤ geomPt N U_lo j₂ := by
  unfold geomPt
  have hη := ηBox_pos hN
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) h) hU.le

lemma uLoNat_le_uHiNat {N : ℕ} {U_lo : ℝ} (hN : 2 ≤ N) (hU : 0 < U_lo) (j : ℕ) :
    uLoNat N U_lo j ≤ uHiNat N U_lo j :=
  Nat.sub_le_sub_right (Nat.ceil_mono (geomPt_mono hN hU (Nat.le_succ j))) 1

lemma mem_uInterval_bounds {N : ℕ} {U_lo : ℝ} (hN : 2 ≤ N) (hU : 0 < U_lo) {j u : ℕ}
    (hu : u ∈ uInterval N U_lo j) :
    geomPt N U_lo j ≤ (u : ℝ) ∧ (u : ℝ) < geomPt N U_lo (j + 1) := by
  rcases Finset.mem_Ioc.mp hu with ⟨h1, h2⟩
  unfold uLoNat at h1
  unfold uHiNat at h2
  have hc1 : 1 ≤ Nat.ceil (geomPt N U_lo j) := Nat.ceil_pos.mpr (geomPt_pos hN hU j)
  have hc2 : 1 ≤ Nat.ceil (geomPt N U_lo (j + 1)) := Nat.ceil_pos.mpr (geomPt_pos hN hU (j + 1))
  constructor
  · exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (geomPt N U_lo j) ≤ u))
  · exact Nat.lt_ceil.mp (by omega : u < Nat.ceil (geomPt N U_lo (j + 1)))

lemma geomPt_ge_Uhi_of_geomCount {N : ℕ} {U_lo U_hi : ℝ} (hN : 2 ≤ N)
    (hU_pos : 0 < U_lo) (hU_le : U_lo ≤ U_hi) :
    U_hi < geomPt N U_lo (geomCount N U_lo U_hi) := by
  have hη := ηBox_pos hN
  have hlog_pos : 0 < Real.log (1 + ηBox N) := Real.log_pos (by linarith)
  have hceil : Real.log (U_hi / U_lo) / Real.log (1 + ηBox N) < (geomCount N U_lo U_hi : ℝ) := by
    unfold geomCount
    push_cast
    linarith [Nat.le_ceil (Real.log (U_hi / U_lo) / Real.log (1 + ηBox N))]
  have hmul : Real.log (U_hi / U_lo) < (geomCount N U_lo U_hi : ℝ) * Real.log (1 + ηBox N) :=
    (div_lt_iff₀ hlog_pos).mp hceil
  have hexp : U_hi / U_lo < (1 + ηBox N) ^ (geomCount N U_lo U_hi) := by
    rw [← Real.exp_log (div_pos (lt_of_lt_of_le hU_pos hU_le) hU_pos),
      ← Real.exp_log (pow_pos (by linarith : 0 < 1 + ηBox N) _), Real.log_pow]
    exact Real.exp_lt_exp.mpr hmul
  unfold geomPt
  rw [mul_comm]
  exact (div_lt_iff₀ hU_pos).mp hexp

lemma geomCount_le {N : ℕ} {U_lo U_hi : ℝ} (hN : 1048576 ≤ N)
    (hU1 : 1 ≤ U_lo) (hUle : U_lo ≤ U_hi) (hUhi : U_hi ≤ (N : ℝ)) :
    (geomCount N U_lo U_hi : ℝ) ≤ 4 * Real.log (N : ℝ) / ηBox N := by
  have hη_pos := ηBox_pos (by omega : 2 ≤ N)
  have hη_le1 := ηBox_le_one hN
  have hlog_η : ηBox N / 2 ≤ Real.log (1 + ηBox N) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + ηBox N)⁻¹ by positivity)
    rw [Real.log_inv] at h1
    have h2 : ηBox N / (1 + ηBox N) ≤ Real.log (1 + ηBox N) := by
      have : 1 - (1 + ηBox N)⁻¹ = ηBox N / (1 + ηBox N) := by field_simp [show 1 + ηBox N ≠ 0 by linarith]; ring
      linarith
    have h3 : ηBox N / 2 ≤ ηBox N / (1 + ηBox N) :=
      div_le_div_of_nonneg_left hη_pos.le (by linarith) (by linarith)
    exact h3.trans h2
  have hlog_ratio : Real.log (U_hi / U_lo) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (div_pos (by linarith) (by linarith))
      ((div_le_self (by linarith) hU1).trans hUhi)
  have hdiv : Real.log (U_hi / U_lo) / Real.log (1 + ηBox N) ≤ 2 * Real.log (N : ℝ) / ηBox N := by
    calc Real.log (U_hi / U_lo) / Real.log (1 + ηBox N)
        ≤ Real.log (N : ℝ) / (ηBox N / 2) :=
          div_le_div₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
            hlog_ratio (by linarith) hlog_η
      _ = 2 * Real.log (N : ℝ) / ηBox N := by ring
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans (by exact_mod_cast (by omega : 4 ≤ N))))
  have hge2 : (2 : ℝ) ≤ 2 * Real.log (N : ℝ) / ηBox N := by
    rw [le_div_iff₀ hη_pos]; nlinarith
  unfold geomCount
  have hceil_lt : (Nat.ceil (Real.log (U_hi / U_lo) / Real.log (1 + ηBox N)) : ℝ) <
      Real.log (U_hi / U_lo) / Real.log (1 + ηBox N) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr hUle))
      (Real.log_pos (by linarith)).le)
  push_cast
  have h4 : 4 * Real.log (N : ℝ) / ηBox N = 2 * (2 * Real.log (N : ℝ) / ηBox N) := by ring
  linarith

private lemma geomPt_max_bound {N : ℕ} {U_lo U_hi : ℝ} (hN : 1048576 ≤ N)
    (hU_pos : 0 < U_lo) (hU_le : U_lo ≤ U_hi) {j : ℕ} (hj : j < geomCount N U_lo U_hi) :
    geomPt N U_lo j ≤ 4 * U_hi := by
  have hη_pos := ηBox_pos (by omega : 2 ≤ N)
  have hη_le1 := ηBox_le_one hN
  have hlog_pos : 0 < Real.log (1 + ηBox N) := Real.log_pos (by linarith)
  have hj_le : j ≤ Nat.ceil (Real.log (U_hi / U_lo) / Real.log (1 + ηBox N)) := by
    unfold geomCount at hj; omega
  have hj_lt : (j : ℝ) ≤ Real.log (U_hi / U_lo) / Real.log (1 + ηBox N) + 1 := by
    have h1 : (j : ℝ) ≤ (Nat.ceil (Real.log (U_hi / U_lo) / Real.log (1 + ηBox N)) : ℝ) := by
      exact_mod_cast hj_le
    have h2 := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg ((one_le_div hU_pos).mpr hU_le)) hlog_pos.le)
    linarith
  have hpow : (1 + ηBox N) ^ j ≤ (U_hi / U_lo) * (1 + ηBox N) := by
    have hlog_pow : Real.log ((1 + ηBox N) ^ j) ≤ Real.log ((U_hi / U_lo) * (1 + ηBox N)) := by
      rw [Real.log_pow, Real.log_mul (div_pos (lt_of_lt_of_le hU_pos hU_le) hU_pos).ne' (by linarith)]
      have hmul := mul_le_mul_of_nonneg_right hj_lt hlog_pos.le
      rw [add_mul, div_mul_cancel₀ _ hlog_pos.ne', one_mul] at hmul
      exact hmul
    rw [← Real.exp_log (pow_pos (by linarith : 0 < 1 + ηBox N) j),
      ← Real.exp_log (mul_pos (div_pos (lt_of_lt_of_le hU_pos hU_le) hU_pos) (by linarith))]
    exact Real.exp_le_exp.mpr hlog_pow
  unfold geomPt
  calc U_lo * (1 + ηBox N) ^ j
      ≤ U_lo * ((U_hi / U_lo) * (1 + ηBox N)) := mul_le_mul_of_nonneg_left hpow hU_pos.le
    _ = U_hi * (1 + ηBox N) := by field_simp [hU_pos.ne']
    _ ≤ 4 * U_hi := by nlinarith

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]

private lemma sum_geomPt_rpow_half_le {N : ℕ} {U_lo U_hi : ℝ} (hN : 1048576 ≤ N)
    (hU_pos : 0 < U_lo) (hU_le : U_lo ≤ U_hi) :
    ∑ j ∈ Finset.range (geomCount N U_lo U_hi), Real.sqrt (geomPt N U_lo j) ≤
      12 * Real.sqrt U_hi / ηBox N := by
  have hη_pos := ηBox_pos (by omega : 2 ≤ N)
  have hη_le1 := ηBox_le_one hN
  set r : ℝ := Real.sqrt (1 + ηBox N)
  have hr1 : 1 < r := by
    dsimp [r]; rw [Real.lt_sqrt zero_le_one]; linarith
  have hr_sub : ηBox N / 4 ≤ r - 1 := by
    have hsq : (1 + ηBox N / 4) ^ 2 ≤ 1 + ηBox N := by nlinarith
    have hle : 1 + ηBox N / 4 ≤ r := by
      dsimp [r]; exact Real.le_sqrt_of_sq_le hsq
    linarith
  set J := geomCount N U_lo U_hi
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, r ^ j = (r ^ m - 1) / (r - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp [show r - 1 ≠ 0 by linarith]; ring
  have hrew : ∑ j ∈ Finset.range J, Real.sqrt (geomPt N U_lo j) =
      Real.sqrt U_lo * ∑ j ∈ Finset.range J, r ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold geomPt
    rw [Real.sqrt_mul hU_pos.le, sqrt_pow_eq (by linarith)]
  rw [hrew, hgeom]
  have hJ_pos : 0 < J := by dsimp [J, geomCount]; omega
  have hrm : Real.sqrt U_lo * r ^ J ≤ 3 * Real.sqrt U_hi := by
    have hprev := geomPt_max_bound hN hU_pos hU_le (j := J - 1) (by omega)
    have hJeq : J = (J - 1) + 1 := by omega
    have hpt : geomPt N U_lo J ≤ 8 * U_hi := by
      unfold geomPt at hprev ⊢
      rw [hJeq, pow_succ]
      have : 1 + ηBox N ≤ 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hprev (show 0 ≤ 1 + ηBox N by linarith)]
    have hsq : Real.sqrt U_lo * r ^ J = Real.sqrt (geomPt N U_lo J) := by
      unfold geomPt; rw [Real.sqrt_mul hU_pos.le, sqrt_pow_eq (by linarith)]
    rw [hsq]
    calc Real.sqrt (geomPt N U_lo J) ≤ Real.sqrt (8 * U_hi) := Real.sqrt_le_sqrt hpt
      _ = Real.sqrt 8 * Real.sqrt U_hi := Real.sqrt_mul (by norm_num) _
      _ ≤ 3 * Real.sqrt U_hi := mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (Real.sqrt_nonneg _)
  have hnum : Real.sqrt U_lo * (r ^ J - 1) ≤ 3 * Real.sqrt U_hi := by
    have : 0 ≤ Real.sqrt U_lo := Real.sqrt_nonneg _
    nlinarith
  calc Real.sqrt U_lo * ((r ^ J - 1) / (r - 1))
      = (Real.sqrt U_lo * (r ^ J - 1)) / (r - 1) := by ring
    _ ≤ (3 * Real.sqrt U_hi) / (ηBox N / 4) :=
        div_le_div₀ (by positivity) hnum (by linarith) hr_sub
    _ = 12 * Real.sqrt U_hi / ηBox N := by ring

private lemma sum_inv_sqrt_geomPt_le {N : ℕ} {U_lo U_hi : ℝ} (hN : 1048576 ≤ N)
    (hU_pos : 0 < U_lo) :
    ∑ j ∈ Finset.range (geomCount N U_lo U_hi), (Real.sqrt (geomPt N U_lo j))⁻¹ ≤
      8 / (Real.sqrt U_lo * ηBox N) := by
  have hη_pos := ηBox_pos (by omega : 2 ≤ N)
  have hη_le1 := ηBox_le_one hN
  set s : ℝ := (Real.sqrt (1 + ηBox N))⁻¹
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_lt1 : s < 1 := by
    dsimp [s]; rw [inv_lt_one_iff₀]; right; rw [Real.lt_sqrt zero_le_one]; linarith
  have h1s : ηBox N / 8 ≤ 1 - s := by
    have hsq : (1 + ηBox N / 4) ^ 2 ≤ 1 + ηBox N := by nlinarith
    have hle : 1 + ηBox N / 4 ≤ Real.sqrt (1 + ηBox N) := Real.le_sqrt_of_sq_le hsq
    have hr_le2 : Real.sqrt (1 + ηBox N) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hsub : 1 - s = (Real.sqrt (1 + ηBox N) - 1) / Real.sqrt (1 + ηBox N) := by
      dsimp [s]; field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < 1 + ηBox N)).ne']
    rw [hsub]
    calc ηBox N / 8 = (ηBox N / 4) / 2 := by ring
      _ ≤ (Real.sqrt (1 + ηBox N) - 1) / Real.sqrt (1 + ηBox N) :=
          div_le_div₀ (by linarith) (by linarith) (Real.sqrt_pos.mpr (by linarith)) hr_le2
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, s ^ j ≤ 1 / (1 - s) := by
    intro m
    have heq : ∑ j ∈ Finset.range m, s ^ j = (1 - s ^ m) / (1 - s) := by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        field_simp [show 1 - s ≠ 0 by linarith]; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hs_pos.le m]) (by linarith)
  have hrew : ∑ j ∈ Finset.range (geomCount N U_lo U_hi), (Real.sqrt (geomPt N U_lo j))⁻¹ =
      (Real.sqrt U_lo)⁻¹ * ∑ j ∈ Finset.range (geomCount N U_lo U_hi), s ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold geomPt
    rw [Real.sqrt_mul hU_pos.le, mul_inv, sqrt_pow_eq (by linarith), inv_pow]
  rw [hrew]
  calc (Real.sqrt U_lo)⁻¹ * ∑ j ∈ Finset.range (geomCount N U_lo U_hi), s ^ j
      ≤ (Real.sqrt U_lo)⁻¹ * (1 / (1 - s)) := mul_le_mul_of_nonneg_left (hgeom _) (by positivity)
    _ ≤ (Real.sqrt U_lo)⁻¹ * (1 / (ηBox N / 8)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by linarith) h1s) (by positivity)
    _ = 8 / (Real.sqrt U_lo * ηBox N) := by field_simp [(Real.sqrt_pos.mpr hU_pos).ne', hη_pos.ne']


lemma short_rect_uLen_le {N : ℕ} {U_lo : ℝ} (hNbig : 1048576 ≤ N)
    (hUlo : (N : ℝ) ^ ((126 : ℝ) / 1000) ≤ U_lo)
    (hN1 : (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) ^ ((76 : ℝ) / 1000)) (j : ℕ) :
    ((uHiNat N U_lo j - uLoNat N U_lo j : ℕ) : ℝ) ≤ 2 * ηBox N * geomPt N U_lo j := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1R : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1R
  have hUlo_pos : 0 < U_lo := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hUlo
  have hη_pos := ηBox_pos (by omega : 2 ≤ N)
  have hηU_ge1 : (1 : ℝ) ≤ ηBox N * U_lo := by
    unfold ηBox
    rw [one_div_mul_eq_div, one_le_div (by positivity)]
    calc (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ ((1 : ℝ) / 20)
        ≤ (N : ℝ) ^ ((76 : ℝ) / 1000) * (N : ℝ) ^ ((1 : ℝ) / 20) :=
          mul_le_mul_of_nonneg_right hN1 (by positivity)
      _ = (N : ℝ) ^ ((126 : ℝ) / 1000) := by rw [← Real.rpow_add hNpos]; congr 1; norm_num
      _ ≤ U_lo := hUlo
  have hc1 : 1 ≤ Nat.ceil (geomPt N U_lo j) := Nat.ceil_pos.mpr (geomPt_pos (N := N) (by omega) hUlo_pos j)
  have hc2 : 1 ≤ Nat.ceil (geomPt N U_lo (j + 1)) := Nat.ceil_pos.mpr (geomPt_pos (N := N) (by omega) hUlo_pos (j + 1))
  have hcle : Nat.ceil (geomPt N U_lo j) ≤ Nat.ceil (geomPt N U_lo (j + 1)) :=
    Nat.ceil_mono (geomPt_mono (N := N) (by omega) hUlo_pos (Nat.le_succ j))
  have hcast : ((uHiNat N U_lo j - uLoNat N U_lo j : ℕ) : ℝ) =
      (Nat.ceil (geomPt N U_lo (j + 1)) : ℝ) - (Nat.ceil (geomPt N U_lo j) : ℝ) := by
    unfold uHiNat uLoNat
    have hsub : (Nat.ceil (geomPt N U_lo (j + 1)) - 1) - (Nat.ceil (geomPt N U_lo j) - 1) =
        Nat.ceil (geomPt N U_lo (j + 1)) - Nat.ceil (geomPt N U_lo j) := by omega
    rw [hsub, Nat.cast_sub hcle]
  rw [hcast]
  have h2 := Nat.ceil_lt_add_one (geomPt_pos (N := N) (by omega : 2 ≤ N) hUlo_pos (j + 1)).le
  have h1 := Nat.le_ceil (geomPt N U_lo j)
  have hdiff : geomPt N U_lo (j + 1) - geomPt N U_lo j = ηBox N * geomPt N U_lo j := by
    unfold geomPt; rw [pow_succ]; ring
  have hge1 : (1 : ℝ) ≤ ηBox N * geomPt N U_lo j :=
    hηU_ge1.trans (mul_le_mul_of_nonneg_left (by
      have := geomPt_mono (N := N) (by omega : 2 ≤ N) hUlo_pos (Nat.zero_le j)
      simpa [geomPt] using this) hη_pos.le)
  linarith

lemma short_rect_pLen_le {N : ℕ} {U_lo U_hi P_lo P_hi : ℝ} (hNbig : 1048576 ≤ N)
    (hUlo_pos : 0 < U_lo) (hUle : U_lo ≤ U_hi) (hUhi : U_hi ≤ (N : ℝ) ^ ((883 : ℝ) / 1000))
    {j : ℕ} (hj : j < geomCount N U_lo U_hi) :
    ((pHiNat N U_lo P_hi j - pLoNat N U_lo P_lo j : ℕ) : ℝ) ≤
      4 * XReal N / geomPt N U_lo j := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans (by exact_mod_cast (by omega : 4 ≤ N))))
  have hη_pos := ηBox_pos (by omega : 2 ≤ N)
  have hpt_pos := geomPt_pos (N := N) (by omega : 2 ≤ N) hUlo_pos j
  have hX_pos := XReal_pos (N := N) (by omega : 1 ≤ N)
  by_cases hle : pLoNat N U_lo P_lo j ≤ pHiNat N U_lo P_hi j
  · rw [Nat.cast_sub hle]
    have hhi : (pHiNat N U_lo P_hi j : ℝ) ≤ (N : ℝ) / geomPt N U_lo j :=
      (by exact_mod_cast min_le_right _ _ : (pHiNat N U_lo P_hi j : ℝ) ≤
        (Nat.floor ((N : ℝ) / geomPt N U_lo j) : ℝ)).trans (Nat.floor_le (by positivity))
    have hlo_fl : (((N - XNat N : ℕ) : ℝ) / geomPt N U_lo (j + 1)) - 1 ≤
        (pLoNat N U_lo P_lo j : ℝ) := by
      have h1 : (Nat.floor (((N - XNat N : ℕ) : ℝ) / geomPt N U_lo (j + 1)) : ℝ) ≤
          (pLoNat N U_lo P_lo j : ℝ) := by exact_mod_cast le_max_right _ _
      have h2 := Nat.lt_floor_add_one (((N - XNat N : ℕ) : ℝ) / geomPt N U_lo (j + 1))
      linarith
    have hNX : (N : ℝ) - XReal N ≤ ((N - XNat N : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by have := XNat_le_sub_two hNbig; omega)]
      unfold XNat
      linarith [Nat.floor_le hX_pos.le]
    have hpt1_eq : geomPt N U_lo (j + 1) = geomPt N U_lo j * (1 + ηBox N) := by
      unfold geomPt; rw [pow_succ]; ring
    have hnum : (N : ℝ) / geomPt N U_lo j - ((N - XNat N : ℕ) : ℝ) / geomPt N U_lo (j + 1) ≤
        2 * XReal N / geomPt N U_lo j := by
      have hdiv_ge : ((N : ℝ) - XReal N) / geomPt N U_lo (j + 1) ≤
          ((N - XNat N : ℕ) : ℝ) / geomPt N U_lo (j + 1) :=
        div_le_div_of_nonneg_right hNX (geomPt_pos (N := N) (by omega) hUlo_pos (j + 1)).le
      have hdiff : (N : ℝ) / geomPt N U_lo j - ((N : ℝ) - XReal N) / geomPt N U_lo (j + 1) =
          (XReal N + ηBox N * (N : ℝ)) / geomPt N U_lo (j + 1) := by
        rw [hpt1_eq]; field_simp [hpt_pos.ne', show 1 + ηBox N ≠ 0 by linarith]; ring
      have hηN : ηBox N * (N : ℝ) ≤ XReal N := by
        unfold ηBox XReal
        have hmul : (N : ℝ) ^ ((19 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 20) = (N : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
        have hlog4 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := one_le_pow₀ hlogN1
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
        calc (N : ℝ) = (N : ℝ) ^ ((19 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 20) := hmul.symm
          _ ≤ (N : ℝ) ^ ((19 : ℝ) / 20) * ((Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ ((1 : ℝ) / 20)) :=
              mul_le_mul_of_nonneg_left (by nlinarith [Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 20)]) (by positivity)
      have hstep : (XReal N + ηBox N * (N : ℝ)) / geomPt N U_lo (j + 1) ≤
          2 * XReal N / geomPt N U_lo j := by
        have h1 : geomPt N U_lo j ≤ geomPt N U_lo (j + 1) := geomPt_mono (N := N) (by omega) hUlo_pos (Nat.le_succ j)
        exact div_le_div₀ (by positivity) (by linarith) hpt_pos h1
      linarith
    have hge1 : (1 : ℝ) ≤ 2 * XReal N / geomPt N U_lo j := by
      have hpt_le : geomPt N U_lo j ≤ 4 * (N : ℝ) ^ ((883 : ℝ) / 1000) :=
        (geomPt_max_bound hNbig hUlo_pos hUle hj).trans (by linarith)
      rw [le_div_iff₀ hpt_pos, one_mul]
      have h67 : (2 : ℝ) ≤ (N : ℝ) ^ ((67 : ℝ) / 1000) := by
        have hN20 : (2 : ℝ) ^ (20 : ℕ) ≤ (N : ℝ) := by
          have : (1048576 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNbig
          linarith [show (2 : ℝ) ^ (20 : ℕ) = 1048576 by norm_num]
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ (((20 : ℕ) : ℝ) * ((67 : ℝ) / 1000)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = ((2 : ℝ) ^ (20 : ℕ)) ^ ((67 : ℝ) / 1000) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          _ ≤ (N : ℝ) ^ ((67 : ℝ) / 1000) := Real.rpow_le_rpow (by positivity) hN20 (by norm_num)
      have hmul : (N : ℝ) ^ ((883 : ℝ) / 1000) * (N : ℝ) ^ ((67 : ℝ) / 1000) = XReal N := by
        unfold XReal; rw [← Real.rpow_add hNpos]; congr 1; norm_num
      calc geomPt N U_lo j ≤ 4 * (N : ℝ) ^ ((883 : ℝ) / 1000) := hpt_le
        _ ≤ 2 * ((N : ℝ) ^ ((883 : ℝ) / 1000) * (N : ℝ) ^ ((67 : ℝ) / 1000)) := by nlinarith
        _ = 2 * XReal N := by rw [hmul]
    have h4eq : 4 * XReal N / geomPt N U_lo j = 2 * (2 * XReal N / geomPt N U_lo j) := by ring
    linarith
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    positivity

private lemma short_rect_partA_small {N t R₀ : ℕ} {C_sm C_b K_t U_lo U_hi P_lo P_hi : ℝ} {b : ℕ → ℝ}
    (hCsm : 0 < C_sm) (hCb : 0 < C_b) (hKt : 0 < K_t)
    (hNbig : 1048576 ≤ N) (hlogN10 : 10 ≤ Real.log (N : ℝ))
    (hUlo : (N : ℝ) ^ ((126 : ℝ) / 1000) ≤ U_lo) (hUle : U_lo ≤ U_hi)
    (hUhi : U_hi ≤ (N : ℝ) ^ ((883 : ℝ) / 1000))
    (hPlo_ge2 : (2 : ℝ) ≤ P_lo) (hPle : P_lo ≤ P_hi) (hPhi : P_hi ≤ (N : ℝ))
    (ht1 : 1 ≤ t) (htpf : (t.primeFactors.card : ℝ) ≤ Real.log (N : ℝ) / Real.log 2)
    (hR0_ge1 : 1 ≤ R₀) (hR0_le : (R₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ 15) (hR0_leN : (R₀ : ℝ) ≤ (N : ℝ))
    (hΔU_le : ∀ j < geomCount N U_lo U_hi, ((uHiNat N U_lo j - uLoNat N U_lo j : ℕ) : ℝ) ≤ 2 * ηBox N * geomPt N U_lo j)
    (hb : ∀ u : ℕ, |b u| ≤ C_b)
    (hSm : ∀ (U₁ U₂ P₁ P₂ t R₀ : ℕ) (b : ℕ → ℝ) (C_b : ℝ),
      U₁ ≤ U₂ → 1 ≤ P₁ → P₁ ≤ P₂ → 1 ≤ t → 1 ≤ R₀ → 0 ≤ C_b →
      (∀ u ∈ Finset.Ioc U₁ U₂, |b u| ≤ C_b) →
      ∑ r ∈ Finset.Icc 1 R₀, (1 / (r.totient : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
          ‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖ * ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖ ≤
        C_sm * C_b * ((U₂ - U₁ : ℕ) : ℝ) *
          ((R₀ : ℝ) ^ 2 * Real.sqrt (P₂ : ℝ) * (Real.log (2 * (R₀ : ℝ) * (P₂ : ℝ))) ^ 2 +
           (R₀ : ℝ) * (t.primeFactors.card : ℝ)))
    (hlog42 : (Real.log (N : ℝ)) ^ 42 ≤
      1 / (5 * (K_t * C_sm * C_b * (288 * 16 + 4 / Real.log 2))) * (N : ℝ) ^ ((17 : ℝ) / 2000)) :
    ∑ j ∈ Finset.range (geomCount N U_lo U_hi),
      ∑ r ∈ Finset.Icc 1 R₀, (1 / (r.totient : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
          ‖maskSumP (pInterval N U_lo P_lo P_hi j) t ψ‖ * ‖maskSumU (uInterval N U_lo j) b t ψ‖ ≤
      (1 / 5 : ℝ) * (XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ)) := by
  have hN1R : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hUlo_ge1 : 1 ≤ U_lo := (Real.one_le_rpow hN1R.le (by norm_num)).trans hUlo
  have hUlo_pos : 0 < U_lo := by linarith
  have hUhi_pos : 0 < U_hi := lt_of_lt_of_le hUlo_pos hUle
  have hUhi_leN : U_hi ≤ (N : ℝ) := hUhi.trans (Real.rpow_le_self_of_one_le hN1R.le (by norm_num))
  have hη_pos := ηBox_pos (by omega : 2 ≤ N)
  set J := geomCount N U_lo U_hi
  set C_r1 : ℝ := K_t * C_sm * C_b * (288 * 16 + 4 / Real.log 2)
  have hCr1 : 0 < C_r1 := by dsimp [C_r1]; positivity
  have htermA : ∀ j ∈ Finset.range J,
      ∑ r ∈ Finset.Icc 1 R₀, (1 / (r.totient : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
          ‖maskSumP (pInterval N U_lo P_lo P_hi j) t ψ‖ * ‖maskSumU (uInterval N U_lo j) b t ψ‖ ≤
      C_sm * C_b * (2 * ηBox N * geomPt N U_lo j) *
        ((Real.log (N : ℝ)) ^ 30 * (Real.sqrt (N : ℝ) / Real.sqrt (geomPt N U_lo j)) * (4 * Real.log (N : ℝ)) ^ 2 +
         (Real.log (N : ℝ)) ^ 15 * (Real.log (N : ℝ) / Real.log 2)) := by
    intro j hj
    have hjlt : j < J := Finset.mem_range.mp hj
    have hpt_pos := geomPt_pos (N := N) (by omega : 2 ≤ N) hUlo_pos j
    by_cases hP_le : pLoNat N U_lo P_lo j ≤ pHiNat N U_lo P_hi j
    · have hp1_ge1 : 1 ≤ pLoNat N U_lo P_lo j :=
        le_trans (by
          have : 2 ≤ Nat.ceil P_lo := by exact_mod_cast hPlo_ge2.trans (Nat.le_ceil P_lo)
          omega) (le_max_left _ _)
      have hsm := hSm (uLoNat N U_lo j) (uHiNat N U_lo j) (pLoNat N U_lo P_lo j) (pHiNat N U_lo P_hi j)
        t R₀ b C_b (uLoNat_le_uHiNat (by omega) hUlo_pos j) hp1_ge1 hP_le ht1 hR0_ge1 hCb.le
        (fun u _ => hb u)
      refine hsm.trans ?_
      have hP2_le_Ndiv : (pHiNat N U_lo P_hi j : ℝ) ≤ (N : ℝ) / geomPt N U_lo j :=
        (by exact_mod_cast min_le_right _ _ : (pHiNat N U_lo P_hi j : ℝ) ≤
          (Nat.floor ((N : ℝ) / geomPt N U_lo j) : ℝ)).trans (Nat.floor_le (by positivity))
      have hP2_le_N : (pHiNat N U_lo P_hi j : ℝ) ≤ (N : ℝ) :=
        (by exact_mod_cast min_le_left _ _ : (pHiNat N U_lo P_hi j : ℝ) ≤ (Nat.floor P_hi : ℝ)).trans
          ((Nat.floor_le (by linarith)).trans hPhi)
      have hsqrt_P2 : Real.sqrt (pHiNat N U_lo P_hi j : ℝ) ≤ Real.sqrt (N : ℝ) / Real.sqrt (geomPt N U_lo j) := by
        rw [← Real.sqrt_div hNpos.le]; exact Real.sqrt_le_sqrt hP2_le_Ndiv
      have hlog_sq : (Real.log (2 * (R₀ : ℝ) * (pHiNat N U_lo P_hi j : ℝ))) ^ 2 ≤ (4 * Real.log (N : ℝ)) ^ 2 := by
        by_cases hP0 : pHiNat N U_lo P_hi j = 0
        · rw [hP0, Nat.cast_zero, mul_zero, Real.log_zero, zero_pow (by norm_num)]; positivity
        · have hP2_ge1 : (1 : ℝ) ≤ (pHiNat N U_lo P_hi j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hP0)
          have hR01 : (1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR0_ge1
          have hpos : 0 < 2 * (R₀ : ℝ) * (pHiNat N U_lo P_hi j : ℝ) := by positivity
          have hge1 : 1 ≤ 2 * (R₀ : ℝ) * (pHiNat N U_lo P_hi j : ℝ) := by nlinarith
          have h2N : 2 * (R₀ : ℝ) * (pHiNat N U_lo P_hi j : ℝ) ≤ (N : ℝ) ^ (4 : ℕ) := by
            have h2le : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
            have h1 : 2 * (R₀ : ℝ) ≤ (N : ℝ) * (N : ℝ) := by nlinarith
            have h2 : (pHiNat N U_lo P_hi j : ℝ) ≤ (N : ℝ) * (N : ℝ) := by nlinarith
            have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
            linarith [show ((N : ℝ) * (N : ℝ)) * ((N : ℝ) * (N : ℝ)) = (N : ℝ) ^ (4 : ℕ) by ring]
          have hlog_le : Real.log (2 * (R₀ : ℝ) * (pHiNat N U_lo P_hi j : ℝ)) ≤ 4 * Real.log (N : ℝ) := by
            have h := Real.log_le_log hpos h2N; rw [Real.log_pow] at h; simpa using h
          exact pow_le_pow_left₀ (Real.log_nonneg hge1) hlog_le 2
      have hR0sq : (R₀ : ℝ) ^ 2 ≤ (Real.log (N : ℝ)) ^ 30 := by
        calc (R₀ : ℝ) ^ 2 ≤ ((Real.log (N : ℝ)) ^ 15) ^ 2 := pow_le_pow_left₀ (by positivity) hR0_le 2
          _ = (Real.log (N : ℝ)) ^ 30 := by ring
      have hinner_le :
          (R₀ : ℝ) ^ 2 * Real.sqrt (pHiNat N U_lo P_hi j : ℝ) * (Real.log (2 * (R₀ : ℝ) * (pHiNat N U_lo P_hi j : ℝ))) ^ 2 +
            (R₀ : ℝ) * (t.primeFactors.card : ℝ) ≤
          (Real.log (N : ℝ)) ^ 30 * (Real.sqrt (N : ℝ) / Real.sqrt (geomPt N U_lo j)) * (4 * Real.log (N : ℝ)) ^ 2 +
            (Real.log (N : ℝ)) ^ 15 * (Real.log (N : ℝ) / Real.log 2) :=
        (add_le_add
          (mul_le_mul (mul_le_mul hR0sq hsqrt_P2 (Real.sqrt_nonneg _) (by positivity)) hlog_sq (sq_nonneg _) (by positivity))
          (mul_le_mul hR0_le htpf (Nat.cast_nonneg _) (by positivity)))
      have hinner_nn : 0 ≤ (R₀ : ℝ) ^ 2 * Real.sqrt (pHiNat N U_lo P_hi j : ℝ) *
          (Real.log (2 * (R₀ : ℝ) * (pHiNat N U_lo P_hi j : ℝ))) ^ 2 + (R₀ : ℝ) * (t.primeFactors.card : ℝ) :=
        (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (sq_nonneg _)) (by positivity))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hΔU_le j hjlt) (by positivity)) hinner_le hinner_nn (by positivity)
    · have hemp : pInterval N U_lo P_lo P_hi j = ∅ := Finset.Ioc_eq_empty (by omega)
      have hzero : ∀ {r : ℕ} (ψ : DirichletCharacter ℂ r), maskSumP (pInterval N U_lo P_lo P_hi j) t ψ = 0 := by
        intro r ψ; unfold maskSumP; rw [hemp]; simp
      simp only [hzero, norm_zero, zero_mul, Finset.sum_const_zero, mul_zero]
      positivity
  have hsum_A1 : ∑ j ∈ Finset.range J, (2 * ηBox N * geomPt N U_lo j) *
        (Real.sqrt (N : ℝ) / Real.sqrt (geomPt N U_lo j)) ≤ 24 * Real.sqrt ((N : ℝ) * U_hi) := by
    have hrew : ∑ j ∈ Finset.range J, (2 * ηBox N * geomPt N U_lo j) *
          (Real.sqrt (N : ℝ) / Real.sqrt (geomPt N U_lo j)) =
        2 * ηBox N * Real.sqrt (N : ℝ) * ∑ j ∈ Finset.range J, Real.sqrt (geomPt N U_lo j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hp := geomPt_pos (N := N) (by omega : 2 ≤ N) hUlo_pos j
      have hsq : geomPt N U_lo j / Real.sqrt (geomPt N U_lo j) = Real.sqrt (geomPt N U_lo j) := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hp).ne', Real.mul_self_sqrt hp.le]
      calc (2 * ηBox N * geomPt N U_lo j) * (Real.sqrt (N : ℝ) / Real.sqrt (geomPt N U_lo j))
          = 2 * ηBox N * Real.sqrt (N : ℝ) * (geomPt N U_lo j / Real.sqrt (geomPt N U_lo j)) := by ring
        _ = 2 * ηBox N * Real.sqrt (N : ℝ) * Real.sqrt (geomPt N U_lo j) := by rw [hsq]
    rw [hrew, Real.sqrt_mul hNpos.le]
    calc 2 * ηBox N * Real.sqrt (N : ℝ) * ∑ j ∈ Finset.range J, Real.sqrt (geomPt N U_lo j)
        ≤ 2 * ηBox N * Real.sqrt (N : ℝ) * (12 * Real.sqrt U_hi / ηBox N) :=
          mul_le_mul_of_nonneg_left (sum_geomPt_rpow_half_le hNbig hUlo_pos hUle) (by positivity)
      _ = 24 * (Real.sqrt (N : ℝ) * Real.sqrt U_hi) := by field_simp [hη_pos.ne']; ring
  have hsum_A2 : ∑ j ∈ Finset.range J, (2 * ηBox N * geomPt N U_lo j) ≤ 32 * Real.log (N : ℝ) * U_hi := by
    calc ∑ j ∈ Finset.range J, (2 * ηBox N * geomPt N U_lo j)
        ≤ ∑ _j ∈ Finset.range J, (2 * ηBox N * (4 * U_hi)) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (geomPt_max_bound hNbig hUlo_pos hUle (Finset.mem_range.mp hj)) (by positivity)
      _ = (J : ℝ) * (8 * ηBox N * U_hi) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (4 * Real.log (N : ℝ) / ηBox N) * (8 * ηBox N * U_hi) :=
          mul_le_mul_of_nonneg_right (geomCount_le hNbig hUlo_ge1 hUle hUhi_leN) (by positivity)
      _ = 32 * Real.log (N : ℝ) * U_hi := by field_simp [hη_pos.ne']; ring
  have hNU_le : Real.sqrt ((N : ℝ) * U_hi) ≤ (N : ℝ) ^ ((1883 : ℝ) / 2000) := by
    have h1 : (N : ℝ) * U_hi ≤ (N : ℝ) ^ ((1883 : ℝ) / 1000) := by
      calc (N : ℝ) * U_hi ≤ (N : ℝ) * (N : ℝ) ^ ((883 : ℝ) / 1000) := mul_le_mul_of_nonneg_left hUhi hNpos.le
        _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((883 : ℝ) / 1000) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((1883 : ℝ) / 1000) := by rw [← Real.rpow_add hNpos]; congr 1; norm_num
    calc Real.sqrt ((N : ℝ) * U_hi) ≤ Real.sqrt ((N : ℝ) ^ ((1883 : ℝ) / 1000)) := Real.sqrt_le_sqrt h1
      _ = (N : ℝ) ^ ((1883 : ℝ) / 2000) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
  have hUhi_le_pow : U_hi ≤ (N : ℝ) ^ ((1883 : ℝ) / 2000) :=
    hUhi.trans (Real.rpow_le_rpow_of_exponent_le hN1R.le (by norm_num))
  have hsum_comb :
      ∑ j ∈ Finset.range J, C_sm * C_b * (2 * ηBox N * geomPt N U_lo j) *
        ((Real.log (N : ℝ)) ^ 30 * (Real.sqrt (N : ℝ) / Real.sqrt (geomPt N U_lo j)) * (4 * Real.log (N : ℝ)) ^ 2 +
         (Real.log (N : ℝ)) ^ 15 * (Real.log (N : ℝ) / Real.log 2)) ≤
      (C_r1 / K_t) * (N : ℝ) ^ ((1883 : ℝ) / 2000) * (Real.log (N : ℝ)) ^ 32 := by
    have hrew :
        ∑ j ∈ Finset.range J, C_sm * C_b * (2 * ηBox N * geomPt N U_lo j) *
          ((Real.log (N : ℝ)) ^ 30 * (Real.sqrt (N : ℝ) / Real.sqrt (geomPt N U_lo j)) * (4 * Real.log (N : ℝ)) ^ 2 +
           (Real.log (N : ℝ)) ^ 15 * (Real.log (N : ℝ) / Real.log 2)) =
        C_sm * C_b * (16 * (Real.log (N : ℝ)) ^ 32) *
          (∑ j ∈ Finset.range J, (2 * ηBox N * geomPt N U_lo j) * (Real.sqrt (N : ℝ) / Real.sqrt (geomPt N U_lo j))) +
        C_sm * C_b * ((Real.log (N : ℝ)) ^ 16 / Real.log 2) *
          (∑ j ∈ Finset.range J, (2 * ηBox N * geomPt N U_lo j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    have hpart1 : C_sm * C_b * (16 * (Real.log (N : ℝ)) ^ 32) *
          (∑ j ∈ Finset.range J, (2 * ηBox N * geomPt N U_lo j) * (Real.sqrt (N : ℝ) / Real.sqrt (geomPt N U_lo j))) ≤
        C_sm * C_b * (24 * 16) * (N : ℝ) ^ ((1883 : ℝ) / 2000) * (Real.log (N : ℝ)) ^ 32 := by
      have h1 := mul_le_mul_of_nonneg_left (hsum_A1.trans (mul_le_mul_of_nonneg_left hNU_le (by norm_num)))
        (show 0 ≤ C_sm * C_b * (16 * (Real.log (N : ℝ)) ^ 32) by positivity)
      linarith
    have hlog17_le32 : (Real.log (N : ℝ)) ^ 17 ≤ (Real.log (N : ℝ)) ^ 32 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    have hpart2 : C_sm * C_b * ((Real.log (N : ℝ)) ^ 16 / Real.log 2) *
          (∑ j ∈ Finset.range J, (2 * ηBox N * geomPt N U_lo j)) ≤
        C_sm * C_b * (32 / Real.log 2) * (N : ℝ) ^ ((1883 : ℝ) / 2000) * (Real.log (N : ℝ)) ^ 32 := by
      have h1 := mul_le_mul_of_nonneg_left hsum_A2 (show 0 ≤ C_sm * C_b * ((Real.log (N : ℝ)) ^ 16 / Real.log 2) by positivity)
      have h2 : C_sm * C_b * ((Real.log (N : ℝ)) ^ 16 / Real.log 2) * (32 * Real.log (N : ℝ) * U_hi) =
          C_sm * C_b * (32 / Real.log 2) * (U_hi * (Real.log (N : ℝ)) ^ 17) := by ring
      have h3 : U_hi * (Real.log (N : ℝ)) ^ 17 ≤ (N : ℝ) ^ ((1883 : ℝ) / 2000) * (Real.log (N : ℝ)) ^ 32 :=
        mul_le_mul hUhi_le_pow hlog17_le32 (by positivity) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ C_sm * C_b * (32 / Real.log 2) by positivity)
      linarith
    have hCr1_eq : C_r1 / K_t = C_sm * C_b * (288 * 16 + 4 / Real.log 2) := by
      dsimp [C_r1]; field_simp [hKt.ne']
    rw [hCr1_eq]
    have h32_le : (24 * 16 : ℝ) + 32 / Real.log 2 ≤ 288 * 16 + 4 / Real.log 2 := by
      have : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have : 32 / Real.log 2 ≤ 64 := by rw [div_le_iff₀ hlog2]; linarith
      have : 0 ≤ 4 / Real.log 2 := by positivity
      linarith
    have hnn : 0 ≤ C_sm * C_b * ((N : ℝ) ^ ((1883 : ℝ) / 2000) * (Real.log (N : ℝ)) ^ 32) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h32_le hnn
    have hLHS_eq : C_sm * C_b * (24 * 16) * (N : ℝ) ^ ((1883 : ℝ) / 2000) * (Real.log (N : ℝ)) ^ 32 +
        C_sm * C_b * (32 / Real.log 2) * (N : ℝ) ^ ((1883 : ℝ) / 2000) * (Real.log (N : ℝ)) ^ 32 =
        ((24 * 16 : ℝ) + 32 / Real.log 2) * (C_sm * C_b * ((N : ℝ) ^ ((1883 : ℝ) / 2000) * (Real.log (N : ℝ)) ^ 32)) := by ring
    have hRHS_eq : C_sm * C_b * (288 * 16 + 4 / Real.log 2) * (N : ℝ) ^ ((1883 : ℝ) / 2000) * (Real.log (N : ℝ)) ^ 32 =
        (288 * 16 + 4 / Real.log 2) * (C_sm * C_b * ((N : ℝ) ^ ((1883 : ℝ) / 2000) * (Real.log (N : ℝ)) ^ 32)) := by ring
    linarith
  refine (Finset.sum_le_sum htermA).trans (hsum_comb.trans ?_)
  have hmul_c : C_r1 * (Real.log (N : ℝ)) ^ 42 ≤ (1 / 5 : ℝ) * (N : ℝ) ^ ((17 : ℝ) / 2000) := by
    have h := mul_le_mul_of_nonneg_left hlog42 hCr1.le
    have hid : C_r1 * (1 / (5 * C_r1) * (N : ℝ) ^ ((17 : ℝ) / 2000)) =
        (1 / 5 : ℝ) * (N : ℝ) ^ ((17 : ℝ) / 2000) := by field_simp [hCr1.ne']
    linarith
  have hRHS_eq : (1 / 5 : ℝ) * (XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ)) =
      ((1 / 5 : ℝ) * XReal N) / ((Real.log (N : ℝ)) ^ 9 * (K_t * Real.log (N : ℝ))) := by ring
  rw [hRHS_eq, le_div_iff₀ (mul_pos (pow_pos hlogN_pos 9) (mul_pos hKt hlogN_pos))]
  calc (C_r1 / K_t) * (N : ℝ) ^ ((1883 : ℝ) / 2000) * (Real.log (N : ℝ)) ^ 32 *
          ((Real.log (N : ℝ)) ^ 9 * (K_t * Real.log (N : ℝ)))
      = (N : ℝ) ^ ((1883 : ℝ) / 2000) * (C_r1 * (Real.log (N : ℝ)) ^ 42) := by
          field_simp [hKt.ne']
    _ ≤ (N : ℝ) ^ ((1883 : ℝ) / 2000) * ((1 / 5 : ℝ) * (N : ℝ) ^ ((17 : ℝ) / 2000)) :=
          mul_le_mul_of_nonneg_left hmul_c (by positivity)
    _ = (1 / 5 : ℝ) * ((N : ℝ) ^ ((1883 : ℝ) / 2000) * (N : ℝ) ^ ((17 : ℝ) / 2000)) := by ring
    _ = (1 / 5 : ℝ) * XReal N := by rw [← Real.rpow_add hNpos]; unfold XReal; congr 2; norm_num

private lemma short_rect_partB_per_j {N R₀ Q : ℕ} (t : ℕ) {C_b U_lo U_hi P_lo P_hi : ℝ} {b : ℕ → ℝ}
    (hCb : 0 < C_b) (hNbig : 1048576 ≤ N) (hlogN_pos : 0 < Real.log (N : ℝ))
    (hUlo_pos : 0 < U_lo) (hR0_ge1 : 1 ≤ R₀)
    (hlogQ_bd : ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) / Real.log 2)
    (hΔU_le : ∀ j < geomCount N U_lo U_hi, ((uHiNat N U_lo j - uLoNat N U_lo j : ℕ) : ℝ) ≤ 2 * ηBox N * geomPt N U_lo j)
    (hL_le : ∀ j < geomCount N U_lo U_hi, ((pHiNat N U_lo P_hi j - pLoNat N U_lo P_lo j : ℕ) : ℝ) ≤ 4 * XReal N / geomPt N U_lo j)
    (hb : ∀ u : ℕ, |b u| ≤ C_b) {j : ℕ} (hjlt : j < geomCount N U_lo U_hi) :
    ∑ r ∈ Finset.Ioc R₀ Q, (1 / (r.totient : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
        ‖maskSumP (pInterval N U_lo P_lo P_hi j) t ψ‖ * ‖maskSumU (uInterval N U_lo j) b t ψ‖ ≤
    C_b * (16 * XReal N * ηBox N / (R₀ : ℝ) +
      (32 * Real.log (N : ℝ) / Real.log 2) * XReal N * Real.sqrt (ηBox N) * (Real.sqrt (geomPt N U_lo j))⁻¹ +
      (16 * Real.log (N : ℝ) / Real.log 2) * ηBox N * Real.sqrt (XReal N) * Real.sqrt (geomPt N U_lo j) +
      32 * (Q : ℝ) * Real.sqrt (XReal N * ηBox N)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη_pos := ηBox_pos (by omega : 2 ≤ N)
  have hpt_pos := geomPt_pos (N := N) (by omega : 2 ≤ N) hUlo_pos j
  have hX_pos := XReal_pos (N := N) (by omega : 1 ≤ N)
  by_cases hP_le : pLoNat N U_lo P_lo j ≤ pHiNat N U_lo P_hi j
  · have hls := large_conductor_rect_bound (uLoNat N U_lo j) (uHiNat N U_lo j)
      (pLoNat N U_lo P_lo j) (pHiNat N U_lo P_hi j) t R₀ Q b
      (uLoNat_le_uHiNat (by omega) hUlo_pos j) hP_le hR0_ge1 hCb.le (fun u _ => hb u)
    refine hls.trans (mul_le_mul_of_nonneg_left ?_ hCb.le)
    set ΔU := ((uHiNat N U_lo j - uLoNat N U_lo j : ℕ) : ℝ)
    set L := ((pHiNat N U_lo P_hi j - pLoNat N U_lo P_lo j : ℕ) : ℝ)
    have hΔ := hΔU_le j hjlt
    have hL := hL_le j hjlt
    have hT1 : 2 * L * ΔU / (R₀ : ℝ) ≤ 16 * XReal N * ηBox N / (R₀ : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc 2 * L * ΔU ≤ 2 * (4 * XReal N / geomPt N U_lo j) * (2 * ηBox N * geomPt N U_lo j) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num)) hΔ (by positivity) (by positivity)
        _ = 16 * XReal N * ηBox N := by field_simp [hpt_pos.ne']; ring
    have hT2 : 2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * (L * Real.sqrt ΔU) ≤
        (32 * Real.log (N : ℝ) / Real.log 2) * XReal N * Real.sqrt (ηBox N) * (Real.sqrt (geomPt N U_lo j))⁻¹ := by
      have hsqΔ : Real.sqrt ΔU ≤ 2 * Real.sqrt (ηBox N) * Real.sqrt (geomPt N U_lo j) := by
        calc Real.sqrt ΔU ≤ Real.sqrt (2 * ηBox N * geomPt N U_lo j) := Real.sqrt_le_sqrt hΔ
          _ = Real.sqrt 2 * Real.sqrt (ηBox N) * Real.sqrt (geomPt N U_lo j) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
          _ ≤ 2 * Real.sqrt (ηBox N) * Real.sqrt (geomPt N U_lo j) := by
              have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
              nlinarith [mul_nonneg (Real.sqrt_nonneg (ηBox N)) (Real.sqrt_nonneg (geomPt N U_lo j))]
      have hLΔ : L * Real.sqrt ΔU ≤ 8 * XReal N * Real.sqrt (ηBox N) * (Real.sqrt (geomPt N U_lo j))⁻¹ := by
        have hinv : Real.sqrt (geomPt N U_lo j) / geomPt N U_lo j = (Real.sqrt (geomPt N U_lo j))⁻¹ := by
          rw [div_eq_iff hpt_pos.ne', inv_mul_eq_div, eq_div_iff (Real.sqrt_pos.mpr hpt_pos).ne',
            Real.mul_self_sqrt hpt_pos.le]
        calc L * Real.sqrt ΔU
            ≤ (4 * XReal N / geomPt N U_lo j) * (2 * Real.sqrt (ηBox N) * Real.sqrt (geomPt N U_lo j)) :=
              mul_le_mul hL hsqΔ (Real.sqrt_nonneg _) (by positivity)
          _ = 8 * XReal N * Real.sqrt (ηBox N) * (Real.sqrt (geomPt N U_lo j) / geomPt N U_lo j) := by ring
          _ = 8 * XReal N * Real.sqrt (ηBox N) * (Real.sqrt (geomPt N U_lo j))⁻¹ := by rw [hinv]
      calc 2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * (L * Real.sqrt ΔU)
          ≤ 2 * (2 * Real.log (N : ℝ) / Real.log 2) *
              (8 * XReal N * Real.sqrt (ηBox N) * (Real.sqrt (geomPt N U_lo j))⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlogQ_bd (by norm_num)) hLΔ (by positivity) (by positivity)
        _ = (32 * Real.log (N : ℝ) / Real.log 2) * XReal N * Real.sqrt (ηBox N) *
              (Real.sqrt (geomPt N U_lo j))⁻¹ := by ring
    have hT3 : 2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * (ΔU * Real.sqrt L) ≤
        (16 * Real.log (N : ℝ) / Real.log 2) * ηBox N * Real.sqrt (XReal N) * Real.sqrt (geomPt N U_lo j) := by
      have hsqL : Real.sqrt L ≤ 2 * Real.sqrt (XReal N) / Real.sqrt (geomPt N U_lo j) := by
        calc Real.sqrt L ≤ Real.sqrt (4 * XReal N / geomPt N U_lo j) := Real.sqrt_le_sqrt hL
          _ = Real.sqrt 4 * Real.sqrt (XReal N) / Real.sqrt (geomPt N U_lo j) := by
              rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
          _ = 2 * Real.sqrt (XReal N) / Real.sqrt (geomPt N U_lo j) := by
              rw [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]
      have hΔL : ΔU * Real.sqrt L ≤ 4 * ηBox N * Real.sqrt (XReal N) * Real.sqrt (geomPt N U_lo j) := by
        have hdiv : geomPt N U_lo j / Real.sqrt (geomPt N U_lo j) = Real.sqrt (geomPt N U_lo j) := by
          rw [div_eq_iff (Real.sqrt_pos.mpr hpt_pos).ne', Real.mul_self_sqrt hpt_pos.le]
        calc ΔU * Real.sqrt L
            ≤ (2 * ηBox N * geomPt N U_lo j) * (2 * Real.sqrt (XReal N) / Real.sqrt (geomPt N U_lo j)) :=
              mul_le_mul hΔ hsqL (Real.sqrt_nonneg _) (by positivity)
          _ = 4 * ηBox N * Real.sqrt (XReal N) * (geomPt N U_lo j / Real.sqrt (geomPt N U_lo j)) := by ring
          _ = 4 * ηBox N * Real.sqrt (XReal N) * Real.sqrt (geomPt N U_lo j) := by rw [hdiv]
      calc 2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * (ΔU * Real.sqrt L)
          ≤ 2 * (2 * Real.log (N : ℝ) / Real.log 2) *
              (4 * ηBox N * Real.sqrt (XReal N) * Real.sqrt (geomPt N U_lo j)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlogQ_bd (by norm_num)) hΔL (by positivity) (by positivity)
        _ = (16 * Real.log (N : ℝ) / Real.log 2) * ηBox N * Real.sqrt (XReal N) *
              Real.sqrt (geomPt N U_lo j) := by ring
    have hT4 : 8 * (Q : ℝ) * Real.sqrt (L * ΔU) ≤ 32 * (Q : ℝ) * Real.sqrt (XReal N * ηBox N) := by
      have hLΔ : L * ΔU ≤ 8 * (XReal N * ηBox N) := by
        calc L * ΔU ≤ (4 * XReal N / geomPt N U_lo j) * (2 * ηBox N * geomPt N U_lo j) :=
              mul_le_mul hL hΔ (by positivity) (by positivity)
          _ = 8 * (XReal N * ηBox N) := by field_simp [hpt_pos.ne']; ring
      have hsq : Real.sqrt (L * ΔU) ≤ 4 * Real.sqrt (XReal N * ηBox N) := by
        calc Real.sqrt (L * ΔU) ≤ Real.sqrt (8 * (XReal N * ηBox N)) := Real.sqrt_le_sqrt hLΔ
          _ = Real.sqrt 8 * Real.sqrt (XReal N * ηBox N) := Real.sqrt_mul (by norm_num) _
          _ ≤ 4 * Real.sqrt (XReal N * ηBox N) := mul_le_mul_of_nonneg_right
              (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (Real.sqrt_nonneg _)
      nlinarith
    have hsplit : 2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * (L * Real.sqrt ΔU + ΔU * Real.sqrt L) =
        2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * (L * Real.sqrt ΔU) +
        2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * (ΔU * Real.sqrt L) := by ring
    linarith
  · have hemp : pInterval N U_lo P_lo P_hi j = ∅ := Finset.Ioc_eq_empty (by omega)
    have hzero : ∀ {r : ℕ} (ψ : DirichletCharacter ℂ r), maskSumP (pInterval N U_lo P_lo P_hi j) t ψ = 0 := by
      intro r ψ; unfold maskSumP; rw [hemp]; simp
    simp only [hzero, norm_zero, zero_mul, Finset.sum_const_zero, mul_zero]
    positivity

private lemma short_rect_partB_large {N R₀ Q : ℕ} (t : ℕ) {C_b K_t U_lo U_hi P_lo P_hi : ℝ} {b : ℕ → ℝ}
    (hCb : 0 < C_b) (hKt : 0 < K_t)
    (hNbig : 1048576 ≤ N) (hlogN10 : 10 ≤ Real.log (N : ℝ))
    (hlogN_t1 : 5 * K_t * C_b * 128 ≤ Real.log (N : ℝ))
    (hUlo : (N : ℝ) ^ ((126 : ℝ) / 1000) ≤ U_lo) (hUle : U_lo ≤ U_hi)
    (hUhi : U_hi ≤ (N : ℝ) ^ ((883 : ℝ) / 1000))
    (hQ1 : 1 ≤ Q) (hQ_le : (Q : ℝ) ≤ (N : ℝ) ^ θSw)
    (hR0_ge1 : 1 ≤ R₀) (hR0_ge_half : (Real.log (N : ℝ)) ^ 15 / 2 ≤ (R₀ : ℝ))
    (hΔU_le : ∀ j < geomCount N U_lo U_hi, ((uHiNat N U_lo j - uLoNat N U_lo j : ℕ) : ℝ) ≤ 2 * ηBox N * geomPt N U_lo j)
    (hL_le : ∀ j < geomCount N U_lo U_hi, ((pHiNat N U_lo P_hi j - pLoNat N U_lo P_lo j : ℕ) : ℝ) ≤ 4 * XReal N / geomPt N U_lo j)
    (hb : ∀ u : ℕ, |b u| ≤ C_b)
    (hlog13_t2 : (Real.log (N : ℝ)) ^ 13 ≤ 1 / (5 * (K_t * C_b * (256 / Real.log 2))) * (N : ℝ) ^ ((38 : ℝ) / 1000))
    (hlog11_t3 : (Real.log (N : ℝ)) ^ 11 ≤ 1 / (5 * (K_t * C_b * (256 / Real.log 2))) * (N : ℝ) ^ ((67 : ℝ) / 2000))
    (hlog13_t4 : (Real.log (N : ℝ)) ^ 13 ≤ 1 / (5 * (K_t * C_b * 128)) * (N : ℝ) ^ ((1 : ℝ) / 200)) :
    ∑ j ∈ Finset.range (geomCount N U_lo U_hi),
      ∑ r ∈ Finset.Ioc R₀ Q, (1 / (r.totient : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
          ‖maskSumP (pInterval N U_lo P_lo P_hi j) t ψ‖ * ‖maskSumU (uInterval N U_lo j) b t ψ‖ ≤
      (4 / 5 : ℝ) * (XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ)) := by
  have hN1R : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hUlo_ge1 : 1 ≤ U_lo := (Real.one_le_rpow hN1R.le (by norm_num)).trans hUlo
  have hUlo_pos : 0 < U_lo := by linarith
  have hUhi_pos : 0 < U_hi := lt_of_lt_of_le hUlo_pos hUle
  have hUhi_leN : U_hi ≤ (N : ℝ) := hUhi.trans (Real.rpow_le_self_of_one_le hN1R.le (by norm_num))
  have hQ_leN : (Q : ℝ) ≤ (N : ℝ) := hQ_le.trans (Real.rpow_le_self_of_one_le hN1R.le (by unfold θSw; norm_num))
  have hη_pos := ηBox_pos (by omega : 2 ≤ N)
  have hX_pos := XReal_pos (N := N) (by omega : 1 ≤ N)
  set J := geomCount N U_lo U_hi
  set C_t2 : ℝ := K_t * C_b * (256 / Real.log 2)
  set C_t3 : ℝ := K_t * C_b * (256 / Real.log 2)
  set C_t4 : ℝ := K_t * C_b * 128
  have hCt2 : 0 < C_t2 := by dsimp [C_t2]; positivity
  have hCt3 : 0 < C_t3 := by dsimp [C_t3]; positivity
  have hCt4 : 0 < C_t4 := by dsimp [C_t4]; positivity
  have hlogQ_bd : ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) / Real.log 2 := by
    have h1 : (Nat.log 2 Q : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      by_cases hQ2 : 2 ≤ Q
      · exact (nat_log2_le_real_log_div hQ2).trans
          (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) hQ_leN) hlog2.le)
      · have hQeq1 : Q = 1 := by omega
        subst hQeq1; simp; positivity
    have h2 : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      rw [one_le_div hlog2]; linarith [Real.log_two_lt_d9]
    push_cast
    linarith [show 2 * Real.log (N : ℝ) / Real.log 2 = 2 * (Real.log (N : ℝ) / Real.log 2) by ring]
  have hper_j : ∀ j ∈ Finset.range J,
      ∑ r ∈ Finset.Ioc R₀ Q, (1 / (r.totient : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
          ‖maskSumP (pInterval N U_lo P_lo P_hi j) t ψ‖ * ‖maskSumU (uInterval N U_lo j) b t ψ‖ ≤
      C_b * (16 * XReal N * ηBox N / (R₀ : ℝ) +
        (32 * Real.log (N : ℝ) / Real.log 2) * XReal N * Real.sqrt (ηBox N) * (Real.sqrt (geomPt N U_lo j))⁻¹ +
        (16 * Real.log (N : ℝ) / Real.log 2) * ηBox N * Real.sqrt (XReal N) * Real.sqrt (geomPt N U_lo j) +
        32 * (Q : ℝ) * Real.sqrt (XReal N * ηBox N)) := fun j hj =>
    short_rect_partB_per_j t hCb hNbig hlogN_pos hUlo_pos hR0_ge1 hlogQ_bd hΔU_le hL_le hb (Finset.mem_range.mp hj)
  have hJ_le := geomCount_le hNbig hUlo_ge1 hUle hUhi_leN
  have hB1 : C_b * ∑ _j ∈ Finset.range J, (16 * XReal N * ηBox N / (R₀ : ℝ)) ≤
      (1 / 5 : ℝ) * (XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hstep : C_b * ((J : ℝ) * (16 * XReal N * ηBox N / (R₀ : ℝ))) ≤
        C_b * 128 * XReal N / (Real.log (N : ℝ)) ^ 14 := by
      calc C_b * ((J : ℝ) * (16 * XReal N * ηBox N / (R₀ : ℝ)))
          ≤ C_b * ((4 * Real.log (N : ℝ) / ηBox N) * (16 * XReal N * ηBox N / ((Real.log (N : ℝ)) ^ 15 / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hJ_le
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hR0_ge_half)
              (by positivity) (by positivity)) hCb.le
        _ = C_b * 128 * XReal N / (Real.log (N : ℝ)) ^ 14 := by field_simp [hη_pos.ne', hlogN_pos.ne']; ring
    refine hstep.trans ?_
    have hlog4 : 5 * K_t * C_b * 128 ≤ (Real.log (N : ℝ)) ^ 4 :=
      hlogN_t1.trans (le_self_pow₀ (by linarith) (by norm_num))
    have hRHS_eq : (1 / 5 : ℝ) * (XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ)) =
        ((1 / 5 : ℝ) * XReal N) / ((Real.log (N : ℝ)) ^ 9 * (K_t * Real.log (N : ℝ))) := by ring
    rw [hRHS_eq, div_le_div_iff₀ (pow_pos hlogN_pos 14) (mul_pos (pow_pos hlogN_pos 9) (mul_pos hKt hlogN_pos))]
    have h1 := mul_le_mul_of_nonneg_right hlog4 (show 0 ≤ XReal N * (Real.log (N : ℝ)) ^ 10 by positivity)
    have hpow : (Real.log (N : ℝ)) ^ 4 * (Real.log (N : ℝ)) ^ 10 = (Real.log (N : ℝ)) ^ 14 := by ring
    linarith [show C_b * 128 * XReal N * ((Real.log (N : ℝ)) ^ 9 * (K_t * Real.log (N : ℝ))) =
      (K_t * C_b * 128) * (XReal N * (Real.log (N : ℝ)) ^ 10) by ring,
      show (1 / 5 : ℝ) * XReal N * (Real.log (N : ℝ)) ^ 14 =
        (1 / 5 : ℝ) * ((Real.log (N : ℝ)) ^ 4 * (XReal N * (Real.log (N : ℝ)) ^ 10)) by rw [← hpow]; ring]
  have hB2 : C_b * ∑ j ∈ Finset.range J,
        (32 * Real.log (N : ℝ) / Real.log 2) * XReal N * Real.sqrt (ηBox N) * (Real.sqrt (geomPt N U_lo j))⁻¹ ≤
      (1 / 5 : ℝ) * (XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ)) := by
    rw [← Finset.mul_sum]
    have hinv := sum_inv_sqrt_geomPt_le (U_hi := U_hi) hNbig hUlo_pos
    have hsqrt_η : Real.sqrt (ηBox N) = 1 / ((Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 40)) := by
      unfold ηBox
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by positivity),
        show (Real.log (N : ℝ)) ^ 4 = ((Real.log (N : ℝ)) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
      congr 2; norm_num
    have hsqrt_Ulo : (N : ℝ) ^ ((63 : ℝ) / 1000) ≤ Real.sqrt U_lo := by
      calc (N : ℝ) ^ ((63 : ℝ) / 1000) = Real.sqrt ((N : ℝ) ^ ((126 : ℝ) / 1000)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
        _ ≤ Real.sqrt U_lo := Real.sqrt_le_sqrt hUlo
    have hstep : C_b * ((32 * Real.log (N : ℝ) / Real.log 2) * XReal N * Real.sqrt (ηBox N) *
          (8 / (Real.sqrt U_lo * ηBox N))) ≤
        (C_t2 / K_t) * XReal N * (Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ ((38 : ℝ) / 1000) := by
      have hratio : Real.sqrt (ηBox N) / ηBox N = (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 40) := by
        rw [hsqrt_η]; unfold ηBox; field_simp [hlogN_pos.ne', (Real.rpow_pos_of_pos hNpos _).ne']
        rw [sq, ← Real.rpow_add hNpos]; congr 1; norm_num
      have hrew : C_b * ((32 * Real.log (N : ℝ) / Real.log 2) * XReal N * Real.sqrt (ηBox N) *
            (8 / (Real.sqrt U_lo * ηBox N))) =
          (C_t2 / K_t) * XReal N * Real.log (N : ℝ) * (Real.sqrt (ηBox N) / ηBox N) / Real.sqrt U_lo := by
        dsimp [C_t2]; field_simp [hKt.ne', hlog2.ne', (Real.sqrt_pos.mpr hUlo_pos).ne', hη_pos.ne']; ring
      rw [hrew, hratio]
      have hdiv := div_le_div_of_nonneg_left
        (show 0 ≤ (C_t2 / K_t) * XReal N * Real.log (N : ℝ) * ((Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 40)) by positivity)
        (Real.rpow_pos_of_pos hNpos _) hsqrt_Ulo
      refine hdiv.trans_eq ?_
      have hpow : (N : ℝ) ^ ((1 : ℝ) / 40) / (N : ℝ) ^ ((63 : ℝ) / 1000) = 1 / (N : ℝ) ^ ((38 : ℝ) / 1000) := by
        rw [div_eq_div_iff (Real.rpow_pos_of_pos hNpos _).ne' (Real.rpow_pos_of_pos hNpos _).ne',
          one_mul, ← Real.rpow_add hNpos]; congr 1; norm_num
      calc (C_t2 / K_t) * XReal N * Real.log (N : ℝ) * ((Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 40)) /
              (N : ℝ) ^ ((63 : ℝ) / 1000)
          = (C_t2 / K_t) * XReal N * (Real.log (N : ℝ)) ^ 3 * ((N : ℝ) ^ ((1 : ℝ) / 40) / (N : ℝ) ^ ((63 : ℝ) / 1000)) := by ring
        _ = (C_t2 / K_t) * XReal N * (Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ ((38 : ℝ) / 1000) := by rw [hpow]; ring
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity)) hCb.le).trans (hstep.trans ?_)
    have hmul_c : C_t2 * (Real.log (N : ℝ)) ^ 13 ≤ (1 / 5 : ℝ) * (N : ℝ) ^ ((38 : ℝ) / 1000) := by
      have h := mul_le_mul_of_nonneg_left hlog13_t2 hCt2.le
      have hid : C_t2 * (1 / (5 * C_t2) * (N : ℝ) ^ ((38 : ℝ) / 1000)) =
          (1 / 5 : ℝ) * (N : ℝ) ^ ((38 : ℝ) / 1000) := by field_simp [hCt2.ne']
      linarith
    have hRHS_eq : (1 / 5 : ℝ) * (XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ)) =
        ((1 / 5 : ℝ) * XReal N) / ((Real.log (N : ℝ)) ^ 9 * (K_t * Real.log (N : ℝ))) := by ring
    rw [hRHS_eq, div_le_div_iff₀ (Real.rpow_pos_of_pos hNpos _) (mul_pos (pow_pos hlogN_pos 9) (mul_pos hKt hlogN_pos))]
    have h1 := mul_le_mul_of_nonneg_left hmul_c hX_pos.le
    have hid : (C_t2 / K_t) * XReal N * (Real.log (N : ℝ)) ^ 3 * ((Real.log (N : ℝ)) ^ 9 * (K_t * Real.log (N : ℝ))) =
        XReal N * (C_t2 * (Real.log (N : ℝ)) ^ 13) := by field_simp [hKt.ne']
    have hmul_rhs : (1 / 5 : ℝ) * XReal N * (N : ℝ) ^ ((38 : ℝ) / 1000) =
        XReal N * ((1 / 5 : ℝ) * (N : ℝ) ^ ((38 : ℝ) / 1000)) := by ring
    linarith
  have hB3 : C_b * ∑ j ∈ Finset.range J,
        (16 * Real.log (N : ℝ) / Real.log 2) * ηBox N * Real.sqrt (XReal N) * Real.sqrt (geomPt N U_lo j) ≤
      (1 / 5 : ℝ) * (XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ)) := by
    rw [← Finset.mul_sum]
    have hs := sum_geomPt_rpow_half_le hNbig hUlo_pos hUle
    have hXU : Real.sqrt (XReal N) * Real.sqrt U_hi ≤ (N : ℝ) ^ ((1833 : ℝ) / 2000) := by
      rw [← Real.sqrt_mul hX_pos.le]
      have h1 : XReal N * U_hi ≤ (N : ℝ) ^ ((1833 : ℝ) / 1000) := by
        unfold XReal
        calc (N : ℝ) ^ ((19 : ℝ) / 20) * U_hi
            ≤ (N : ℝ) ^ ((19 : ℝ) / 20) * (N : ℝ) ^ ((883 : ℝ) / 1000) := mul_le_mul_of_nonneg_left hUhi (by positivity)
          _ = (N : ℝ) ^ ((1833 : ℝ) / 1000) := by rw [← Real.rpow_add hNpos]; congr 1; norm_num
      calc Real.sqrt (XReal N * U_hi) ≤ Real.sqrt ((N : ℝ) ^ ((1833 : ℝ) / 1000)) := Real.sqrt_le_sqrt h1
        _ = (N : ℝ) ^ ((1833 : ℝ) / 2000) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
    have hstep : C_b * ((16 * Real.log (N : ℝ) / Real.log 2) * ηBox N * Real.sqrt (XReal N) *
          (12 * Real.sqrt U_hi / ηBox N)) ≤
        (C_t3 / K_t) * (N : ℝ) ^ ((1833 : ℝ) / 2000) * Real.log (N : ℝ) := by
      have hrew : C_b * ((16 * Real.log (N : ℝ) / Real.log 2) * ηBox N * Real.sqrt (XReal N) *
            (12 * Real.sqrt U_hi / ηBox N)) =
          C_b * (192 / Real.log 2) * (Real.sqrt (XReal N) * Real.sqrt U_hi) * Real.log (N : ℝ) := by
        field_simp [hη_pos.ne', hlog2.ne']; ring
      rw [hrew]
      have hCt3_eq : C_t3 / K_t = C_b * (256 / Real.log 2) := by dsimp [C_t3]; field_simp [hKt.ne']
      rw [hCt3_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hlog2.le) hCb.le)
          hXU (by positivity) (by positivity)) hlogN_pos.le
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) hCb.le).trans (hstep.trans ?_)
    have hmul_c : C_t3 * (Real.log (N : ℝ)) ^ 11 ≤ (1 / 5 : ℝ) * (N : ℝ) ^ ((67 : ℝ) / 2000) := by
      have h := mul_le_mul_of_nonneg_left hlog11_t3 hCt3.le
      have hid : C_t3 * (1 / (5 * C_t3) * (N : ℝ) ^ ((67 : ℝ) / 2000)) =
          (1 / 5 : ℝ) * (N : ℝ) ^ ((67 : ℝ) / 2000) := by field_simp [hCt3.ne']
      linarith
    have hRHS_eq : (1 / 5 : ℝ) * (XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ)) =
        ((1 / 5 : ℝ) * XReal N) / ((Real.log (N : ℝ)) ^ 9 * (K_t * Real.log (N : ℝ))) := by ring
    rw [hRHS_eq, le_div_iff₀ (mul_pos (pow_pos hlogN_pos 9) (mul_pos hKt hlogN_pos))]
    calc (C_t3 / K_t) * (N : ℝ) ^ ((1833 : ℝ) / 2000) * Real.log (N : ℝ) *
            ((Real.log (N : ℝ)) ^ 9 * (K_t * Real.log (N : ℝ)))
        = (N : ℝ) ^ ((1833 : ℝ) / 2000) * (C_t3 * (Real.log (N : ℝ)) ^ 11) := by field_simp [hKt.ne']
      _ ≤ (N : ℝ) ^ ((1833 : ℝ) / 2000) * ((1 / 5 : ℝ) * (N : ℝ) ^ ((67 : ℝ) / 2000)) :=
            mul_le_mul_of_nonneg_left hmul_c (by positivity)
      _ = (1 / 5 : ℝ) * ((N : ℝ) ^ ((1833 : ℝ) / 2000) * (N : ℝ) ^ ((67 : ℝ) / 2000)) := by ring
      _ = (1 / 5 : ℝ) * XReal N := by rw [← Real.rpow_add hNpos]; unfold XReal; congr 2; norm_num
  have hB4 : C_b * ∑ _j ∈ Finset.range J, (32 * (Q : ℝ) * Real.sqrt (XReal N * ηBox N)) ≤
      (1 / 5 : ℝ) * (XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsqrt_Xη : Real.sqrt (XReal N * ηBox N) / ηBox N =
        (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : XReal N * ηBox N = (N : ℝ) ^ ((9 : ℝ) / 10) / (Real.log (N : ℝ)) ^ 4 := by
        unfold XReal ηBox
        rw [mul_one_div, div_mul_eq_div_div, div_right_comm, ← Real.rpow_sub hNpos]; congr 2; norm_num
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le,
        show (Real.log (N : ℝ)) ^ 4 = ((Real.log (N : ℝ)) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
      unfold ηBox
      field_simp [hlogN_pos.ne', (Real.rpow_pos_of_pos hNpos _).ne']
      rw [← Real.rpow_add hNpos]; congr 1; norm_num
    have hstep : C_b * ((J : ℝ) * (32 * (Q : ℝ) * Real.sqrt (XReal N * ηBox N))) ≤
        (C_t4 / K_t) * (N : ℝ) ^ ((189 : ℝ) / 200) * (Real.log (N : ℝ)) ^ 3 := by
      calc C_b * ((J : ℝ) * (32 * (Q : ℝ) * Real.sqrt (XReal N * ηBox N)))
          ≤ C_b * ((4 * Real.log (N : ℝ) / ηBox N) * (32 * (N : ℝ) ^ θSw * Real.sqrt (XReal N * ηBox N))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hJ_le
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_le (by norm_num)) (Real.sqrt_nonneg _))
              (by positivity) (by positivity)) hCb.le
        _ = (C_t4 / K_t) * Real.log (N : ℝ) * (N : ℝ) ^ θSw * (Real.sqrt (XReal N * ηBox N) / ηBox N) := by
            dsimp [C_t4]; field_simp [hKt.ne', hη_pos.ne']; ring
        _ = (C_t4 / K_t) * ((N : ℝ) ^ θSw * (N : ℝ) ^ ((1 : ℝ) / 2)) * (Real.log (N : ℝ)) ^ 3 := by
            rw [hsqrt_Xη]; ring
        _ = (C_t4 / K_t) * (N : ℝ) ^ ((189 : ℝ) / 200) * (Real.log (N : ℝ)) ^ 3 := by
            have hrp : (N : ℝ) ^ θSw * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ ((189 : ℝ) / 200) := by
              rw [← Real.rpow_add hNpos]; unfold θSw; congr 1; norm_num
            rw [hrp]
    refine hstep.trans ?_
    have hmul_c : C_t4 * (Real.log (N : ℝ)) ^ 13 ≤ (1 / 5 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 200) := by
      have h := mul_le_mul_of_nonneg_left hlog13_t4 hCt4.le
      have hid : C_t4 * (1 / (5 * C_t4) * (N : ℝ) ^ ((1 : ℝ) / 200)) =
          (1 / 5 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 200) := by field_simp [hCt4.ne']
      linarith
    have hRHS_eq : (1 / 5 : ℝ) * (XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ)) =
        ((1 / 5 : ℝ) * XReal N) / ((Real.log (N : ℝ)) ^ 9 * (K_t * Real.log (N : ℝ))) := by ring
    rw [hRHS_eq, le_div_iff₀ (mul_pos (pow_pos hlogN_pos 9) (mul_pos hKt hlogN_pos))]
    calc (C_t4 / K_t) * (N : ℝ) ^ ((189 : ℝ) / 200) * (Real.log (N : ℝ)) ^ 3 *
            ((Real.log (N : ℝ)) ^ 9 * (K_t * Real.log (N : ℝ)))
        = (N : ℝ) ^ ((189 : ℝ) / 200) * (C_t4 * (Real.log (N : ℝ)) ^ 13) := by field_simp [hKt.ne']
      _ ≤ (N : ℝ) ^ ((189 : ℝ) / 200) * ((1 / 5 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 200)) :=
            mul_le_mul_of_nonneg_left hmul_c (by positivity)
      _ = (1 / 5 : ℝ) * ((N : ℝ) ^ ((189 : ℝ) / 200) * (N : ℝ) ^ ((1 : ℝ) / 200)) := by ring
      _ = (1 / 5 : ℝ) * XReal N := by rw [← Real.rpow_add hNpos]; unfold XReal; congr 2; norm_num
  refine (Finset.sum_le_sum hper_j).trans ?_
  rw [← Finset.mul_sum]
  have hsplit :
      C_b * ∑ j ∈ Finset.range J,
        (16 * XReal N * ηBox N / (R₀ : ℝ) +
         (32 * Real.log (N : ℝ) / Real.log 2) * XReal N * Real.sqrt (ηBox N) * (Real.sqrt (geomPt N U_lo j))⁻¹ +
         (16 * Real.log (N : ℝ) / Real.log 2) * ηBox N * Real.sqrt (XReal N) * Real.sqrt (geomPt N U_lo j) +
         32 * (Q : ℝ) * Real.sqrt (XReal N * ηBox N)) =
      C_b * (∑ _j ∈ Finset.range J, (16 * XReal N * ηBox N / (R₀ : ℝ))) +
      C_b * (∑ j ∈ Finset.range J, (32 * Real.log (N : ℝ) / Real.log 2) * XReal N * Real.sqrt (ηBox N) *
          (Real.sqrt (geomPt N U_lo j))⁻¹) +
      C_b * (∑ j ∈ Finset.range J, (16 * Real.log (N : ℝ) / Real.log 2) * ηBox N * Real.sqrt (XReal N) *
          Real.sqrt (geomPt N U_lo j)) +
      C_b * (∑ _j ∈ Finset.range J, (32 * (Q : ℝ) * Real.sqrt (XReal N * ηBox N))) := by
    simp_rw [← mul_add, ← Finset.sum_add_distrib]
  rw [hsplit]
  have h45 : 4 * ((1 / 5 : ℝ) * (XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ))) =
      (4 / 5 : ℝ) * (XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ)) := by ring
  linarith

/-- Uniform short-interval bilinear Bombieri-Vinogradov bound for a geometric rectangle family
covering `u * p ∈ [N - X, N]` with `N^(126/1000) ≤ U_lo ≤ U_hi ≤ N^(883/1000)` and
`N^(117/1000) ≤ P_lo ≤ P_hi ≤ N`, up to modulus `Q = ⌊N^θSw⌋₊` (`θSw = 89/200 = 0.445`). -/
theorem short_rect_family_bv (hGRH : GrhPsiHyp) (C_b : ℝ) (hCb : 0 < C_b) :
    ∃ N₀ : ℕ, 1048576 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (U_lo U_hi P_lo P_hi : ℝ) (b : ℕ → ℝ),
        (N : ℝ) ^ ((126 : ℝ) / 1000) ≤ U_lo →
        U_lo ≤ U_hi →
        U_hi ≤ (N : ℝ) ^ ((883 : ℝ) / 1000) →
        (N : ℝ) ^ ((117 : ℝ) / 1000) ≤ P_lo →
        P_lo ≤ P_hi →
        P_hi ≤ (N : ℝ) →
        (∀ u : ℕ, |b u| ≤ C_b) →
        ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θSw⌋₊,
          ∑ j ∈ Finset.range (geomCount N U_lo U_hi),
            rectAPError (uInterval N U_lo j) (pInterval N U_lo P_lo P_hi j) b q ≤
          XReal N / (Real.log (N : ℝ)) ^ 9 := by
  obtain ⟨C_sm, hCsm, hSm⟩ := small_conductor_rect_bound hGRH
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_log_pow_le_rpow (c := (1 : ℝ)) (α := (76 : ℝ) / 1000) (by norm_num) (by norm_num) 4
  obtain ⟨N₂, _, hN₂⟩ := exists_nat_log_pow_le_rpow (c := (1 : ℝ)) (α := (1 : ℝ)) (by norm_num) (by norm_num) 15
  set K_t : ℝ := 2 * Real.exp 1
  have hKt_pos : 0 < K_t := by dsimp [K_t]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N_r1, _, hNr1⟩ := exists_nat_log_pow_le_rpow
    (c := 1 / (5 * (K_t * C_sm * C_b * (288 * 16 + 4 / Real.log 2)))) (α := (17 : ℝ) / 2000) (by positivity) (by norm_num) 42
  obtain ⟨N_t2, _, hNt2⟩ := exists_nat_log_pow_le_rpow
    (c := 1 / (5 * (K_t * C_b * (256 / Real.log 2)))) (α := (38 : ℝ) / 1000) (by positivity) (by norm_num) 13
  obtain ⟨N_t3, _, hNt3⟩ := exists_nat_log_pow_le_rpow
    (c := 1 / (5 * (K_t * C_b * (256 / Real.log 2)))) (α := (67 : ℝ) / 2000) (by positivity) (by norm_num) 11
  obtain ⟨N_t4, _, hNt4⟩ := exists_nat_log_pow_le_rpow
    (c := 1 / (5 * (K_t * C_b * 128))) (α := (1 : ℝ) / 200) (by positivity) (by norm_num) 13
  set N_t1 : ℕ := Nat.ceil (Real.exp (max 10 (5 * K_t * C_b * 128)))
  set N_p1 : ℕ := Nat.ceil ((2 : ℝ) ^ ((1000 : ℝ) / 117))
  set N₀ : ℕ := max (max (max 1048576 N_p1) (max N₁ N₂)) (max (max N_r1 N_t1) (max (max N_t2 N_t3) N_t4))
  refine ⟨N₀, le_trans (le_max_left 1048576 _) (le_trans (le_max_left _ _) (le_max_left _ _)), fun N hN => ?_⟩
  intro U_lo U_hi P_lo P_hi b hUlo hUle hUhi hPlo hPle hPhi hb
  have hNbig : 1048576 ≤ N := le_trans (le_max_left 1048576 _) ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hNp1 : N_p1 ≤ N := le_trans (le_max_right 1048576 _) ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hNr1' : N_r1 ≤ N := le_trans (le_max_left _ _) ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hNt1' : N_t1 ≤ N := le_trans (le_max_right _ _) ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hNt2' : N_t2 ≤ N := le_trans (le_max_left _ _) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hNt3' : N_t3 ≤ N := le_trans (le_max_right _ _) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hNt4' : N_t4 ≤ N := le_trans (le_max_right _ _) ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN1R : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hX_pos := XReal_pos (N := N) (by omega : 1 ≤ N)
  have hlogN_ge10 : max 10 (5 * K_t * C_b * 128) ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp (max 10 (5 * K_t * C_b * 128))]
    exact Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans (by exact_mod_cast hNt1'))
  have hlogN10 : 10 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlogN_ge10
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  set Q : ℕ := ⌊(N : ℝ) ^ θSw⌋₊
  have hQ1 : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow hN1R.le (by unfold θSw; norm_num))
  have hQ_le : (Q : ℝ) ≤ (N : ℝ) ^ θSw := Nat.floor_le (by positivity)
  have hQ_leN : (Q : ℝ) ≤ (N : ℝ) := hQ_le.trans (Real.rpow_le_self_of_one_le hN1R.le (by unfold θSw; norm_num))
  set R₀ : ℕ := ⌊(Real.log (N : ℝ)) ^ 15⌋₊
  have hR0_ge1 : 1 ≤ R₀ := Nat.le_floor (one_le_pow₀ (by linarith))
  have hR0_le : (R₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ 15 := Nat.floor_le (by positivity)
  have hR0_leN : (R₀ : ℝ) ≤ (N : ℝ) := hR0_le.trans (by simpa [Real.rpow_one] using hN₂ N hN2)
  have hR0_ge_half : (Real.log (N : ℝ)) ^ 15 / 2 ≤ (R₀ : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((Real.log (N : ℝ)) ^ 15)
    have h2 : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ 15 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hlogN10 15)
    linarith
  have hUlo_pos : 0 < U_lo := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hUlo
  have hPlo_ge2 : (2 : ℝ) ≤ P_lo := by
    have hge : (2 : ℝ) ^ ((1000 : ℝ) / 117) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNp1)
    calc (2 : ℝ) = ((2 : ℝ) ^ ((1000 : ℝ) / 117)) ^ ((117 : ℝ) / 1000) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (N : ℝ) ^ ((117 : ℝ) / 1000) := Real.rpow_le_rpow (by positivity) hge (by norm_num)
      _ ≤ P_lo := hPlo
  have hΔU_le : ∀ j < geomCount N U_lo U_hi, ((uHiNat N U_lo j - uLoNat N U_lo j : ℕ) : ℝ) ≤ 2 * ηBox N * geomPt N U_lo j :=
    fun j _ => short_rect_uLen_le hNbig hUlo (by simpa using hN₁ N hN1) j
  have hL_le : ∀ j < geomCount N U_lo U_hi, ((pHiNat N U_lo P_hi j - pLoNat N U_lo P_lo j : ℕ) : ℝ) ≤ 4 * XReal N / geomPt N U_lo j :=
    fun j hj => short_rect_pLen_le hNbig hUlo_pos hUle hUhi hj
  set J := geomCount N U_lo U_hi
  rw [Finset.sum_comm]
  have hprim :
      ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 Q,
        rectAPError (uInterval N U_lo j) (pInterval N U_lo P_lo P_hi j) b q ≤
      ∑ t ∈ Finset.Icc 1 Q, (1 / (t.totient : ℝ)) *
        ((∑ j ∈ Finset.range J, ∑ r ∈ Finset.Icc 1 R₀, (1 / (r.totient : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
              ‖maskSumP (pInterval N U_lo P_lo P_hi j) t ψ‖ * ‖maskSumU (uInterval N U_lo j) b t ψ‖) +
         (∑ j ∈ Finset.range J, ∑ r ∈ Finset.Ioc R₀ Q, (1 / (r.totient : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
              ‖maskSumP (pInterval N U_lo P_lo P_hi j) t ψ‖ * ‖maskSumU (uInterval N U_lo j) b t ψ‖)) := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range J) =>
      rectAPError_sum_le_primitive (uInterval N U_lo j) (pInterval N U_lo P_lo P_hi j) b Q
    refine h1.trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
    have hsplit_r : Finset.Icc 1 Q ⊆ Finset.Icc 1 R₀ ∪ Finset.Ioc R₀ Q := fun r hr => by
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrQ⟩
      by_cases hle : r ≤ R₀
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hr1, hle⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨by omega, hrQ⟩)
    have hdisj_r : Disjoint (Finset.Icc 1 R₀) (Finset.Ioc R₀ Q) :=
      Finset.disjoint_left.mpr fun r h1 h2 => by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [← Finset.sum_union hdisj_r]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsplit_r fun _ _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsum_t : ∑ t ∈ Finset.Icc 1 Q, (1 : ℝ) / (t.totient : ℝ) ≤ K_t * Real.log (N : ℝ) := by
    have h1 := CaiExceptionalModuli.sum_inv_totient_le Q hQ1
    have hlogQ : 1 + Real.log (Q : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      linarith [Real.log_le_log (by exact_mod_cast hQ1 : (0 : ℝ) < Q) hQ_leN]
    calc ∑ t ∈ Finset.Icc 1 Q, (1 : ℝ) / (t.totient : ℝ)
        ≤ Real.exp 1 * (1 + Real.log (Q : ℝ)) := h1
      _ ≤ Real.exp 1 * (2 * Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hlogQ (Real.exp_pos 1).le
      _ = K_t * Real.log (N : ℝ) := by dsimp [K_t]; ring
  refine hprim.trans ?_
  have hper_t : ∀ t ∈ Finset.Icc 1 Q,
      (1 / (t.totient : ℝ)) *
        ((∑ j ∈ Finset.range J, ∑ r ∈ Finset.Icc 1 R₀, (1 / (r.totient : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
              ‖maskSumP (pInterval N U_lo P_lo P_hi j) t ψ‖ * ‖maskSumU (uInterval N U_lo j) b t ψ‖) +
         (∑ j ∈ Finset.range J, ∑ r ∈ Finset.Ioc R₀ Q, (1 / (r.totient : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
              ‖maskSumP (pInterval N U_lo P_lo P_hi j) t ψ‖ * ‖maskSumU (uInterval N U_lo j) b t ψ‖)) ≤
      (1 / (t.totient : ℝ)) * ((XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ))) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htQ : t ≤ Q := (Finset.mem_Icc.mp ht).2
    have htpf : (t.primeFactors.card : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      by_cases ht2 : 2 ≤ t
      · exact (by exact_mod_cast primeFactors_card_le_log2 ht2 : (t.primeFactors.card : ℝ) ≤ (Nat.log 2 t : ℝ)).trans
          ((nat_log2_le_real_log_div ht2).trans (div_le_div_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast (by omega : 0 < t)) ((by exact_mod_cast htQ : (t : ℝ) ≤ Q).trans hQ_leN)) hlog2.le))
      · have : t = 1 := by omega
        subst this; simp; positivity
    have hA := short_rect_partA_small hCsm hCb hKt_pos hNbig hlogN10 hUlo hUle hUhi hPlo_ge2 hPle hPhi ht1 htpf
      hR0_ge1 hR0_le hR0_leN hΔU_le hb hSm (hNr1 N hNr1')
    have hB := short_rect_partB_large t hCb hKt_pos hNbig hlogN10 ((le_max_right _ _).trans hlogN_ge10)
      hUlo hUle hUhi hQ1 hQ_le hR0_ge1 hR0_ge_half hΔU_le hL_le hb (hNt2 N hNt2') (hNt3 N hNt3') (hNt4 N hNt4')
    have hAB : (1 / 5 : ℝ) * (XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ)) +
        (4 / 5 : ℝ) * (XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ)) =
        (XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ)) := by ring
    exact mul_le_mul_of_nonneg_left ((add_le_add hA hB).trans_eq hAB) (by positivity)
  calc ∑ t ∈ Finset.Icc 1 Q, _
      ≤ ∑ t ∈ Finset.Icc 1 Q, (1 / (t.totient : ℝ)) * ((XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ))) :=
        Finset.sum_le_sum hper_t
    _ = (∑ t ∈ Finset.Icc 1 Q, (1 : ℝ) / (t.totient : ℝ)) * ((XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ))) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (K_t * Real.log (N : ℝ)) * ((XReal N / (Real.log (N : ℝ)) ^ 9) / (K_t * Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_right hsum_t (by positivity)
    _ = XReal N / (Real.log (N : ℝ)) ^ 9 := by field_simp [hKt_pos.ne', hlogN_pos.ne']

end CaiShortConvBV
