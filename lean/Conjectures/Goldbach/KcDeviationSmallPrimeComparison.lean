import Mathlib
import Main
import Conjectures.Goldbach.DynShiftSieve
import Conjectures.Goldbach.FourthEnergy
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.MajorArcAbelApproximation
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcDeviationSmallPrimeComparison.B

namespace KcSPC

open Finset

open Conjectures.Goldbach.ShiftPairSieve Conjectures.Goldbach.ShiftPairSieve.Foundation
open Filter Conjectures.Goldbach.ShiftPairSieve Conjectures.Goldbach.ShiftPairSieve.Foundation

-- @@ assembly

noncomputable def assembly_L (lo M : ℕ) (m : ℕ) : ℝ := if lo ≤ m ∧ m ≤ M then w m else 0

lemma assembly_w_nonneg (m : ℕ) : 0 ≤ w m := by
  unfold w
  split_ifs
  · exact Real.log_natCast_nonneg m
  · exact le_refl 0

lemma assembly_L_nonneg (lo M m : ℕ) : 0 ≤ assembly_L lo M m := by
  unfold assembly_L
  split_ifs
  · exact assembly_w_nonneg m
  · exact le_refl 0

lemma assembly_L_le (lo M m : ℕ) : assembly_L lo M m ≤ w m := by
  unfold assembly_L
  split_ifs
  · exact le_refl _
  · exact assembly_w_nonneg m

lemma assembly_range_filter (M : ℕ) : (range (M + 1)).filter (fun t => 1 ≤ t) = Icc 1 M := by
  ext t
  simp only [mem_filter, mem_range, mem_Icc]
  omega

lemma assembly_corrL_zero (lo M : ℕ) (hlo : 1 ≤ lo) :
    corr M (assembly_L lo M) 0 ≤ ∑ m ∈ Icc 1 M, (w m) ^ 2 := by
  unfold corr
  rw [← assembly_range_filter M, sum_filter]
  apply sum_le_sum
  intro t _
  simp only [add_zero]
  by_cases ht : 1 ≤ t
  · rw [if_pos ht]
    have h1 := assembly_L_nonneg lo M t
    have h2 := assembly_L_le lo M t
    nlinarith
  · rw [if_neg ht]
    have : assembly_L lo M t = 0 := by
      unfold assembly_L
      rw [if_neg (show ¬ (lo ≤ t ∧ t ≤ M) by omega)]
    rw [this]
    simp

lemma assembly_corrL_nonneg (lo M d : ℕ) : 0 ≤ corr M (assembly_L lo M) d := by
  unfold corr
  exact sum_nonneg (fun t _ =>
    mul_nonneg (assembly_L_nonneg lo M t) (assembly_L_nonneg lo M (t + d)))

lemma assembly_corrL_le (lo M d : ℕ) (hlo : 1 ≤ lo) :
    corr M (assembly_L lo M) d ≤ ∑ m ∈ Icc 1 M, w m * w (m + d) := by
  unfold corr
  rw [← assembly_range_filter M, sum_filter]
  apply sum_le_sum
  intro t _
  by_cases ht : 1 ≤ t
  · rw [if_pos ht]
    exact mul_le_mul (assembly_L_le lo M t) (assembly_L_le lo M (t + d))
      (assembly_L_nonneg lo M (t + d)) (assembly_w_nonneg t)
  · rw [if_neg ht]
    have : assembly_L lo M t = 0 := by
      unfold assembly_L
      rw [if_neg (show ¬ (lo ≤ t ∧ t ≤ M) by omega)]
    rw [this]
    simp

lemma assembly_a_sq (V x1 x2 H t : ℕ) (hx : x1 ≤ x2) (hx2 : x2 ≤ H) (ht : t ≤ H) :
    (A V x2 t - A V x1 t) * (A V x2 t - A V x1 t) ≤ (A V H t) ^ 2 := by
  unfold A
  by_cases h1 : 1 ≤ t ∧ t ≤ x1
  · rw [if_pos h1, if_pos (show 1 ≤ t ∧ t ≤ x2 by omega)]
    simp only [sub_self, mul_zero]
    positivity
  · rw [if_neg h1]
    by_cases h2 : 1 ≤ t ∧ t ≤ x2
    · rw [if_pos h2, if_pos (show 1 ≤ t ∧ t ≤ H by omega)]
      simp only [sub_zero, sq, le_refl]
    · rw [if_neg h2]
      simp only [sub_self, mul_zero]
      positivity

lemma assembly_a_zero (V x1 x2 H : ℕ) (hx : x1 ≤ x2) (hx2 : x2 ≤ H) :
    ∀ t, H < t → (A V x2 t - A V x1 t) = 0 := by
  intro t ht
  unfold A
  rw [if_neg (show ¬ (1 ≤ t ∧ t ≤ x2) by omega), if_neg (show ¬ (1 ≤ t ∧ t ≤ x1) by omega)]
  simp

lemma assembly_amgm (u s l : ℝ) (hl : 0 < l) : 2 * u * s ≤ l * u ^ 2 + s ^ 2 / l := by
  have e : s ^ 2 / l = l * (s / l) ^ 2 := by
    field_simp
  have e2 : s = l * (s / l) := by
    field_simp
  have e3 : u * s = u * (l * (s / l)) := by
    rw [← e2]
  rw [e]
  nlinarith [mul_nonneg hl.le (sq_nonneg (u - s / l)), e3]

lemma assembly_core : ∃ C : ℝ, 0 < C ∧ ∀ (N h z : ℝ), 16 ≤ h → h ≤ N / 2 → 2 ≤ z →
    ((primorial ⌊z⌋₊ : ℕ) : ℝ) ≤ Real.log h → ∀ x1 x2 : ℕ, x1 ≤ x2 → x2 ≤ ⌊h⌋₊ →
    ∀ lo M : ℕ, 1 ≤ lo → (M : ℝ) ≤ 3 * N → ⌊h⌋₊ ≤ M →
    corr ⌊h⌋₊ (fun t => A (primorial ⌊z⌋₊) x2 t - A (primorial ⌊z⌋₊) x1 t) 0 *
        corr M (assembly_L lo M) 0 +
      2 * ∑ d ∈ Icc 1 ⌊h⌋₊,
        |corr ⌊h⌋₊ (fun t => A (primorial ⌊z⌋₊) x2 t - A (primorial ⌊z⌋₊) x1 t) d| *
          |corr M (assembly_L lo M) d| ≤
      C * N * h ^ 2 * ((Nat.totient (primorial ⌊z⌋₊) : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
  obtain ⟨CD, hCD, hD⟩ := diag_A
  obtain ⟨CW, hCW, hW⟩ := sq_w_sum
  obtain ⟨CP, hCP, hP⟩ := pair_sieve
  obtain ⟨CS, hCS, hS⟩ := S2_sq_sum
  obtain ⟨CE, hCE, hE⟩ := energy_interval
  have hCpos : 0 < 6 * CD * CW + 3 * CP * (CE + CS) := by positivity
  refine ⟨6 * CD * CW + 3 * CP * (CE + CS), hCpos, ?_⟩
  intro N h z hh hhN hz hV x1 x2 hx12 hx2 lo M hlo hM3 hHM
  set H := ⌊h⌋₊ with hHdef
  set V := primorial ⌊z⌋₊ with hVdef
  set a : ℕ → ℝ := fun t => A V x2 t - A V x1 t with hadef
  set L := assembly_L lo M with hLdef
  have h0 : (0 : ℝ) ≤ h := by linarith
  have hhpos : (0 : ℝ) < h := by linarith
  have hH16 : 16 ≤ H := Nat.le_floor (by norm_num; linarith)
  have hHh : (H : ℝ) ≤ h := Nat.floor_le h0
  have hhH : h < (H : ℝ) + 1 := Nat.lt_floor_add_one h
  have hH16r : (16 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH16
  have hN32 : (32 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hM2 : 2 ≤ M := by omega
  have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hlogh : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
  have hz0 : 0 < z := by linarith
  have hV1 : 1 ≤ V := primorial_pos _
  have hphi : (1 : ℝ) ≤ (Nat.totient V : ℝ) := by
    have := Nat.totient_pos.mpr (by omega : 0 < V)
    exact_mod_cast this
  have hlogH2 : Real.log h ≤ 2 * Real.log (H : ℝ) := by
    have hH0 : (0 : ℝ) < H := by linarith
    have h1 : Real.log h ≤ Real.log (2 * (H : ℝ)) := Real.log_le_log hhpos (by linarith)
    rw [Real.log_mul (by norm_num) hH0.ne'] at h1
    have h2 : Real.log 2 ≤ Real.log (H : ℝ) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hVH : (V : ℝ) ≤ 2 * Real.log (H : ℝ) := le_trans hV hlogH2
  have hc0 : corr H a 0 ≤ CD * h * Real.log h := by
    have h1 : corr H a 0 ≤ ∑ t ∈ range (H + 1), (A V H t) ^ 2 := by
      unfold corr
      apply sum_le_sum
      intro t ht
      simp only [add_zero, hadef]
      exact assembly_a_sq V x1 x2 H t hx12 hx2 (by simp only [mem_range] at ht; omega)
    have h2 : ∑ t ∈ range (H + 1), (A V H t) ^ 2 ≤ CD * (H : ℝ) * Real.log (H : ℝ) :=
      hD H V (by omega) hV1 hVH
    have h3 : Real.log (H : ℝ) ≤ Real.log h := Real.log_le_log (by linarith) hHh
    have h4 : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by linarith)
    have h5 : (H : ℝ) * Real.log (H : ℝ) ≤ h * Real.log h := mul_le_mul hHh h3 h4 h0
    have h6 : CD * ((H : ℝ) * Real.log (H : ℝ)) ≤ CD * (h * Real.log h) :=
      mul_le_mul_of_nonneg_left h5 hCD.le
    linarith
  have hc0n : 0 ≤ corr H a 0 := by
    unfold corr
    exact sum_nonneg (fun t _ => by simp only [add_zero]; exact mul_self_nonneg _)
  have hL0 : corr M L 0 ≤ 6 * CW * N * Real.log N := by
    have h1 : corr M L 0 ≤ ∑ m ∈ Icc 1 M, (w m) ^ 2 := assembly_corrL_zero lo M hlo
    have h2 : ∑ m ∈ Icc 1 M, (w m) ^ 2 ≤ CW * (M : ℝ) * Real.log (M : ℝ) := hW M hM2
    have h3 : Real.log (M : ℝ) ≤ 2 * Real.log N := by
      have i1 : Real.log (M : ℝ) ≤ Real.log (3 * N) := Real.log_le_log hMpos hM3
      rw [Real.log_mul (by norm_num) (by linarith)] at i1
      have i2 : Real.log 3 ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hlM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith)
    have h4 : (M : ℝ) * Real.log (M : ℝ) ≤ (3 * N) * (2 * Real.log N) :=
      mul_le_mul hM3 h3 hlM (by linarith)
    have h5 : CW * ((M : ℝ) * Real.log (M : ℝ)) ≤ CW * ((3 * N) * (2 * Real.log N)) :=
      mul_le_mul_of_nonneg_left h4 hCW.le
    linarith
  have hX1 : 0 ≤ CD * h * Real.log h := mul_nonneg (mul_nonneg hCD.le h0) hlogh
  have hprod : corr H a 0 * corr M L 0 ≤ (CD * h * Real.log h) * (6 * CW * N * Real.log N) :=
    mul_le_mul hc0 hL0 (assembly_corrL_nonneg lo M 0) hX1
  have hl : 0 < z / h := div_pos hz0 hhpos
  have hcm : 0 ≤ CP * (M : ℝ) := mul_nonneg hCP.le hMpos.le
  have hd : ∀ d ∈ Icc 1 H, 2 * (|corr H a d| * |corr M L d|) ≤
      CP * (M : ℝ) * ((z / h) * (corr H a d) ^ 2 + (S2 d) ^ 2 / (z / h)) := by
    intro d hdm
    rw [mem_Icc] at hdm
    have hG : |corr M L d| ≤ CP * (M : ℝ) * S2 d := by
      rw [abs_of_nonneg (assembly_corrL_nonneg lo M d)]
      exact le_trans (assembly_corrL_le lo M d hlo) (hP M d hM2 hdm.1 (by omega))
    have hamgm := assembly_amgm (|corr H a d|) (S2 d) (z / h) hl
    rw [sq_abs] at hamgm
    calc 2 * (|corr H a d| * |corr M L d|) ≤ 2 * (|corr H a d| * (CP * M * S2 d)) := by
          have i1 := mul_le_mul_of_nonneg_left hG (abs_nonneg (corr H a d))
          linarith
      _ = CP * M * (2 * |corr H a d| * S2 d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hamgm hcm
  have hE' : ∑ d ∈ Icc 1 H, (corr H a d) ^ 2 ≤ CE * h ^ 3 / z ^ 2 :=
    hE h z hh hz hV x1 x2 hx12 hx2
  have hS' : ∑ d ∈ Icc 1 H, (S2 d) ^ 2 ≤ CS * (H : ℝ) := hS H
  have hsum : 2 * ∑ d ∈ Icc 1 H, |corr H a d| * |corr M L d| ≤
      CP * (M : ℝ) * ((z / h) * (CE * h ^ 3 / z ^ 2) + (CS * (H : ℝ)) / (z / h)) := by
    rw [mul_sum]
    refine le_trans (sum_le_sum hd) ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_div]
    apply mul_le_mul_of_nonneg_left _ hcm
    have i1 := mul_le_mul_of_nonneg_left hE' hl.le
    have i2 := div_le_div_of_nonneg_right hS' hl.le
    linarith
  have e1 : (z / h) * (CE * h ^ 3 / z ^ 2) = CE * (h ^ 2 / z) := by
    field_simp
  have e2 : (CS * (H : ℝ)) / (z / h) = CS * ((H : ℝ) * h / z) := by
    field_simp
  have hY0 : 0 ≤ h ^ 2 / z := by positivity
  have i3 : (H : ℝ) * h / z ≤ h ^ 2 / z := by
    rw [sq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hHh h0) hz0.le
  have i4 : CS * ((H : ℝ) * h / z) ≤ CS * (h ^ 2 / z) := mul_le_mul_of_nonneg_left i3 hCS.le
  have hT2 : CP * (M : ℝ) * ((z / h) * (CE * h ^ 3 / z ^ 2) + (CS * (H : ℝ)) / (z / h)) ≤
      3 * CP * (CE + CS) * (N * (h ^ 2 / z)) := by
    rw [e1, e2]
    have j1 : CE * (h ^ 2 / z) + CS * ((H : ℝ) * h / z) ≤ (CE + CS) * (h ^ 2 / z) := by
      linarith
    have j2 : 0 ≤ (CE + CS) * (h ^ 2 / z) := mul_nonneg (by linarith) hY0
    have j3 : CP * (M : ℝ) * (CE * (h ^ 2 / z) + CS * ((H : ℝ) * h / z)) ≤
        CP * (M : ℝ) * ((CE + CS) * (h ^ 2 / z)) := mul_le_mul_of_nonneg_left j1 hcm
    have j4 : CP * (M : ℝ) ≤ CP * (3 * N) := mul_le_mul_of_nonneg_left hM3 hCP.le
    have j5 := mul_le_mul_of_nonneg_right j4 j2
    nlinarith
  set P := h * Real.log N * Real.log h with hPdef
  have hP0 : 0 ≤ P := mul_nonneg (mul_nonneg h0 hlogN) hlogh
  have eR : (6 * CD * CW + 3 * CP * (CE + CS)) * N * h ^ 2 *
      ((Nat.totient V : ℝ) * Real.log N * Real.log h / h + 1 / z) =
      (6 * CD * CW + 3 * CP * (CE + CS)) * (N * ((Nat.totient V : ℝ) * P)) +
        (6 * CD * CW + 3 * CP * (CE + CS)) * (N * (h ^ 2 / z)) := by
    rw [hPdef]
    field_simp
  rw [eR]
  have hφP : P ≤ (Nat.totient V : ℝ) * P := le_mul_of_one_le_left hP0 hphi
  have k1 : 6 * CD * CW * (N * P) ≤
      (6 * CD * CW + 3 * CP * (CE + CS)) * (N * ((Nat.totient V : ℝ) * P)) := by
    apply mul_le_mul _ (mul_le_mul_of_nonneg_left hφP hN0) (mul_nonneg hN0 hP0) hCpos.le
    have : 0 ≤ 3 * CP * (CE + CS) := by positivity
    linarith
  have k2 : 3 * CP * (CE + CS) * (N * (h ^ 2 / z)) ≤
      (6 * CD * CW + 3 * CP * (CE + CS)) * (N * (h ^ 2 / z)) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hN0 hY0)
    have : 0 ≤ 6 * CD * CW := by positivity
    linarith
  have k3 : (CD * h * Real.log h) * (6 * CW * N * Real.log N) = 6 * CD * CW * (N * P) := by
    rw [hPdef]
    ring
  linarith

lemma key_minus : ∃ C : ℝ, 0 < C ∧ ∀ (N h z : ℝ), 16 ≤ h → h ≤ N / 2 → 2 ≤ z →
    ((primorial ⌊z⌋₊ : ℕ) : ℝ) ≤ Real.log h → ∀ x1 x2 : ℕ, x1 ≤ x2 → x2 ≤ ⌊h⌋₊ →
    ∑ n ∈ Icc (⌊N⌋₊ + 1) ⌊2 * N⌋₊,
        (∑ t ∈ range (⌊h⌋₊ + 1),
          (A (primorial ⌊z⌋₊) x2 t - A (primorial ⌊z⌋₊) x1 t) * w (n - t)) ^ 2 ≤
      C * N * h ^ 2 * ((Nat.totient (primorial ⌊z⌋₊) : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
  obtain ⟨C, hC, hcore⟩ := assembly_core
  refine ⟨C, hC, ?_⟩
  intro N h z hh hhN hz hV x1 x2 hx12 hx2
  have h0 : (0 : ℝ) ≤ h := by linarith
  have hHh : (⌊h⌋₊ : ℝ) ≤ h := Nat.floor_le h0
  have hHN : ⌊h⌋₊ ≤ ⌊N⌋₊ := Nat.le_floor (by linarith)
  have hHM : ⌊h⌋₊ ≤ ⌊2 * N⌋₊ := Nat.le_floor (by linarith)
  have hM3 : ((⌊2 * N⌋₊ : ℕ) : ℝ) ≤ 3 * N :=
    le_trans (Nat.floor_le (by linarith)) (by linarith)
  have hq := quad_le_minus ⌊h⌋₊ ⌊2 * N⌋₊
    (fun t => A (primorial ⌊z⌋₊) x2 t - A (primorial ⌊z⌋₊) x1 t)
    (assembly_L (⌊N⌋₊ + 1 - ⌊h⌋₊) ⌊2 * N⌋₊) (Icc (⌊N⌋₊ + 1) ⌊2 * N⌋₊)
    (assembly_a_zero _ x1 x2 _ hx12 hx2)
    (by
      unfold assembly_L
      rw [if_neg (show ¬ (⌊N⌋₊ + 1 - ⌊h⌋₊ ≤ 0 ∧ 0 ≤ ⌊2 * N⌋₊) by omega)])
    (fun m hm => by
      unfold assembly_L
      rw [if_neg (show ¬ (⌊N⌋₊ + 1 - ⌊h⌋₊ ≤ m ∧ m ≤ ⌊2 * N⌋₊) by omega)])
    (fun n hn => by
      rw [mem_Icc] at hn
      omega)
  refine le_trans (le_of_eq ?_)
    (le_trans hq (hcore N h z hh hhN hz hV x1 x2 hx12 hx2 _ _ (by omega) hM3 hHM))
  apply sum_congr rfl
  intro n hn
  rw [mem_Icc] at hn
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  unfold assembly_L
  rw [if_pos (show ⌊N⌋₊ + 1 - ⌊h⌋₊ ≤ n - t ∧ n - t ≤ ⌊2 * N⌋₊ by omega)]

lemma key_plus : ∃ C : ℝ, 0 < C ∧ ∀ (N h z : ℝ), 16 ≤ h → h ≤ N / 2 → 2 ≤ z →
    ((primorial ⌊z⌋₊ : ℕ) : ℝ) ≤ Real.log h → ∀ x1 x2 : ℕ, x1 ≤ x2 → x2 ≤ ⌊h⌋₊ →
    ∑ n ∈ Icc (⌊N⌋₊ + 1) ⌊2 * N⌋₊,
        (∑ t ∈ range (⌊h⌋₊ + 1),
          (A (primorial ⌊z⌋₊) x2 t - A (primorial ⌊z⌋₊) x1 t) * w (n + t)) ^ 2 ≤
      C * N * h ^ 2 * ((Nat.totient (primorial ⌊z⌋₊) : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
  obtain ⟨C, hC, hcore⟩ := assembly_core
  refine ⟨C, hC, ?_⟩
  intro N h z hh hhN hz hV x1 x2 hx12 hx2
  have h0 : (0 : ℝ) ≤ h := by linarith
  have hHh : (⌊h⌋₊ : ℝ) ≤ h := Nat.floor_le h0
  have hHN : ⌊h⌋₊ ≤ ⌊N⌋₊ := Nat.le_floor (by linarith)
  have hM3 : ((⌊2 * N⌋₊ + ⌊h⌋₊ : ℕ) : ℝ) ≤ 3 * N := by
    push_cast
    have := Nat.floor_le (show (0 : ℝ) ≤ 2 * N by linarith)
    linarith
  have hq := quad_le_plus ⌊h⌋₊ (⌊2 * N⌋₊ + ⌊h⌋₊)
    (fun t => A (primorial ⌊z⌋₊) x2 t - A (primorial ⌊z⌋₊) x1 t)
    (assembly_L (⌊N⌋₊ + 1) (⌊2 * N⌋₊ + ⌊h⌋₊)) (Icc (⌊N⌋₊ + 1) ⌊2 * N⌋₊)
    (assembly_a_zero _ x1 x2 _ hx12 hx2)
    (fun m hm => by
      unfold assembly_L
      rw [if_neg (show ¬ (⌊N⌋₊ + 1 ≤ m ∧ m ≤ ⌊2 * N⌋₊ + ⌊h⌋₊) by omega)])
    (fun m hm => by
      unfold assembly_L
      rw [if_neg (show ¬ (⌊N⌋₊ + 1 ≤ m ∧ m ≤ ⌊2 * N⌋₊ + ⌊h⌋₊) by omega)])
    (fun n hn => by
      rw [mem_Icc] at hn
      omega)
  refine le_trans (le_of_eq ?_)
    (le_trans hq (hcore N h z hh hhN hz hV x1 x2 hx12 hx2 _ _ (by omega) hM3 (by omega)))
  apply sum_congr rfl
  intro n hn
  rw [mem_Icc] at hn
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  unfold assembly_L
  rw [if_pos (show ⌊N⌋₊ + 1 ≤ n + t ∧ n + t ≤ ⌊2 * N⌋₊ + ⌊h⌋₊ by omega)]

end KcSPC

theorem Conjectures.Goldbach.KcDeviationSmallPrimeComparison : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; ∃ C : ℝ, 0 < C ∧ ∀ (N h z : ℝ), 16 ≤ h → h ≤ N / 2 → 2 ≤ z → let V := (∏ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p : ℕ => Nat.Prime p), p); (V : ℝ) ≤ Real.log h → ∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h → let NS := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))); let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); let TS' := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => (((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t V))); (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n - t)) - (((V : ℝ) / (Nat.totient V : ℝ)) * (∑ t ∈ TS', w (n - t)))) ^ 2) ≤ C * N * h ^ 2 * ((Nat.totient V : ℝ) * Real.log N * Real.log h / h + 1 / z) ∧ (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n + t)) - (((V : ℝ) / (Nat.totient V : ℝ)) * (∑ t ∈ TS', w (n + t)))) ^ 2) ≤ C * N * h ^ 2 * ((Nat.totient V : ℝ) * Real.log N * Real.log h / h + 1 / z)) := by
  intro w
  obtain ⟨C1, hC1, h1⟩ := KcSPC.key_minus
  obtain ⟨C2, hC2, h2⟩ := KcSPC.key_plus
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, ?_⟩
  intro N h z hh hhN hz V hV lo hi lc rc hlo hlohi hhi NS TS TS'
  have hVp : V = primorial ⌊z⌋₊ := by
    simp only [V, primorial]
  have hw : w = KcSPC.w := by
    funext p
    simp only [w, KcSPC.w]
  rw [hVp] at hV
  obtain ⟨x1, x2, hx12, hx2, hiff⟩ := KcSPC.interval_Ioc ⌊h⌋₊ lo hi lc rc hlo
  have hTS : ∀ t, t ∈ TS ↔ (x1 < t ∧ t ≤ x2) := by
    intro t
    simp only [TS, Finset.mem_filter]
    exact hiff t
  have hTS' : ∀ t, t ∈ TS' ↔ ((x1 < t ∧ t ≤ x2) ∧ Nat.Coprime t (primorial ⌊z⌋₊)) := by
    intro t
    simp only [TS', Finset.mem_filter, ← hVp]
    rw [← and_assoc, hiff t]
  have h16 : (16 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hlogh : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
  have hR : 0 ≤ N * h ^ 2 * ((Nat.totient V : ℝ) * Real.log N * Real.log h / h + 1 / z) := by
    have : 0 ≤ (Nat.totient V : ℝ) * Real.log N * Real.log h / h + 1 / z := by
      have hz0 : 0 ≤ 1 / z := by positivity
      have hh0 : 0 ≤ h := by linarith
      have : 0 ≤ (Nat.totient V : ℝ) * Real.log N * Real.log h / h := by positivity
      linarith
    positivity
  rw [hVp] at hR
  constructor
  · have hb : ∀ n ∈ NS, ((∑ t ∈ TS, w t * w (n - t)) -
        (((V : ℝ) / (Nat.totient V : ℝ)) * (∑ t ∈ TS', w (n - t)))) =
        ∑ t ∈ Finset.range (⌊h⌋₊ + 1),
          (KcSPC.A (primorial ⌊z⌋₊) x2 t - KcSPC.A (primorial ⌊z⌋₊) x1 t) * KcSPC.w (n - t) := by
      intro n _
      rw [hw, hVp]
      exact KcSPC.bracket_eq ⌊h⌋₊ (primorial ⌊z⌋₊) x1 x2 hx12 hx2 TS TS' hTS hTS'
        (fun t => KcSPC.w (n - t))
    rw [Finset.sum_congr rfl (fun n hn => by rw [hb n hn])]
    rw [hVp]
    calc _ ≤ _ := h1 N h z hh hhN hz hV x1 x2 hx12 hx2
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_right (le_max_left C1 C2) hR
        linarith [hm]
  · have hb : ∀ n ∈ NS, ((∑ t ∈ TS, w t * w (n + t)) -
        (((V : ℝ) / (Nat.totient V : ℝ)) * (∑ t ∈ TS', w (n + t)))) =
        ∑ t ∈ Finset.range (⌊h⌋₊ + 1),
          (KcSPC.A (primorial ⌊z⌋₊) x2 t - KcSPC.A (primorial ⌊z⌋₊) x1 t) * KcSPC.w (n + t) := by
      intro n _
      rw [hw, hVp]
      exact KcSPC.bracket_eq ⌊h⌋₊ (primorial ⌊z⌋₊) x1 x2 hx12 hx2 TS TS' hTS hTS'
        (fun t => KcSPC.w (n + t))
    rw [Finset.sum_congr rfl (fun n hn => by rw [hb n hn])]
    rw [hVp]
    calc _ ≤ _ := h2 N h z hh hhN hz hV x1 x2 hx12 hx2
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_right (le_max_right C1 C2) hR
        linarith [hm]
