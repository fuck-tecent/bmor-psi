import Conjectures.TriangleLogSaving.SZ4.Base

open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount
open scoped BigOperators Topology

noncomputable section

namespace TriangleLogSavingSZ4

/-! ### Section 3: Low-Zero Mean-Square Bound (`0 < Im ρ ≤ X / H`) -/

lemma low_zero_integral_rep {x h δ : ℝ} (hx : 0 < x) (hh : 0 < h) (hδ : 0 < δ)
    {ρ : ℂ} (hρne : ρ ≠ 0) :
    let x' := Real.exp δ * x
    let h' := Real.exp δ * h
    let L := Real.log (1 + h / x)
    let φ : ℝ → ℝ := fun v => (1 / δ) * (1 - |v| / δ)
    ((((x' + h' : ℝ) : ℂ) ^ ρ - (x' : ℂ) ^ ρ) * mellin δ ρ / ρ) =
      ∫ v in (-δ)..δ, (φ v : ℂ) *
        ∫ u in (0 : ℝ)..L, ((x * Real.exp (u + v + δ) : ℝ) : ℂ) ^ ρ := by
  intro x' h' L φ
  have hx' : 0 < x' := mul_pos (Real.exp_pos _) hx
  have hL : 0 ≤ L := Real.log_nonneg (by have : 0 < h / x := div_pos hh hx; linarith)
  have hinner : ∫ u in (0 : ℝ)..L, (x' : ℂ) ^ ρ * Complex.exp (ρ * (u : ℂ)) =
      (((x' + h' : ℝ) : ℂ) ^ ρ - (x' : ℂ) ^ ρ) / ρ := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun t : ℝ => (x' : ℂ) ^ ρ * Complex.exp (ρ * (t : ℂ)) / ρ)
          ((x' : ℂ) ^ ρ * Complex.exp (ρ * (u : ℂ))) u := by
      intro u _
      have hd1 : HasDerivAt (fun t : ℝ => Complex.exp (ρ * (t : ℂ)))
          (ρ * Complex.exp (ρ * (u : ℂ))) u :=
        Conjectures.Goldbach.GmSmoothingKernelMellin_aux.hasDerivAt_exp_mul ρ u
      have hd2 := (hd1.const_mul ((x' : ℂ) ^ ρ)).div_const ρ
      convert hd2 using 1
      field_simp [hρne]
    have hcont : Continuous (fun t : ℝ => (x' : ℂ) ^ ρ * Complex.exp (ρ * (t : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have h0 : Complex.exp (ρ * ((0 : ℝ) : ℂ)) = 1 := by simp
    have hLval : (x' : ℂ) ^ ρ * Complex.exp (ρ * (L : ℂ)) = ((x' + h' : ℝ) : ℂ) ^ ρ := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx'.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : x' + h' ≠ 0)),
        ← Complex.ofReal_log hx'.le, ← Complex.ofReal_log (by positivity : 0 ≤ x' + h'),
        ← Complex.exp_add]
      congr 1
      have hlog_eq : Real.log x' + L = Real.log (x' + h') := by
        dsimp only [L]
        rw [← Real.log_mul hx'.ne' (by positivity)]
        congr 1
        dsimp only [x', h']
        field_simp [hx.ne']
      rw [← hlog_eq]
      push_cast; ring
    rw [h0, mul_one, hLval, sub_div]
  have hmellin_int : mellin δ ρ = ∫ v in (-δ)..δ, (φ v : ℂ) * Complex.exp (ρ * (v : ℂ)) :=
    (Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id δ ρ hδ hρne).symm
  rw [show ((((x' + h' : ℝ) : ℂ) ^ ρ - (x' : ℂ) ^ ρ) * mellin δ ρ / ρ) =
      mellin δ ρ * ((((x' + h' : ℝ) : ℂ) ^ ρ - (x' : ℂ) ^ ρ) / ρ) by ring]
  rw [hmellin_int, ← hinner, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun v _ => ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hzpos : 0 < x * Real.exp (u + v + δ) := by positivity
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hzpos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx'.ne'),
    ← Complex.ofReal_log hzpos.le, ← Complex.ofReal_log hx'.le]
  have hlogz : Real.log (x * Real.exp (u + v + δ)) = Real.log x' + u + v := by
    rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [x']
    rw [Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp]
    ring
  rw [hlogz]
  calc (φ v : ℂ) * Complex.exp (ρ * (v : ℂ)) *
        (Complex.exp ((Real.log x' : ℂ) * ρ) * Complex.exp (ρ * (u : ℂ)))
      = (φ v : ℂ) * (Complex.exp ((Real.log x' : ℂ) * ρ) *
          (Complex.exp (ρ * (u : ℂ)) * Complex.exp (ρ * (v : ℂ)))) := by ring
    _ = (φ v : ℂ) * Complex.exp (((Real.log x' + u + v : ℝ) : ℂ) * ρ) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 2; push_cast; ring

lemma hD_block_bound_V {X H Y a : ℝ} (hX : 10 ≤ X) (hH1 : 1 ≤ H) (hHX : H ≤ X)
    (hYlo : X ≤ Y) (hYhi : Y ≤ 2 * X) :
    let l := Real.log (2 * X)
    let T := X / H
    let lo : ℝ → ℕ → ℝ := fun Y m =>
      2 * Real.pi * Real.exp (-(1 / 2 : ℝ) - (3 / 10 : ℝ) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let hi : ℝ → ℕ → ℝ := fun Y m =>
      512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let idx : ℝ → Finset ℕ := fun Y => Finset.Ico 2 ⌈Real.sqrt (Real.log Y / 6)⌉₊
    let V := H * X * (l + l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H)) +
      ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
        (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)))
    H ^ 2 * (T * Real.log Y +
      (∑ m ∈ idx Y, if lo Y m / 4 ≤ T ∧ a < 2 * hi Y m then
        min T (2 * hi Y m) * (Real.log Y / (m : ℝ)) ^ 2 else 0) +
      (if a < Y ∧ Y / (Real.log Y) ^ 2 ≤ 2 * T then min T Y * (Real.log Y) ^ 2 else 0)) ≤ 2 * V := by
  intro l T lo hi idx V
  have hY2 : 2 ≤ Y := by linarith
  have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hlogY_le : Real.log Y ≤ l := Real.log_le_log (by linarith) hYhi
  have hT_pos : 0 < T := div_pos (by linarith) (by linarith)
  have hterm1 : H ^ 2 * (T * Real.log Y) ≤ H * X * l := by
    have heq : H ^ 2 * T = H * X := by dsimp [T]; field_simp [show H ≠ 0 by linarith]
    rw [← mul_assoc, heq]
    exact mul_le_mul_of_nonneg_left hlogY_le (by positivity)
  have hterm2 : H ^ 2 * (∑ m ∈ idx Y, if lo Y m / 4 ≤ T ∧ a < 2 * hi Y m then
        min T (2 * hi Y m) * (Real.log Y / (m : ℝ)) ^ 2 else 0) ≤
      H * X * ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
        (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)) := by
    rw [Finset.mul_sum]
    calc (∑ m ∈ idx Y, H ^ 2 * if lo Y m / 4 ≤ T ∧ a < 2 * hi Y m then
            min T (2 * hi Y m) * (Real.log Y / (m : ℝ)) ^ 2 else 0)
        ≤ ∑ m ∈ idx Y, H * X * ((l / (m : ℝ)) ^ 2 * min 1
            (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T))) := by
          refine Finset.sum_le_sum fun m _ => ?_
          by_cases hcond : lo Y m / 4 ≤ T ∧ a < 2 * hi Y m
          · rw [if_pos hcond]
            have hlo_pos : 0 < lo X m / 4 := by dsimp [lo]; positivity
            have hlo_le : lo X m / 4 ≤ lo Y m / 4 :=
              div_le_div_of_nonneg_right (lo_le_of_le (by linarith) hYlo) (by norm_num)
            have hsqrt1 : 1 ≤ Real.sqrt (T / (lo X m / 4)) := by
              rw [← Real.sqrt_one]
              exact Real.sqrt_le_sqrt ((one_le_div hlo_pos).mpr (hlo_le.trans hcond.1))
            have hhi_le : hi Y m ≤ hi (2 * X) m := hi_le_of_le (by linarith) hYhi
            have hmin_eq : min 1 (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)) =
                min 1 (2 * hi (2 * X) m / T) := by
              rcases le_or_gt 1 (2 * hi (2 * X) m / T) with h1 | h1
              · rw [min_eq_left h1, min_eq_left (le_min hsqrt1 h1)]
              · rw [min_eq_right h1.le, min_eq_right (le_trans (min_le_right _ _) h1.le),
                  min_eq_right (h1.le.trans hsqrt1)]
            rw [hmin_eq]
            have hmul : H ^ 2 * (min T (2 * hi Y m) * (Real.log Y / (m : ℝ)) ^ 2) =
                (H * X) * ((Real.log Y / (m : ℝ)) ^ 2 * min 1 (2 * hi Y m / T)) := by
              have heq : H ^ 2 * T = H * X := by dsimp [T]; field_simp [show H ≠ 0 by linarith]
              rw [show min T (2 * hi Y m) = T * min 1 (2 * hi Y m / T) by
                rw [mul_min_of_nonneg _ _ hT_pos.le, mul_one, mul_div_cancel₀ _ hT_pos.ne']]
              calc H ^ 2 * (T * min 1 (2 * hi Y m / T) * (Real.log Y / (m : ℝ)) ^ 2)
                  = (H ^ 2 * T) * ((Real.log Y / (m : ℝ)) ^ 2 * min 1 (2 * hi Y m / T)) := by ring
                _ = (H * X) * ((Real.log Y / (m : ℝ)) ^ 2 * min 1 (2 * hi Y m / T)) := by rw [heq]
            rw [hmul]
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ ?_ (sq_nonneg _)) (by positivity)
            · exact pow_le_pow_left₀ (div_nonneg hlogY_nn (Nat.cast_nonneg _))
                (div_le_div_of_nonneg_right hlogY_le (Nat.cast_nonneg _)) 2
            · exact min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hT_pos.le)
            · exact le_min zero_le_one (div_nonneg (by dsimp [hi]; positivity) hT_pos.le)
          · rw [if_neg hcond, mul_zero]
            exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
              (le_min zero_le_one (le_min (Real.sqrt_nonneg _) (div_nonneg (by dsimp [hi]; positivity) hT_pos.le))))
      _ = H * X * ∑ m ∈ idx Y, (l / (m : ℝ)) ^ 2 * min 1
            (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)) := (Finset.mul_sum _ _ _).symm
      _ ≤ H * X * ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
            (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg (idx_subset_of_le hY2 hYhi) ?_
          intro m _ _
          exact mul_nonneg (sq_nonneg _) (le_min zero_le_one (le_min (Real.sqrt_nonneg _)
            (div_nonneg (by dsimp [hi]; positivity) hT_pos.le)))
  have hterm3 : H ^ 2 * (if a < Y ∧ Y / (Real.log Y) ^ 2 ≤ 2 * T then min T Y * (Real.log Y) ^ 2 else 0) ≤
      2 * (H * X * (l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H)))) := by
    by_cases hcond : a < Y ∧ Y / (Real.log Y) ^ 2 ≤ 2 * T
    · rw [if_pos hcond]
      have hl1 : 1 ≤ l := log_two_X_ge_one (by linarith)
      have hl_pos : 0 < l := by linarith
      have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
      have hH_bd : H ≤ 2 * l ^ 2 := by
        have h1 : X / l ^ 2 ≤ Y / (Real.log Y) ^ 2 := by
          calc X / l ^ 2 ≤ Y / l ^ 2 := div_le_div_of_nonneg_right hYlo (sq_nonneg _)
            _ ≤ Y / (Real.log Y) ^ 2 := div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hlogY_pos)
                (pow_le_pow_left₀ hlogY_pos.le hlogY_le 2)
        have h2 : X / l ^ 2 ≤ 2 * X / H := h1.trans (hcond.2.trans_eq (by dsimp [T]; ring))
        rw [div_le_div_iff₀ (sq_pos_of_pos hl_pos) (by positivity)] at h2
        nlinarith
      have hsqrt_ge : 1 ≤ Real.sqrt 2 * Real.sqrt (l ^ 2 / H) := by
        rw [← Real.sqrt_mul (by norm_num), show 2 * (l ^ 2 / H) = (2 * l ^ 2) / H by ring]
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt ((one_le_div (by positivity)).mpr hH_bd)
      have hmin_ge : 1 ≤ 2 * min 1 (Real.sqrt (l ^ 2 / H)) := by
        rcases le_or_gt 1 (Real.sqrt (l ^ 2 / H)) with h1 | h1
        · rw [min_eq_left h1]; norm_num
        · rw [min_eq_right h1.le]
          have hsq2 : Real.sqrt 2 ≤ 2 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.sqrt_le_sqrt (by norm_num)
          nlinarith [Real.sqrt_nonneg (l ^ 2 / H)]
      have hmain_le : H ^ 2 * (min T Y * (Real.log Y) ^ 2) ≤ H * X * l ^ 2 := by
        have hminT : min T Y ≤ T := min_le_left _ _
        have hsqY : (Real.log Y) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hlogY_nn hlogY_le 2
        have h1 : min T Y * (Real.log Y) ^ 2 ≤ T * l ^ 2 :=
          mul_le_mul hminT hsqY (sq_nonneg _) hT_pos.le
        calc H ^ 2 * (min T Y * (Real.log Y) ^ 2)
            ≤ H ^ 2 * (T * l ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = (H ^ 2 * T) * l ^ 2 := by ring
          _ = H * X * l ^ 2 := by
              have heq : H ^ 2 * T = H * X := by dsimp [T]; field_simp [show H ≠ 0 by linarith]
              rw [heq]
      calc H ^ 2 * (min T Y * (Real.log Y) ^ 2)
          ≤ H * X * l ^ 2 * 1 := by linarith
        _ ≤ H * X * l ^ 2 * (2 * min 1 (Real.sqrt (l ^ 2 / H))) :=
            mul_le_mul_of_nonneg_left hmin_ge (by positivity)
        _ = 2 * (H * X * (l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H)))) := by ring
    · rw [if_neg hcond, mul_zero]
      exact mul_nonneg zero_le_two (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
        (le_min zero_le_one (Real.sqrt_nonneg _))))
  dsimp only [V]
  have hadd : H ^ 2 * (T * Real.log Y +
      (∑ m ∈ idx Y, if lo Y m / 4 ≤ T ∧ a < 2 * hi Y m then
        min T (2 * hi Y m) * (Real.log Y / (m : ℝ)) ^ 2 else 0) +
      (if a < Y ∧ Y / (Real.log Y) ^ 2 ≤ 2 * T then min T Y * (Real.log Y) ^ 2 else 0)) ≤
      2 * (H * X * l + H * X * (l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H))) +
        H * X * ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
          (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T))) := by
    have hhl_nn : 0 ≤ H * X * l := mul_nonneg (by positivity) (by linarith [log_two_X_ge_one (by linarith : 2 ≤ X)])
    have hsum_nn : 0 ≤ H * X * ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
        (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)) := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ =>
        mul_nonneg (sq_nonneg _) (le_min zero_le_one (le_min (Real.sqrt_nonneg _)
          (div_nonneg (by dsimp [hi]; positivity) hT_pos.le))))
    linarith
  exact hadd.trans_eq (by ring)

lemma low_zero_L2_bound
    (hRH : RiemannHypothesis)
    (D : ℝ) (hDpos : 0 < D)
    (hD : ∀ Y a T : ℝ, 2 ≤ Y → 0 ≤ a → a < T → 1 ≤ T → T ≤ Y ^ 2 →
      let F : ℝ → ℂ := fun x => ∑ᶠ y : ℝ, if a < y ∧ y ≤ T then
        ((analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) : ℕ) : ℂ) *
          Complex.exp (Complex.I * ((y * Real.log x : ℝ) : ℂ)) else 0
      let l := Real.log Y
      let B := ∑ m ∈ Finset.Ico 2 ⌈Real.sqrt (Real.log Y / 6)⌉₊,
        if (2 * Real.pi * Real.exp (-(1 / 2 : ℝ) - (3 / 10 : ℝ) / (m : ℝ)) * Y ^ (1 / (m : ℝ))) / 4 ≤ T ∧
            a < 2 * (512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ))) then
          min T (2 * (512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ)))) *
            (l / (m : ℝ)) ^ 2 else 0
      let U := if a < Y ∧ Y / l ^ 2 ≤ 2 * T then min T Y * l ^ 2 else 0
      (∫ x in Set.Icc Y (2 * Y), ‖F x‖ ^ 2 / x) ≤ D * (T * l + B + U))
    {X H : ℝ} (hX : 10 ≤ X) (hH1 : 1 ≤ H) (hHX : H ≤ X)
    (Z : Finset ℂ) (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ X ^ 2 ∧ riemannZeta s = 0) :
    let δ := 1 / (200 * X)
    let T := X / H
    let Z_lo := Z.filter (fun ρ => 0 < ρ.im ∧ ρ.im ≤ T)
    let S_lo : ℝ → ℂ := fun x =>
      ∑ ρ ∈ Z_lo, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        ((((Real.exp δ * x + Real.exp δ * H : ℝ) : ℂ) ^ ρ -
          ((Real.exp δ * x : ℝ) : ℂ) ^ ρ) * mellin δ ρ / ρ)
    let l := Real.log (2 * X)
    let lo : ℝ → ℕ → ℝ := fun Y m =>
      2 * Real.pi * Real.exp (-(1 / 2 : ℝ) - (3 / 10 : ℝ) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let hi : ℝ → ℕ → ℝ := fun Y m =>
      512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let idx : ℝ → Finset ℕ := fun Y => Finset.Ico 2 ⌈Real.sqrt (Real.log Y / 6)⌉₊
    let V := H * X * (l + l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H)) +
      ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
        (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)))
    (∫ x in Set.Icc X (2 * X), ‖S_lo x‖ ^ 2) ≤ 64 * D * V := by
  intro δ T Z_lo S_lo l lo hi idx V
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hT1 : 1 ≤ T := (one_le_div (by positivity : 0 < H)).mpr hHX
  have hTX : T ≤ X := div_le_self (by positivity) hH1
  have hTX2 : T ≤ X ^ 2 := hTX.trans (by nlinarith)
  have hT2X2 : T ≤ (2 * X) ^ 2 := hTX2.trans (by nlinarith)
  let φ : ℝ → ℝ := fun v => (1 / δ) * (1 - |v| / δ)
  have hφ_int : ∫ v in (-δ)..δ, φ v = 1 :=
    Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδpos
  have hφ_nn : ∀ v ∈ Set.Icc (-δ) δ, 0 ≤ φ v := fun v hv =>
    Conjectures.Goldbach.GmSmoothingKernelMellin_aux.ker_nonneg hδpos (abs_le.mpr ⟨hv.1, hv.2⟩)
  have hφ_cont : Continuous φ :=
    continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ))
  let F_lo : ℝ → ℂ := fun z =>
    ∑ᶠ y : ℝ, if 0 < y ∧ y ≤ T then
      ((analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) : ℕ) : ℂ) *
        Complex.exp (Complex.I * ((y * Real.log z : ℝ) : ℂ)) else 0
  let F_fin : ℝ → ℂ := fun z =>
    ∑ ρ ∈ Z_lo, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
      Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ))
  have hF_eq : ∀ z : ℝ, F_lo z = F_fin z := fun z =>
    finsum_block_eq_zero_sum Z (X ^ 2) hZ hRH le_rfl hTX2 z
  have hF_cont : ContinuousOn F_fin (Set.Ioi 0) := by
    intro z hz
    have hz0 : z ≠ 0 := ne_of_gt hz
    refine ContinuousAt.continuousWithinAt (continuousAt_sum_finset Z_lo _ z fun ρ _ => ?_)
    refine continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp ?_)
    refine continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp ?_)
    exact continuousAt_const.mul (Real.continuousAt_log hz0)
  have hF_meas : Measurable F_fin := by
    dsimp only [F_fin]
    refine Finset.measurable_sum _ fun ρ _ => ?_
    exact measurable_const.mul (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul Real.measurable_log))))
  let L_max : ℝ := Real.log (1 + H / X)
  have hL_max_nn : 0 ≤ L_max := Real.log_nonneg (by have : 0 < H / X := div_pos (by linarith) (by linarith); linarith)
  have hL_max_le : L_max ≤ H / X := (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  have hS_int : IntegrableOn (fun x => ‖S_lo x‖ ^ 2) (Set.Icc X (2 * X)) :=
    (continuousOn_S_diff Z_lo (by linarith) (by linarith)).integrableOn_Icc
  let K : ℝ → ℝ → ℝ → ℝ := fun x v u =>
    if X ≤ x ∧ u ≤ Real.log (1 + H / x) ∧ |v| ≤ δ then
      φ v * ((x * Real.exp (u + v + δ)) * ‖F_fin (x * Real.exp (u + v + δ))‖ ^ 2) else 0
  have hK_nn : ∀ x v u, 0 ≤ K x v u := by
    intro x v u
    dsimp only [K]
    split_ifs with hc
    · have h1 : 0 ≤ φ v := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.ker_nonneg hδpos hc.2.2
      have h2 : 0 ≤ x * Real.exp (u + v + δ) := mul_nonneg (by linarith [hc.1]) (Real.exp_pos _).le
      exact mul_nonneg h1 (mul_nonneg h2 (sq_nonneg _))
    · exact le_rfl
  have hS_pt : ∀ x ∈ Set.Icc X (2 * X),
      ‖S_lo x‖ ^ 2 ≤ (H / X) * ∫ v, (∫ u, K x v u ∂volume.restrict (Set.Icc 0 L_max))
        ∂volume.restrict (Set.Icc (-δ) δ) := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    let L_x : ℝ := Real.log (1 + H / x)
    have hLx_nn : 0 ≤ L_x := Real.log_nonneg (by have : 0 < H / x := div_pos (by linarith) hxpos; linarith)
    have hLx_le_max : L_x ≤ L_max := by
      apply Real.log_le_log (by positivity)
      have := div_le_div_of_nonneg_left (by linarith : 0 ≤ H) (by linarith : 0 < X) hx.1
      linarith
    have hLx_le : L_x ≤ H / X := hLx_le_max.trans hL_max_le
    have hS_rep : S_lo x = ∫ v in (-δ)..δ, (φ v : ℂ) *
        ∫ u in (0 : ℝ)..L_x, (Real.sqrt (x * Real.exp (u + v + δ)) : ℂ) *
          F_fin (x * Real.exp (u + v + δ)) := by
      have hterm : ∀ ρ ∈ Z_lo,
          ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
            ((((Real.exp δ * x + Real.exp δ * H : ℝ) : ℂ) ^ ρ -
              ((Real.exp δ * x : ℝ) : ℂ) ^ ρ) * mellin δ ρ / ρ) =
          ∫ v in (-δ)..δ, (φ v : ℂ) *
            ∫ u in (0 : ℝ)..L_x,
              ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
                ((x * Real.exp (u + v + δ) : ℝ) : ℂ) ^ ρ := by
        intro ρ hρ
        have hρm := (Finset.mem_filter.mp hρ).2
        have hρne : ρ ≠ 0 := fun h0 => by simp [h0] at hρm
        have hrep := low_zero_integral_rep hxpos (by linarith : 0 < H) hδpos hρne
        rw [hrep, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v _ => ?_
        rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
      dsimp only [S_lo]
      rw [Finset.sum_congr rfl hterm]
      have hint_v : ∀ ρ ∈ Z_lo, IntervalIntegrable (fun v => (φ v : ℂ) *
          ∫ u in (0 : ℝ)..L_x,
            ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
              ((x * Real.exp (u + v + δ) : ℝ) : ℂ) ^ ρ) volume (-δ) δ := by
        intro ρ _
        have hc1 : Continuous (fun v : ℝ => (φ v : ℂ)) := Complex.continuous_ofReal.comp hφ_cont
        have hc2 : Continuous (fun v : ℝ => ∫ u in (0 : ℝ)..L_x,
            ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
              ((x * Real.exp (u + v + δ) : ℝ) : ℂ) ^ ρ) := by
          have hjoint : Continuous (fun p : ℝ × ℝ =>
              ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
                ((x * Real.exp (p.2 + p.1 + δ) : ℝ) : ℂ) ^ ρ) := by
            refine continuous_const.mul (Continuous.cpow ?_ continuous_const ?_)
            · exact Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
                ((continuous_snd.add continuous_fst).add continuous_const)))
            · intro p; exact Or.inl (by norm_cast; positivity)
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 L_x
        exact (hc1.mul hc2).intervalIntegrable _ _
      rw [← intervalIntegral_finset_sum hint_v]
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      have hint_u : ∀ ρ ∈ Z_lo, IntervalIntegrable (fun u =>
          ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
            ((x * Real.exp (u + v + δ) : ℝ) : ℂ) ^ ρ) volume 0 L_x := by
        intro ρ _
        have hc : Continuous (fun u : ℝ =>
            ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
              ((x * Real.exp (u + v + δ) : ℝ) : ℂ) ^ ρ) := by
          refine continuous_const.mul (Continuous.cpow ?_ continuous_const ?_)
          · exact Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
              ((continuous_id.add continuous_const).add continuous_const)))
          · intro u; exact Or.inl (by norm_cast; positivity)
        exact hc.intervalIntegrable _ _
      rw [← intervalIntegral_finset_sum hint_u]
      refine intervalIntegral.integral_congr fun u _ => ?_
      dsimp only [F_fin]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hρZ := (hZ ρ).mp (Finset.mem_filter.mp hρ).1
      have hre : ρ.re = 1 / 2 := re_eq_half_of_rh hRH hρZ.1 hρZ.2.1
        (by simpa [DirichletCharacter.LFunction_modOne_eq] using hρZ.2.2.2)
      have hzpos : 0 < x * Real.exp (u + v + δ) := by positivity
      have hcpow : ((x * Real.exp (u + v + δ) : ℝ) : ℂ) ^ ρ =
          (Real.sqrt (x * Real.exp (u + v + δ)) : ℂ) *
            Complex.exp (Complex.I * ((ρ.im * Real.log (x * Real.exp (u + v + δ)) : ℝ) : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hzpos.ne'),
          ← Complex.ofReal_log hzpos.le, Real.sqrt_eq_rpow,
          Real.rpow_def_of_pos hzpos, Complex.ofReal_exp]
        have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [hre]
        conv_lhs => rw [hρ_eq]
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hcpow]
      ring
    let g_v : ℝ → ℂ := fun v => ∫ u in (0 : ℝ)..L_x,
      (Real.sqrt (x * Real.exp (u + v + δ)) : ℂ) * F_fin (x * Real.exp (u + v + δ))
    have hg_cont : Continuous g_v := by
      have hjoint : Continuous (fun p : ℝ × ℝ =>
          (Real.sqrt (x * Real.exp (p.2 + p.1 + δ)) : ℂ) * F_fin (x * Real.exp (p.2 + p.1 + δ))) := by
        refine (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
          (continuous_const.mul (Real.continuous_exp.comp
            ((continuous_snd.add continuous_fst).add continuous_const))))).mul ?_
        have : Continuous (fun p : ℝ × ℝ => x * Real.exp (p.2 + p.1 + δ)) := by fun_prop
        exact hF_cont.comp_continuous this fun p => Set.mem_Ioi.mpr (by positivity)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 L_x
    have hcs_v : ‖S_lo x‖ ^ 2 ≤ ∫ v in (-δ)..δ, φ v * ‖g_v v‖ ^ 2 := by
      rw [hS_rep]
      have h1 := norm_sq_integral_weighted_le (by linarith : -δ ≤ δ) φ g_v hφ_nn
        (hφ_cont.intervalIntegrable _ _)
        ((Complex.continuous_ofReal.comp hφ_cont |>.mul hg_cont).intervalIntegrable _ _)
        ((hφ_cont.mul (continuous_norm.comp hg_cont)).intervalIntegrable _ _)
        ((hφ_cont.mul ((continuous_norm.comp hg_cont).pow 2)).intervalIntegrable _ _)
      rwa [hφ_int, one_mul] at h1
    have hcs_u : ∀ v : ℝ, ‖g_v v‖ ^ 2 ≤ (H / X) *
        ∫ u in (0 : ℝ)..L_x, (x * Real.exp (u + v + δ)) * ‖F_fin (x * Real.exp (u + v + δ))‖ ^ 2 := by
      intro v
      let g_u : ℝ → ℂ := fun u =>
        (Real.sqrt (x * Real.exp (u + v + δ)) : ℂ) * F_fin (x * Real.exp (u + v + δ))
      have hgu_cont : Continuous g_u := by
        refine (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
          (continuous_const.mul (Real.continuous_exp.comp
            ((continuous_id.add continuous_const).add continuous_const))))).mul ?_
        exact hF_cont.comp_continuous (by fun_prop) fun u => Set.mem_Ioi.mpr (by positivity)
      have h1 := norm_sq_integral_weighted_le hLx_nn (fun _ => (1 : ℝ)) g_u (fun _ _ => zero_le_one)
        (continuous_const.intervalIntegrable _ _)
        (by simpa using hgu_cont.intervalIntegrable 0 L_x)
        ((continuous_const.mul hgu_cont.norm).intervalIntegrable 0 L_x)
        ((continuous_const.mul (hgu_cont.norm.pow 2)).intervalIntegrable 0 L_x)
      have hnorm_sq : ∀ u : ℝ, 1 * ‖g_u u‖ ^ 2 =
          (x * Real.exp (u + v + δ)) * ‖F_fin (x * Real.exp (u + v + δ))‖ ^ 2 := by
        intro u
        rw [one_mul]
        dsimp only [g_u]
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (by positivity)]
      simp_rw [hnorm_sq] at h1
      have hlen : (∫ u in (0 : ℝ)..L_x, (1 : ℝ)) ≤ H / X := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
        exact hLx_le
      have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..L_x,
          (x * Real.exp (u + v + δ)) * ‖F_fin (x * Real.exp (u + v + δ))‖ ^ 2 :=
        intervalIntegral.integral_nonneg hLx_nn fun u _ => by positivity
      simp only [Complex.ofReal_one, one_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hlen hint_nn)
    have hinner_eq : ∀ v ∈ Set.Icc (-δ) δ,
        φ v * ((H / X) * ∫ u in (0 : ℝ)..L_x,
          (x * Real.exp (u + v + δ)) * ‖F_fin (x * Real.exp (u + v + δ))‖ ^ 2) =
        (H / X) * ∫ u in Set.Icc 0 L_max, K x v u := by
      intro v hv
      have hset_eq : Set.Icc (0 : ℝ) L_x = Set.Icc (0 : ℝ) L_max ∩ Set.Iic L_x := by
        ext u; simp only [Set.mem_Icc, Set.mem_inter_iff, Set.mem_Iic]
        exact ⟨fun hu => ⟨⟨hu.1, hu.2.trans hLx_le_max⟩, hu.2⟩, fun hu => ⟨hu.1.1, hu.2⟩⟩
      rw [intervalIntegral.integral_of_le hLx_nn, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        hset_eq, ← MeasureTheory.setIntegral_indicator measurableSet_Iic,
        ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      have heq_fun : Set.EqOn
          (fun u => φ v * ((H / X) * (Set.Iic L_x).indicator (fun u =>
            (x * Real.exp (u + v + δ)) * ‖F_fin (x * Real.exp (u + v + δ))‖ ^ 2) u))
          (fun u => (H / X) * K x v u) (Set.Icc 0 L_max) := by
        intro u _
        dsimp only [K]
        have habs : |v| ≤ δ := abs_le.mpr ⟨hv.1, hv.2⟩
        by_cases hu : u ≤ L_x
        · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hu), if_pos ⟨hx.1, hu, habs⟩]; ring
        · rw [Set.indicator_of_notMem (show u ∉ Set.Iic L_x from hu), if_neg (fun h => hu h.2.1)]; ring
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc heq_fun,
        MeasureTheory.integral_const_mul]
    have hi1 : IntervalIntegrable (fun v => φ v * ‖g_v v‖ ^ 2) volume (-δ) δ :=
      (hφ_cont.mul ((continuous_norm.comp hg_cont).pow 2)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun v => φ v * ((H / X) * ∫ u in (0 : ℝ)..L_x,
        (x * Real.exp (u + v + δ)) * ‖F_fin (x * Real.exp (u + v + δ))‖ ^ 2)) volume (-δ) δ := by
      have hj : Continuous (fun v : ℝ => ∫ u in (0 : ℝ)..L_x,
          (x * Real.exp (u + v + δ)) * ‖F_fin (x * Real.exp (u + v + δ))‖ ^ 2) := by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 L_x
        refine (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_snd.add continuous_fst).add continuous_const))).mul ?_
        exact (continuous_norm.comp (hF_cont.comp_continuous (by fun_prop) fun p => Set.mem_Ioi.mpr (by positivity))).pow 2
      exact (hφ_cont.mul (continuous_const.mul hj)).intervalIntegrable _ _
    have hcomb1 : ∫ v in (-δ)..δ, φ v * ‖g_v v‖ ^ 2 ≤
        ∫ v in (-δ)..δ, φ v * ((H / X) * ∫ u in (0 : ℝ)..L_x,
          (x * Real.exp (u + v + δ)) * ‖F_fin (x * Real.exp (u + v + δ))‖ ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith) hi1 hi2 fun v hv =>
        mul_le_mul_of_nonneg_left (hcs_u v) (hφ_nn v hv)
    refine hcs_v.trans (hcomb1.trans_eq ?_)
    rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.setIntegral_congr_fun measurableSet_Icc hinner_eq,
      MeasureTheory.integral_const_mul]
  have hF_bd : ∃ B_F : ℝ, 0 ≤ B_F ∧ ∀ z ∈ Set.Icc X (4 * X), ‖F_fin z‖ ^ 2 ≤ B_F := by
    have hc : ContinuousOn (fun z => ‖F_fin z‖ ^ 2) (Set.Icc X (4 * X)) :=
      ((hF_cont.mono (fun z hz => Set.mem_Ioi.mpr (by linarith [hz.1]))).norm).pow 2
    obtain ⟨z₀, _, hz₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith)) hc
    exact ⟨‖F_fin z₀‖ ^ 2, sq_nonneg _, fun z hz => hz₀ hz⟩
  obtain ⟨B_F, hBF_nn, hBF⟩ := hF_bd
  have hz_range : ∀ x ∈ Set.Icc X (2 * X), ∀ v ∈ Set.Icc (-δ) δ, ∀ u ∈ Set.Icc 0 L_max,
      u ≤ Real.log (1 + H / x) → x * Real.exp (u + v + δ) ∈ Set.Icc X (4 * X) := by
    intro x hx v hv u hu hux
    have hlo : X ≤ x * Real.exp (u + v + δ) := by
      have hexp1 : 1 ≤ Real.exp (u + v + δ) := Real.one_le_exp (by linarith [hu.1, hv.1])
      nlinarith [hx.1]
    have hhi : x * Real.exp (u + v + δ) ≤ 4 * X := by
      have hxpos : 0 < x := by linarith [hx.1]
      have h1 : Real.exp u ≤ 1 + H / x := by
        have := Real.exp_le_exp.mpr hux
        rwa [Real.exp_log (by positivity)] at this
      have h2 : x * Real.exp u ≤ x + H := by
        have := mul_le_mul_of_nonneg_left h1 hxpos.le
        rwa [show x * (1 + H / x) = x + H by field_simp [hxpos.ne']] at this
      have h3 : Real.exp (v + δ) ≤ 1 + 4 * δ := by
        have hvd_nn : 0 ≤ v + δ := by linarith [hv.1]
        have hvd_le : v + δ ≤ 2 * δ := by linarith [hv.2]
        have h2d_le : 2 * δ ≤ 1 := by dsimp [δ]; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
        have hb := Real.exp_bound (x := v + δ) (n := 1) (by rw [abs_of_nonneg hvd_nn]; linarith) (by omega)
        simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          pow_one, Nat.factorial_one, mul_one] at hb
        have hle := le_abs_self (Real.exp (v + δ) - 1)
        norm_num at hb
        rw [abs_of_nonneg hvd_nn] at hb
        linarith
      have h4 : (x + H) * (1 + 4 * δ) ≤ 4 * X := by
        have hsum : x + H ≤ 3 * X := by linarith [hx.2]
        have h4d : 4 * δ * (3 * X) ≤ X := by
          dsimp [δ]; field_simp [show X ≠ 0 by linarith]; linarith
        nlinarith
      calc x * Real.exp (u + v + δ)
          = (x * Real.exp u) * Real.exp (v + δ) := by rw [add_assoc u v δ, Real.exp_add, mul_assoc]
        _ ≤ (x + H) * (1 + 4 * δ) := mul_le_mul h2 h3 (Real.exp_pos _).le (by linarith)
        _ ≤ 4 * X := h4
    exact ⟨hlo, hhi⟩
  let μx : Measure ℝ := volume.restrict (Set.Icc X (2 * X))
  let μv : Measure ℝ := volume.restrict (Set.Icc (-δ) δ)
  let μu : Measure ℝ := volume.restrict (Set.Icc 0 L_max)
  haveI : IsFiniteMeasure μx := ⟨by simp [μx, measure_Icc_lt_top]⟩
  haveI : IsFiniteMeasure μv := ⟨by simp [μv, measure_Icc_lt_top]⟩
  haveI : IsFiniteMeasure μu := ⟨by simp [μu, measure_Icc_lt_top]⟩
  have hK_meas : Measurable (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2) := by
    have hcond : MeasurableSet {p : ℝ × (ℝ × ℝ) |
        X ≤ p.1 ∧ p.2.2 ≤ Real.log (1 + H / p.1) ∧ |p.2.1| ≤ δ} := by
      change MeasurableSet ({p : ℝ × (ℝ × ℝ) | X ≤ p.1} ∩
        ({p : ℝ × (ℝ × ℝ) | p.2.2 ≤ Real.log (1 + H / p.1)} ∩ {p : ℝ × (ℝ × ℝ) | |p.2.1| ≤ δ}))
      refine (measurableSet_le measurable_const measurable_fst).inter ?_
      refine (measurableSet_le (measurable_snd.comp measurable_snd) ?_).inter
        (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.comp measurable_snd)) measurable_const)
      exact Real.measurable_log.comp (measurable_const.add (measurable_const.div measurable_fst))
    refine Measurable.ite hcond ?_ measurable_const
    have hφm : Measurable (fun p : ℝ × (ℝ × ℝ) => φ p.2.1) :=
      hφ_cont.measurable.comp (measurable_fst.comp measurable_snd)
    have hzm : Measurable (fun p : ℝ × (ℝ × ℝ) => p.1 * Real.exp (p.2.2 + p.2.1 + δ)) :=
      measurable_fst.mul (Real.measurable_exp.comp
        (((measurable_snd.comp measurable_snd).add (measurable_fst.comp measurable_snd)).add measurable_const))
    exact hφm.mul (hzm.mul ((hF_meas.comp hzm).norm.pow_const 2))
  have hK_bd : ∃ M : ℝ, ∀ p : ℝ × (ℝ × ℝ), p ∈ Set.Icc X (2 * X) ×ˢ (Set.Icc (-δ) δ ×ˢ Set.Icc 0 L_max) →
      ‖K p.1 p.2.1 p.2.2‖ ≤ M := by
    refine ⟨(1 / δ) * (4 * X * B_F), fun p hp => ?_⟩
    rw [Real.norm_of_nonneg (hK_nn p.1 p.2.1 p.2.2)]
    dsimp only [K]
    split_ifs with hc
    · have hz := hz_range p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2 hc.2.1
      have hφ_le : φ p.2.1 ≤ 1 / δ := by
        dsimp only [φ]
        have hsub : 1 - |p.2.1| / δ ≤ 1 := sub_le_self _ (div_nonneg (abs_nonneg _) hδpos.le)
        exact (mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 1 / δ)).trans_eq (mul_one _)
      have hprod : p.1 * Real.exp (p.2.2 + p.2.1 + δ) * ‖F_fin (p.1 * Real.exp (p.2.2 + p.2.1 + δ))‖ ^ 2 ≤
          4 * X * B_F :=
        mul_le_mul hz.2 (hBF _ hz) (sq_nonneg _) (by positivity)
      exact mul_le_mul hφ_le hprod (mul_nonneg (mul_nonneg (by linarith [hc.1]) (Real.exp_pos _).le) (sq_nonneg _)) (by positivity)
    · positivity
  obtain ⟨M_K, hMK⟩ := hK_bd
  have hK_int_prod : Integrable (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2) (μx.prod (μv.prod μu)) := by
    refine (integrable_const M_K).mono' hK_meas.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p ∂(μx.prod (μv.prod μu)),
        p ∈ Set.Icc X (2 * X) ×ˢ (Set.Icc (-δ) δ ×ˢ Set.Icc 0 L_max) :=
      ae_mem_prod3_restrict measurableSet_Icc measurableSet_Icc measurableSet_Icc
    filter_upwards [hmem] with p hp
    exact hMK p hp
  have hK_int_x : Integrable (fun x : ℝ => ∫ v, (∫ u, K x v u ∂μu) ∂μv) μx := by
    have h1 := hK_int_prod.integral_prod_left
    refine h1.congr ?_
    filter_upwards [hK_int_prod.prod_right_ae] with x hx
    exact MeasureTheory.integral_prod (fun q : ℝ × ℝ => K x q.1 q.2) hx
  have hswap : (∫ x, (∫ v, (∫ u, K x v u ∂μu) ∂μv) ∂μx) =
      ∫ v, (∫ u, (∫ x, K x v u ∂μx) ∂μu) ∂μv := by
    have h1 : (∫ x, (∫ v, (∫ u, K x v u ∂μu) ∂μv) ∂μx) =
        ∫ x, (∫ q, K x q.1 q.2 ∂(μv.prod μu)) ∂μx := by
      refine integral_congr_ae ?_
      filter_upwards [hK_int_prod.prod_right_ae] with x hx
      exact (MeasureTheory.integral_prod (fun q : ℝ × ℝ => K x q.1 q.2) hx).symm
    have h2 : (∫ x, (∫ q, K x q.1 q.2 ∂(μv.prod μu)) ∂μx) =
        ∫ q, (∫ x, K x q.1 q.2 ∂μx) ∂(μv.prod μu) :=
      MeasureTheory.integral_integral_swap hK_int_prod
    have h3 : (∫ q, (∫ x, K x q.1 q.2 ∂μx) ∂(μv.prod μu)) =
        ∫ v, (∫ u, (∫ x, K x v u ∂μx) ∂μu) ∂μv :=
      MeasureTheory.integral_prod (fun q : ℝ × ℝ => ∫ x, K x q.1 q.2 ∂μx) hK_int_prod.integral_prod_right
    rw [h1, h2, h3]
  let g_F : ℝ → ℝ := fun z => if 0 < z then ‖F_fin z‖ ^ 2 / z else 0
  have hg_F_nn : ∀ z : ℝ, 0 ≤ g_F z := fun z => by
    dsimp only [g_F]
    split_ifs with hz
    · exact div_nonneg (sq_nonneg _) hz.le
    · exact le_rfl
  have hg_F_meas : Measurable g_F := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
    exact (hF_meas.norm.pow_const 2).div measurable_id
  have hg_F_cont : ∀ a' b' : ℝ, 0 < a' → ContinuousOn g_F (Set.Icc a' b') := by
    intro a' b' ha'
    refine ContinuousOn.congr (f := fun z => ‖F_fin z‖ ^ 2 / z) ?_ (fun z hz => by
      dsimp only [g_F]; exact if_pos (lt_of_lt_of_le ha' hz.1))
    exact ((hF_cont.mono (fun z hz => Set.mem_Ioi.mpr (by linarith [hz.1, ha']))).norm.pow 2).div continuousOn_id
      fun z hz => ne_of_gt (by linarith [hz.1, ha'])
  have hg_F_int1 : IntegrableOn g_F (Set.Icc X (2 * X)) := (hg_F_cont X (2 * X) (by linarith)).integrableOn_Icc
  have hg_F_int2 : IntegrableOn g_F (Set.Icc (2 * X) (4 * X)) := (hg_F_cont (2 * X) (4 * X) (by linarith)).integrableOn_Icc
  have hg_F_int4 : IntegrableOn g_F (Set.Icc X (4 * X)) := (hg_F_cont X (4 * X) (by linarith)).integrableOn_Icc
  let I_tot : ℝ := ∫ z in Set.Icc X (4 * X), g_F z
  have hI_tot_nn : 0 ≤ I_tot := setIntegral_nonneg measurableSet_Icc fun z _ => hg_F_nn z
  have hinner_x : ∀ v ∈ Set.Icc (-δ) δ, ∀ u ∈ Set.Icc 0 L_max,
      (∫ x, K x v u ∂μx) ≤ φ v * (16 * X ^ 2 * I_tot) := by
    intro v hv u hu
    let c : ℝ := Real.exp (u + v + δ)
    have hc1 : 1 ≤ c := Real.one_le_exp (by linarith [hu.1, hv.1])
    let A : Set ℝ := {x : ℝ | u ≤ Real.log (1 + H / x)}
    have hA_meas : MeasurableSet A :=
      measurableSet_le measurable_const (Real.measurable_log.comp (measurable_const.add (measurable_const.div measurable_id)))
    have hK_le : ∀ x ∈ Set.Icc X (2 * X),
        K x v u ≤ φ v * (16 * X ^ 2) * A.indicator (fun x => g_F (c * (x + 0))) x := by
      intro x hx
      dsimp only [K]
      have habs : |v| ≤ δ := abs_le.mpr ⟨hv.1, hv.2⟩
      by_cases hux : u ≤ Real.log (1 + H / x)
      · have hxA : x ∈ A := hux
        have hz := hz_range x hx v hv u hu hux
        have hzeq : x * Real.exp (u + v + δ) = c * (x + 0) := by dsimp [c]; ring
        rw [if_pos ⟨hx.1, hux, habs⟩, Set.indicator_of_mem hxA, ← hzeq]
        have hzpos : 0 < x * Real.exp (u + v + δ) := by linarith [hz.1]
        have hg_eq : g_F (x * Real.exp (u + v + δ)) =
            ‖F_fin (x * Real.exp (u + v + δ))‖ ^ 2 / (x * Real.exp (u + v + δ)) := by
          dsimp [g_F]; rw [if_pos hzpos]
        rw [hg_eq]
        have hsq_le : (x * Real.exp (u + v + δ)) ^ 2 ≤ 16 * X ^ 2 := by
          nlinarith [hz.1, hz.2]
        have hcalc : (x * Real.exp (u + v + δ)) * ‖F_fin (x * Real.exp (u + v + δ))‖ ^ 2 =
            (x * Real.exp (u + v + δ)) ^ 2 *
              (‖F_fin (x * Real.exp (u + v + δ))‖ ^ 2 / (x * Real.exp (u + v + δ))) := by
          field_simp [hzpos.ne']
        rw [hcalc]
        have hdiv_nn : 0 ≤ ‖F_fin (x * Real.exp (u + v + δ))‖ ^ 2 / (x * Real.exp (u + v + δ)) :=
          div_nonneg (sq_nonneg _) hzpos.le
        calc φ v * ((x * Real.exp (u + v + δ)) ^ 2 * _)
            ≤ φ v * (16 * X ^ 2 * _) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq_le hdiv_nn) (hφ_nn v hv)
          _ = φ v * (16 * X ^ 2) * _ := by ring
      · have hxA : x ∉ A := hux
        rw [if_neg (fun hc => hux hc.2.1), Set.indicator_of_notMem hxA, mul_zero]
    have himg : ∀ x ∈ Set.Icc X (2 * X) ∩ A, c * (x + 0) ∈ Set.Icc X (4 * X) := by
      intro x ⟨hx, hxA⟩
      have := hz_range x hx v hv u hu hxA
      simpa [c, mul_comm x] using this
    have hshift := setIntegral_Icc_scale_shift_le hc1 A hA_meas g_F hg_F_nn hg_F_int4 himg
    have hint_ind : Integrable (A.indicator (fun x => g_F (c * (x + 0)))) μx := by
      have hm : Measurable (A.indicator (fun x => g_F (c * (x + 0)))) :=
        (hg_F_meas.comp (measurable_const.mul (measurable_id.add measurable_const))).indicator hA_meas
      refine (integrable_const (B_F / X)).mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      by_cases hxA : x ∈ A
      · rw [Set.indicator_of_mem hxA]
        have hz := himg x ⟨hx, hxA⟩
        have hzpos : 0 < c * (x + 0) := by linarith [hz.1]
        have hg_eq : g_F (c * (x + 0)) = ‖F_fin (c * (x + 0))‖ ^ 2 / (c * (x + 0)) := by
          dsimp [g_F]; rw [if_pos hzpos]
        rw [Real.norm_of_nonneg (hg_F_nn _), hg_eq]
        exact div_le_div₀ hBF_nn (hBF _ hz) (by positivity) hz.1
      · rw [Set.indicator_of_notMem hxA, norm_zero]
        exact div_nonneg hBF_nn (by positivity)
    have hint_lhs : Integrable (fun x => K x v u) μx := by
      have hm : Measurable (fun x => K x v u) :=
        hK_meas.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
      refine (integrable_const M_K).mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hMK (x, (v, u)) ⟨hx, hv, hu⟩
    calc (∫ x, K x v u ∂μx)
        ≤ ∫ x, φ v * (16 * X ^ 2) * A.indicator (fun x => g_F (c * (x + 0))) x ∂μx := by
          refine integral_mono_ae hint_lhs (hint_ind.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          exact hK_le x hx
      _ = φ v * (16 * X ^ 2) * ∫ x, A.indicator (fun x => g_F (c * (x + 0))) x ∂μx :=
          integral_const_mul _ _
      _ ≤ φ v * (16 * X ^ 2) * I_tot :=
          mul_le_mul_of_nonneg_left hshift (mul_nonneg (hφ_nn v hv) (by positivity))
      _ = φ v * (16 * X ^ 2 * I_tot) := by ring
  have hK_xu_int : ∀ v ∈ Set.Icc (-δ) δ, Integrable (fun p : ℝ × ℝ => K p.1 v p.2) (μx.prod μu) := by
    intro v hv
    have hm : Measurable (fun p : ℝ × ℝ => K p.1 v p.2) :=
      hK_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    refine (integrable_const M_K).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_mem_prod_restrict measurableSet_Icc measurableSet_Icc]
      with p hp
    exact hMK (p.1, (v, p.2)) ⟨hp.1, hv, hp.2⟩
  have hint_vu : (∫ v, (∫ u, (∫ x, K x v u ∂μx) ∂μu) ∂μv) ≤ 16 * H * X * I_tot := by
    have h_u : ∀ v ∈ Set.Icc (-δ) δ,
        (∫ u, (∫ x, K x v u ∂μx) ∂μu) ≤ φ v * (16 * H * X * I_tot) := by
      intro v hv
      have hu_int : Integrable (fun u => ∫ x, K x v u ∂μx) μu :=
        (hK_xu_int v hv).integral_prod_right
      calc (∫ u, (∫ x, K x v u ∂μx) ∂μu)
          ≤ ∫ _u, φ v * (16 * X ^ 2 * I_tot) ∂μu := by
            refine integral_mono_ae hu_int (integrable_const _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
            exact hinner_x v hv u hu
        _ = L_max * (φ v * (16 * X ^ 2 * I_tot)) := by
            rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal hL_max_nn]
        _ ≤ (H / X) * (φ v * (16 * X ^ 2 * I_tot)) :=
            mul_le_mul_of_nonneg_right hL_max_le (mul_nonneg (hφ_nn v hv) (by positivity))
        _ = φ v * (16 * H * X * I_tot) := by field_simp [show X ≠ 0 by linarith]
    have hv_int : Integrable (fun v => ∫ u, (∫ x, K x v u ∂μx) ∂μu) μv :=
      hK_int_prod.integral_prod_right.integral_prod_left
    calc (∫ v, (∫ u, (∫ x, K x v u ∂μx) ∂μu) ∂μv)
        ≤ ∫ v, φ v * (16 * H * X * I_tot) ∂μv := by
          refine integral_mono_ae hv_int ((hφ_cont.integrableOn_Icc).mul_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
          exact h_u v hv
      _ = (∫ v, φ v ∂μv) * (16 * H * X * I_tot) := integral_mul_const _ _
      _ = 16 * H * X * I_tot := by
          have hφ1 : (∫ v, φ v ∂μv) = 1 := by
            rw [← hφ_int, intervalIntegral.integral_of_le (by linarith),
              ← MeasureTheory.integral_Icc_eq_integral_Ioc]
          rw [hφ1, one_mul]
  have hmain_int : (∫ x in Set.Icc X (2 * X), ‖S_lo x‖ ^ 2) ≤ 16 * H ^ 2 * I_tot := by
    calc (∫ x in Set.Icc X (2 * X), ‖S_lo x‖ ^ 2)
        ≤ ∫ x, (H / X) * (∫ v, (∫ u, K x v u ∂μu) ∂μv) ∂μx := by
          refine integral_mono_ae hS_int (hK_int_x.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          exact hS_pt x hx
      _ = (H / X) * ∫ x, (∫ v, (∫ u, K x v u ∂μu) ∂μv) ∂μx := integral_const_mul _ _
      _ = (H / X) * ∫ v, (∫ u, (∫ x, K x v u ∂μx) ∂μu) ∂μv := by rw [hswap]
      _ ≤ (H / X) * (16 * H * X * I_tot) :=
          mul_le_mul_of_nonneg_left hint_vu (by positivity)
      _ = 16 * H ^ 2 * I_tot := by field_simp [show X ≠ 0 by linarith]
  have hsplit : I_tot = (∫ z in Set.Icc X (2 * X), g_F z) + (∫ z in Set.Icc (2 * X) (4 * X), g_F z) :=
    setIntegral_Icc_X_4X_split (by linarith) g_F hg_F_int1 hg_F_int2
  have hI1 : H ^ 2 * (∫ z in Set.Icc X (2 * X), g_F z) ≤ 2 * D * V := by
    have hD1 := hD X 0 T (by linarith) le_rfl (by linarith) hT1 hTX2
    have heq1 : (∫ z in Set.Icc X (2 * X), g_F z) = ∫ z in Set.Icc X (2 * X), ‖F_lo z‖ ^ 2 / z := by
      refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
      dsimp only [g_F]; rw [if_pos (by linarith [hz.1]), hF_eq z]
    rw [heq1]
    have hbd1 := hD_block_bound_V (X := X) (H := H) (Y := X) (a := 0) hX hH1 hHX le_rfl (by linarith)
    calc H ^ 2 * (∫ z in Set.Icc X (2 * X), ‖F_lo z‖ ^ 2 / z)
        ≤ H ^ 2 * (D * _) := mul_le_mul_of_nonneg_left hD1 (sq_nonneg _)
      _ = D * (H ^ 2 * _) := by ring
      _ ≤ D * (2 * V) := mul_le_mul_of_nonneg_left hbd1 hDpos.le
      _ = 2 * D * V := by ring
  have hI2 : H ^ 2 * (∫ z in Set.Icc (2 * X) (4 * X), g_F z) ≤ 2 * D * V := by
    have hD2 := hD (2 * X) 0 T (by linarith) le_rfl (by linarith) hT1 hT2X2
    have heq2 : (∫ z in Set.Icc (2 * X) (4 * X), g_F z) =
        ∫ z in Set.Icc (2 * X) (2 * (2 * X)), ‖F_lo z‖ ^ 2 / z := by
      rw [show (2 : ℝ) * (2 * X) = 4 * X by ring]
      refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
      dsimp only [g_F]; rw [if_pos (by linarith [hz.1]), hF_eq z]
    rw [heq2]
    have hbd2 := hD_block_bound_V (X := X) (H := H) (Y := 2 * X) (a := 0) hX hH1 hHX (by linarith) le_rfl
    calc H ^ 2 * (∫ z in Set.Icc (2 * X) (2 * (2 * X)), ‖F_lo z‖ ^ 2 / z)
        ≤ H ^ 2 * (D * _) := mul_le_mul_of_nonneg_left hD2 (sq_nonneg _)
      _ = D * (H ^ 2 * _) := by ring
      _ ≤ D * (2 * V) := mul_le_mul_of_nonneg_left hbd2 hDpos.le
      _ = 2 * D * V := by ring
  calc (∫ x in Set.Icc X (2 * X), ‖S_lo x‖ ^ 2)
      ≤ 16 * H ^ 2 * I_tot := hmain_int
    _ = 16 * (H ^ 2 * (∫ z in Set.Icc X (2 * X), g_F z) + H ^ 2 * (∫ z in Set.Icc (2 * X) (4 * X), g_F z)) := by
        rw [hsplit]; ring
    _ ≤ 16 * (2 * D * V + 2 * D * V) := by linarith [hI1, hI2]
    _ = 64 * D * V := by ring


end TriangleLogSavingSZ4

end
