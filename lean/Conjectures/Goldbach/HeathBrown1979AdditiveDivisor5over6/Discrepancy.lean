import Mathlib
import Conjectures.Goldbach.ErdosTuran1948DiscrepancyExponentialSumInequality

open Finset MeasureTheory
open scoped Interval

namespace HBAdditiveDivisor

noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

private theorem frac_indicator_integrable (x : ℝ) :
    IntervalIntegrable ((Set.Iic (Int.fract x)).indicator fun _ : ℝ => (1 : ℝ))
      volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply Integrable.indicator
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_const (c := (1 : ℝ)))
  · exact measurableSet_Iic

private theorem frac_indicator_integral (x : ℝ) :
    (∫ t in (0 : ℝ)..1, (Set.Iic (Int.fract x)).indicator (fun _ => (1 : ℝ)) t) =
      Int.fract x := by
  change (∫ t in (0 : ℝ)..1,
    {y : ℝ | y ≤ Int.fract x}.indicator (fun _ => (1 : ℝ)) t) = _
  rw [intervalIntegral.integral_indicator (μ := volume)
      (a₂ := Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩]
  simp

private theorem fractional_discrepancy_fin :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N H : ℕ) (x : Fin N → ℝ), 1 ≤ H →
        |∑ n : Fin N, (Int.fract (x n) - 1 / 2)| ≤
          C * ((N : ℝ) / ((H : ℝ) + 1) +
            ∑ h ∈ Icc 1 H, (1 / (h : ℝ)) *
              ‖∑ n : Fin N, phase ((h : ℝ) * x n)‖) := by
  classical
  obtain ⟨C, hC, hET⟩ :=
    Conjectures.Goldbach.ErdosTuran1948DiscrepancyExponentialSumInequality
  refine ⟨C, hC, fun N H x hH => ?_⟩
  by_cases hN : N = 0
  · subst N
    simp
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  let J : ℝ → ℝ := fun t =>
    (∑ n : Fin N, (Set.Iic (Int.fract (x n))).indicator (fun _ => (1 : ℝ)) t) -
      (N : ℝ) * (1 - t)
  let B : ℝ := C * ((N : ℝ) / ((H : ℝ) + 1) +
    ∑ h ∈ Icc 1 H, (1 / (h : ℝ)) * ‖∑ n : Fin N, phase ((h : ℝ) * x n)‖)
  change _ ≤ B
  have hJ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |J t| ≤ B := by
    intro t ht
    have hcount : (∑ n : Fin N,
        (Set.Iic (Int.fract (x n))).indicator (fun _ => (1 : ℝ)) t) =
        ((univ.filter (fun n : Fin N => t ≤ Int.fract (x n) ∧
          Int.fract (x n) < 1)).card : ℝ) := by
      simp only [Set.indicator_apply, Set.mem_Iic, Int.fract_lt_one, and_true,
        card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hb := hET N H (Nat.pos_of_ne_zero hN) hH x t 1 ht.1 ht.2 le_rfl
    have hn (h : ℕ) :
        ‖(∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((h : ℝ) * x n))) /
          (N : ℂ)‖ = ‖∑ n : Fin N, phase ((h : ℝ) * x n)‖ / (N : ℝ) := by
      simp [phase]
    simp_rw [hn] at hb
    have hc : |J t| =
        (N : ℝ) * |((univ.filter (fun n : Fin N => t ≤ Int.fract (x n) ∧
          Int.fract (x n) < 1)).card : ℝ) / (N : ℝ) - (1 - t)| := by
      dsimp [J]
      rw [hcount, ← abs_of_pos hNpos, ← abs_mul, abs_of_pos hNpos]
      congr 1
      field_simp
    rw [hc]
    have hl := mul_le_mul_of_nonneg_left hb hNpos.le
    have hs :
        (∑ h ∈ Icc 1 H, (1 / (h : ℝ)) *
          (‖∑ n : Fin N, phase ((h : ℝ) * x n)‖ / (N : ℝ))) =
        (∑ h ∈ Icc 1 H, (1 / (h : ℝ)) *
          ‖∑ n : Fin N, phase ((h : ℝ) * x n)‖) / (N : ℝ) := by
      rw [sum_div]
      exact sum_congr rfl (fun _ _ => by ring)
    rw [hs] at hl
    have hb_eq : (N : ℝ) * (C * (1 / ((H : ℝ) + 1) +
        (∑ h ∈ Icc 1 H, (1 / (h : ℝ)) *
          ‖∑ n : Fin N, phase ((h : ℝ) * x n)‖) / (N : ℝ))) = B := by
      dsimp [B]
      field_simp
    rw [hb_eq] at hl
    convert hl using 3
    congr 4
    ext n
    simp only [mem_filter]
  let w (n : Fin N) := (Set.Iic (Int.fract (x n))).indicator (fun _ => (1 : ℝ))
  have hfun : (fun t => ∑ n : Fin N, w n t) = ∑ n : Fin N, w n := by
    funext t
    exact (Finset.sum_apply t Finset.univ w).symm
  have hi : IntervalIntegrable (fun t => ∑ n : Fin N, w n t) volume 0 1 := by
    rw [hfun]
    exact IntervalIntegrable.sum Finset.univ fun n _ => frac_indicator_integrable (x n)
  have hl : IntervalIntegrable (fun t : ℝ => (N : ℝ) * (1 - t)) volume 0 1 :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hj : IntervalIntegrable J volume 0 1 := hi.sub hl
  have Hint : (∫ t in (0 : ℝ)..1, J t) =
      ∑ n : Fin N, (Int.fract (x n) - 1 / 2) := by
    dsimp only [J]
    change (∫ t in (0 : ℝ)..1, (∑ n : Fin N, w n t) - (N : ℝ) * (1 - t)) = _
    rw [intervalIntegral.integral_sub hi hl, intervalIntegral.integral_finsetSum (f := w)
      (fun n (_ : n ∈ (univ : Finset (Fin N))) => frac_indicator_integrable (x n)),
      intervalIntegral.integral_const_mul]
    have hlin : (∫ t in (0 : ℝ)..1, 1 - t) = 1 / 2 := by
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun t => t)
          intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
      norm_num [integral_id]
    rw [hlin]
    simp [w, frac_indicator_integral, sum_sub_distrib, nsmul_eq_mul]
  rw [← Hint, abs_le]
  constructor
  · have hb := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (intervalIntegrable_const (c := -B)) hj
      (fun t ht => (abs_le.mp (hJ t ht)).1)
    simpa using hb
  · have hb := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      hj (intervalIntegrable_const (c := B))
      (fun t ht => (abs_le.mp (hJ t ht)).2)
    simpa using hb

theorem fractional_discrepancy :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type} (s : Finset ι) (H : ℕ) (x : ι → ℝ), 1 ≤ H →
        |∑ n ∈ s, (Int.fract (x n) - 1 / 2)| ≤
          C * ((s.card : ℝ) / ((H : ℝ) + 1) +
            ∑ h ∈ Icc 1 H, (1 / (h : ℝ)) *
              ‖∑ n ∈ s, phase ((h : ℝ) * x n)‖) := by
  classical
  obtain ⟨C, hC, hs⟩ := fractional_discrepancy_fin
  refine ⟨C, hC, fun {ι} s H x hH => ?_⟩
  let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  have hsum {R : Type} [AddCommMonoid R] (w : ι → R) :
      (∑ i : Fin s.card, w (e.symm i)) = ∑ i ∈ s, w i := by
    calc
      _ = ∑ i : s, w i :=
        Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      _ = _ := Finset.sum_coe_sort s w
  have hl := hsum (fun i => Int.fract (x i) - 1 / 2)
  have hr (h : ℕ) := hsum (fun i => phase ((h : ℝ) * x i))
  rw [← hl]
  simp_rw [← hr]
  exact hs s.card H (fun i => x (e.symm i)) hH

end HBAdditiveDivisor

namespace HBAdditiveDivisor

private theorem cutoff_inverse_sqrt_sum (N : ℕ) :
    (∑ h ∈ Icc 1 N, 1 / Real.sqrt (h : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by
      ext i; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp)]
    have hp : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hm : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hh : 1 / Real.sqrt ((n : ℝ) + 1) ≤
        2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) := by
      apply (div_le_iff₀ hp).2
      nlinarith only [Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity),
        Real.sq_sqrt (Nat.cast_nonneg n),
        mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hm)]
    push_cast
    linarith

private theorem cutoff_power_sum (δ : ℝ) (hδ : 0 ≤ δ) (H : ℕ) (hH : 1 ≤ H) :
    (∑ h ∈ Icc 1 H, (1 / (h : ℝ)) * (h : ℝ) ^ ((1 : ℝ) / 2 + δ)) ≤
      2 * (H : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  calc
    _ ≤ ∑ h ∈ Icc 1 H, (1 / Real.sqrt (h : ℝ)) * (H : ℝ) ^ δ := by
      apply sum_le_sum
      intro h hh
      have hh0 : (0 : ℝ) < h := by exact_mod_cast (mem_Icc.mp hh).1
      have hhH : (h : ℝ) ≤ H := by exact_mod_cast (mem_Icc.mp hh).2
      have he : (1 / (h : ℝ)) * (h : ℝ) ^ ((1 : ℝ) / 2 + δ) =
          (1 / Real.sqrt (h : ℝ)) * (h : ℝ) ^ δ := by
        rw [Real.rpow_add hh0, ← Real.sqrt_eq_rpow]
        have hs : (Real.sqrt (h : ℝ)) ^ 2 = h := Real.sq_sqrt hh0.le
        have hs0 : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.2 hh0
        field_simp
        nlinarith only [hs]
      rw [he]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh0.le hhH hδ) (by positivity)
    _ = (∑ h ∈ Icc 1 H, 1 / Real.sqrt (h : ℝ)) * (H : ℝ) ^ δ := by rw [sum_mul]
    _ ≤ (2 * Real.sqrt (H : ℝ)) * (H : ℝ) ^ δ :=
      mul_le_mul_of_nonneg_right (cutoff_inverse_sqrt_sum H) (by positivity)
    _ = _ := by rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hH0]

theorem fractional_error_bound (ε K : ℝ) (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (s : Finset (ℕ × ℕ)) (x : ℕ × ℕ → ℝ),
      s.card ≤ M →
      (∀ h : ℕ, 1 ≤ h → ‖∑ p ∈ s, phase ((h : ℝ) * x p)‖ ≤
        K * (M : ℝ) ^ ((3 : ℝ) / 4 + 3 * (ε / 8)) * (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 8)) →
      |∑ p ∈ s, (Int.fract (x p) - 1 / 2)| ≤ C * (M : ℝ) ^ ((5 : ℝ) / 6 + ε) := by
  obtain ⟨D, hD, hdisc⟩ := fractional_discrepancy
  refine ⟨D * (1 + 2 * K), by positivity, ?_⟩
  intro M hM s x hs hfreq
  let δ := ε / 8
  let T := (M : ℝ) ^ ((1 : ℝ) / 6)
  let H := ⌊T⌋₊
  let P := (M : ℝ) ^ ((3 : ℝ) / 4 + 3 * δ)
  let Q := (M : ℝ) ^ ((5 : ℝ) / 6 + ε)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hM0 : (0 : ℝ) < M := zero_lt_one.trans_le hM1
  have hT : 1 ≤ T := Real.one_le_rpow hM1 (by norm_num)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hH : 1 ≤ H := (Nat.le_floor_iff hT0.le).mpr (by simpa using hT)
  have hHT : (H : ℝ) ≤ T := Nat.floor_le hT0.le
  have hTH : T ≤ (H : ℝ) + 1 := (Nat.lt_floor_add_one T).le
  have hsM : (s.card : ℝ) ≤ M := by exact_mod_cast hs
  have hcut : (s.card : ℝ) / ((H : ℝ) + 1) ≤ Q := by
    calc
      _ ≤ (M : ℝ) / T := div_le_div₀ (by positivity) hsM hT0 hTH
      _ = (M : ℝ) ^ ((5 : ℝ) / 6) := by
        dsimp [T]
        rw [show ((5 : ℝ) / 6) = 1 - 1 / 6 by norm_num, Real.rpow_sub hM0, Real.rpow_one]
      _ ≤ Q := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hsum : (∑ h ∈ Icc 1 H, (1 / (h : ℝ)) * ‖∑ p ∈ s, phase ((h : ℝ) * x p)‖) ≤
      (2 * K) * Q := by
    calc
      _ ≤ ∑ h ∈ Icc 1 H, (K * P) * ((1 / (h : ℝ)) * (h : ℝ) ^ ((1 : ℝ) / 2 + δ)) := by
        apply sum_le_sum
        intro h hh
        have hh1 := (mem_Icc.mp hh).1
        have he := mul_le_mul_of_nonneg_left (hfreq h hh1) (show 0 ≤ (1 / (h : ℝ)) by positivity)
        change (1 / (h : ℝ)) * ‖∑ p ∈ s, phase ((h : ℝ) * x p)‖ ≤
          (1 / (h : ℝ)) * (K * P * (h : ℝ) ^ ((1 : ℝ) / 2 + δ)) at he
        exact he.trans_eq (by ring)
      _ = (K * P) * (∑ h ∈ Icc 1 H, (1 / (h : ℝ)) * (h : ℝ) ^ ((1 : ℝ) / 2 + δ)) := by
        rw [mul_sum]
      _ ≤ (K * P) * (2 * (H : ℝ) ^ ((1 : ℝ) / 2 + δ)) :=
        mul_le_mul_of_nonneg_left (cutoff_power_sum δ hδ H hH) (by positivity)
      _ ≤ (K * P) * (2 * T ^ ((1 : ℝ) / 2 + δ)) := by
        gcongr
      _ = (2 * K) * ((M : ℝ) ^ ((3 : ℝ) / 4 + 3 * δ) *
          (M : ℝ) ^ ((1 / 6) * (1 / 2 + δ))) := by
        dsimp [P, T]
        rw [← Real.rpow_mul hM0.le]
        ring
      _ = (2 * K) * (M : ℝ) ^ ((3 : ℝ) / 4 + 3 * δ + (1 / 6) * (1 / 2 + δ)) := by
        rw [← Real.rpow_add hM0]
      _ ≤ (2 * K) * Q := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hM1 (by dsimp [δ]; linarith)
  have h := hdisc s H x hH
  change _ ≤ D * (1 + 2 * K) * Q
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add hcut hsum) hD.le).trans_eq (by ring))

end HBAdditiveDivisor
