import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset MeasureTheory

theorem Conjectures.TriangleLogSaving.Z02a : (∀ (N H M : ℝ) (z : ℕ → ℝ) (v : ℝ → ℝ),
  3 ≤ N → 1 ≤ H → H ≤ N → 0 ≤ M →
  ContDiff ℝ 1 v →
  (∀ x : ℝ, 0 ≤ v x ∧ v x ≤ 1) →
  (∀ x : ℝ, 0 ≤ x → x ≤ N → v x = 1) →
  (∀ x : ℝ, 2 * N ≤ x → v x = 0) →
  (∀ x : ℝ, |deriv v x| ≤ 2 / N) →
  let E : ℝ → ℝ := fun t => ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, z n
  let comm : ℝ → ℝ := fun x =>
    (∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + H⌋₊, z n * v (n : ℝ)) -
      v x * (E (x + H) - E x)
  (∀ t ∈ Set.Icc 0 (3 * N), |E t| ≤ M) →
  (∀ x : ℝ, 0 ≤ x →
    comm x = (v (x + H) - v x) * E (x + H) - ∫ t in x..(x + H), E t * deriv v t) ∧
  (∫ x in (0 : ℝ)..(2 * N), (comm x) ^ 2) ≤ 32 * H ^ 2 * M ^ 2 / N) := by
  intro N H M z v hN hH hHN hM hv _ _ _ hd E comm hE
  have hN0 : 0 < N := by linarith
  have hH0 : 0 ≤ H := by linarith
  have vd := hv.differentiable one_ne_zero
  have vc := hv.continuous_deriv le_rfl
  let c : ℕ → ℝ := fun n => if n = 0 then 0 else z n
  have sumc (t : ℝ) : ∑ n ∈ Icc 0 ⌊t⌋₊, c n = E t := by
    rw [Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons, ← Icc_add_one_left_eq_Ioc,
      zero_add, show c 0 = 0 by simp [c], zero_add]
    apply sum_congr rfl
    intro n hn
    exact ite_eq_right (show n ≠ 0 from (zero_lt_one.trans_le (mem_Icc.mp hn).1).ne')
  have formula (x : ℝ) (hx : 0 ≤ x) :
      comm x = (v (x + H) - v x) * E (x + H) -
        ∫ t in x..(x + H), E t * deriv v t := by
    have hle : x ≤ x + H := by linarith
    have ab := sum_mul_eq_sub_sub_integral_mul c hx hle
      (fun t _ => vd t) (vc.integrableOn_Icc)
    simp_rw [sumc, mul_comm (deriv v _) (E _)] at ab
    have swap : (∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, z n * v n) =
        ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, v n * c n := by
      refine sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1).ne'
      simp [c, hn0, mul_comm]
    dsimp only [comm]
    rw [Icc_add_one_left_eq_Ioc, swap, ab, intervalIntegral.integral_of_le hle]
    ring
  refine ⟨formula, ?_⟩
  have point (x : ℝ) (hx : x ∈ Set.Ioc 0 (2 * N)) :
      |comm x| ≤ 4 * H * M / N := by
    have hle : x ≤ x + H := by linarith
    have endpt : x + H ∈ Set.Icc 0 (3 * N) :=
      ⟨add_nonneg hx.1.le hH0, by linarith [hx.2]⟩
    have step : |v (x + H) - v x| ≤ 2 / N * H := by
      have b := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := x) (b := x + H) (f := deriv v) (C := 2 / N)
        (fun t _ => by simpa only [Real.norm_eq_abs] using hd t)
      rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => vd t)
        (vc.intervalIntegrable _ _), Real.norm_eq_abs, add_sub_cancel_left,
        abs_of_nonneg hH0] at b
      exact b
    have integ : |∫ t in x..(x + H), E t * deriv v t| ≤ M * (2 / N) * H := by
      have b := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := x) (b := x + H) (f := fun t => E t * deriv v t) (C := M * (2 / N))
      rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hH0] at b
      apply b
      intro t ht
      rw [Set.uIoc_of_le hle] at ht
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hE t ⟨hx.1.le.trans ht.1.le, ht.2.trans endpt.2⟩)
        (hd t) (abs_nonneg _) hM
    rw [formula x hx.1.le]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    calc
      _ ≤ 2 / N * H * M + M * (2 / N) * H := by
        exact add_le_add (mul_le_mul step (hE _ endpt) (abs_nonneg _) (by positivity)) integ
      _ = _ := by ring
  have sq (x : ℝ) (hx : x ∈ Set.uIoc 0 (2 * N)) :
      ‖comm x ^ 2‖ ≤ (4 * H * M / N) ^ 2 := by
    rw [Set.uIoc_of_le (by positivity : 0 ≤ 2 * N)] at hx
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (point x hx) 2
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const sq
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (by positivity : 0 ≤ 2 * N)] at bound
  refine (le_abs_self _).trans (bound.trans ?_)
  exact le_of_eq (by field_simp; ring)
