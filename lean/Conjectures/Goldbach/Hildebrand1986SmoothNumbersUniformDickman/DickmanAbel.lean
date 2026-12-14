import Mathlib
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.DeBruijn1951DickmanSmoothAsymptotic.DickmanEquation

namespace Conjectures.Goldbach.Hildebrand1986Aux

open Filter MeasureTheory Set Topology
open scoped BigOperators Classical
open OAI.Erdos970.NumberTheoryLean.Dickman

lemma intervalIntegral_finset_sum_loc {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ x ∈ s, IntervalIntegrable (f x) volume a b) :
    IntervalIntegrable (fun t : ℝ => ∑ x ∈ s, f x t) volume a b ∧
    (∫ t in a..b, ∑ x ∈ s, f x t) = ∑ x ∈ s, ∫ t in a..b, f x t := by
  induction s using Finset.induction_on with
  | empty =>
    simp [intervalIntegrable_const]
  | insert x s' hx ih =>
    have hfx := hf x (Finset.mem_insert_self x s')
    have hih := ih (fun y hy => hf y (Finset.mem_insert_of_mem hy))
    have hfun : (fun t : ℝ => ∑ y ∈ insert x s', f y t) = fun t : ℝ => f x t + ∑ y ∈ s', f y t := by
      ext t; exact Finset.sum_insert hx
    rw [hfun]
    refine ⟨hfx.add hih.1, ?_⟩
    rw [intervalIntegral.integral_add hfx hih.1, hih.2, Finset.sum_insert hx]

/-! ### Part 1: Dickman function log-derivative, ratio, and integral bounds -/

lemma exp_sub_one_ge_div {t : ℝ} (ht : 0 ≤ t) : t / (1 + t) ≤ Real.log (1 + t) := by
  have h1 : 1 - 1 / (1 + t) ≤ Real.log (1 + t) := by
    have hpos : 0 < (1 + t)⁻¹ := inv_pos.mpr (by linarith)
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_inv] at hlog
    rw [one_div]
    linarith
  have heq : 1 - 1 / (1 + t) = t / (1 + t) := by
    have hne : (1 + t : ℝ) ≠ 0 := by linarith
    field_simp [hne]
    ring
  rwa [heq] at h1

lemma exp_mul_rho_monotoneOn {a b A : ℝ} (ha : 1 ≤ a) (_hab : a ≤ b)
    (hbound : ∀ t ∈ Set.Icc a b, rho (t - 1) / (t * rho t) ≤ A) :
    MonotoneOn (fun t : ℝ => Real.exp (A * t) * rho t) (Set.Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul rho_continuous).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    have hx1 : 1 < x := lt_of_le_of_lt ha hx.1
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (A * t)) (Real.exp (A * x) * A) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul A).exp
    exact (h1.mul (rho_hasDerivAt hx1)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx1 : 1 < x := lt_of_le_of_lt ha hx.1
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (A * t)) (Real.exp (A * x) * A) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul A).exp
    have hderiv : HasDerivAt (fun t : ℝ => Real.exp (A * t) * rho t)
        (Real.exp (A * x) * A * rho x + Real.exp (A * x) * (-rho (x - 1) / x)) x :=
      h1.mul (rho_hasDerivAt hx1)
    rw [hderiv.deriv]
    have hx_pos : 0 < x := by linarith
    have hrho_pos : 0 < rho x := rho_pos x
    have hbd := hbound x ⟨hx.1.le, hx.2.le⟩
    have hmul : rho (x - 1) ≤ A * (x * rho x) := (div_le_iff₀ (mul_pos hx_pos hrho_pos)).mp hbd
    have hdiv : rho (x - 1) / x ≤ A * rho x := (div_le_iff₀ hx_pos).mpr (by linarith)
    have hexp_pos : 0 < Real.exp (A * x) := Real.exp_pos _
    have hrew : Real.exp (A * x) * A * rho x + Real.exp (A * x) * (-rho (x - 1) / x) =
        Real.exp (A * x) * (A * rho x - rho (x - 1) / x) := by ring
    rw [hrew]
    exact mul_nonneg hexp_pos.le (by linarith)

lemma rho_log_deriv_bound_step (n : ℕ) :
    ∀ v : ℝ, 1 ≤ v → v ≤ 2 + (n : ℝ) / 2 →
      rho (v - 1) / (v * rho v) ≤ 6 * Real.log (v + 6) := by
  induction n with
  | zero =>
    intro v hv1 hv2
    simp only [Nat.cast_zero, zero_div, add_zero] at hv2
    rw [rho_initial (by linarith : v - 1 ≤ 1), rho_first_interval hv1 hv2]
    have hlogv : Real.log v ≤ Real.log 2 := Real.log_le_log (by linarith) hv2
    have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    have hden : (3 / 10 : ℝ) ≤ v * (1 - Real.log v) := by
      have h1 : (3 / 10 : ℝ) ≤ 1 - Real.log v := by linarith
      nlinarith
    have hleft : 1 / (v * (1 - Real.log v)) ≤ 10 / 3 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hlog7 : (1 : ℝ) ≤ Real.log (v + 6) := by
      have he : Real.exp 1 ≤ v + 6 := by linarith [Real.exp_one_lt_d9]
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
    linarith
  | succ n ih =>
    intro v hv1 hv_hi
    by_cases hle : v ≤ 2 + (n : ℝ) / 2
    · exact ih v hv1 hle
    · have hv2 : 2 ≤ v := by
        have hgt : 2 + (n : ℝ) / 2 < v := lt_of_not_ge hle
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      let A : ℝ := 6 * Real.log (v + 11 / 2)
      have hlog_pos : 0 < Real.log (v + 11 / 2) := Real.log_pos (by linarith)
      have hA_pos : 0 < A := by dsimp only [A]; positivity
      have hmono : MonotoneOn (fun t : ℝ => Real.exp (A * t) * rho t) (Set.Icc (v - 1) (v - 1 / 2)) := by
        refine exp_mul_rho_monotoneOn (by linarith) (by linarith) fun t ht => ?_
        have ht_hi : t ≤ 2 + (n : ℝ) / 2 := by
          push_cast at hv_hi
          linarith [ht.2]
        have h1 := ih t (by linarith [ht.1]) ht_hi
        have hlog_le : Real.log (t + 6) ≤ Real.log (v + 11 / 2) :=
          Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
        dsimp only [A]
        linarith
      have hpt : ∀ t ∈ Set.Icc (v - 1) (v - 1 / 2),
          rho (v - 1) * Real.exp (-A * (t - (v - 1))) ≤ rho t := by
        intro t ht
        have h1 := hmono ⟨le_rfl, by linarith⟩ ht ht.1
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-A * t)).le
        have hlhs : Real.exp (-A * t) * (Real.exp (A * (v - 1)) * rho (v - 1)) =
            rho (v - 1) * Real.exp (-A * (t - (v - 1))) := by
          rw [mul_comm (Real.exp (A * (v - 1))), ← mul_assoc, mul_comm (Real.exp (-A * t)),
            mul_assoc, ← Real.exp_add]
          congr 2
          ring
        have hrhs : Real.exp (-A * t) * (Real.exp (A * t) * rho t) = rho t := by
          rw [← mul_assoc, ← Real.exp_add]
          simp
        rwa [hlhs, hrhs] at hmul
      have hint_ge : rho (v - 1) * ((1 - Real.exp (-A / 2)) / A) ≤ v * rho v := by
        have hcont_l : Continuous (fun t : ℝ => rho (v - 1) * Real.exp (-A * (t - (v - 1)))) :=
          continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        have h1 : ∫ t in (v - 1)..(v - 1 / 2), rho (v - 1) * Real.exp (-A * (t - (v - 1))) ≤
            ∫ t in (v - 1)..(v - 1 / 2), rho t :=
          intervalIntegral.integral_mono_on (by linarith) (hcont_l.intervalIntegrable _ _)
            (rho_continuous.intervalIntegrable _ _) hpt
        have h2 : ∫ t in (v - 1)..(v - 1 / 2), rho t ≤ ∫ t in (v - 1)..v, rho t :=
          intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
            (Filter.Eventually.of_forall rho_nonneg) (rho_continuous.intervalIntegrable _ _)
        rw [← rho_unit_integral hv1] at h2
        have hFTC : ∫ t in (v - 1)..(v - 1 / 2), rho (v - 1) * Real.exp (-A * (t - (v - 1))) =
            rho (v - 1) * ((1 - Real.exp (-A / 2)) / A) := by
          let F : ℝ → ℝ := fun t => -rho (v - 1) * Real.exp (-A * (t - (v - 1))) / A
          have hderiv : ∀ t ∈ Set.uIcc (v - 1) (v - 1 / 2),
              HasDerivAt F (rho (v - 1) * Real.exp (-A * (t - (v - 1)))) t := by
            intro t _
            have hlin : HasDerivAt (fun s : ℝ => -A * (s - (v - 1))) (-A) t := by
              simpa only [mul_one] using ((hasDerivAt_id' t).sub_const (v - 1)).const_mul (-A)
            have hexp : HasDerivAt (fun s : ℝ => Real.exp (-A * (s - (v - 1))))
                (Real.exp (-A * (t - (v - 1))) * (-A)) t := hlin.exp
            have hscaled := (hexp.const_mul (-rho (v - 1))).div_const A
            have hval : -rho (v - 1) * (Real.exp (-A * (t - (v - 1))) * (-A)) / A =
                rho (v - 1) * Real.exp (-A * (t - (v - 1))) := by
              field_simp [hA_pos.ne']
            rwa [hval] at hscaled
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_l.intervalIntegrable _ _)]
          dsimp only [F]
          have harg1 : -A * (v - 1 / 2 - (v - 1)) = -A / 2 := by ring
          have harg2 : -A * (v - 1 - (v - 1)) = 0 := by ring
          rw [harg1, harg2, Real.exp_zero]
          ring
        linarith
      have hexp_eq : Real.exp (-A / 2) = ((v + 11 / 2) ^ (3 : ℕ))⁻¹ := by
        have harg : -A / 2 = -(((3 : ℕ) : ℝ) * Real.log (v + 11 / 2)) := by
          dsimp only [A]; push_cast; ring
        rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
      have hexp_lt1 : Real.exp (-A / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hratio_le : rho (v - 1) / (v * rho v) ≤ A / (1 - Real.exp (-A / 2)) := by
        have hden1 : 0 < v * rho v := mul_pos (by linarith) (rho_pos v)
        have hden2 : 0 < 1 - Real.exp (-A / 2) := by linarith
        rw [div_le_div_iff₀ hden1 hden2]
        have hmul := mul_le_mul_of_nonneg_right hint_ge hA_pos.le
        have hsimp : rho (v - 1) * ((1 - Real.exp (-A / 2)) / A) * A =
            rho (v - 1) * (1 - Real.exp (-A / 2)) := by field_simp [hA_pos.ne']
        linarith
      have hdiff_ge : 3 / (v + 6) ≤ 6 * Real.log (v + 6) - A := by
        have hlog_sub : Real.log (v + 6) - Real.log (v + 11 / 2) =
            Real.log (1 + 1 / (2 * v + 11)) := by
          rw [← Real.log_div (by linarith) (by linarith)]
          congr 1
          field_simp
          ring
        have hge := exp_sub_one_ge_div (t := 1 / (2 * v + 11)) (by positivity)
        have hsimp : (1 / (2 * v + 11)) / (1 + 1 / (2 * v + 11)) = 1 / (2 * v + 12) := by
          field_simp
          ring
        rw [hsimp] at hge
        dsimp only [A]
        have h6 : 6 * (1 / (2 * v + 12)) = 3 / (v + 6) := by field_simp; ring
        linarith
      have herr_le : 6 * Real.log (v + 6) * Real.exp (-A / 2) ≤ 3 / (v + 6) := by
        rw [hexp_eq]
        have hlog_le : Real.log (v + 6) ≤ v + 6 := by
          linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < v + 6 by linarith)]
        have h1 : 6 * Real.log (v + 6) * ((v + 11 / 2) ^ (3 : ℕ))⁻¹ ≤ 6 * (v + 6) / (v + 11 / 2) ^ (3 : ℕ) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (show 6 * Real.log (v + 6) ≤ 6 * (v + 6) by linarith only [hlog_le])
            (by positivity)
        have h2 : 6 * (v + 6) / (v + 11 / 2) ^ (3 : ℕ) ≤ 3 / (v + 6) := by
          rw [div_le_div_iff₀ (by positivity) (by linarith)]
          have hv3 : 0 ≤ v ^ 3 := pow_nonneg (by linarith) 3
          have hv2s : 0 ≤ v ^ 2 := sq_nonneg v
          have hid : 3 * (v + 11 / 2) ^ (3 : ℕ) - 6 * (v + 6) * (v + 6) =
              3 * v ^ 3 + (87 / 2 : ℝ) * v ^ 2 + (801 / 4 : ℝ) * v + 2265 / 8 := by ring
          linarith only [hv2, hv2s, hv3, hid]
        exact h1.trans h2
      have hstep : A / (1 - Real.exp (-A / 2)) ≤ 6 * Real.log (v + 6) := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      exact hratio_le.trans hstep

lemma rho_log_deriv_bound {v : ℝ} (hv : 1 ≤ v) :
    rho (v - 1) / (v * rho v) ≤ 6 * Real.log (v + 6) := by
  let n : ℕ := Nat.ceil (2 * v)
  have hle : v ≤ 2 + (n : ℝ) / 2 := by
    have h1 : 2 * v ≤ (n : ℝ) := Nat.le_ceil (2 * v)
    linarith
  exact rho_log_deriv_bound_step n v hv hle

lemma rho_ratio_exp_bound {u v : ℝ} (_hv0 : 0 ≤ v) (hvu : v ≤ u) :
    rho v ≤ rho u * Real.exp (6 * Real.log (max u 1 + 6) * (u - v)) := by
  let A : ℝ := 6 * Real.log (max u 1 + 6)
  have hA_nn : 0 ≤ A := by
    have h1 : (1 : ℝ) ≤ max u 1 + 6 := by linarith [le_max_right u 1]
    have h2 : 0 ≤ Real.log (max u 1 + 6) := Real.log_nonneg h1
    dsimp only [A]
    linarith
  have hmono_full : Real.exp (A * v) * rho v ≤ Real.exp (A * u) * rho u := by
    by_cases hu1 : u ≤ 1
    · rw [rho_initial (hvu.trans hu1), rho_initial hu1, mul_one, mul_one]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvu hA_nn)
    · have hu1' : 1 ≤ u := le_of_not_ge hu1
      have hmono_hi : MonotoneOn (fun t : ℝ => Real.exp (A * t) * rho t) (Set.Icc 1 u) := by
        refine exp_mul_rho_monotoneOn le_rfl hu1' fun t ht => ?_
        have h1 := rho_log_deriv_bound ht.1
        have hlog : Real.log (t + 6) ≤ Real.log (max u 1 + 6) :=
          Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2, le_max_left u 1])
        dsimp only [A]
        linarith
      by_cases hv1 : 1 ≤ v
      · exact hmono_hi ⟨hv1, hvu⟩ ⟨hu1', le_rfl⟩ hvu
      · have hv1' : v ≤ 1 := le_of_not_ge hv1
        have hstep1 : Real.exp (A * v) * rho v ≤ Real.exp (A * 1) * rho 1 := by
          rw [rho_initial hv1', rho_initial le_rfl, mul_one, mul_one]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv1' hA_nn)
        have hstep2 : Real.exp (A * 1) * rho 1 ≤ Real.exp (A * u) * rho u :=
          hmono_hi ⟨le_rfl, hu1'⟩ ⟨hu1', le_rfl⟩ hu1'
        exact hstep1.trans hstep2
  have hmul := mul_le_mul_of_nonneg_left hmono_full (Real.exp_pos (-A * v)).le
  have hlhs : Real.exp (-A * v) * (Real.exp (A * v) * rho v) = rho v := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  have hrhs : Real.exp (-A * v) * (Real.exp (A * u) * rho u) =
      rho u * Real.exp (A * (u - v)) := by
    rw [mul_comm (Real.exp (A * u)), ← mul_assoc, mul_comm (Real.exp (-A * v)),
      mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rwa [hlhs, hrhs] at hmul

lemma rho_shift_rpow_bound {x y t : ℝ} (hy : 1 < y) (hx : y ≤ x)
    (ht1 : 1 ≤ t) (htx : t ≤ x) :
    let u : ℝ := Real.log x / Real.log y
    let η : ℝ := 6 * Real.log (u + 6) / Real.log y
    rho (Real.log (x / t) / Real.log y) ≤ rho u * t ^ η := by
  intro u η
  have hly : 0 < Real.log y := Real.log_pos hy
  have hu1 : 1 ≤ u := (one_le_div hly).mpr (Real.log_le_log (by linarith) hx)
  have hv0 : 0 ≤ Real.log (x / t) / Real.log y :=
    div_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr htx)) hly.le
  have hdiff : u - Real.log (x / t) / Real.log y = Real.log t / Real.log y := by
    dsimp only [u]
    rw [Real.log_div (by linarith) (by linarith)]
    ring
  have hvu : Real.log (x / t) / Real.log y ≤ u := by
    have : 0 ≤ Real.log t / Real.log y := div_nonneg (Real.log_nonneg ht1) hly.le
    linarith
  have hbound := rho_ratio_exp_bound hv0 hvu
  rw [max_eq_left hu1, hdiff] at hbound
  have hexp : Real.exp (6 * Real.log (u + 6) * (Real.log t / Real.log y)) = t ^ η := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < t)]
    dsimp only [η]
    congr 1
    ring
  rwa [hexp] at hbound

lemma rho_integral_change_var {y u a b : ℝ} (hy : 1 < y) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, rho (u - Real.log t / Real.log y) / t =
      Real.log y * ∫ v in (u - Real.log b / Real.log y)..(u - Real.log a / Real.log y), rho v := by
  have hly : 0 < Real.log y := Real.log_pos hy
  let F : ℝ → ℝ := fun t => -Real.log y * primitive (u - Real.log t / Real.log y)
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (rho (u - Real.log t / Real.log y) / t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hinner : HasDerivAt (fun s : ℝ => u - Real.log s / Real.log y) (-1 / (t * Real.log y)) t := by
      have h1 := ((Real.hasDerivAt_log ht_pos.ne').div_const (Real.log y)).const_sub u
      have hval : -(t⁻¹ / Real.log y) = -1 / (t * Real.log y) := by
        field_simp [ht_pos.ne', hly.ne']
      rwa [hval] at h1
    have hcomp := (primitive_hasDerivAt (u - Real.log t / Real.log y)).comp t hinner
    have hscaled := hcomp.const_mul (-Real.log y)
    have hval : -Real.log y * (rho (u - Real.log t / Real.log y) * (-1 / (t * Real.log y))) =
        rho (u - Real.log t / Real.log y) / t := by
      field_simp [ht_pos.ne', hly.ne']
    rwa [hval] at hscaled
  have hcont : ContinuousOn (fun t : ℝ => rho (u - Real.log t / Real.log y) / t) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => by linarith [ht.1])
    refine rho_continuous.comp_continuousOn ?_
    exact continuousOn_const.sub ((Real.continuousOn_log.mono (fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])).div_const _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]
  have hsub : primitive (u - Real.log a / Real.log y) - primitive (u - Real.log b / Real.log y) =
      ∫ v in (u - Real.log b / Real.log y)..(u - Real.log a / Real.log y), rho v := by
    unfold primitive
    have h := intervalIntegral.integral_add_adjacent_intervals
      (rho_continuous.intervalIntegrable (μ := volume) 0 (u - Real.log b / Real.log y))
      (rho_continuous.intervalIntegrable (μ := volume) (u - Real.log b / Real.log y) (u - Real.log a / Real.log y))
    linarith
  rw [← hsub]
  ring

noncomputable def psiReal (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (Nat.floor t + 1), ArithmeticFunction.vonMangoldt k

lemma grh_psiReal_bound
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ t : ℝ, 1 ≤ t → |psiReal t - t| ≤ C₁ * t ^ (5 / 8 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hprog⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  let C₁ : ℝ := max 3 (C₀ * 1024 + 2)
  refine ⟨C₁, by linarith [le_max_left 3 (C₀ * 1024 + 2)], fun t ht => ?_⟩
  by_cases ht2 : t < 2
  · have hfl : Nat.floor t = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      norm_num
      exact ⟨ht, ht2⟩
    have hpsi : psiReal t = 0 := by
      unfold psiReal
      rw [hfl]
      simp [Finset.sum_range_succ]
    rw [hpsi, zero_sub, abs_neg, abs_of_pos (by linarith)]
    have ht_pow : (1 : ℝ) ≤ t ^ (5 / 8 : ℝ) := Real.one_le_rpow ht (by norm_num)
    have hC3 : (3 : ℝ) ≤ C₁ := le_max_left _ _
    nlinarith
  · have ht2' : 2 ≤ t := le_of_not_gt ht2
    let X : ℕ := Nat.floor t
    have hX2 : 2 ≤ X := Nat.le_floor ht2'
    have hXR_le : (X : ℝ) ≤ t := Nat.floor_le (by linarith)
    have hXR_gt : t - 1 < (X : ℝ) := by linarith [Nat.lt_floor_add_one t]
    have hprog1 := hprog 1 0 X (by decide) (by decide) hX2
    have hfilt : (Finset.range (X + 1)).filter (fun k => k % 1 = 0 % 1) = Finset.range (X + 1) := by
      apply Finset.filter_eq_self.mpr
      intro k _
      simp [Nat.mod_one]
    rw [hfilt, Nat.totient_one, Nat.cast_one, div_one] at hprog1
    have hpsi_eq : psiReal t = ∑ k ∈ Finset.range (X + 1), ArithmeticFunction.vonMangoldt k := rfl
    rw [← hpsi_eq] at hprog1
    have hlog_le : Real.log (2 * (1 : ℝ) * (X : ℝ)) ≤ 32 * (X : ℝ) ^ (1 / 16 : ℝ) := by
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have h2X_le : 2 * (1 : ℝ) * (X : ℝ) ≤ (X : ℝ) ^ (2 : ℕ) := by
        have h2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
        nlinarith
      have hlog1 : Real.log (2 * (1 : ℝ) * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
        have h := Real.log_le_log (by positivity) h2X_le
        rw [Real.log_pow] at h
        push_cast at h
        exact h
      have hlog2 : Real.log ((X : ℝ) ^ (1 / 16 : ℝ)) ≤ (X : ℝ) ^ (1 / 16 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hXpos (1 / 16 : ℝ))
      rw [Real.log_rpow hXpos] at hlog2
      have hlogX : Real.log (X : ℝ) ≤ 16 * (X : ℝ) ^ (1 / 16 : ℝ) := by linarith only [hlog2]
      calc
        Real.log (2 * (1 : ℝ) * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := hlog1
        _ ≤ 2 * (16 * (X : ℝ) ^ (1 / 16 : ℝ)) := mul_le_mul_of_nonneg_left hlogX (by norm_num)
        _ = 32 * (X : ℝ) ^ (1 / 16 : ℝ) := by ring
    have hlog_nn : 0 ≤ Real.log (2 * (1 : ℝ) * (X : ℝ)) := by
      apply Real.log_nonneg
      have h2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
      linarith
    have hlog_sq : (Real.log (2 * (1 : ℝ) * (X : ℝ))) ^ 2 ≤ 1024 * (X : ℝ) ^ (1 / 8 : ℝ) := by
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      calc
        (Real.log (2 * (1 : ℝ) * (X : ℝ))) ^ 2
            ≤ (32 * (X : ℝ) ^ (1 / 16 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
        _ = 1024 * ((X : ℝ) ^ (1 / 16 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ)) := by ring
        _ = 1024 * (X : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hmain_err : |psiReal t - (X : ℝ)| ≤ C₀ * 1024 * (X : ℝ) ^ (5 / 8 : ℝ) := by
      have h1 : C₀ * Real.sqrt (X : ℝ) * (Real.log (2 * (1 : ℝ) * (X : ℝ))) ^ 2 ≤
          C₀ * Real.sqrt (X : ℝ) * (1024 * (X : ℝ) ^ (1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      have h2 : C₀ * Real.sqrt (X : ℝ) * (1024 * (X : ℝ) ^ (1 / 8 : ℝ)) =
          C₀ * 1024 * (X : ℝ) ^ (5 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        have hadd : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) = (X : ℝ) ^ (5 / 8 : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        rw [show C₀ * (X : ℝ) ^ (1 / 2 : ℝ) * (1024 * (X : ℝ) ^ (1 / 8 : ℝ)) =
            C₀ * 1024 * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ)) by ring, hadd]
      exact hprog1.trans (h1.trans_eq h2)
    have hXpow_le : (X : ℝ) ^ (5 / 8 : ℝ) ≤ t ^ (5 / 8 : ℝ) :=
      Real.rpow_le_rpow hXpos.le hXR_le (by norm_num)
    have ht_pow1 : (1 : ℝ) ≤ t ^ (5 / 8 : ℝ) := Real.one_le_rpow ht (by norm_num)
    have htri : |psiReal t - t| ≤ |psiReal t - (X : ℝ)| + |(X : ℝ) - t| := by
      calc
        |psiReal t - t| = |(psiReal t - (X : ℝ)) + ((X : ℝ) - t)| := by ring_nf
        _ ≤ |psiReal t - (X : ℝ)| + |(X : ℝ) - t| := abs_add_le _ _
    have hfl_err : |(X : ℝ) - t| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hC_ge : C₀ * 1024 + 2 ≤ C₁ := le_max_right _ _
    have h1 : C₀ * 1024 * (X : ℝ) ^ (5 / 8 : ℝ) ≤ C₀ * 1024 * t ^ (5 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left hXpow_le (by positivity)
    nlinarith

lemma integral_indicator_mul {a b c : ℝ} {g : ℝ → ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t : ℝ => if c ≤ t then g t else 0) volume a b ∧
    (∫ t in a..b, if c ≤ t then g t else 0) = ∫ t in c..b, g t := by
  have hg1 : IntervalIntegrable g volume a c := hg.mono_set (Set.uIcc_subset_uIcc_left (by
    rw [Set.uIcc_of_le (hac.trans hcb)]; exact ⟨hac, hcb⟩))
  have hg2 : IntervalIntegrable g volume c b := hg.mono_set (Set.uIcc_subset_uIcc_right (by
    rw [Set.uIcc_of_le (hac.trans hcb)]; exact ⟨hac, hcb⟩))
  have hae1 : ∀ᵐ t ∂volume, t ∈ Set.uIoc a c → (if c ≤ t then g t else 0) = 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton c)] with t ht hmem
    rw [Set.uIoc_of_le hac] at hmem
    have hne : t ≠ c := ht
    exact ite_eq_right_iff.mpr (fun hle => absurd (le_antisymm hmem.2 hle) hne)
  have hae2 : ∀ᵐ t ∂volume, t ∈ Set.uIoc c b → (if c ≤ t then g t else 0) = g t := by
    refine Filter.Eventually.of_forall fun t hmem => ?_
    rw [Set.uIoc_of_le hcb] at hmem
    exact ite_eq_left_iff.mpr (fun h => absurd hmem.1.le h)
  have hint1 : IntervalIntegrable (fun t : ℝ => if c ≤ t then g t else 0) volume a c := by
    have h0 : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume a c := intervalIntegrable_const
    rw [intervalIntegrable_iff] at h0 ⊢
    exact h0.congr (by
      filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mpr hae1] with t ht
      exact ht.symm)
  have hint2 : IntervalIntegrable (fun t : ℝ => if c ≤ t then g t else 0) volume c b := by
    rw [intervalIntegrable_iff] at hg2 ⊢
    exact hg2.congr (by
      filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mpr hae2] with t ht
      exact ht.symm)
  refine ⟨hint1.trans hint2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have heq1 : (∫ t in a..c, if c ≤ t then g t else 0) = 0 := by
    rw [intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_zero]
  have heq2 : (∫ t in c..b, if c ≤ t then g t else 0) = ∫ t in c..b, g t :=
    intervalIntegral.integral_congr_ae hae2
  rw [heq1, zero_add, heq2]

lemma abel_summation_psiReal {a b : ℝ} {f f' : ℝ → ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hint : IntervalIntegrable f' volume a b) :
    IntervalIntegrable (fun t : ℝ => (psiReal t - t) * f' t) volume a b ∧
    (∑ k ∈ Finset.Ioc (Nat.floor a) (Nat.floor b), ArithmeticFunction.vonMangoldt k * f (k : ℝ)) -
      (∫ t in a..b, f t) =
    (psiReal b - b) * f b - (psiReal a - a) * f a - ∫ t in a..b, (psiReal t - t) * f' t := by
  let S : Finset ℕ := Finset.Ioc (Nat.floor a) (Nat.floor b)
  have hmem_bounds : ∀ k ∈ S, a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk
    have hlt : a < (Nat.floor a : ℝ) + 1 := Nat.lt_floor_add_one a
    have hk1 : (Nat.floor a : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
    have hk2 : (k : ℝ) ≤ b := (Nat.le_floor_iff (by linarith)).mp h2
    exact ⟨by linarith, hk2⟩
  have hpsi_decomp : ∀ t ∈ Set.Icc a b,
      psiReal t = psiReal a + ∑ k ∈ S, if (k : ℝ) ≤ t then ArithmeticFunction.vonMangoldt k else 0 := by
    intro t ht
    have hfla : Nat.floor a ≤ Nat.floor t := Nat.floor_mono ht.1
    have hflb : Nat.floor t ≤ Nat.floor b := Nat.floor_mono ht.2
    have hsplit : Finset.range (Nat.floor t + 1) =
        Finset.range (Nat.floor a + 1) ∪ S.filter (fun k => (k : ℝ) ≤ t) := by
      ext k
      simp only [S, Finset.mem_range, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · intro hk
        by_cases hka : k ≤ Nat.floor a
        · exact Or.inl (by omega)
        · refine Or.inr ⟨⟨by omega, by omega⟩, ?_⟩
          exact (Nat.le_floor_iff (by linarith [ht.1])).mp (by omega)
      · rintro (h | ⟨⟨_, _⟩, hkt⟩)
        · omega
        · have : k ≤ Nat.floor t := (Nat.le_floor_iff (by linarith [ht.1])).mpr hkt
          omega
    have hdisj : Disjoint (Finset.range (Nat.floor a + 1)) (S.filter (fun k => (k : ℝ) ≤ t)) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      have := Finset.mem_range.mp h1
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
    unfold psiReal
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_filter]
  have hterm_int : ∀ k ∈ S,
      IntervalIntegrable (fun t : ℝ => (if (k : ℝ) ≤ t then ArithmeticFunction.vonMangoldt k else 0) * f' t) volume a b ∧
      (∫ t in a..b, (if (k : ℝ) ≤ t then ArithmeticFunction.vonMangoldt k else 0) * f' t) =
        ArithmeticFunction.vonMangoldt k * (f b - f (k : ℝ)) := by
    intro k hk
    obtain ⟨hka, hkb⟩ := hmem_bounds k hk
    have h1 := integral_indicator_mul hka hkb hint
    have hrew : (fun t : ℝ => (if (k : ℝ) ≤ t then ArithmeticFunction.vonMangoldt k else 0) * f' t) =
        fun t : ℝ => ArithmeticFunction.vonMangoldt k * (if (k : ℝ) ≤ t then f' t else 0) := by
      ext t
      split_ifs <;> ring
    rw [hrew]
    refine ⟨h1.1.const_mul _, ?_⟩
    rw [intervalIntegral.integral_const_mul, h1.2]
    congr 1
    have hint_kb : IntervalIntegrable f' volume (k : ℝ) b :=
      hint.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hab]; exact ⟨hka, hkb⟩))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hkb
      (hcont.mono (Set.Icc_subset_Icc_left hka))
      (fun t ht => hderiv t ⟨lt_of_le_of_lt hka ht.1, ht.2⟩)
      hint_kb
  have hfin_sum := intervalIntegral_finset_sum_loc S
    (fun k t => (if (k : ℝ) ≤ t then ArithmeticFunction.vonMangoldt k else 0) * f' t)
    (fun k hk => (hterm_int k hk).1)
  have hpsi_int : IntervalIntegrable (fun t : ℝ => psiReal t * f' t) volume a b := by
    have hsum_int : IntervalIntegrable
        (fun t : ℝ => psiReal a * f' t +
          ∑ k ∈ S, (if (k : ℝ) ≤ t then ArithmeticFunction.vonMangoldt k else 0) * f' t) volume a b :=
      (hint.const_mul (psiReal a)).add hfin_sum.1
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
        psiReal t * f' t = psiReal a * f' t +
          ∑ k ∈ S, (if (k : ℝ) ≤ t then ArithmeticFunction.vonMangoldt k else 0) * f' t := by
      refine Filter.Eventually.of_forall fun t hmem => ?_
      rw [Set.uIoc_of_le hab] at hmem
      rw [hpsi_decomp t ⟨hmem.1.le, hmem.2⟩, add_mul, Finset.sum_mul]
    rw [intervalIntegrable_iff] at hsum_int ⊢
    exact hsum_int.congr (by
      filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mpr hae] with t ht
      exact ht.symm)
  have hpsi_eq : (∫ t in a..b, psiReal t * f' t) =
      psiReal b * f b - psiReal a * f a - ∑ k ∈ S, ArithmeticFunction.vonMangoldt k * f (k : ℝ) := by
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
        psiReal t * f' t = psiReal a * f' t +
          ∑ k ∈ S, (if (k : ℝ) ≤ t then ArithmeticFunction.vonMangoldt k else 0) * f' t := by
      refine Filter.Eventually.of_forall fun t hmem => ?_
      rw [Set.uIoc_of_le hab] at hmem
      rw [hpsi_decomp t ⟨hmem.1.le, hmem.2⟩, add_mul, Finset.sum_mul]
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_add (hint.const_mul _) hfin_sum.1,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint,
      hfin_sum.2]
    have hsum_val : (∑ k ∈ S, ∫ t in a..b, (if (k : ℝ) ≤ t then ArithmeticFunction.vonMangoldt k else 0) * f' t) =
        (∑ k ∈ S, ArithmeticFunction.vonMangoldt k) * f b - ∑ k ∈ S, ArithmeticFunction.vonMangoldt k * f (k : ℝ) := by
      calc
        (∑ k ∈ S, ∫ t in a..b, (if (k : ℝ) ≤ t then ArithmeticFunction.vonMangoldt k else 0) * f' t)
            = ∑ k ∈ S, (ArithmeticFunction.vonMangoldt k * f b - ArithmeticFunction.vonMangoldt k * f (k : ℝ)) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [(hterm_int k hk).2, mul_sub]
        _ = (∑ k ∈ S, ArithmeticFunction.vonMangoldt k * f b) - ∑ k ∈ S, ArithmeticFunction.vonMangoldt k * f (k : ℝ) :=
              Finset.sum_sub_distrib _ _
        _ = (∑ k ∈ S, ArithmeticFunction.vonMangoldt k) * f b - ∑ k ∈ S, ArithmeticFunction.vonMangoldt k * f (k : ℝ) := by
              rw [Finset.sum_mul]
    rw [hsum_val]
    have hpsib : psiReal b = psiReal a + ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := by
      have h := hpsi_decomp b ⟨hab, le_rfl⟩
      rw [h]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      exact ite_eq_left_iff.mpr (fun hnot => absurd (hmem_bounds k hk).2 hnot)
    rw [hpsib]
    ring
  have hid_int : IntervalIntegrable (fun t : ℝ => t * f' t) volume a b := by
    have hcont_id : ContinuousOn (fun t : ℝ => t) (Set.uIcc a b) := continuousOn_id
    exact hint.continuousOn_mul hcont_id
  have hid_eq : (∫ t in a..b, t * f' t) = b * f b - a * f a - ∫ t in a..b, f t := by
    have hcont_prod : ContinuousOn (fun t : ℝ => t * f t) (Set.Icc a b) :=
      continuousOn_id.mul hcont
    have hderiv_prod : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s : ℝ => s * f s) (f t + t * f' t) t := by
      intro t ht
      have h := (hasDerivAt_id' t).mul (hderiv t ht)
      convert h using 1
      ring
    have hf_int : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc hab
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont_prod hderiv_prod (hf_int.add hid_int)
    rw [intervalIntegral.integral_add hf_int hid_int] at hFTC
    linarith
  have hsub_int : IntervalIntegrable (fun t : ℝ => (psiReal t - t) * f' t) volume a b := by
    have hrew : (fun t : ℝ => (psiReal t - t) * f' t) = fun t : ℝ => psiReal t * f' t - t * f' t := by
      ext t; ring
    rw [hrew]
    exact hpsi_int.sub hid_int
  refine ⟨hsub_int, ?_⟩
  have hsub_eq : (∫ t in a..b, (psiReal t - t) * f' t) =
      (∫ t in a..b, psiReal t * f' t) - (∫ t in a..b, t * f' t) := by
    have hrew : (fun t : ℝ => (psiReal t - t) * f' t) = fun t : ℝ => psiReal t * f' t - t * f' t := by
      ext t; ring
    rw [hrew]
    exact intervalIntegral.integral_sub hpsi_int hid_int
  rw [hsub_eq, hpsi_eq, hid_eq]
  ring

lemma abel_rho_error {C₁ y w A B : ℝ}
    (hC₁ : 1 ≤ C₁) (hpsi : ∀ t : ℝ, 1 ≤ t → |psiReal t - t| ≤ C₁ * t ^ (5 / 8 : ℝ))
    (hy : 3 ≤ y) (hw : 2 ≤ w)
    (hA : 1 ≤ A) (hAB : A ≤ B) (hBy : B ≤ y)
    (hη : 6 * Real.log (w + 6) / Real.log y ≤ 1 / 4) :
    |(∑ k ∈ Finset.Ioc (Nat.floor A) (Nat.floor B),
        ArithmeticFunction.vonMangoldt k * (rho (w - Real.log (k : ℝ) / Real.log y) / (k : ℝ))) -
      (∫ t in A..B, rho (w - Real.log t / Real.log y) / t)| ≤
      12 * C₁ * rho w := by
  have hy1 : 1 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos hy1
  let f : ℝ → ℝ := fun t => rho (w - Real.log t / Real.log y) / t
  let f' : ℝ → ℝ := fun t =>
    -rho (w - Real.log t / Real.log y) / t ^ 2 +
      rho (w - Real.log t / Real.log y - 1) / ((w - Real.log t / Real.log y) * t ^ 2 * Real.log y)
  have hv_ge1 : ∀ t ∈ Set.Icc A B, 1 ≤ w - Real.log t / Real.log y := by
    intro t ht
    have h1 : Real.log t / Real.log y ≤ 1 :=
      (div_le_one hly).mpr (Real.log_le_log (by linarith [ht.1]) (ht.2.trans hBy))
    linarith
  have hv_gt1 : ∀ t ∈ Set.Ioo A B, 1 < w - Real.log t / Real.log y := by
    intro t ht
    have h1 : Real.log t / Real.log y < 1 :=
      (div_lt_one hly).mpr (Real.log_lt_log (by linarith [ht.1]) (ht.2.trans_le hBy))
    linarith
  have hcont_f : ContinuousOn f (Set.Icc A B) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => by linarith [ht.1])
    refine rho_continuous.comp_continuousOn ?_
    exact continuousOn_const.sub ((Real.continuousOn_log.mono (fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])).div_const _)
  have hcont_f' : ContinuousOn f' (Set.Icc A B) := by
    have hlog_c : ContinuousOn (fun t : ℝ => w - Real.log t / Real.log y) (Set.Icc A B) :=
      continuousOn_const.sub ((Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])).div_const _)
    refine ContinuousOn.add ?_ ?_
    · exact (rho_continuous.comp_continuousOn hlog_c).neg.div (continuousOn_pow 2)
        (fun t ht => by change t ^ 2 ≠ 0; exact pow_ne_zero 2 (by linarith [ht.1]))
    · refine (rho_continuous.comp_continuousOn (hlog_c.sub continuousOn_const)).div ?_ ?_
      · exact (hlog_c.mul (continuousOn_pow 2)).mul continuousOn_const
      · intro t ht
        change (w - Real.log t / Real.log y) * t ^ 2 * Real.log y ≠ 0
        have hv1 := hv_ge1 t ht
        have ht0 : 0 < t := by linarith [ht.1]
        positivity
  have hderiv : ∀ t ∈ Set.Ioo A B, HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hv1 : 1 < w - Real.log t / Real.log y := hv_gt1 t ht
    have hlin : HasDerivAt (fun s : ℝ => w - Real.log s / Real.log y) (-1 / (t * Real.log y)) t := by
      have h1 := ((Real.hasDerivAt_log ht0.ne').div_const (Real.log y)).const_sub w
      have hval : -(t⁻¹ / Real.log y) = -1 / (t * Real.log y) := by field_simp [ht0.ne', hly.ne']
      rwa [hval] at h1
    have hnum : HasDerivAt (fun s : ℝ => rho (w - Real.log s / Real.log y))
        (-rho (w - Real.log t / Real.log y - 1) / (w - Real.log t / Real.log y) * (-1 / (t * Real.log y))) t :=
      (rho_hasDerivAt hv1).comp t hlin
    have hquot : HasDerivAt f
        ((-rho (w - Real.log t / Real.log y - 1) / (w - Real.log t / Real.log y) *
          (-1 / (t * Real.log y)) * t - rho (w - Real.log t / Real.log y) * 1) / t ^ 2) t :=
      hnum.div (hasDerivAt_id' t) ht0.ne'
    have hval : (-rho (w - Real.log t / Real.log y - 1) / (w - Real.log t / Real.log y) *
          (-1 / (t * Real.log y)) * t - rho (w - Real.log t / Real.log y) * 1) / t ^ 2 = f' t := by
      dsimp only [f']
      have hv_ne : w - Real.log t / Real.log y ≠ 0 := by linarith
      field_simp [ht0.ne', hly.ne', hv_ne]
      ring
    rwa [hval] at hquot
  have hint_f' : IntervalIntegrable f' volume A B := hcont_f'.intervalIntegrable_of_Icc hAB
  obtain ⟨hint_err, habel⟩ := abel_summation_psiReal hA hAB hcont_f hderiv hint_f'
  rw [habel]
  have hrho_t : ∀ t ∈ Set.Icc A B, rho (w - Real.log t / Real.log y) ≤ rho w * t ^ (1 / 4 : ℝ) := by
    intro t ht
    have ht1 : 1 ≤ t := hA.trans ht.1
    have hv0 : 0 ≤ w - Real.log t / Real.log y := by linarith [hv_ge1 t ht]
    have hvu : w - Real.log t / Real.log y ≤ w := by
      have : 0 ≤ Real.log t / Real.log y := div_nonneg (Real.log_nonneg ht1) hly.le
      linarith
    have h1 := rho_ratio_exp_bound hv0 hvu
    rw [max_eq_left (by linarith : 1 ≤ w)] at h1
    have hsub : w - (w - Real.log t / Real.log y) = Real.log t / Real.log y := by ring
    rw [hsub] at h1
    have hexp : Real.exp (6 * Real.log (w + 6) * (Real.log t / Real.log y)) ≤ t ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < t)]
      apply Real.exp_le_exp.mpr
      have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht1
      have heq : 6 * Real.log (w + 6) * (Real.log t / Real.log y) =
          (6 * Real.log (w + 6) / Real.log y) * Real.log t := by ring
      rw [heq, mul_comm (Real.log t)]
      exact mul_le_mul_of_nonneg_right hη hlogt
    exact h1.trans (mul_le_mul_of_nonneg_left hexp (rho_nonneg w))
  have hbd_end : ∀ t ∈ Set.Icc A B, |(psiReal t - t) * f t| ≤ C₁ * rho w := by
    intro t ht
    have ht1 : 1 ≤ t := hA.trans ht.1
    have ht0 : 0 < t := by linarith
    rw [abs_mul]
    have hf_abs : |f t| ≤ rho w * t ^ (-(3 / 4 : ℝ)) := by
      dsimp only [f]
      rw [abs_of_nonneg (div_nonneg (rho_nonneg _) ht0.le)]
      calc
        rho (w - Real.log t / Real.log y) / t ≤ (rho w * t ^ (1 / 4 : ℝ)) / t :=
          div_le_div_of_nonneg_right (hrho_t t ht) ht0.le
        _ = rho w * (t ^ (1 / 4 : ℝ) / t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = rho w * t ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_sub ht0]; norm_num
    have hpow : t ^ (5 / 8 : ℝ) * t ^ (-(3 / 4 : ℝ)) ≤ 1 := by
      rw [← Real.rpow_add ht0]
      exact Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
    calc
      |psiReal t - t| * |f t|
          ≤ (C₁ * t ^ (5 / 8 : ℝ)) * (rho w * t ^ (-(3 / 4 : ℝ))) :=
            mul_le_mul (hpsi t ht1) hf_abs (abs_nonneg _) (by positivity)
      _ = C₁ * rho w * (t ^ (5 / 8 : ℝ) * t ^ (-(3 / 4 : ℝ))) := by ring
      _ ≤ C₁ * rho w * 1 := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by linarith) (rho_nonneg w))
      _ = C₁ * rho w := mul_one _
  have hint_bound : |∫ t in A..B, (psiReal t - t) * f' t| ≤ 10 * C₁ * rho w := by
    have hpt : ∀ t ∈ Set.Icc A B,
        |(psiReal t - t) * f' t| ≤ (5 / 4 : ℝ) * C₁ * rho w * t ^ (-(9 / 8 : ℝ)) := by
      intro t ht
      have ht1 : 1 ≤ t := hA.trans ht.1
      have ht0 : 0 < t := by linarith
      have hv1 := hv_ge1 t ht
      have hvu : w - Real.log t / Real.log y ≤ w := by
        have : 0 ≤ Real.log t / Real.log y := div_nonneg (Real.log_nonneg ht1) hly.le
        linarith
      have hratio : rho (w - Real.log t / Real.log y - 1) / ((w - Real.log t / Real.log y) * Real.log y) ≤
          (1 / 4 : ℝ) * rho (w - Real.log t / Real.log y) := by
        have h1 := rho_log_deriv_bound hv1
        have hlog_le : Real.log ((w - Real.log t / Real.log y) + 6) ≤ Real.log (w + 6) :=
          Real.log_le_log (by linarith) (by linarith)
        have h2 : rho (w - Real.log t / Real.log y - 1) /
            ((w - Real.log t / Real.log y) * rho (w - Real.log t / Real.log y)) ≤ 6 * Real.log (w + 6) :=
          h1.trans (by linarith)
        have h3 : rho (w - Real.log t / Real.log y - 1) ≤
            6 * Real.log (w + 6) * ((w - Real.log t / Real.log y) * rho (w - Real.log t / Real.log y)) :=
          (div_le_iff₀ (mul_pos (by linarith) (rho_pos _))).mp h2
        rw [div_le_iff₀ (mul_pos (by linarith) hly)]
        have h4 : 6 * Real.log (w + 6) ≤ (1 / 4 : ℝ) * Real.log y := (div_le_iff₀ hly).mp hη
        calc
          rho (w - Real.log t / Real.log y - 1)
              ≤ 6 * Real.log (w + 6) * ((w - Real.log t / Real.log y) * rho (w - Real.log t / Real.log y)) := h3
          _ ≤ ((1 / 4 : ℝ) * Real.log y) * ((w - Real.log t / Real.log y) * rho (w - Real.log t / Real.log y)) :=
                mul_le_mul_of_nonneg_right h4 (mul_nonneg (by linarith) (rho_nonneg _))
          _ = (1 / 4 : ℝ) * rho (w - Real.log t / Real.log y) * ((w - Real.log t / Real.log y) * Real.log y) := by ring
      have hf'_abs : |f' t| ≤ (5 / 4 : ℝ) * rho w * t ^ (-(7 / 4 : ℝ)) := by
        dsimp only [f']
        have htri : |-rho (w - Real.log t / Real.log y) / t ^ 2 +
            rho (w - Real.log t / Real.log y - 1) / ((w - Real.log t / Real.log y) * t ^ 2 * Real.log y)| ≤
            rho (w - Real.log t / Real.log y) / t ^ 2 +
              rho (w - Real.log t / Real.log y - 1) / ((w - Real.log t / Real.log y) * t ^ 2 * Real.log y) := by
          have h1 := abs_add_le (-rho (w - Real.log t / Real.log y) / t ^ 2)
            (rho (w - Real.log t / Real.log y - 1) / ((w - Real.log t / Real.log y) * t ^ 2 * Real.log y))
          have ha1 : |-rho (w - Real.log t / Real.log y) / t ^ 2| = rho (w - Real.log t / Real.log y) / t ^ 2 := by
            rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg (rho_nonneg _) (sq_nonneg t))]
          have ha2 : |rho (w - Real.log t / Real.log y - 1) / ((w - Real.log t / Real.log y) * t ^ 2 * Real.log y)| =
              rho (w - Real.log t / Real.log y - 1) / ((w - Real.log t / Real.log y) * t ^ 2 * Real.log y) :=
            abs_of_nonneg (div_nonneg (rho_nonneg _) (by positivity))
          rwa [ha1, ha2] at h1
        have hrew2 : rho (w - Real.log t / Real.log y - 1) / ((w - Real.log t / Real.log y) * t ^ 2 * Real.log y) =
            (rho (w - Real.log t / Real.log y - 1) / ((w - Real.log t / Real.log y) * Real.log y)) / t ^ 2 := by
          rw [div_div, mul_right_comm]
        have hsum_le : rho (w - Real.log t / Real.log y) / t ^ 2 +
            rho (w - Real.log t / Real.log y - 1) / ((w - Real.log t / Real.log y) * t ^ 2 * Real.log y) ≤
            (5 / 4 : ℝ) * rho (w - Real.log t / Real.log y) / t ^ 2 := by
          rw [hrew2]
          have h54 : rho (w - Real.log t / Real.log y) / t ^ 2 +
              (1 / 4 : ℝ) * rho (w - Real.log t / Real.log y) / t ^ 2 =
              (5 / 4 : ℝ) * rho (w - Real.log t / Real.log y) / t ^ 2 := by ring
          have := div_le_div_of_nonneg_right hratio (sq_nonneg t)
          linarith only [this, h54]
        have hpow_eq : rho w * t ^ (1 / 4 : ℝ) / t ^ 2 = rho w * t ^ (-(7 / 4 : ℝ)) := by
          rw [show t ^ 2 = t ^ (2 : ℝ) by norm_cast, mul_div_assoc, ← Real.rpow_sub ht0]
          norm_num
        calc
          |f' t| ≤ (5 / 4 : ℝ) * rho (w - Real.log t / Real.log y) / t ^ 2 := htri.trans hsum_le
          _ ≤ (5 / 4 : ℝ) * (rho w * t ^ (1 / 4 : ℝ)) / t ^ 2 := by
                have := hrho_t t ht
                gcongr
          _ = (5 / 4 : ℝ) * (rho w * t ^ (1 / 4 : ℝ) / t ^ 2) := by ring
          _ = (5 / 4 : ℝ) * rho w * t ^ (-(7 / 4 : ℝ)) := by rw [hpow_eq]; ring
      rw [abs_mul]
      calc
        |psiReal t - t| * |f' t|
            ≤ (C₁ * t ^ (5 / 8 : ℝ)) * ((5 / 4 : ℝ) * rho w * t ^ (-(7 / 4 : ℝ))) :=
              mul_le_mul (hpsi t ht1) hf'_abs (abs_nonneg _) (by positivity)
        _ = (5 / 4 : ℝ) * C₁ * rho w * (t ^ (5 / 8 : ℝ) * t ^ (-(7 / 4 : ℝ))) := by ring
        _ = (5 / 4 : ℝ) * C₁ * rho w * t ^ (-(9 / 8 : ℝ)) := by
              rw [← Real.rpow_add ht0]; norm_num
    have hcont_rhs : ContinuousOn (fun t : ℝ => (5 / 4 : ℝ) * C₁ * rho w * t ^ (-(9 / 8 : ℝ))) (Set.Icc A B) :=
      continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1]))
    have h1 : |∫ t in A..B, (psiReal t - t) * f' t| ≤
        ∫ t in A..B, (5 / 4 : ℝ) * C₁ * rho w * t ^ (-(9 / 8 : ℝ)) := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hAB
        (Filter.Eventually.of_forall fun t ht => by
          rw [Real.norm_eq_abs]
          exact hpt t ⟨ht.1.le, ht.2⟩)
        (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) hAB)
      simpa only [Real.norm_eq_abs] using hnorm
    have h2 : (∫ t in A..B, (5 / 4 : ℝ) * C₁ * rho w * t ^ (-(9 / 8 : ℝ))) ≤ 10 * C₁ * rho w := by
      rw [intervalIntegral.integral_const_mul]
      have hint_pow : (∫ t in A..B, t ^ (-(9 / 8 : ℝ))) = 8 * (A ^ (-(1 / 8 : ℝ)) - B ^ (-(1 / 8 : ℝ))) := by
        let G : ℝ → ℝ := fun t => -8 * t ^ (-(1 / 8 : ℝ))
        have hd : ∀ t ∈ Set.uIcc A B, HasDerivAt G (t ^ (-(9 / 8 : ℝ))) t := by
          intro t ht
          rw [Set.uIcc_of_le hAB] at ht
          have ht0 : 0 < t := by linarith [ht.1]
          have h := (Real.hasDerivAt_rpow_const (p := -(1 / 8 : ℝ)) (Or.inl ht0.ne')).const_mul (-8)
          have hval : -8 * (-(1 / 8 : ℝ) * t ^ (-(1 / 8 : ℝ) - 1)) = t ^ (-(9 / 8 : ℝ)) := by
            have : -(1 / 8 : ℝ) - 1 = -(9 / 8 : ℝ) := by norm_num
            rw [this]
            ring
          rwa [hval] at h
        have hc : ContinuousOn (fun t : ℝ => t ^ (-(9 / 8 : ℝ))) (Set.uIcc A B) := by
          rw [Set.uIcc_of_le hAB]
          exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
        dsimp only [G]
        ring
      rw [hint_pow]
      have hA_le1 : A ^ (-(1 / 8 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA (by norm_num)
      have hB_nn : 0 ≤ B ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg (by linarith) _
      have hbr : 8 * (A ^ (-(1 / 8 : ℝ)) - B ^ (-(1 / 8 : ℝ))) ≤ 8 := by linarith
      have hnn : 0 ≤ (5 / 4 : ℝ) * C₁ * rho w := by
        have := rho_nonneg w
        positivity
      nlinarith
    exact h1.trans h2
  have hB_bd := hbd_end B ⟨hAB, le_rfl⟩
  have hA_bd := hbd_end A ⟨le_rfl, hAB⟩
  have htri1 := abs_sub ((psiReal B - B) * f B - (psiReal A - A) * f A) (∫ t in A..B, (psiReal t - t) * f' t)
  have htri2 := abs_sub ((psiReal B - B) * f B) ((psiReal A - A) * f A)
  linarith

lemma abel_inv_t_log_error {C₁ y x : ℝ}
    (hC₁ : 1 ≤ C₁) (hpsi : ∀ t : ℝ, 1 ≤ t → |psiReal t - t| ≤ C₁ * t ^ (5 / 8 : ℝ))
    (hy : 16 ≤ y) (hxy : y ≤ x) :
    |(∑ k ∈ Finset.Ioc (Nat.floor y) (Nat.floor x),
        ArithmeticFunction.vonMangoldt k * (1 / ((k : ℝ) * Real.log (k : ℝ)))) -
      Real.log (Real.log x / Real.log y)| ≤
      12 * C₁ / Real.log y := by
  have hy1 : 1 < y := by linarith
  have hx1 : 1 < x := by linarith
  have hly : 0 < Real.log y := Real.log_pos hy1
  have hlx : 0 < Real.log x := Real.log_pos hx1
  let f : ℝ → ℝ := fun t => 1 / (t * Real.log t)
  let f' : ℝ → ℝ := fun t => -(Real.log t + 1) / (t * Real.log t) ^ 2
  have hcont_f : ContinuousOn f (Set.Icc y x) := by
    refine continuousOn_const.div (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])) fun t ht => ?_
    change t * Real.log t ≠ 0
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have ht0 : 0 < t := by linarith [ht.1]
    exact mul_ne_zero ht0.ne' hlt.ne'
  have hcont_f' : ContinuousOn f' (Set.Icc y x) := by
    have hlogc : ContinuousOn Real.log (Set.Icc y x) := Real.continuousOn_log.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1]
    refine (hlogc.add continuousOn_const).neg.div ((continuousOn_id.mul hlogc).pow 2) fun t ht => ?_
    change (t * Real.log t) ^ 2 ≠ 0
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have ht0 : 0 < t := by linarith [ht.1]
    exact pow_ne_zero 2 (mul_ne_zero ht0.ne' hlt.ne')
  have hderiv : ∀ t ∈ Set.Ioo y x, HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hmul : HasDerivAt (fun s : ℝ => s * Real.log s) (Real.log t + 1) t := by
      have h : HasDerivAt (fun s : ℝ => s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
        (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0.ne')
      have hval : 1 * Real.log t + t * t⁻¹ = Real.log t + 1 := by field_simp [ht0.ne']
      rwa [hval] at h
    have hinv : HasDerivAt (fun s : ℝ => (s * Real.log s)⁻¹) (-(Real.log t + 1) / (t * Real.log t) ^ 2) t := by
      convert hmul.inv (mul_ne_zero ht0.ne' hlt.ne') using 1
    have hf_eq : f = fun s : ℝ => (s * Real.log s)⁻¹ := by ext s; simp [f, one_div]
    rw [hf_eq]
    exact hinv
  have hint_eq : (∫ t in y..x, f t) = Real.log (Real.log x / Real.log y) := by
    have hd : ∀ t ∈ Set.uIcc y x, HasDerivAt (fun s : ℝ => Real.log (Real.log s)) (f t) t := by
      intro t ht
      rw [Set.uIcc_of_le hxy] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have h : HasDerivAt (fun s : ℝ => Real.log (Real.log s)) ((Real.log t)⁻¹ * t⁻¹) t :=
        (Real.hasDerivAt_log hlt.ne').comp t (Real.hasDerivAt_log ht0.ne')
      have hval : (Real.log t)⁻¹ * t⁻¹ = f t := by dsimp only [f]; field_simp [ht0.ne', hlt.ne']
      rwa [hval] at h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_f.intervalIntegrable_of_Icc hxy),
      Real.log_div hlx.ne' hly.ne']
  obtain ⟨_, habel⟩ := abel_summation_psiReal (by linarith) hxy hcont_f hderiv (hcont_f'.intervalIntegrable_of_Icc hxy)
  rw [← hint_eq, habel]
  have hbd_end : ∀ t ∈ Set.Icc y x, |(psiReal t - t) * f t| ≤ C₁ / Real.log y := by
    intro t ht
    have ht1 : 1 ≤ t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith
    have hlt : Real.log y ≤ Real.log t := Real.log_le_log (by linarith) ht.1
    have hlt_pos : 0 < Real.log t := lt_of_lt_of_le hly hlt
    rw [abs_mul, abs_of_nonneg (show 0 ≤ f t by dsimp only [f]; positivity)]
    dsimp only [f]
    have hpow : t ^ (5 / 8 : ℝ) / t ≤ 1 := by
      rw [div_le_one ht0]
      exact (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (5 / 8 : ℝ) ≤ 1)).trans_eq (Real.rpow_one t)
    calc
      |psiReal t - t| * (1 / (t * Real.log t))
          ≤ (C₁ * t ^ (5 / 8 : ℝ)) * (1 / (t * Real.log y)) := by
            refine mul_le_mul (hpsi t ht1) ?_ (by positivity) (by positivity)
            exact one_div_le_one_div_of_le (mul_pos ht0 hly) (mul_le_mul_of_nonneg_left hlt ht0.le)
      _ = (C₁ / Real.log y) * (t ^ (5 / 8 : ℝ) / t) := by ring
      _ ≤ (C₁ / Real.log y) * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = C₁ / Real.log y := mul_one _
  have hint_bd : |∫ t in y..x, (psiReal t - t) * f' t| ≤ 10 * C₁ / Real.log y := by
    have hpt : ∀ t ∈ Set.Icc y x,
        |(psiReal t - t) * f' t| ≤ (2 * C₁ / Real.log y) * t ^ (-(11 / 8 : ℝ)) := by
      intro t ht
      have ht1 : 1 ≤ t := by linarith [ht.1]
      have ht0 : 0 < t := by linarith
      have hly1 : (1 : ℝ) ≤ Real.log y := by
        have he : Real.exp 1 ≤ y := by linarith [Real.exp_one_lt_d9]
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
      have hlt_ge : Real.log y ≤ Real.log t := Real.log_le_log (by linarith) ht.1
      have hlt1 : (1 : ℝ) ≤ Real.log t := hly1.trans hlt_ge
      have hf'_abs : |f' t| ≤ 2 / (t ^ 2 * Real.log y) := by
        dsimp only [f']
        rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
        have hnum : Real.log t + 1 ≤ 2 * Real.log t := by linarith
        calc
          (Real.log t + 1) / (t * Real.log t) ^ 2
              ≤ (2 * Real.log t) / (t ^ 2 * (Real.log t) ^ 2) := by
                rw [mul_pow]
                exact div_le_div_of_nonneg_right hnum (by positivity)
          _ = 2 / (t ^ 2 * Real.log t) := by
                have hlt0 : Real.log t ≠ 0 := by linarith
                field_simp [ht0.ne', hlt0]
          _ ≤ 2 / (t ^ 2 * Real.log y) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hlt_ge (sq_nonneg t))
      rw [abs_mul]
      have hpow_eq : t ^ (5 / 8 : ℝ) / t ^ 2 = t ^ (-(11 / 8 : ℝ)) := by
        rw [show t ^ 2 = t ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub ht0]; norm_num
      calc
        |psiReal t - t| * |f' t|
            ≤ (C₁ * t ^ (5 / 8 : ℝ)) * (2 / (t ^ 2 * Real.log y)) :=
              mul_le_mul (hpsi t ht1) hf'_abs (abs_nonneg _) (by positivity)
        _ = (2 * C₁ / Real.log y) * (t ^ (5 / 8 : ℝ) / t ^ 2) := by ring
        _ = (2 * C₁ / Real.log y) * t ^ (-(11 / 8 : ℝ)) := by rw [hpow_eq]
    have hcont_rhs : ContinuousOn (fun t : ℝ => (2 * C₁ / Real.log y) * t ^ (-(11 / 8 : ℝ))) (Set.Icc y x) :=
      continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1]))
    have h1 : |∫ t in y..x, (psiReal t - t) * f' t| ≤
        ∫ t in y..x, (2 * C₁ / Real.log y) * t ^ (-(11 / 8 : ℝ)) := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hxy
        (Filter.Eventually.of_forall fun t ht => by
          rw [Real.norm_eq_abs]
          exact hpt t ⟨ht.1.le, ht.2⟩)
        (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) hxy)
      simpa only [Real.norm_eq_abs] using hnorm
    have h2 : (∫ t in y..x, (2 * C₁ / Real.log y) * t ^ (-(11 / 8 : ℝ))) ≤ 10 * C₁ / Real.log y := by
      rw [intervalIntegral.integral_const_mul]
      have hint_pow : (∫ t in y..x, t ^ (-(11 / 8 : ℝ))) = (8 / 3 : ℝ) * (y ^ (-(3 / 8 : ℝ)) - x ^ (-(3 / 8 : ℝ))) := by
        let G : ℝ → ℝ := fun t => -(8 / 3 : ℝ) * t ^ (-(3 / 8 : ℝ))
        have hd : ∀ t ∈ Set.uIcc y x, HasDerivAt G (t ^ (-(11 / 8 : ℝ))) t := by
          intro t ht
          rw [Set.uIcc_of_le hxy] at ht
          have ht0 : 0 < t := by linarith [ht.1]
          have h := (Real.hasDerivAt_rpow_const (p := -(3 / 8 : ℝ)) (Or.inl ht0.ne')).const_mul (-(8 / 3 : ℝ))
          have hval : -(8 / 3 : ℝ) * (-(3 / 8 : ℝ) * t ^ (-(3 / 8 : ℝ) - 1)) = t ^ (-(11 / 8 : ℝ)) := by
            have : -(3 / 8 : ℝ) - 1 = -(11 / 8 : ℝ) := by norm_num
            rw [this]
            ring
          rwa [hval] at h
        have hc : ContinuousOn (fun t : ℝ => t ^ (-(11 / 8 : ℝ))) (Set.uIcc y x) := by
          rw [Set.uIcc_of_le hxy]
          exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
        dsimp only [G]
        ring
      rw [hint_pow]
      have hy_le1 : y ^ (-(3 / 8 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have hx_nn : 0 ≤ x ^ (-(3 / 8 : ℝ)) := Real.rpow_nonneg (by linarith) _
      have hbr : (8 / 3 : ℝ) * (y ^ (-(3 / 8 : ℝ)) - x ^ (-(3 / 8 : ℝ))) ≤ 5 := by linarith
      have hnn : 0 ≤ 2 * C₁ / Real.log y := by positivity
      have hmul := mul_le_mul_of_nonneg_left hbr hnn
      have h10 : 2 * C₁ / Real.log y * 5 = 10 * C₁ / Real.log y := by ring
      linarith only [hmul, h10]
    exact h1.trans h2
  have hx_bd := hbd_end x ⟨hxy, le_rfl⟩
  have hy_bd := hbd_end y ⟨le_rfl, hxy⟩
  have htri1 := abs_sub ((psiReal x - x) * f x - (psiReal y - y) * f y) (∫ t in y..x, (psiReal t - t) * f' t)
  have htri2 := abs_sub ((psiReal x - x) * f x) ((psiReal y - y) * f y)
  have h12 : C₁ / Real.log y + C₁ / Real.log y + 10 * C₁ / Real.log y = 12 * C₁ / Real.log y := by ring
  linarith only [htri1, htri2, hx_bd, hy_bd, hint_bd, h12]


end Conjectures.Goldbach.Hildebrand1986Aux
