import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set intervalIntegral

private lemma telescope16 (f : ℤ → ℝ) (l h : ℤ) (hl : l ≤ h) :
    (∑ k ∈ Finset.Icc l h, (f k - f (k-2))) =
      f h + f (h-1) - f (l-1) - f (l-2) := by
  obtain ⟨n, hn⟩ := Int.le.dest hl
  clear hl
  subst h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    have e : Finset.Icc l (l + (n:ℤ) + 1) =
        insert (l + n + 1) (Finset.Icc l (l + n)) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [e, Finset.sum_insert (by simp), ih,
      show l + (n:ℤ) + 1 - 2 = l + n - 1 by omega, add_sub_cancel_right]
    ring

theorem Conjectures.TriangleLogSaving.M02a1 :
∀ (a b : ℝ) (Φ Ψ w : ℝ → ℝ),
  a < b →
  ContDiff ℝ 1 Φ →
  StrictMonoOn Φ (Set.Icc a b) →
  (∀ u ∈ Set.Icc a b, Ψ (Φ u) = u) →
  (∀ y ∈ Set.Icc (Φ a) (Φ b), Φ (Ψ y) = y ∧ Ψ y ∈ Set.Icc a b) →
  ContinuousOn w (Set.Icc a b) →
  (∀ u ∈ Set.Icc a b, 0 ≤ w u) →
  let Kmin : ℤ := ⌊(Φ a - Real.pi / 2) / Real.pi⌋ - 2
  let Kmax : ℤ := ⌈(Φ b + 2 * Real.pi - Real.pi / 2) / Real.pi⌉ + 2
  let N : ℝ → ℝ := fun θ0 =>
    ∑ k ∈ (Finset.Icc Kmin Kmax).filter
      (fun k : ℤ => Φ a ≤ Real.pi / 2 + (k : ℝ) * Real.pi - θ0 ∧
                    Real.pi / 2 + (k : ℝ) * Real.pi - θ0 ≤ Φ b),
      w (Ψ (Real.pi / 2 + (k : ℝ) * Real.pi - θ0))
  (1 / (2 * Real.pi)) * (∫ θ0 in (0 : ℝ)..(2 * Real.pi), N θ0) =
    (1 / Real.pi) * (∫ u in a..b, w u * |deriv Φ u|) := by
  intro a b Φ Ψ w hab hd hm left right hw _ l h N
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hp := Real.pi_pos
  have hab' := hm ha hb hab
  let g := fun y => w (Ψ y)
  let f := (Icc (Φ a) (Φ b)).indicator g
  have im : Φ '' Icc a b = Icc (Φ a) (Φ b) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hm.monotoneOn ha hx hx.1, hm.monotoneOn hx hb hx.2⟩
    · intro hy
      exact ⟨Ψ y, (right y hy).2, (right y hy).1⟩
  have der : ∀ x ∈ Icc a b, HasDerivWithinAt Φ (deriv Φ x) (Icc a b) x :=
    fun x _ => ((hd.differentiable one_ne_zero x).hasDerivAt).hasDerivWithinAt
  have eq : EqOn (fun x => |deriv Φ x| • g (Φ x)) (fun x => w x * |deriv Φ x|) (Icc a b) := by
    intro x hx
    simp [g, left x hx, mul_comm]
  have fi : Integrable f := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    rw [← im, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc der hm.injOn]
    exact (hw.mul (hd.continuous_deriv le_rfl).abs.continuousOn).integrableOn_Icc.congr_fun
      eq.symm measurableSet_Icc
  have full (u v : ℝ) (hu : u ≤ Φ a) (hv : Φ b ≤ v) :
      (∫ x in u..v, f x) = ∫ x in a..b, w x * |deriv Φ x| := by
    rw [integral_of_le (hu.trans (hab'.le.trans hv)), ← integral_Icc_eq_integral_Ioc,
      integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
    unfold f
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr (Icc_subset_Icc hu hv),
      ← im, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc der hm.injOn]
    exact setIntegral_congr_fun measurableSet_Icc eq
  let c := fun k : ℤ => Real.pi / 2 + (k:ℝ) * Real.pi
  let P := fun k : ℤ => ∫ x in (0:ℝ)..c k, f x
  have pd (i j : ℤ) : P i - P j = ∫ x in c j..c i, f x := by
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact
      (integral_add_adjacent_intervals fi.intervalIntegrable fi.intervalIntegrable).symm)
  have low : c (l-1) ≤ Φ a ∧ c (l-2) ≤ Φ a ∧ c l ≤ Φ a := by
    have e := (le_div_iff₀ hp).mp (Int.floor_le ((Φ a - Real.pi / 2) / Real.pi))
    unfold c l
    push_cast
    constructor <;> [skip; constructor] <;> linarith
  have high : Φ b ≤ c (h-1) ∧ Φ b ≤ c h := by
    have e := (div_le_iff₀ hp).mp (Int.le_ceil ((Φ b + 2 * Real.pi - Real.pi / 2) / Real.pi))
    unfold c h
    push_cast
    constructor <;> linarith
  have lh : l ≤ h := by
    have e := low.2.2.trans (hab'.le.trans high.2)
    unfold c at e
    exact_mod_cast (le_of_mul_le_mul_right (le_of_add_le_add_left e) hp)
  have ne : N = fun t => ∑ k ∈ Finset.Icc l h, f (c k - t) := by
    funext t
    simp only [N, Finset.sum_filter, f, indicator, mem_Icc, g, c]
  have it (k : ℤ) (_ : k ∈ Finset.Icc l h) :
      IntervalIntegrable (fun t => f (c k - t)) volume 0 (2 * Real.pi) := by
    simpa using (fi.intervalIntegrable (a := c k) (b := c k - 2 * Real.pi)).comp_sub_left (c k)
  have term (k : ℤ) : (∫ t in (0:ℝ)..2 * Real.pi, f (c k - t)) = P k - P (k-2) := by
    rw [integral_comp_sub_left, sub_zero, pd,
      show c (k-2) = c k - 2 * Real.pi by unfold c; push_cast; ring]
  rw [ne, intervalIntegral.integral_finsetSum (f := fun k t => f (c k - t)) it]
  simp_rw [term]
  rw [telescope16 P l h lh, show P h + P (h-1) - P (l-1) - P (l-2) =
    (P h - P (l-1)) + (P (h-1) - P (l-2)) by ring,
    pd, pd, full _ _ low.1 high.2, full _ _ low.2.1 high.1]
  ring

