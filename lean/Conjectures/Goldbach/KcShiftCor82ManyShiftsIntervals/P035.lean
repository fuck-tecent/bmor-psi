import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P007
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P008
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P006

/- Original component Conjectures.Goldbach.KcOmegaSatheTarget.TIMain.Core.
Source SHA256 6e29599d574dc82f2cd9376a9f9cd48931647bb9650fca604fcef693fb1ba042; Git blob ead9273ea9da5fbb10e93cb9bd4adb67d03f5804.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Rough Möbius sums `Σ_{n ≤ Y, (n, P) = 1} μ(n)/n` and `Σ μ(n) log n / n` (KOTM)
-/

namespace KcSatheTarget
namespace TIM

noncomputable section

open Finset
open scoped BigOperators Classical

/-- `M(Y) = Σ_{n ≤ Y} μ(n)/n` -/
def Mf (Y : ℕ) : ℝ := ∑ n ∈ Icc 1 Y, (ArithmeticFunction.moebius n : ℝ) / n

/-- `M_log(Y) = Σ_{n ≤ Y} μ(n) log n / n` -/
def Mlf (Y : ℕ) : ℝ := ∑ n ∈ Icc 1 Y, (ArithmeticFunction.moebius n : ℝ) * Real.log n / n

/-- `T_P(Y) = Σ_{n ≤ Y, (n,P)=1} μ(n)/n` -/
def TP (P : Finset ℕ) (Y : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 Y, (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) / n

/-- `T^log_P(Y) = Σ_{n ≤ Y, (n,P)=1} μ(n) log n / n` -/
def TlP (P : Finset ℕ) (Y : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 Y, (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) * Real.log n / n

lemma conv_sum (P : Finset ℕ) (Y : ℕ) (w : ℕ → ℝ) :
    ∑ n ∈ Icc 1 Y, (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) * w n =
      ∑ b ∈ Icc 1 Y, ∑ a ∈ Icc 1 (Y / b),
        (if b ∈ Nat.factoredNumbers P then (ArithmeticFunction.moebius a : ℝ) else 0) * w (b * a) := by
  have h1 : ∀ n ∈ Icc 1 Y, (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) * w n =
      ∑ b ∈ n.divisors, (if b ∈ Nat.factoredNumbers P then
        (ArithmeticFunction.moebius (n / b) : ℝ) else 0) * w (b * (n / b)) := by
    intro n hn
    rw [mem_Icc] at hn
    rw [mu_coP_eq P n (by omega), sum_mul]
    refine sum_congr rfl fun b hb => ?_
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb)]
  rw [sum_congr rfl h1]
  exact sum_divisors_swap (fun b a => (if b ∈ Nat.factoredNumbers P then
    (ArithmeticFunction.moebius a : ℝ) else 0) * w (b * a)) Y

lemma TP_eq (P : Finset ℕ) (Y : ℕ) :
    TP P Y = ∑ b ∈ Icc 1 Y, facW P 1 b * Mf (Y / b) := by
  have h := conv_sum P Y (fun n => 1 / (n:ℝ))
  have e : TP P Y = ∑ n ∈ Icc 1 Y,
      (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) * (1 / (n:ℝ)) :=
    sum_congr rfl fun n _ => by ring
  rw [e, h]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_Icc] at hb
  have hb0 : (b:ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  rw [facW_one_eq, Mf]
  split_ifs
  · rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_Icc] at ha
    have ha0 : (a:ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    push_cast
    field_simp
  · simp

lemma TlP_eq (P : Finset ℕ) (Y : ℕ) :
    TlP P Y = ∑ b ∈ Icc 1 Y, facW P 1 b * (Mlf (Y / b) + Real.log b * Mf (Y / b)) := by
  have h := conv_sum P Y (fun n => Real.log n / (n:ℝ))
  have e : TlP P Y = ∑ n ∈ Icc 1 Y,
      (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) * (Real.log n / (n:ℝ)) :=
    sum_congr rfl fun n _ => by ring
  rw [e, h]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_Icc] at hb
  have hb0 : (b:ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  rw [facW_one_eq, Mf, Mlf]
  split_ifs
  · rw [mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_Icc] at ha
    have ha0 : (a:ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    push_cast
    rw [Real.log_mul hb0 ha0]
    field_simp
    ring
  · simp

/-- a weighted sum split at `V` -/
lemma split_bound (P : Finset ℕ) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) (Y V : ℕ) (hV : 1 ≤ V)
    (g : ℕ → ℝ) (A B : ℝ) (hA : ∀ b, 1 ≤ b → b ≤ V → |g b| ≤ A) (hB : ∀ b, 1 ≤ b → b ≤ Y → |g b| ≤ B)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) :
    |∑ b ∈ Icc 1 Y, facW P 1 b * g b| ≤ A * PiP P 1 + B * ((V:ℝ) ^ (-σ) * PiP P (1 - σ)) := by
  have hV0 : (0:ℝ) < V := by exact_mod_cast hV
  rw [← sum_filter_add_sum_filter_not (Icc 1 Y) (fun b : ℕ => (V:ℝ) < b)]
  have h1 : |∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => (V:ℝ) < b), facW P 1 b * g b| ≤
      B * ((V:ℝ) ^ (-σ) * PiP P (1 - σ)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => (V:ℝ) < b), facW P 1 b * B :=
          sum_le_sum fun b hb => by
            have hb' := mem_Icc.mp (mem_filter.mp hb).1
            rw [abs_mul, abs_of_nonneg (facW_nonneg P 1 b)]
            exact mul_le_mul_of_nonneg_left (hB b hb'.1 hb'.2) (facW_nonneg P 1 b)
      _ = B * ∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => (V:ℝ) < b), facW P 1 b := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rankin_sum P σ V hσ hσ1 hV0 _) hB0
  have h2 : |∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => ¬ (V:ℝ) < b), facW P 1 b * g b| ≤
      A * PiP P 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => ¬ (V:ℝ) < b), facW P 1 b * A :=
          sum_le_sum fun b hb => by
            have hb' := mem_Icc.mp (mem_filter.mp hb).1
            have hbV : b ≤ V := by
              have := (mem_filter.mp hb).2; push Not at this; exact_mod_cast this
            rw [abs_mul, abs_of_nonneg (facW_nonneg P 1 b)]
            exact mul_le_mul_of_nonneg_left (hA b hb'.1 hbV) (facW_nonneg P 1 b)
      _ = A * ∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => ¬ (V:ℝ) < b), facW P 1 b := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_facW_le P 1 one_pos _) hA0
  exact (abs_add_le _ _).trans (by linarith)

lemma PiP_one_le (P : Finset ℕ) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) :
    PiP P 1 ≤ PiP P (1 - σ) := by
  refine hasSum_le (fun n => ?_) (hasSum_facW P 1 one_pos) (hasSum_facW P (1 - σ) (by linarith))
  unfold facW
  split_ifs with h
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ne_zero_of_mem_factoredNumbers h)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  · rfl

/-- **Core estimate** for the rough Möbius sums. -/
theorem core_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ (P : Finset ℕ) (σ : ℝ), 0 < σ → σ < 1 →
    ∀ (Y V : ℕ), 1 ≤ V → V * V ≤ Y →
      |TP P Y| ≤ K * ((V:ℝ) ^ (-(1:ℝ)/40) + (V:ℝ) ^ (-σ)) * PiP P (1 - σ) ∧
      |TlP P Y + PiP P 1| ≤
        K * (1 + Real.log Y) * ((V:ℝ) ^ (-(1:ℝ)/40) + (V:ℝ) ^ (-σ)) * PiP P (1 - σ) := by
  obtain ⟨K0, hK0, hmob⟩ := mob_bound
  refine ⟨K0 + 1, by linarith, fun P σ hσ hσ1 Y V hV hVY => ?_⟩
  have hY : 1 ≤ Y := le_trans (Nat.mul_le_mul hV hV) hVY
  have hV0 : (0:ℝ) < V := by exact_mod_cast hV
  have hPi0 := PiP_nonneg P (1 - σ) (by linarith)
  have hPi1 := PiP_one_le P σ hσ hσ1
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by exact_mod_cast hY)
  set c : ℝ := -(1:ℝ)/40
  -- bounds for `M` and `M_log` at `Y / b`
  have hq : ∀ b, 1 ≤ b → b ≤ Y → 1 ≤ Y / b := fun b hb hbY =>
    (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hqV : ∀ b, 1 ≤ b → b ≤ V → V ≤ Y / b := fun b hb hbV =>
    (Nat.le_div_iff_mul_le (by omega)).2 (le_trans (Nat.mul_le_mul_left V hbV) hVY)
  have hpowV : ∀ b, 1 ≤ b → b ≤ V → ((Y / b : ℕ) : ℝ) ^ c ≤ (V:ℝ) ^ c := fun b hb hbV =>
    Real.rpow_le_rpow_of_nonpos hV0 (by exact_mod_cast hqV b hb hbV) (by norm_num [c])
  have hpow1 : ∀ b, 1 ≤ b → b ≤ Y → ((Y / b : ℕ) : ℝ) ^ c ≤ 1 := fun b hb hbY =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq b hb hbY) (by norm_num [c])
  have hVc : 0 ≤ (V:ℝ) ^ c := by positivity
  have hVs : 0 ≤ (V:ℝ) ^ (-σ) := by positivity
  have hVc1 : (V:ℝ) ^ c ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hV) (by norm_num [c])
  constructor
  · rw [TP_eq]
    have := split_bound P σ hσ hσ1 Y V hV (fun b => Mf (Y / b)) (K0 * (V:ℝ) ^ c) K0
      (fun b hb hbV => ((hmob _ (hq b hb (le_trans hbV (le_trans (Nat.le_mul_self V) hVY)))).1).trans
        (mul_le_mul_of_nonneg_left (hpowV b hb hbV) hK0.le))
      (fun b hb hbY => ((hmob _ (hq b hb hbY)).1).trans
        (by have := hpow1 b hb hbY; nlinarith))
      (by positivity) hK0.le
    refine this.trans ?_
    have e1 : K0 * (V:ℝ) ^ c * PiP P 1 ≤ (K0 + 1) * (V:ℝ) ^ c * PiP P (1 - σ) := by
      have := mul_le_mul_of_nonneg_left hPi1 (by positivity : 0 ≤ K0 * (V:ℝ) ^ c)
      nlinarith [mul_nonneg hVc hPi0]
    have e2 : K0 * ((V:ℝ) ^ (-σ) * PiP P (1 - σ)) ≤ (K0 + 1) * (V:ℝ) ^ (-σ) * PiP P (1 - σ) := by
      nlinarith [mul_nonneg hVs hPi0]
    nlinarith
  · -- the logarithmic sum
    rw [TlP_eq]
    have hYsum := rankin_tail P σ hσ hσ1 Y hY
    have hsplit : ∑ b ∈ Icc 1 Y, facW P 1 b * (Mlf (Y / b) + Real.log b * Mf (Y / b)) + PiP P 1 =
        ∑ b ∈ Icc 1 Y, facW P 1 b * ((Mlf (Y / b) + 1) + Real.log b * Mf (Y / b)) +
          (PiP P 1 - ∑ b ∈ Icc 1 Y, facW P 1 b) := by
      have : ∑ b ∈ Icc 1 Y, facW P 1 b * ((Mlf (Y / b) + 1) + Real.log b * Mf (Y / b)) =
          ∑ b ∈ Icc 1 Y, facW P 1 b * (Mlf (Y / b) + Real.log b * Mf (Y / b)) +
            ∑ b ∈ Icc 1 Y, facW P 1 b := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [this]; ring
    rw [hsplit]
    have hlogb : ∀ b, 1 ≤ b → b ≤ Y → 0 ≤ Real.log b ∧ Real.log b ≤ Real.log Y := fun b hb hbY =>
      ⟨Real.log_nonneg (by exact_mod_cast hb),
        Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast hbY)⟩
    have hg : ∀ b, 1 ≤ b → b ≤ Y → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        |Mf (Y / b)| ≤ K0 * u → |Mlf (Y / b) + 1| ≤ K0 * u →
        |(Mlf (Y / b) + 1) + Real.log b * Mf (Y / b)| ≤ K0 * (1 + Real.log Y) * u := by
      intro b hb hbY u _ _ h1 h2
      obtain ⟨l0, l1⟩ := hlogb b hb hbY
      calc _ ≤ |Mlf (Y / b) + 1| + |Real.log b * Mf (Y / b)| := abs_add_le _ _
        _ ≤ K0 * u + Real.log Y * (K0 * u) := by
            rw [abs_mul, abs_of_nonneg l0]
            exact add_le_add h2 (mul_le_mul l1 h1 (abs_nonneg _) hlogY)
        _ = K0 * (1 + Real.log Y) * u := by ring
    have := split_bound P σ hσ hσ1 Y V hV (fun b => (Mlf (Y / b) + 1) + Real.log b * Mf (Y / b))
      (K0 * (1 + Real.log Y) * (V:ℝ) ^ c) (K0 * (1 + Real.log Y) * 1)
      (fun b hb hbV => by
        have hbY : b ≤ Y := le_trans hbV (le_trans (Nat.le_mul_self V) hVY)
        have hm := hmob _ (hq b hb hbY)
        refine hg b hb hbY _ hVc hVc1 (hm.1.trans ?_) (hm.2.trans ?_) <;>
          exact mul_le_mul_of_nonneg_left (hpowV b hb hbV) hK0.le)
      (fun b hb hbY => by
        have hm := hmob _ (hq b hb hbY)
        refine hg b hb hbY 1 zero_le_one le_rfl (hm.1.trans ?_) (hm.2.trans ?_) <;>
          exact mul_le_mul_of_nonneg_left (hpow1 b hb hbY) hK0.le)
      (by positivity) (by positivity)
    have hYs : (Y:ℝ) ^ (-σ) ≤ (V:ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hV0 (by exact_mod_cast le_trans (Nat.le_mul_self V) hVY)
        (by linarith)
    have htail : |PiP P 1 - ∑ b ∈ Icc 1 Y, facW P 1 b| ≤ (V:ℝ) ^ (-σ) * PiP P (1 - σ) := by
      rw [abs_of_nonneg hYsum.1]
      exact hYsum.2.trans (mul_le_mul_of_nonneg_right hYs hPi0)
    have hL1 : 1 ≤ 1 + Real.log Y := by linarith
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (K0 * (1 + Real.log Y) * (V:ℝ) ^ c * PiP P 1 +
            K0 * (1 + Real.log Y) * 1 * ((V:ℝ) ^ (-σ) * PiP P (1 - σ))) +
          (V:ℝ) ^ (-σ) * PiP P (1 - σ) := add_le_add this htail
      _ ≤ _ := by
          have a1 : K0 * (1 + Real.log Y) * (V:ℝ) ^ c * PiP P 1 ≤
              K0 * (1 + Real.log Y) * (V:ℝ) ^ c * PiP P (1 - σ) :=
            mul_le_mul_of_nonneg_left hPi1 (by positivity)
          have a2 : (V:ℝ) ^ (-σ) * PiP P (1 - σ) ≤
              (1 + Real.log Y) * ((V:ℝ) ^ (-σ) * PiP P (1 - σ)) := by
            nlinarith [mul_nonneg hVs hPi0]
          have a3 : 0 ≤ (1 + Real.log Y) * (V:ℝ) ^ c * PiP P (1 - σ) := by positivity
          nlinarith [mul_nonneg hVs hPi0]

end

end TIM
end KcSatheTarget

end SourcePart001

