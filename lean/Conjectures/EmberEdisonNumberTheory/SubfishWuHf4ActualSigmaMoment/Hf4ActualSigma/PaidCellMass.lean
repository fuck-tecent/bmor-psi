import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.Support

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
Based on subfish-zhou/goldbach-lean, including the Wu Hf4 constructive certificate candidate.
Adapted for Goldbach Proofs.
-/

noncomputable section
namespace WuHf4Actual
open Real Set MeasureTheory Compact
open scoped Interval

def Cubic.primitive (p : Cubic) (m h t : ℝ) : ℝ :=
  h * (p.a * ((t - m) / h) + p.b * ((t - m) / h) ^ 2 / 2 +
    p.c * ((t - m) / h) ^ 3 / 3 + p.d * ((t - m) / h) ^ 4 / 4)

theorem Cubic.primitive_deriv (p : Cubic) (m h t : ℝ) (hh : h ≠ 0) :
    HasDerivAt (p.primitive m h) (p.eval ((t - m) / h)) t := by
  have hy := ((hasDerivAt_id t).sub_const m).div_const h
  convert ((((hy.const_mul p.a).add ((hy.pow 2).const_mul p.b |>.div_const 2)).add
    ((hy.pow 3).const_mul p.c |>.div_const 3)).add
    ((hy.pow 4).const_mul p.d |>.div_const 4)).const_mul h using 1 <;>
    first | rfl | (simp only [Cubic.eval, id_eq]; norm_num; field_simp [hh])

theorem Cubic.integral (p : Cubic) (m h : ℝ) (hh : 0 < h) :
    (∫ t in (m - h)..(m + h), p.eval ((t - m) / h)) = 2 * h * (p.a + p.c / 3) := by
  have hc : Continuous (fun t => p.eval ((t - m) / h)) := by
    unfold Cubic.eval
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => p.primitive_deriv m h t hh.ne') (hc.intervalIntegrable _ _)]
  unfold Cubic.primitive
  field_simp
  ring

theorem compactKernel_continuousOn : ContinuousOn Compact.compactKernel (Icc 1 3) := by
  have hk : ContinuousOn KernelData.kernel (Icc 1 3) := by
    intro t ht
    exact (KernelData.kernel_continuousAt ht).continuousWithinAt
  exact hk.congr (fun t ht => Compact.compactKernel_eq_kernel ht)

def compactPrimitive (x : ℝ) : ℝ := ∫ t in (1 : ℝ)..x, Compact.compactKernel t

def endpointCellMass (a b : ℝ) : ℝ := compactPrimitive b - compactPrimitive a

theorem compactKernel_intervalIntegrable {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 3) : IntervalIntegrable Compact.compactKernel volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact compactKernel_continuousOn.mono (Icc_subset_Icc ha hb)

theorem endpointCellMass_eq_integral {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 3) : endpointCellMass a b = ∫ t in a..b, Compact.compactKernel t := by
  have h1 := compactKernel_intervalIntegrable (a := (1 : ℝ)) (b := a)
    le_rfl ha (hab.trans hb)
  have h2 := compactKernel_intervalIntegrable ha hab hb
  have h := intervalIntegral.integral_add_adjacent_intervals h1 h2
  unfold endpointCellMass compactPrimitive
  linarith only [h]

theorem endpoint_compact_model {m h : ℝ} {p : Cubic} {e : ℝ}
    (hh : 0 < h) (ha : 1 ≤ m - h) (hb : m + h ≤ 3)
    (hm : Model (fun x => Compact.compactKernel (m + h * x)) p e) :
    2 * h * (p.a + p.c / 3 - e) ≤ endpointCellMass (m - h) (m + h) ∧
    endpointCellMass (m - h) (m + h) ≤ 2 * h * (p.a + p.c / 3 + e) := by
  rw [endpointCellMass_eq_integral ha (by linarith) hb]
  have hab : m - h ≤ m + h := by linarith
  have hi := compactKernel_intervalIntegrable ha hab hb
  have hc : Continuous (fun t => p.eval ((t - m) / h)) := by
    unfold Cubic.eval
    fun_prop
  have hbound (t : ℝ) (ht : t ∈ Icc (m - h) (m + h)) :
      p.eval ((t - m) / h) - e ≤ Compact.compactKernel t ∧
      Compact.compactKernel t ≤ p.eval ((t - m) / h) + e := by
    have hx : |(t - m) / h| ≤ 1 := by
      apply abs_le.mpr
      constructor
      · apply (le_div_iff₀ hh).mpr
        linarith only [ht.1]
      · apply (div_le_iff₀ hh).mpr
        linarith only [ht.2]
    have he : m + h * ((t - m) / h) = t := by field_simp; ring
    have hp := hm ((t - m) / h) hx
    dsimp only at hp
    rw [he] at hp
    obtain ⟨hl, hu⟩ := abs_le.mp hp
    constructor <;> linarith only [hl, hu]
  have hlo := intervalIntegral.integral_mono_on hab
    ((hc.sub continuous_const).intervalIntegrable _ _) hi (fun t ht => (hbound t ht).1)
  have hup := intervalIntegral.integral_mono_on hab hi
    ((hc.add continuous_const).intervalIntegrable _ _) (fun t ht => (hbound t ht).2)
  simp only [Pi.sub_apply, Pi.add_apply] at hlo hup
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    p.integral m h hh, intervalIntegral.integral_const] at hlo
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) intervalIntegrable_const,
    p.integral m h hh, intervalIntegral.integral_const] at hup
  simp only [smul_eq_mul] at hlo hup
  constructor <;> linarith only [hlo, hup]

end WuHf4Actual
