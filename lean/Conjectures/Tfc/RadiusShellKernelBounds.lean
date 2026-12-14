import Mathlib

open MeasureTheory Set Filter
noncomputable section

namespace RadiusShell

def g (t s : ℝ) : ℝ :=
  if t = 0 then (Real.pi * s ^ 2)⁻¹ else
    Real.log ((s + t) / (s - t)) / (2 * Real.pi * s * t)

def gTerm (t s : ℝ) (n : ℕ) : ℝ :=
  (t / s) ^ (2 * n) / ((2 * (n : ℝ) + 1) * (Real.pi * s ^ 2))

theorem g_hasSum (t s : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) (hs : 1 ≤ s) :
    HasSum (gTerm t s) (g t s) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have ht0 := ht.1
  have hts := ht.2.trans_le hs
  by_cases hz : t = 0
  · subst t
    rw [show g 0 s = gTerm 0 s 0 by simp [g,gTerm]]
    apply hasSum_single 0
    intro n hn
    simp [gTerm, zero_pow (Nat.mul_ne_zero (by decide : 2 ≠ 0) hn)]
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hz)
  have hlt : t / s < 1 := (div_lt_one hs0).mpr hts
  have habs : |t / s| < 1 := by rw [abs_of_pos (div_pos htpos hs0)]; exact hlt
  have hlog : Real.log ((s+t)/(s-t)) =
      Real.log (1+t/s) - Real.log (1-t/s) := by
    rw [← Real.log_div (by positivity : 1+t/s ≠ 0) (sub_pos.mpr hlt).ne']
    congr 1
    have hsp := sub_pos.mpr hts
    field_simp
  rw [g, ite_eq_right hz, hlog]
  convert (Real.hasSum_log_sub_log_of_abs_lt_one habs).div_const (2 * Real.pi * s * t) using 1
  funext n
  dsimp only [gTerm]
  rw [pow_succ (t / s) (2*n)]
  generalize (t / s) ^ (2 * n) = z
  field_simp

theorem g_mono (s : ℝ) (hs : 1 ≤ s) :
    MonotoneOn (fun t => g t s) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hx0 := hx.1
  apply hasSum_le _ (g_hasSum x s hx hs) (g_hasSum y s hy hs)
  intro n
  unfold gTerm
  gcongr

theorem g_anti (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) : AntitoneOn (g t) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have ht0 := ht.1
  apply hasSum_le _ (g_hasSum t y ht hy) (g_hasSum t x ht hx)
  intro n
  unfold gTerm
  gcongr

theorem g_nonneg (t s : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) (hs : 1 ≤ s) : 0 ≤ g t s := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have ht0 := ht.1
  apply hasSum_le _ hasSum_zero (g_hasSum t s ht hs)
  intro n
  unfold gTerm
  positivity

end RadiusShell

namespace Dot012

open MeasureTheory

theorem moments {b U : ℝ} {ν : Measure ℝ} {Y : ℝ → ℝ}
    (hν : ν Set.univ = 1) (hY : Measurable Y)
    (hs : ∀ᵐ s ∂ν, s ∈ Set.Icc (1 : ℝ) b ∧ Real.rpow 5 (1 / 4 : ℝ) ≤ Y s ∧
      Y s ^ 2 ≤ U) :
    5 ≤ (∫ s, Y s ^ 4 ∂ν) ∧
    ((∫ s, Y s ^ 4 ∂ν) + Real.sqrt 5 * U) / (Real.sqrt 5 + U) ≤ (∫ s, Y s ^ 2 ∂ν) ∧
    (∫ s, Y s ^ 2 ∂ν) ≤ Real.sqrt (∫ s, Y s ^ 4 ∂ν) ∧
    Integrable (fun s => Y s ^ 2) ν ∧ Integrable (fun s => Y s ^ 4) ν ∧
    Real.sqrt 5 ≤ U := by
  let _ : IsProbabilityMeasure ν := ⟨hν⟩
  have hs2 : ∀ᵐ s ∂ν, Real.sqrt 5 ≤ Y s ^ 2 ∧ Y s ^ 2 ≤ U := by
    filter_upwards [hs] with s h
    refine ⟨?_, h.2.2⟩
    calc
      Real.sqrt 5 = ((5 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_eq_rpow]
        norm_num
      _ ≤ Y s ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) (1 / 4 : ℝ)) h.2.1 2
  obtain ⟨s₀, hs₀⟩ := hs2.exists
  have hU : Real.sqrt 5 ≤ U := hs₀.1.trans hs₀.2
  have hi2 : Integrable (fun s => Y s ^ 2) ν := by
    apply (integrable_const U).mono' (by fun_prop)
    filter_upwards [hs2] with s h
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Y s))] using h.2
  have hi4 : Integrable (fun s => Y s ^ 4) ν := by
    apply (integrable_const (U ^ 2)).mono' (by fun_prop)
    filter_upwards [hs2] with s h
    change ‖Y s ^ 4‖ ≤ U ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Y s ^ 4)]
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg (Y s)) h.2 2
  have ic (c : ℝ) : (∫ _s : ℝ, c ∂ν) = c := by
    simp [integral_const]
  refine ⟨?_, ?_, ?_, hi2, hi4, hU⟩
  · rw [← ic 5]
    apply integral_mono_ae (integrable_const _) hi4
    filter_upwards [hs2] with s h
    change (5 : ℝ) ≤ Y s ^ 4
    have ht := pow_le_pow_left₀ (Real.sqrt_nonneg 5) h.1 2
    rw [Real.sq_sqrt (by norm_num), ← pow_mul] at ht
    exact ht
  · have hden : 0 < Real.sqrt 5 + U :=
      by linarith [Real.sqrt_pos.2 (by norm_num : (0:ℝ)<5)]
    apply (div_le_iff₀ hden).mpr
    rw [mul_comm (∫ s, Y s ^ 2 ∂ν), ← integral_const_mul,
      ← ic (Real.sqrt 5 * U), ← integral_add hi4 (integrable_const _)]
    apply integral_mono_ae (hi4.add (integrable_const _)) (hi2.const_mul _)
    filter_upwards [hs2] with s h
    change Y s ^ 4 + Real.sqrt 5 * U ≤ (Real.sqrt 5 + U) * Y s ^ 2
    linarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]
  · let m := ∫ s, Y s ^ 2 ∂ν
    have hcomp : (∫ s, 2*m * Y s ^ 2 ∂ν) ≤ (∫ s, Y s ^ 4 + m ^ 2 ∂ν) := by
      apply integral_mono_ae (hi2.const_mul (2*m)) (hi4.add (integrable_const _))
      filter_upwards with s
      change 2*m * Y s ^ 2 ≤ Y s ^ 4 + m ^ 2
      linarith only [sq_nonneg (Y s ^ 2 - m)]
    rw [integral_const_mul, integral_add hi4 (integrable_const _), ic] at hcomp
    apply Real.le_sqrt_of_sq_le
    change m ^ 2 ≤ _
    change 2*m*m ≤ _ + m ^ 2 at hcomp
    linarith only [hcomp]

end Dot012

namespace DotRad
open MeasureTheory

theorem shellJoint {Y : ℝ → ℝ} (hY : Measurable Y) :
    Measurable (fun p : ℝ × ℝ =>
      Y p.2 ^ 2 * Real.log ((p.2+p.1)/(p.2-p.1)) / (Real.pi*p.2)) := by
  fun_prop

theorem shellMeas (ν : Measure ℝ) [SFinite ν] {Y : ℝ → ℝ} (hY : Measurable Y) :
    StronglyMeasurable (fun t => ∫ s, Y s ^ 2 * Real.log ((s+t)/(s-t)) / (Real.pi*s) ∂ν) :=
  (shellJoint hY).stronglyMeasurable.integral_prod_right'

theorem shellInt {b U t : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] {Y : ℝ → ℝ}
    (hY : Measurable Y)
    (hs : ∀ᵐ s ∂ν, s ∈ Set.Icc (1:ℝ) b ∧ Real.rpow 5 (1/4 : ℝ) ≤ Y s ∧ Y s ^ 2 ≤ U)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Integrable (fun s => Y s ^ 2 * Real.log ((s+t)/(s-t)) / (Real.pi*s)) ν := by
  have hm : Measurable (fun s => Y s ^ 2 * Real.log ((s+t)/(s-t)) / (Real.pi*s)) := by
    fun_prop
  refine (integrable_const (μ := ν) (U * Real.log ((b+t)/(1-t)) / Real.pi)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [hs] with s h
  have hp := ht.1
  have hm1 : 0 < 1-t := sub_pos.mpr ht.2
  have hs1 := h.1.1
  have hs2 := h.1.2
  have hU := h.2.2
  have hsp : 0 < s := zero_lt_one.trans_le hs1
  have hst : 0 < s-t := sub_pos.mpr (ht.2.trans_le hs1)
  have hlog : 0 ≤ Real.log ((s+t)/(s-t)) :=
    Real.log_nonneg ((one_le_div hst).mpr (by linarith))
  have hlog2 : Real.log ((s+t)/(s-t)) ≤ Real.log ((b+t)/(1-t)) := by
    apply Real.log_le_log (by positivity)
    exact div_le_div₀ (by linarith) (add_le_add_left hs2 t) hm1 (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hU0 := (sq_nonneg (Y s)).trans hU
  have hlog0 := hlog.trans hlog2
  apply div_le_div₀ (by positivity) (mul_le_mul hU hlog2 hlog hU0) Real.pi_pos
  simpa using mul_le_mul_of_nonneg_left hs1 Real.pi_pos.le

end DotRad

theorem logMajorant (c : ℝ) :
    MemLp (fun t : ℝ => c * Real.log (2 / (1 - t)) / Real.pi) 2
      ((volume : Measure ℝ).restrict (Set.Ioo 0 1)) := by
  have hr : Integrable (fun t : ℝ => (1 - t) ^ (-(1/2) : ℝ))
      ((volume : Measure ℝ).restrict (Set.Ioo 0 1)) := by
    have hp := (intervalIntegral.intervalIntegrable_rpow'
      (a := 1) (b := 0) (by norm_num : (-1 : ℝ) < -(1/2))).comp_sub_left 1
    norm_num only [sub_self, sub_zero] at hp
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hp
  have hlog : MemLp (fun t : ℝ => Real.log (2 / (1 - t))) 2
      ((volume : Measure ℝ).restrict (Set.Ioo 0 1)) := by
    have hmeas : Measurable (fun t : ℝ => Real.log (2 / (1 - t))) := by fun_prop
    refine (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 ?_
    refine (hr.const_mul (16 * (2 : ℝ) ^ (1 / 2 : ℝ))).mono'
      (hmeas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hpos : 0 < 1 - t := sub_pos.mpr ht.2
    have hu : 0 < 2 / (1 - t) := by positivity
    have hnn : 0 ≤ Real.log (2 / (1 - t)) :=
      Real.log_nonneg ((le_div_iff₀ hpos).2 (by linarith [ht.1]))
    have hlogle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (1/4 : ℝ))
    rw [Real.log_rpow hu] at hlogle
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (4 * (2 / (1 - t)) ^ (1/4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hnn (by linarith) _
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hu.le,
          show (1/4 : ℝ) * ((2 : ℕ) : ℝ) = 1/2 by norm_num,
          Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) hpos.le, Real.rpow_neg hpos.le]
        ring
  simpa only [div_eq_mul_inv] using (hlog.const_mul c).mul_const Real.pi⁻¹

end

open MeasureTheory Set Filter
noncomputable section
namespace DotShell

def K (ν : Measure ℝ) (Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s, Y s ^ 2 * Real.log ((s + t) / (s - t)) / (Real.pi * s) ∂ν

theorem compareKernel {ν : Measure ℝ} {Y : ℝ → ℝ} {b t β m : ℝ}
    (hb : 1 ≤ b) (ht : t ∈ Ioo (0:ℝ) 1)
    (hs : ∀ᵐ s ∂ν, s ∈ Icc (1:ℝ) b)
    (hy : Integrable (fun s => Y s ^ 2) ν)
    (hi : Integrable (fun s => Y s ^ 2 * Real.log ((s+t)/(s-t)) / (Real.pi*s)) ν)
    (hlo : m ≤ ∫ s, Y s ^ 2 ∂ν)
    (hhi : (∫ s, Y s ^ 2 ∂ν) ≤ Real.sqrt β)
    (g : ℝ → ℝ)
    (hg : ∀ s, g s = Real.log ((s + t) / (s - t)) / (2 * Real.pi * s * t))
    (hanti : AntitoneOn g (Ici 1))
    (hpos : ∀ s, 1 ≤ s → 0 ≤ g s) :
    m * g b ≤ K ν Y t / (2*t) ∧
    K ν Y t / (2*t) ≤ Real.sqrt β * g 1 ∧
    0 ≤ K ν Y t ∧ K ν Y t ≤ Real.sqrt β * Real.log (2 / (1 - t)) / Real.pi := by
  have ht0 := ht.1
  have ht1 := ht.2
  have h2t : 0 < 2*t := by positivity
  have hπ := Real.pi_pos
  let J := fun s => Y s ^ 2 * Real.log ((s+t)/(s-t)) / (Real.pi*s) / (2*t)
  have hj (s : ℝ) : J s = Y s ^ 2 * g s := by
    rw [hg]
    dsimp [J]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hjint : Integrable J ν := hi.div_const (2*t)
  have hjeq : (∫ s, J s ∂ν) = K ν Y t / (2*t) :=
    integral_div (2*t) (fun s => Y s ^ 2 * Real.log ((s+t)/(s-t)) / (Real.pi*s))
  have hlow : (∫ s, Y s ^ 2 ∂ν) * g b ≤ K ν Y t / (2*t) := by
    rw [← hjeq, ← integral_mul_const]
    apply integral_mono_ae (hy.mul_const _) hjint
    filter_upwards [hs] with s h
    change Y s ^ 2 * g b ≤ J s
    rw [hj]
    exact mul_le_mul_of_nonneg_left (hanti h.1 hb h.2) (sq_nonneg _)
  have hupp : K ν Y t / (2*t) ≤ (∫ s, Y s ^ 2 ∂ν) * g 1 := by
    rw [← hjeq, ← integral_mul_const]
    apply integral_mono_ae hjint (hy.mul_const _)
    filter_upwards [hs] with s h
    change J s ≤ Y s ^ 2 * g 1
    rw [hj]
    exact mul_le_mul_of_nonneg_left (hanti (show (1:ℝ) ∈ Ici 1 by simp) h.1 h.1) (sq_nonneg _)
  have hu := hupp.trans (mul_le_mul_of_nonneg_right hhi (hpos 1 le_rfl))
  refine ⟨(mul_le_mul_of_nonneg_right hlo (hpos b hb)).trans hlow, hu, ?_, ?_⟩
  · have nonneg : 0 ≤ (∫ s, Y s ^ 2 ∂ν) := integral_nonneg fun _ => sq_nonneg _
    have h := (mul_nonneg nonneg (hpos b hb)).trans hlow
    simpa only [zero_mul] using (le_div_iff₀ h2t).mp h
  · have hr : 0 < 1-t := by linarith
    have hlog : Real.log ((1+t)/(1-t)) ≤ Real.log (2/(1-t)) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hr.le)
    calc
      _ ≤ Real.sqrt β * g 1 * (2*t) := (div_le_iff₀ h2t).mp hu
      _ = Real.sqrt β * Real.log ((1+t)/(1-t)) / Real.pi := by
        rw [hg]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)) hπ.le

end DotShell
end

theorem Conjectures.Tfc.RadiusShellKernelBounds : (by
    classical
    exact
      ∀ (b U : ℝ) (ν : MeasureTheory.Measure ℝ) (Y : ℝ → ℝ),
        let I := Set.Ioo (0 : ℝ) 1
        let μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict I
        let L := Real.rpow 5 (1 / 4 : ℝ)
        let β := ∫ s, Y s ^ 4 ∂ν
        let g := fun (t s : ℝ) =>
          if t = 0 then (Real.pi * s ^ 2)⁻¹ else
            Real.log ((s + t) / (s - t)) / (2 * Real.pi * s * t)
        let K := fun t =>
          ∫ s, Y s ^ 2 * Real.log ((s + t) / (s - t)) / (Real.pi * s) ∂ν
        1 ≤ b → ν Set.univ = 1 → Measurable Y →
        (∀ᵐ s ∂ν, s ∈ Set.Icc (1 : ℝ) b ∧ L ≤ Y s ∧ Y s ^ 2 ≤ U) →
        5 ≤ β ∧
        (∀ s ∈ Set.Ici (1 : ℝ), MonotoneOn (fun t => g t s) (Set.Ico 0 1)) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) 1, AntitoneOn (g t) (Set.Ici 1)) ∧
        (∀ t ∈ I,
          (β + Real.sqrt 5 * U) / (Real.sqrt 5 + U) * g t b ≤ K t / (2 * t) ∧
          K t / (2 * t) ≤ Real.sqrt β * g t 1 ∧
          0 ≤ K t ∧ K t ≤ Real.sqrt β * Real.log (2 / (1 - t)) / Real.pi) ∧
        MeasureTheory.MemLp K 2 μ) := by
  intro b U ν Y I μ L β g K hb hν hY hs
  let _ : IsProbabilityMeasure ν := ⟨hν⟩
  obtain ⟨hβ, hLo, hHi, hi2, _, _⟩ := Dot012.moments hν hY hs
  have hbound (t : ℝ) (ht : t ∈ I) :
      (β + Real.sqrt 5 * U) / (Real.sqrt 5 + U) * g t b ≤ K t / (2 * t) ∧
      K t / (2 * t) ≤ Real.sqrt β * g t 1 ∧
      0 ≤ K t ∧ K t ≤ Real.sqrt β * Real.log (2 / (1 - t)) / Real.pi := by
    have ht' : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    exact DotShell.compareKernel hb ht (hs.mono fun _ h => h.1) hi2
      (DotRad.shellInt hY hs ht) hLo hHi (g t) (fun s => ite_eq_right ht.1.ne')
      (RadiusShell.g_anti t ht') (fun s h => RadiusShell.g_nonneg t s ht' h)
  refine ⟨hβ, fun s h => RadiusShell.g_mono s h, RadiusShell.g_anti, hbound, ?_⟩
  have hKm : StronglyMeasurable K := DotRad.shellMeas ν hY
  refine (logMajorant (Real.sqrt β)).mono' hKm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  change ‖K t‖ ≤ Real.sqrt β * Real.log (2 / (1 - t)) / Real.pi
  rw [Real.norm_eq_abs, abs_of_nonneg (hbound t ht).2.2.1]
  exact (hbound t ht).2.2.2
