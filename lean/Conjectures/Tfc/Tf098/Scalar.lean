import Mathlib
import Conjectures.Tfc.Tf095.Response

noncomputable section

namespace Tf098

open MeasureTheory Filter Topology Set Metric Real
open scoped ENNReal

abbrev X := Tf095.X
abbrev σ := Tf095.σ
abbrev κ := Tf095.κ
abbrev W := Tf095.W
abbrev H := Tf095.H
abbrev area := Tf095.area
abbrev Ent := Tf095.Ent
abbrev M := Tf095.M
abbrev J := Tf095.J
abbrev A := Tf095.A
abbrev F := Tf095.F
abbrev S := Tf095.S
abbrev R := Tf095.R
abbrev B := Tf095.B
abbrev K := Tf095.K
abbrev Q := Tf095.Q
abbrev c := Tf095.c
abbrev centered := Tf095.centered
abbrev G := Tf095.G

def aVal : ℝ := Real.exp (-3 / 4)
def bVal : ℝ := Real.exp (-1 / 2)

/-! ### Part 1: Numerical bounds for aVal and bVal, and 1D Taylor inequalities -/

lemma aVal_pos : 0 < aVal := Real.exp_pos _

lemma bVal_pos : 0 < bVal := Real.exp_pos _

lemma aVal_lt_half : aVal < 1 / 2 := by
  unfold aVal
  have hlog2 : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  have h1 : Real.exp (-3 / 4 : ℝ) < Real.exp (-Real.log 2) :=
    Real.exp_lt_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1
  simpa [one_div] using h1

lemma half_lt_bVal : 1 / 2 < bVal := by
  unfold bVal
  have hlog2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : Real.exp (-Real.log 2) < Real.exp (-1 / 2 : ℝ) :=
    Real.exp_lt_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1
  simpa [one_div] using h1

lemma bVal_lt_two_thirds : bVal < 2 / 3 := by
  unfold bVal
  have he1 : (3 / 2 : ℝ) ^ 2 < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    norm_num at *
    linarith
  have he2 : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hgt : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have heq : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [heq]
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  rw [inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 2 / 3)]
  norm_num
  exact hgt

lemma aVal_gt_two_fifths : (2 / 5 : ℝ) < aVal := by
  unfold aVal
  have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have he3 : Real.exp 3 < (5 / 2 : ℝ) ^ 4 := by
    have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hcube : (Real.exp 1) ^ 3 < (272 / 100 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he1 hpos (by decide)
    norm_num at hcube ⊢
    linarith
  have he4 : Real.exp 3 = (Real.exp (3 / 4 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [he4] at he3
  have hlt : Real.exp (3 / 4 : ℝ) < 5 / 2 := by
    by_contra hge
    push Not at hge
    have hp : (5 / 2 : ℝ) ^ 4 ≤ (Real.exp (3 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hge 4
    linarith
  have heq : Real.exp (-3 / 4 : ℝ) = (Real.exp (3 / 4 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [heq]
  rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 2 / 5) (Real.exp_pos _)]
  norm_num
  exact hlt

lemma aVal_lt_bVal : aVal < bVal := lt_trans aVal_lt_half half_lt_bVal

lemma bVal_add_half_aVal_lt_one : bVal + aVal / 2 < 1 := by
  linarith [bVal_lt_two_thirds, aVal_lt_half]

lemma log_ge_neg_two_of_gt_fifth {s : ℝ} (hs : (1 / 5 : ℝ) < s) : -2 < Real.log s := by
  have he2 : Real.exp (-2 : ℝ) < 1 / 5 := by
    have he1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (25 / 4 : ℝ) < Real.exp 2 := by
      have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; nlinarith
    rw [Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 1 / 5)]
    norm_num; linarith
  have h := Real.log_lt_log (Real.exp_pos (-2 : ℝ)) (he2.trans hs)
  rwa [Real.log_exp] at h

lemma ent_taylor {t u : ℝ} (ht1 : aVal ≤ t) (ht2 : t ≤ bVal) (hu : |u| ≤ aVal / 2) :
    |(t + u) ^ 2 * Real.log (t + u) - t ^ 2 * Real.log t - (2 * t * Real.log t + t) * u| ≤
      4 * u ^ 2 := by
  have hbound_lo : ∀ v ∈ Icc (-(aVal / 2)) (aVal / 2), (1 / 5 : ℝ) < t + v := by
    intro v hv; linarith [hv.1, ht1, aVal_gt_two_fifths]
  have hbound_hi : ∀ v ∈ Icc (-(aVal / 2)) (aVal / 2), t + v < 1 := by
    intro v hv; linarith [hv.2, ht2, bVal_add_half_aVal_lt_one]
  let f1 : ℝ → ℝ := fun v => (t + v) ^ 2 * Real.log (t + v) - t ^ 2 * Real.log t -
    (2 * t * Real.log t + t) * v
  let df1 : ℝ → ℝ := fun v => (2 * (t + v) * Real.log (t + v) + (t + v)) -
    (2 * t * Real.log t + t)
  have hdf1 : ∀ v ∈ Icc (-(aVal / 2)) (aVal / 2), HasDerivAt f1 (df1 v) v := by
    intro v hv
    have hs : 0 < t + v := by linarith [hbound_lo v hv]
    have hadd : HasDerivAt (fun y => t + y) 1 v := (hasDerivAt_id v).const_add t
    have hsq : HasDerivAt (fun y => (t + y) ^ 2) (2 * (t + v) ^ (2 - 1) * 1) v := hadd.pow 2
    have hlog : HasDerivAt (fun y => Real.log (t + y)) (1 / (t + v)) v :=
      hadd.log hs.ne'
    have hprod := hsq.mul hlog
    have hlin : HasDerivAt (fun y => (2 * t * Real.log t + t) * y)
        ((2 * t * Real.log t + t) * 1) v := (hasDerivAt_id v).const_mul _
    convert (hprod.sub_const (t ^ 2 * Real.log t)).sub hlin using 1
    dsimp [df1]
    field_simp [hs.ne']
  have hddf1 : ∀ v ∈ Icc (-(aVal / 2)) (aVal / 2),
      HasDerivAt df1 (2 * Real.log (t + v) + 3) v := by
    intro v hv
    have hs : 0 < t + v := by linarith [hbound_lo v hv]
    have hadd : HasDerivAt (fun y => t + y) 1 v := (hasDerivAt_id v).const_add t
    have h2 : HasDerivAt (fun y => 2 * (t + y)) (2 * 1) v := hadd.const_mul 2
    have hlog : HasDerivAt (fun y => Real.log (t + y)) (1 / (t + v)) v :=
      hadd.log hs.ne'
    have hcomb := ((h2.mul hlog).add hadd).sub_const (2 * t * Real.log t + t)
    convert hcomb using 1
    field_simp [hs.ne']
    ring
  have hqp : f1 u ≤ 4 * u ^ 2 := by
    let q : ℝ → ℝ := fun v => f1 v - 4 * v ^ 2
    let dq : ℝ → ℝ := fun v => df1 v - 8 * v
    have hdq : ∀ v ∈ Icc (-(aVal / 2)) (aVal / 2), HasDerivAt q (dq v) v := by
      intro v hv
      have h1 := hdf1 v hv
      have h2 : HasDerivAt (fun y => 4 * y ^ 2) (4 * (2 * v ^ (2 - 1) * 1)) v :=
        ((hasDerivAt_id v).pow 2).const_mul 4
      convert h1.sub h2 using 1; dsimp [dq]; ring
    have hddq : ∀ v ∈ Icc (-(aVal / 2)) (aVal / 2),
        HasDerivAt dq (2 * Real.log (t + v) - 5) v := by
      intro v hv
      have h1 := hddf1 v hv
      have h2 : HasDerivAt (fun y => 8 * y) (8 * 1) v := (hasDerivAt_id v).const_mul 8
      convert h1.sub h2 using 1; ring
    have hdq_anti : AntitoneOn dq (Icc (-(aVal / 2)) (aVal / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · exact fun v hv => (hddq v hv).continuousAt.continuousWithinAt
      · exact fun v hv => (hddq v (interior_subset hv)).differentiableAt.differentiableWithinAt
      · intro v hv
        have hv' := interior_subset hv
        rw [(hddq v hv').deriv]
        have hlt : Real.log (t + v) ≤ 0 :=
          Real.log_nonpos (by linarith [hbound_lo v hv']) (hbound_hi v hv').le
        linarith
    have hdq0 : dq 0 = 0 := by simp [dq, df1]
    have hq0 : q 0 = 0 := by simp [q, f1]
    have h0mem : (0 : ℝ) ∈ Icc (-(aVal / 2)) (aVal / 2) :=
      ⟨by linarith [aVal_pos], by linarith [aVal_pos]⟩
    have humem : u ∈ Icc (-(aVal / 2)) (aVal / 2) := abs_le.mp hu
    have hle0 : q u ≤ 0 := by
      rcases le_or_gt 0 u with h0u | hu0
      · have hq_anti : AntitoneOn q (Icc 0 (aVal / 2)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
          · exact fun v hv => (hdq v ⟨by linarith [hv.1, aVal_pos], hv.2⟩).continuousAt.continuousWithinAt
          · exact fun v hv => (hdq v ⟨by linarith [(interior_subset hv).1, aVal_pos],
              (interior_subset hv).2⟩).differentiableAt.differentiableWithinAt
          · intro v hv
            have hv' := interior_subset hv
            have hvI : v ∈ Icc (-(aVal / 2)) (aVal / 2) := ⟨by linarith [hv'.1, aVal_pos], hv'.2⟩
            rw [(hdq v hvI).deriv]
            exact hdq0 ▸ hdq_anti h0mem hvI hv'.1
        exact hq0 ▸ hq_anti ⟨le_rfl, by linarith [aVal_pos]⟩ ⟨h0u, humem.2⟩ h0u
      · have hq_mono : MonotoneOn q (Icc (-(aVal / 2)) 0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
          · exact fun v hv => (hdq v ⟨hv.1, by linarith [hv.2, aVal_pos]⟩).continuousAt.continuousWithinAt
          · exact fun v hv => (hdq v ⟨(interior_subset hv).1,
              by linarith [(interior_subset hv).2, aVal_pos]⟩).differentiableAt.differentiableWithinAt
          · intro v hv
            have hv' := interior_subset hv
            have hvI : v ∈ Icc (-(aVal / 2)) (aVal / 2) := ⟨hv'.1, by linarith [hv'.2, aVal_pos]⟩
            rw [(hdq v hvI).deriv]
            exact hdq0 ▸ hdq_anti hvI h0mem hv'.2
        exact hq0 ▸ hq_mono ⟨humem.1, hu0.le⟩ ⟨by linarith [aVal_pos], le_rfl⟩ hu0.le
    dsimp [q] at hle0; linarith
  have hqm : -(4 * u ^ 2) ≤ f1 u := by
    let q : ℝ → ℝ := fun v => f1 v + 4 * v ^ 2
    let dq : ℝ → ℝ := fun v => df1 v + 8 * v
    have hdq : ∀ v ∈ Icc (-(aVal / 2)) (aVal / 2), HasDerivAt q (dq v) v := by
      intro v hv
      have h1 := hdf1 v hv
      have h2 : HasDerivAt (fun y => 4 * y ^ 2) (4 * (2 * v ^ (2 - 1) * 1)) v :=
        ((hasDerivAt_id v).pow 2).const_mul 4
      convert h1.add h2 using 1; dsimp [dq]; ring
    have hddq : ∀ v ∈ Icc (-(aVal / 2)) (aVal / 2),
        HasDerivAt dq (2 * Real.log (t + v) + 11) v := by
      intro v hv
      have h1 := hddf1 v hv
      have h2 : HasDerivAt (fun y => 8 * y) (8 * 1) v := (hasDerivAt_id v).const_mul 8
      convert h1.add h2 using 1; ring
    have hdq_mono : MonotoneOn dq (Icc (-(aVal / 2)) (aVal / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · exact fun v hv => (hddq v hv).continuousAt.continuousWithinAt
      · exact fun v hv => (hddq v (interior_subset hv)).differentiableAt.differentiableWithinAt
      · intro v hv
        have hv' := interior_subset hv
        rw [(hddq v hv').deriv]
        linarith [log_ge_neg_two_of_gt_fifth (hbound_lo v hv')]
    have hdq0 : dq 0 = 0 := by simp [dq, df1]
    have hq0 : q 0 = 0 := by simp [q, f1]
    have h0mem : (0 : ℝ) ∈ Icc (-(aVal / 2)) (aVal / 2) :=
      ⟨by linarith [aVal_pos], by linarith [aVal_pos]⟩
    have humem : u ∈ Icc (-(aVal / 2)) (aVal / 2) := abs_le.mp hu
    have hge0 : 0 ≤ q u := by
      rcases le_or_gt 0 u with h0u | hu0
      · have hq_mono : MonotoneOn q (Icc 0 (aVal / 2)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
          · exact fun v hv => (hdq v ⟨by linarith [hv.1, aVal_pos], hv.2⟩).continuousAt.continuousWithinAt
          · exact fun v hv => (hdq v ⟨by linarith [(interior_subset hv).1, aVal_pos],
              (interior_subset hv).2⟩).differentiableAt.differentiableWithinAt
          · intro v hv
            have hv' := interior_subset hv
            have hvI : v ∈ Icc (-(aVal / 2)) (aVal / 2) := ⟨by linarith [hv'.1, aVal_pos], hv'.2⟩
            rw [(hdq v hvI).deriv]
            exact hdq0 ▸ hdq_mono h0mem hvI hv'.1
        exact hq0 ▸ hq_mono ⟨le_rfl, by linarith [aVal_pos]⟩ ⟨h0u, humem.2⟩ h0u
      · have hq_anti : AntitoneOn q (Icc (-(aVal / 2)) 0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
          · exact fun v hv => (hdq v ⟨hv.1, by linarith [hv.2, aVal_pos]⟩).continuousAt.continuousWithinAt
          · exact fun v hv => (hdq v ⟨(interior_subset hv).1,
              by linarith [(interior_subset hv).2, aVal_pos]⟩).differentiableAt.differentiableWithinAt
          · intro v hv
            have hv' := interior_subset hv
            have hvI : v ∈ Icc (-(aVal / 2)) (aVal / 2) := ⟨hv'.1, by linarith [hv'.2, aVal_pos]⟩
            rw [(hdq v hvI).deriv]
            exact hdq0 ▸ hdq_mono hvI h0mem hv'.2
        exact hq0 ▸ hq_anti ⟨humem.1, hu0.le⟩ ⟨by linarith [aVal_pos], le_rfl⟩ hu0.le
    dsimp [q] at hge0; linarith
  exact abs_le.mpr ⟨hqm, hqp⟩

lemma mom_second_diff_nonneg {t u : ℝ} (ht1 : aVal ≤ t) (ht2 : t ≤ bVal)
    (hu0 : 0 ≤ u) (hu : u ≤ aVal / 2) :
    ((t + u) * Real.log (t + u)) ^ 2 + ((t - u) * Real.log (t - u)) ^ 2 -
      2 * (t * Real.log t) ^ 2 ≤ -(1 / 2 : ℝ) * u ^ 2 + 50 * u ^ 3 := by
  let m : ℝ → ℝ := fun s => (s * Real.log s) ^ 2
  let dm : ℝ → ℝ := fun s => 2 * s * (Real.log s) ^ 2 + 2 * s * Real.log s
  let d2m : ℝ → ℝ := fun s => 2 * (Real.log s) ^ 2 + 6 * Real.log s + 2
  let d3m : ℝ → ℝ := fun s => (4 * Real.log s + 6) / s
  have hm_d1 : ∀ s : ℝ, 0 < s → HasDerivAt m (dm s) s := by
    intro s hs
    have h1 : HasDerivAt (fun y => y * Real.log y) (1 * Real.log s + s * s⁻¹) s :=
      (hasDerivAt_id s).mul (Real.hasDerivAt_log hs.ne')
    convert h1.pow 2 using 1
    dsimp [dm]; field_simp [hs.ne']
  have hm_d2 : ∀ s : ℝ, 0 < s → HasDerivAt dm (d2m s) s := by
    intro s hs
    have hlog := Real.hasDerivAt_log hs.ne'
    have h1 : HasDerivAt (fun y => 2 * y) (2 * 1) s := (hasDerivAt_id s).const_mul 2
    have h2 : HasDerivAt (fun y => (Real.log y) ^ 2) (2 * (Real.log s) ^ (2 - 1) * s⁻¹) s :=
      hlog.pow 2
    have hcomb := (h1.mul h2).add (h1.mul hlog)
    convert hcomb using 1
    dsimp [d2m]; field_simp [hs.ne']; ring
  have hm_d3 : ∀ s : ℝ, 0 < s → HasDerivAt d2m (d3m s) s := by
    intro s hs
    have hlog := Real.hasDerivAt_log hs.ne'
    have h1 : HasDerivAt (fun y => 2 * (Real.log y) ^ 2)
        (2 * (2 * (Real.log s) ^ (2 - 1) * s⁻¹)) s := (hlog.pow 2).const_mul 2
    have h2 : HasDerivAt (fun y => 6 * Real.log y) (6 * s⁻¹) s := hlog.const_mul 6
    convert (h1.add h2).add_const 2 using 1
    dsimp [d3m]; field_simp [hs.ne']; ring
  let ψ : ℝ → ℝ := fun v => m (t + v) + m (t - v) - 2 * m t + (1 / 2) * v ^ 2 - 50 * v ^ 3
  let dψ : ℝ → ℝ := fun v => dm (t + v) - dm (t - v) + v - 150 * v ^ 2
  let d2ψ : ℝ → ℝ := fun v => d2m (t + v) + d2m (t - v) + 1 - 300 * v
  let d3ψ : ℝ → ℝ := fun v => d3m (t + v) - d3m (t - v) - 300
  have hlo : ∀ v ∈ Icc (0 : ℝ) (aVal / 2), (1 / 5 : ℝ) < t - v := by
    intro v hv; linarith [hv.2, ht1, aVal_gt_two_fifths]
  have hhi : ∀ v ∈ Icc (0 : ℝ) (aVal / 2), t + v < 1 := by
    intro v hv; linarith [hv.2, ht2, bVal_add_half_aVal_lt_one]
  have hpos_p : ∀ v ∈ Icc (0 : ℝ) (aVal / 2), 0 < t + v := by
    intro v hv; linarith [hv.1, hlo v hv]
  have hpos_m : ∀ v ∈ Icc (0 : ℝ) (aVal / 2), 0 < t - v := by
    intro v hv; linarith [hlo v hv]
  have hψ1 : ∀ v ∈ Icc (0 : ℝ) (aVal / 2), HasDerivAt ψ (dψ v) v := by
    intro v hv
    have hp : HasDerivAt (fun y => m (t + y)) (dm (t + v) * 1) v :=
      (hm_d1 (t + v) (hpos_p v hv)).comp v ((hasDerivAt_id v).const_add t)
    have hm : HasDerivAt (fun y => m (t - y)) (dm (t - v) * (-1)) v :=
      (hm_d1 (t - v) (hpos_m v hv)).comp v ((hasDerivAt_id v).const_sub t)
    have hq : HasDerivAt (fun y => (1 / 2 : ℝ) * y ^ 2) ((1 / 2 : ℝ) * (2 * v ^ (2 - 1) * 1)) v :=
      ((hasDerivAt_id v).pow 2).const_mul (1 / 2 : ℝ)
    have hc : HasDerivAt (fun y => 50 * y ^ 3) (50 * (3 * v ^ (3 - 1) * 1)) v :=
      ((hasDerivAt_id v).pow 3).const_mul 50
    have hcomb := (((hp.add hm).sub_const (2 * m t)).add hq).sub hc
    have hfn : (fun y => m (t + y) + m (t - y) - 2 * m t + (1 / 2) * y ^ 2 - 50 * y ^ 3) = ψ := rfl
    convert hcomb using 1
    dsimp [dψ]; ring
  have hψ2 : ∀ v ∈ Icc (0 : ℝ) (aVal / 2), HasDerivAt dψ (d2ψ v) v := by
    intro v hv
    have hp : HasDerivAt (fun y => dm (t + y)) (d2m (t + v) * 1) v :=
      (hm_d2 (t + v) (hpos_p v hv)).comp v ((hasDerivAt_id v).const_add t)
    have hm : HasDerivAt (fun y => dm (t - y)) (d2m (t - v) * (-1)) v :=
      (hm_d2 (t - v) (hpos_m v hv)).comp v ((hasDerivAt_id v).const_sub t)
    have hq : HasDerivAt (fun y => 150 * y ^ 2) (150 * (2 * v ^ (2 - 1) * 1)) v :=
      ((hasDerivAt_id v).pow 2).const_mul 150
    have hcomb := ((hp.sub hm).add (hasDerivAt_id v)).sub hq
    have hdeq : d2m (t + v) * 1 - d2m (t - v) * (-1) + 1 - 150 * (2 * v ^ (2 - 1) * 1) = d2ψ v := by
      dsimp [d2ψ]; ring
    rw [hdeq] at hcomb
    exact hcomb
  have hψ3 : ∀ v ∈ Icc (0 : ℝ) (aVal / 2), HasDerivAt d2ψ (d3ψ v) v := by
    intro v hv
    have hp : HasDerivAt (fun y => d2m (t + y)) (d3m (t + v) * 1) v :=
      (hm_d3 (t + v) (hpos_p v hv)).comp v ((hasDerivAt_id v).const_add t)
    have hm : HasDerivAt (fun y => d2m (t - y)) (d3m (t - v) * (-1)) v :=
      (hm_d3 (t - v) (hpos_m v hv)).comp v ((hasDerivAt_id v).const_sub t)
    have hlin : HasDerivAt (fun y => 300 * y) (300 * 1) v := (hasDerivAt_id v).const_mul 300
    have hcomb := ((hp.add hm).add_const 1).sub hlin
    have hdeq : d3m (t + v) * 1 + d3m (t - v) * (-1) - 300 * 1 = d3ψ v := by dsimp [d3ψ]; ring
    rw [hdeq] at hcomb
    exact hcomb
  have hd3m_bound : ∀ s : ℝ, (1 / 5 : ℝ) < s → s < 1 → |d3m s| ≤ 30 := by
    intro s hs1 hs2
    have hlog_lo : -2 < Real.log s := log_ge_neg_two_of_gt_fifth hs1
    have hlog_hi : Real.log s ≤ 0 := Real.log_nonpos (by linarith) hs2.le
    dsimp [d3m]
    rw [abs_div, abs_of_pos (by linarith : 0 < s), div_le_iff₀ (by linarith : 0 < s)]
    have habs : |4 * Real.log s + 6| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hd2_anti : AntitoneOn d2ψ (Icc (0 : ℝ) (aVal / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact fun v hv => (hψ3 v hv).continuousAt.continuousWithinAt
    · exact fun v hv => (hψ3 v (interior_subset hv)).differentiableAt.differentiableWithinAt
    · intro v hv
      have hv' := interior_subset hv
      rw [(hψ3 v hv').deriv]
      dsimp [d3ψ]
      have h1 := hd3m_bound (t + v) (by linarith [hlo v hv', hv'.1]) (hhi v hv')
      have h2 := hd3m_bound (t - v) (hlo v hv') (by linarith [hhi v hv', hv'.1])
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
  have hd2_zero : d2ψ 0 ≤ 0 := by
    simp only [d2ψ, d2m, add_zero, sub_zero, mul_zero]
    have hlog_lo : -3 / 4 ≤ Real.log t := by
      have h := Real.log_le_log aVal_pos ht1
      unfold aVal at h; rwa [Real.log_exp] at h
    have hlog_hi : Real.log t ≤ -1 / 2 := by
      have h := Real.log_le_log (lt_of_lt_of_le aVal_pos ht1) ht2
      unfold bVal at h; rwa [Real.log_exp] at h
    have hfac : 2 * (Real.log t) ^ 2 + 6 * Real.log t + 2 + 1 / 2 =
        2 * (Real.log t + 1 / 2) * (Real.log t + 5 / 2) := by ring
    have hneg : 2 * (Real.log t + 1 / 2) * (Real.log t + 5 / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  have hd1_anti : AntitoneOn dψ (Icc (0 : ℝ) (aVal / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact fun v hv => (hψ2 v hv).continuousAt.continuousWithinAt
    · exact fun v hv => (hψ2 v (interior_subset hv)).differentiableAt.differentiableWithinAt
    · intro v hv
      have hv' := interior_subset hv
      rw [(hψ2 v hv').deriv]
      exact (hd2_anti ⟨le_rfl, by linarith [aVal_pos]⟩ hv' hv'.1).trans hd2_zero
  have hd1_zero : dψ 0 = 0 := by simp [dψ]
  have hψ_anti : AntitoneOn ψ (Icc (0 : ℝ) (aVal / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact fun v hv => (hψ1 v hv).continuousAt.continuousWithinAt
    · exact fun v hv => (hψ1 v (interior_subset hv)).differentiableAt.differentiableWithinAt
    · intro v hv
      have hv' := interior_subset hv
      rw [(hψ1 v hv').deriv]
      exact (hd1_anti ⟨le_rfl, by linarith [aVal_pos]⟩ hv' hv'.1).trans hd1_zero.le
  have hψ0 : ψ 0 = 0 := by simp only [ψ, add_zero, sub_zero]; ring
  have hle := hψ_anti ⟨le_rfl, by linarith [aVal_pos]⟩ ⟨hu0, hu⟩ hu0
  rw [hψ0] at hle
  dsimp [ψ, m] at hle
  linarith

lemma mom_second_diff {t u : ℝ} (ht1 : aVal ≤ t) (ht2 : t ≤ bVal) (hu : |u| ≤ aVal / 2) :
    ((t + u) * Real.log (t + u)) ^ 2 + ((t - u) * Real.log (t - u)) ^ 2 -
      2 * (t * Real.log t) ^ 2 ≤ -(1 / 2 : ℝ) * u ^ 2 + 50 * |u| ^ 3 := by
  have h := mom_second_diff_nonneg ht1 ht2 (abs_nonneg u) hu
  rcases le_or_gt 0 u with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢; exact h
  · rw [abs_of_neg h0] at h ⊢
    have hsq : (-u) ^ 2 = u ^ 2 := by ring
    have heq : t + -u = t - u := by ring
    have heq2 : t - -u = t + u := by ring
    rw [heq, heq2, hsq] at h
    linarith

/-! ### Part 2: Explicit 3-vector orthogonality -/

lemma exists_unit_orth_two (v₁ v₂ : Fin 3 → ℝ) :
    ∃ coeff : Fin 3 → ℝ,
      (coeff 0) ^ 2 + (coeff 1) ^ 2 + (coeff 2) ^ 2 = 1 ∧
      coeff 0 * v₁ 0 + coeff 1 * v₁ 1 + coeff 2 * v₁ 2 = 0 ∧
      coeff 0 * v₂ 0 + coeff 1 * v₂ 1 + coeff 2 * v₂ 2 = 0 := by
  let w0 := v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1
  let w1 := v₁ 2 * v₂ 0 - v₁ 0 * v₂ 2
  let w2 := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
  by_cases hw : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 ≠ 0
  · have hpos : 0 < w0 ^ 2 + w1 ^ 2 + w2 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hw)
    set nrm := Real.sqrt (w0 ^ 2 + w1 ^ 2 + w2 ^ 2)
    have hnrm : 0 < nrm := Real.sqrt_pos.mpr hpos
    refine ⟨![w0 / nrm, w1 / nrm, w2 / nrm], ?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hsq : nrm ^ 2 = w0 ^ 2 + w1 ^ 2 + w2 ^ 2 := Real.sq_sqrt hpos.le
      field_simp [hnrm.ne']
      linarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      dsimp [w0, w1, w2]; field_simp [hnrm.ne']; ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      dsimp [w0, w1, w2]; field_simp [hnrm.ne']; ring
  · push Not at hw
    have hw0 : w0 = 0 := by nlinarith [sq_nonneg w0, sq_nonneg w1, sq_nonneg w2]
    have hw1 : w1 = 0 := by nlinarith [sq_nonneg w0, sq_nonneg w1, sq_nonneg w2]
    have hw2 : w2 = 0 := by nlinarith [sq_nonneg w0, sq_nonneg w1, sq_nonneg w2]
    have hex_orth : ∀ u : Fin 3 → ℝ,
        ∃ z : Fin 3 → ℝ, (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 = 1 ∧
          z 0 * u 0 + z 1 * u 1 + z 2 * u 2 = 0 := by
      intro u
      by_cases h01 : (u 0) ^ 2 + (u 1) ^ 2 ≠ 0
      · have hpos : 0 < (u 0) ^ 2 + (u 1) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h01)
        set nrm := Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2)
        have hnrm : 0 < nrm := Real.sqrt_pos.mpr hpos
        refine ⟨![-(u 1) / nrm, u 0 / nrm, 0], ?_, ?_⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hsq : nrm ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := Real.sq_sqrt hpos.le
          field_simp [hnrm.ne']; linarith
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp [hnrm.ne']; ring
      · push Not at h01
        have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        refine ⟨![1, 0, 0], ?_, ?_⟩ <;> simp [hu0]
    by_cases hv1 : (v₁ 0) ^ 2 + (v₁ 1) ^ 2 + (v₁ 2) ^ 2 ≠ 0
    · obtain ⟨z, hz1, hz2⟩ := hex_orth v₁
      refine ⟨z, hz1, hz2, ?_⟩
      have hpos : 0 < (v₁ 0) ^ 2 + (v₁ 1) ^ 2 + (v₁ 2) ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hv1)
      have h0 : v₁ 0 * (z 0 * v₂ 0 + z 1 * v₂ 1 + z 2 * v₂ 2) = 0 := by
        have : v₁ 0 * (z 0 * v₂ 0 + z 1 * v₂ 1 + z 2 * v₂ 2) =
            v₂ 0 * (z 0 * v₁ 0 + z 1 * v₁ 1 + z 2 * v₁ 2) + z 1 * w2 - z 2 * w1 := by
          dsimp [w1, w2]; ring
        rw [this, hz2, hw1, hw2]; ring
      have h1 : v₁ 1 * (z 0 * v₂ 0 + z 1 * v₂ 1 + z 2 * v₂ 2) = 0 := by
        have : v₁ 1 * (z 0 * v₂ 0 + z 1 * v₂ 1 + z 2 * v₂ 2) =
            v₂ 1 * (z 0 * v₁ 0 + z 1 * v₁ 1 + z 2 * v₁ 2) - z 0 * w2 + z 2 * w0 := by
          dsimp [w0, w2]; ring
        rw [this, hz2, hw0, hw2]; ring
      have h2 : v₁ 2 * (z 0 * v₂ 0 + z 1 * v₂ 1 + z 2 * v₂ 2) = 0 := by
        have : v₁ 2 * (z 0 * v₂ 0 + z 1 * v₂ 1 + z 2 * v₂ 2) =
            v₂ 2 * (z 0 * v₁ 0 + z 1 * v₁ 1 + z 2 * v₁ 2) + z 0 * w1 - z 1 * w0 := by
          dsimp [w0, w1]; ring
        rw [this, hz2, hw0, hw1]; ring
      have hsum : ((v₁ 0) ^ 2 + (v₁ 1) ^ 2 + (v₁ 2) ^ 2) *
          (z 0 * v₂ 0 + z 1 * v₂ 1 + z 2 * v₂ 2) = 0 := by
        have : ((v₁ 0) ^ 2 + (v₁ 1) ^ 2 + (v₁ 2) ^ 2) * (z 0 * v₂ 0 + z 1 * v₂ 1 + z 2 * v₂ 2) =
            v₁ 0 * (v₁ 0 * (z 0 * v₂ 0 + z 1 * v₂ 1 + z 2 * v₂ 2)) +
            v₁ 1 * (v₁ 1 * (z 0 * v₂ 0 + z 1 * v₂ 1 + z 2 * v₂ 2)) +
            v₁ 2 * (v₁ 2 * (z 0 * v₂ 0 + z 1 * v₂ 1 + z 2 * v₂ 2)) := by ring
        rw [this, h0, h1, h2]; ring
      exact (mul_eq_zero.mp hsum).resolve_left hpos.ne'
    · push Not at hv1
      have h10 : v₁ 0 = 0 := by nlinarith [sq_nonneg (v₁ 0), sq_nonneg (v₁ 1), sq_nonneg (v₁ 2)]
      have h11 : v₁ 1 = 0 := by nlinarith [sq_nonneg (v₁ 0), sq_nonneg (v₁ 1), sq_nonneg (v₁ 2)]
      have h12 : v₁ 2 = 0 := by nlinarith [sq_nonneg (v₁ 0), sq_nonneg (v₁ 1), sq_nonneg (v₁ 2)]
      obtain ⟨z, hz1, hz2⟩ := hex_orth v₂
      exact ⟨z, hz1, by rw [h10, h11, h12]; ring, hz2⟩

/-! ### Part 3: Spherical shell-ball volume bound and dyadic kernel integral -/

lemma shell_ball_vol_le {r_b r_a ρ : ℝ}
    (hrb : R / 2 ≤ r_b) (hrba : r_b < r_a) (hra : r_a ≤ 2 * R)
    {x : X} (hx : r_b < ‖x‖ ∧ ‖x‖ < r_a) (hρ0 : 0 < ρ) (hρ : ρ ≤ R / 8) :
    volume.real ({y : X | r_b < ‖y‖ ∧ ‖y‖ < r_a} ∩ ball x ρ) ≤ 128 * (r_a - r_b) * ρ ^ 2 := by
  have hRpos : 0 < R := Tf093.R_pos
  have hw_pos : 0 < r_a - r_b := sub_pos.mpr hrba
  have hx_norm : R / 2 < ‖x‖ := lt_of_le_of_lt hrb hx.1
  have hcoord_ex : ∃ i : Fin 3, R / 4 ≤ |x i| := by
    by_contra hall
    push Not at hall
    have hsq_sum : ‖x‖ ^ 2 = ∑ i : Fin 3, (x i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    have hs0 : (x 0) ^ 2 < (R / 4) ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ h0 (abs_nonneg _) (by decide)
    have hs1 : (x 1) ^ 2 < (R / 4) ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ h1 (abs_nonneg _) (by decide)
    have hs2 : (x 2) ^ 2 < (R / 4) ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ h2 (abs_nonneg _) (by decide)
    rw [Fin.sum_univ_three] at hsq_sum
    nlinarith
  obtain ⟨i, hi⟩ := hcoord_ex
  let e1 : X ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  let e : X ≃ᵐ ℝ × (Fin 2 → ℝ) := e1.trans e2
  have hmp1 : MeasurePreserving e1 volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hmp2 : MeasurePreserving e2 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hmp : MeasurePreserving e volume (volume.prod volume) := hmp2.comp hmp1
  let Sset : Set X := {y : X | r_b < ‖y‖ ∧ ‖y‖ < r_a} ∩ ball x ρ
  have hSset_meas : MeasurableSet Sset :=
    ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)).inter measurableSet_ball
  let Tset : Set (ℝ × (Fin 2 → ℝ)) := e.symm ⁻¹' Sset
  have hTset_meas : MeasurableSet Tset := hSset_meas.preimage e.symm.measurable
  have hvol_eq : volume Sset = (volume.prod volume) Tset := by
    have h1 := hmp.measure_preimage hTset_meas.nullMeasurableSet
    have hpre : e ⁻¹' Tset = Sset := by ext y; simp [Tset]
    rw [hpre] at h1
    exact h1
  let Box : Set (Fin 2 → ℝ) := Set.univ.pi fun j : Fin 2 =>
    Icc (x (i.succAbove j) - ρ) (x (i.succAbove j) + ρ)
  have hBox_meas : MeasurableSet Box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hslice_le : ∀ u : Fin 2 → ℝ,
      volume {t : ℝ | (t, u) ∈ Tset} ≤
        Box.indicator (fun _ => ENNReal.ofReal (32 * (r_a - r_b))) u := by
    intro u
    by_cases huB : u ∈ Box
    · rw [Set.indicator_of_mem huB]
      by_cases hne : ({t : ℝ | (t, u) ∈ Tset}).Nonempty
      · obtain ⟨t₀, ht₀⟩ := hne
        have hsub : {t : ℝ | (t, u) ∈ Tset} ⊆ Icc (t₀ - 16 * (r_a - r_b)) (t₀ + 16 * (r_a - r_b)) := by
          intro t ht
          let y : X := e.symm (t, u)
          let y₀ : X := e.symm (t₀, u)
          have hyS : y ∈ Sset := ht
          have hy₀S : y₀ ∈ Sset := ht₀
          have hy_coord : y i = t := by
            dsimp [y, e, e1, e2]
            simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
          have hy₀_coord : y₀ i = t₀ := by
            dsimp [y₀, e, e1, e2]
            simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
          have hy_other : ∀ j : Fin 2, y (i.succAbove j) = u j := by
            intro j
            dsimp [y, e, e1, e2]
            simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
          have hy₀_other : ∀ j : Fin 2, y₀ (i.succAbove j) = u j := by
            intro j
            dsimp [y₀, e, e1, e2]
            simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
          have ht_close : |t - x i| < ρ := by
            have h1 : ‖y - x‖ < ρ := mem_ball_iff_norm.mp hyS.2
            have h2 : |y i - x i| ≤ ‖y - x‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
            rw [hy_coord] at h2
            exact lt_of_le_of_lt h2 h1
          have ht₀_close : |t₀ - x i| < ρ := by
            have h1 : ‖y₀ - x‖ < ρ := mem_ball_iff_norm.mp hy₀S.2
            have h2 : |y₀ i - x i| ≤ ‖y₀ - x‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y₀ - x) i
            rw [hy₀_coord] at h2
            exact lt_of_le_of_lt h2 h1
          have hsum_abs : R / 4 ≤ |t + t₀| := by
            rcases le_or_gt 0 (x i) with hxi | hxi
            · rw [abs_of_nonneg hxi] at hi
              have ht1 : R / 8 ≤ t := by linarith [(abs_lt.mp ht_close).1]
              have ht2 : R / 8 ≤ t₀ := by linarith [(abs_lt.mp ht₀_close).1]
              rw [abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_neg hxi] at hi
              have ht1 : t ≤ -(R / 8) := by linarith [(abs_lt.mp ht_close).2]
              have ht2 : t₀ ≤ -(R / 8) := by linarith [(abs_lt.mp ht₀_close).2]
              rw [abs_of_nonpos (by linarith)]; linarith
          have hnorm_diff : ‖y‖ ^ 2 - ‖y₀‖ ^ 2 = t ^ 2 - t₀ ^ 2 := by
            have hny : ‖y‖ ^ 2 = ∑ k : Fin 3, (y k) ^ 2 := by
              rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
              simp [Real.norm_eq_abs, sq_abs]
            have hny₀ : ‖y₀‖ ^ 2 = ∑ k : Fin 3, (y₀ k) ^ 2 := by
              rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
              simp [Real.norm_eq_abs, sq_abs]
            rw [hny, hny₀, Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ i,
              hy_coord, hy₀_coord]
            have hrest : (∑ j : Fin 2, (y (i.succAbove j)) ^ 2) =
                ∑ j : Fin 2, (y₀ (i.succAbove j)) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hy_other j, hy₀_other j]
            linarith
          have hsq_diff : |t ^ 2 - t₀ ^ 2| ≤ r_a ^ 2 - r_b ^ 2 := by
            rw [← hnorm_diff]
            have h1 : r_b ^ 2 < ‖y‖ ^ 2 := pow_lt_pow_left₀ hyS.1.1 (by linarith) (by decide)
            have h2 : ‖y‖ ^ 2 < r_a ^ 2 := pow_lt_pow_left₀ hyS.1.2 (norm_nonneg _) (by decide)
            have h3 : r_b ^ 2 < ‖y₀‖ ^ 2 := pow_lt_pow_left₀ hy₀S.1.1 (by linarith) (by decide)
            have h4 : ‖y₀‖ ^ 2 < r_a ^ 2 := pow_lt_pow_left₀ hy₀S.1.2 (norm_nonneg _) (by decide)
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have habs_diff : |t - t₀| ≤ 16 * (r_a - r_b) := by
            have hmul : |t - t₀| * |t + t₀| = |t ^ 2 - t₀ ^ 2| := by
              rw [← abs_mul]; congr 1; ring
            have h1 : |t - t₀| * (R / 4) ≤ |t ^ 2 - t₀ ^ 2| := by
              rw [← hmul]
              exact mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg _)
            have h2 : r_a ^ 2 - r_b ^ 2 ≤ 4 * R * (r_a - r_b) := by
              have : r_a ^ 2 - r_b ^ 2 = (r_a + r_b) * (r_a - r_b) := by ring
              rw [this]; nlinarith
            nlinarith
          exact ⟨by linarith [(abs_le.mp habs_diff).1], by linarith [(abs_le.mp habs_diff).2]⟩
        calc
          volume {t : ℝ | (t, u) ∈ Tset} ≤ volume (Icc (t₀ - 16 * (r_a - r_b)) (t₀ + 16 * (r_a - r_b))) :=
            measure_mono hsub
          _ = ENNReal.ofReal (32 * (r_a - r_b)) := by
            rw [Real.volume_Icc]; congr 1; ring
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
        exact zero_le
    · rw [Set.indicator_of_notMem huB]
      have hempty : {t : ℝ | (t, u) ∈ Tset} = ∅ := by
        ext t
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        intro ht
        apply huB
        intro j _
        let y : X := e.symm (t, u)
        have hyS : y ∈ Sset := ht
        have hyj : y (i.succAbove j) = u j := by
          dsimp [y, e, e1, e2]; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
        have h1 : ‖y - x‖ < ρ := mem_ball_iff_norm.mp hyS.2
        have h2 : |y (i.succAbove j) - x (i.succAbove j)| ≤ ‖y - x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) (i.succAbove j)
        rw [hyj] at h2
        have hlt := lt_of_le_of_lt h2 h1
        exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      rw [hempty, measure_empty]
  have hprod_le : (volume.prod volume) Tset ≤ ENNReal.ofReal (128 * (r_a - r_b) * ρ ^ 2) := by
    rw [Measure.prod_apply_symm hTset_meas]
    calc
      (∫⁻ u : Fin 2 → ℝ, volume {t : ℝ | (t, u) ∈ Tset} ∂volume)
        ≤ ∫⁻ u : Fin 2 → ℝ, Box.indicator (fun _ => ENNReal.ofReal (32 * (r_a - r_b))) u ∂volume :=
          lintegral_mono hslice_le
      _ = ENNReal.ofReal (32 * (r_a - r_b)) * volume Box := by
          rw [lintegral_indicator hBox_meas, setLIntegral_const]
      _ = ENNReal.ofReal (128 * (r_a - r_b) * ρ ^ 2) := by
          have hBox_vol : volume Box = ENNReal.ofReal (4 * ρ ^ 2) := by
            dsimp [Box]
            change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) _ = _
            rw [Measure.pi_pi, Fin.prod_univ_two, Real.volume_Icc, Real.volume_Icc]
            have h0 : x (i.succAbove 0) + ρ - (x (i.succAbove 0) - ρ) = 2 * ρ := by ring
            have h1 : x (i.succAbove 1) + ρ - (x (i.succAbove 1) - ρ) = 2 * ρ := by ring
            rw [h0, h1, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          rw [hBox_vol, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  unfold Measure.real
  rw [hvol_eq]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le
  rwa [ENNReal.toReal_ofReal (by positivity)] at hle

lemma shell_kernel_integral_le {r_b r_a : ℝ}
    (hrb : R / 2 ≤ r_b) (hrba : r_b < r_a) (hra : r_a ≤ 2 * R)
    (hw_small : r_a - r_b < R / 16)
    {x : X} (hx : r_b < ‖x‖ ∧ ‖x‖ < r_a) :
    let S := {y : X | r_b < ‖y‖ ∧ ‖y‖ < r_a}
    let w := r_a - r_b
    (∫ y : X, {y : X | y ∈ S ∧ w < ‖y - x‖ ∧ ‖y - x‖ < 1}.indicator
      (fun y => ‖y - x‖ ^ (-(3 : ℝ))) y) ≤ 1024 + (16 / R) ^ 3 * (12 / R) * w := by
  dsimp only
  set S : Set X := {y : X | r_b < ‖y‖ ∧ ‖y‖ < r_a}
  set w : ℝ := r_a - r_b
  have hRpos : 0 < R := Tf093.R_pos
  have hw_pos : 0 < w := sub_pos.mpr hrba
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hS_fin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono fun y hy => mem_ball_zero_iff.mpr hy.2)
  have hS_vol : volume.real S ≤ (12 / R) * w := by
    have hsub : S ⊆ ball (0 : X) r_a \ ball (0 : X) r_b := fun y hy =>
      ⟨mem_ball_zero_iff.mpr hy.2, by simp [mem_ball_zero_iff, not_lt.mpr hy.1.le]⟩
    have hmv : volume S ≤ volume (ball (0 : X) r_a \ ball (0 : X) r_b) := measure_mono hsub
    have hreal : volume.real S ≤ volume.real (ball (0 : X) r_a \ ball (0 : X) r_b) :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono diff_subset)) hmv
    have hdiff : volume.real (ball (0 : X) r_a \ ball (0 : X) r_b) =
        volume.real (ball (0 : X) r_a) - volume.real (ball (0 : X) r_b) := by
      unfold Measure.real
      rw [measure_diff (Metric.ball_subset_ball hrba.le) measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, ENNReal.toReal_sub_of_le (measure_mono (Metric.ball_subset_ball hrba.le))
        measure_ball_lt_top.ne]
    rw [hdiff, Tf095.volume_real_ball_eq r_a (by linarith),
      Tf095.volume_real_ball_eq r_b (by linarith)] at hreal
    have hfac : (r_a / R) ^ 3 - (r_b / R) ^ 3 =
        ((r_a / R) ^ 2 + (r_a / R) * (r_b / R) + (r_b / R) ^ 2) * (w / R) := by
      dsimp [w]; ring
    rw [hfac] at hreal
    have hraR : r_a / R ≤ 2 := (div_le_iff₀ hRpos).mpr (by linarith)
    have hrbR : r_b / R ≤ 2 := (div_le_iff₀ hRpos).mpr (by linarith)
    have hrbR0 : 0 ≤ r_b / R := div_nonneg (by linarith) hRpos.le
    have hraR0 : 0 ≤ r_a / R := div_nonneg (by linarith) hRpos.le
    have hsum_le : (r_a / R) ^ 2 + (r_a / R) * (r_b / R) + (r_b / R) ^ 2 ≤ 12 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right hsum_le (div_nonneg hw_pos.le hRpos.le)
    linarith [show 12 * (w / R) = (12 / R) * w by ring]
  -- Choose N with R / 16 ≤ 2^N * w
  obtain ⟨N, hN⟩ : ∃ N : ℕ, R / 16 ≤ (2 : ℝ) ^ N * w := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((R / 16) / w)
    refine ⟨N, ?_⟩
    have h2N : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    have h1 : (R / 16) / w < (2 : ℝ) ^ N := lt_of_lt_of_le hN h2N
    exact ((div_lt_iff₀ hw_pos).mp h1).le
  let E : Set X := {y : X | y ∈ S ∧ w < ‖y - x‖ ∧ ‖y - x‖ < 1}
  let Aset : ℕ → Set X := fun k =>
    {y : X | y ∈ S ∧ (2 : ℝ) ^ k * w ≤ ‖y - x‖ ∧ ‖y - x‖ < min ((2 : ℝ) ^ (k + 1) * w) (R / 16)}
  let Fset : Set X := {y : X | y ∈ S ∧ R / 16 ≤ ‖y - x‖ ∧ ‖y - x‖ < 1}
  have hE_meas : MeasurableSet E :=
    hS_meas.inter ((measurableSet_lt measurable_const (measurable_id.sub measurable_const).norm).inter
      (measurableSet_lt (measurable_id.sub measurable_const).norm measurable_const))
  have hA_meas : ∀ k, MeasurableSet (Aset k) := fun k =>
    hS_meas.inter ((measurableSet_le measurable_const (measurable_id.sub measurable_const).norm).inter
      (measurableSet_lt (measurable_id.sub measurable_const).norm measurable_const))
  have hF_meas : MeasurableSet Fset :=
    hS_meas.inter ((measurableSet_le measurable_const (measurable_id.sub measurable_const).norm).inter
      (measurableSet_lt (measurable_id.sub measurable_const).norm measurable_const))
  have hE_int : Integrable (E.indicator (fun y : X => ‖y - x‖ ^ (-(3 : ℝ)))) volume := by
    refine ((integrableOn_const (C := (1 : ℝ)) hS_fin).integrable_indicator hS_meas).const_mul (w ^ (-(3 : ℝ)))
      |>.mono' ?_ (.of_forall fun y => ?_)
    · exact ((measurable_id.sub measurable_const).norm.pow_const _).aestronglyMeasurable.indicator hE_meas
    · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)]
      by_cases hyE : y ∈ E
      · rw [Set.indicator_of_mem hyE, Set.indicator_of_mem hyE.1, mul_one]
        exact Real.rpow_le_rpow_of_nonpos hw_pos hyE.2.1.le (by norm_num)
      · rw [Set.indicator_of_notMem hyE]
        exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  let gA : ℕ → X → ℝ := fun k => (Aset k).indicator (fun _ => ((2 : ℝ) ^ k * w) ^ (-(3 : ℝ)))
  let gF : X → ℝ := Fset.indicator (fun _ => (R / 16) ^ (-(3 : ℝ)))
  have hgA_int : ∀ k, Integrable (gA k) volume := fun k =>
    (integrableOn_const (ne_top_of_le_ne_top hS_fin (measure_mono (show Aset k ⊆ S from fun _ hy => hy.1)))).integrable_indicator
      (hA_meas k)
  have hgF_int : Integrable gF volume :=
    (integrableOn_const (ne_top_of_le_ne_top hS_fin (measure_mono (show Fset ⊆ S from fun _ hy => hy.1)))).integrable_indicator
      hF_meas
  have hpt : ∀ y : X, E.indicator (fun z : X => ‖z - x‖ ^ (-(3 : ℝ))) y ≤
      (∑ k ∈ Finset.range N, gA k y) + gF y := by
    intro y
    have hnnA : 0 ≤ ∑ k ∈ Finset.range N, gA k y :=
      Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => by positivity) y
    have hnnF : 0 ≤ gF y := Set.indicator_nonneg (fun _ _ => by positivity) y
    by_cases hyE : y ∈ E
    · rw [Set.indicator_of_mem hyE]
      by_cases hyF : R / 16 ≤ ‖y - x‖
      · have hmF : y ∈ Fset := ⟨hyE.1, hyF, hyE.2.2⟩
        have hle : ‖y - x‖ ^ (-(3 : ℝ)) ≤ gF y := by
          dsimp [gF]; rw [Set.indicator_of_mem hmF]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hyF (by norm_num)
        linarith
      · push Not at hyF
        have hex_k : ∃ k ∈ Finset.range N, (2 : ℝ) ^ k * w ≤ ‖y - x‖ ∧
            ‖y - x‖ < (2 : ℝ) ^ (k + 1) * w := by
          have hset_ne : (Finset.range (N + 1)).filter (fun k => (2 : ℝ) ^ k * w ≤ ‖y - x‖) |>.Nonempty := by
            refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), ?_⟩⟩
            simpa using hyE.2.1.le
          let Sfin := (Finset.range (N + 1)).filter (fun k => (2 : ℝ) ^ k * w ≤ ‖y - x‖)
          let k := Sfin.max' hset_ne
          have hk_mem := Finset.max'_mem Sfin hset_ne
          have hk_le : (2 : ℝ) ^ k * w ≤ ‖y - x‖ := (Finset.mem_filter.mp hk_mem).2
          have hk_ltN : k < N := by
            by_contra hge
            push Not at hge
            have hk_eq : k = N := le_antisymm (Nat.lt_succ_iff.mp (Finset.mem_range.mp
              (Finset.mem_filter.mp hk_mem).1)) hge
            rw [hk_eq] at hk_le
            linarith
          have hk_upper : ‖y - x‖ < (2 : ℝ) ^ (k + 1) * w := by
            by_contra hge
            push Not at hge
            have hmem1 : k + 1 ∈ Sfin := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), hge⟩
            have hmax := Finset.le_max' Sfin (k + 1) hmem1
            omega
          exact ⟨k, Finset.mem_range.mpr hk_ltN, hk_le, hk_upper⟩
        obtain ⟨k, hk_range, hk1, hk2⟩ := hex_k
        have hmA : y ∈ Aset k := ⟨hyE.1, hk1, lt_min hk2 hyF⟩
        have hle1 : ‖y - x‖ ^ (-(3 : ℝ)) ≤ gA k y := by
          dsimp [gA]; rw [Set.indicator_of_mem hmA]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hk1 (by norm_num)
        have hle2 : gA k y ≤ ∑ j ∈ Finset.range N, gA j y :=
          Finset.single_le_sum (f := fun j => gA j y) (fun j _ => Set.indicator_nonneg (fun _ _ => by positivity) y) hk_range
        linarith
    · rw [Set.indicator_of_notMem hyE]; linarith
  have hA_sum_both : ∀ s : Finset ℕ,
      Integrable (fun y : X => ∑ k ∈ s, gA k y) volume ∧
      (∫ y : X, ∑ k ∈ s, gA k y) = ∑ k ∈ s, ∫ y : X, gA k y := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [integrable_zero]
    | cons a s ha ih =>
      have h1 : (fun y : X => ∑ k ∈ Finset.cons a s ha, gA k y) =
          fun y : X => gA a y + ∑ k ∈ s, gA k y := by
        funext y; exact Finset.sum_cons ha
      rw [h1, Finset.sum_cons ha]
      exact ⟨(hgA_int a).add ih.1, by rw [integral_add (hgA_int a) ih.1, ih.2]⟩
  have hA_sum_int : Integrable (fun y : X => ∑ k ∈ Finset.range N, gA k y) volume :=
    (hA_sum_both (Finset.range N)).1
  have hint_le : (∫ y : X, E.indicator (fun z : X => ‖z - x‖ ^ (-(3 : ℝ))) y) ≤
      (∑ k ∈ Finset.range N, ∫ y : X, gA k y) + ∫ y : X, gF y := by
    have hsum_int : Integrable (fun y : X => (∑ k ∈ Finset.range N, gA k y) + gF y) volume :=
      hA_sum_int.add hgF_int
    calc
      _ ≤ ∫ y : X, ((∑ k ∈ Finset.range N, gA k y) + gF y) :=
        integral_mono hE_int hsum_int hpt
      _ = (∑ k ∈ Finset.range N, ∫ y : X, gA k y) + ∫ y : X, gF y := by
        rw [integral_add hA_sum_int hgF_int, (hA_sum_both (Finset.range N)).2]
  have hF_bound : (∫ y : X, gF y) ≤ (16 / R) ^ 3 * (12 / R) * w := by
    dsimp [gF]
    rw [integral_indicator hF_meas, setIntegral_const, smul_eq_mul]
    have hvolF : volume.real Fset ≤ (12 / R) * w :=
      le_trans (ENNReal.toReal_mono hS_fin (measure_mono fun _ hy => hy.1)) hS_vol
    have hpow : (R / 16) ^ (-(3 : ℝ)) = (16 / R) ^ 3 := by
      rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← inv_pow, inv_div]
    rw [hpow]
    have h1 := mul_le_mul_of_nonneg_right hvolF (by positivity : (0 : ℝ) ≤ (16 / R) ^ 3)
    linarith
  have hA_term : ∀ k : ℕ, (∫ y : X, gA k y) ≤ 512 * ((1 / 2 : ℝ) ^ k) := by
    intro k
    dsimp [gA]
    rw [integral_indicator (hA_meas k), setIntegral_const, smul_eq_mul]
    by_cases hk : (2 : ℝ) ^ k * w < R / 16
    · have hρ_pos : 0 < (2 : ℝ) ^ (k + 1) * w := by positivity
      have hρ_le : (2 : ℝ) ^ (k + 1) * w ≤ R / 8 := by rw [pow_succ]; linarith
      have hsub : Aset k ⊆ S ∩ ball x ((2 : ℝ) ^ (k + 1) * w) := fun y hy =>
        ⟨hy.1, mem_ball_iff_norm.mpr (lt_of_lt_of_le hy.2.2 (min_le_left _ _))⟩
      have hvolA : volume.real (Aset k) ≤ 128 * w * ((2 : ℝ) ^ (k + 1) * w) ^ 2 := by
        have h1 : volume.real (Aset k) ≤ volume.real (S ∩ ball x ((2 : ℝ) ^ (k + 1) * w)) :=
          ENNReal.toReal_mono (ne_top_of_le_ne_top hS_fin (measure_mono inter_subset_left))
            (measure_mono hsub)
        exact h1.trans (shell_ball_vol_le hrb hrba hra hx hρ_pos hρ_le)
      have hpow : ((2 : ℝ) ^ k * w) ^ (-(3 : ℝ)) = (((2 : ℝ) ^ k * w) ^ 3)⁻¹ := by
        rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      rw [hpow]
      have hpos3 : 0 < ((2 : ℝ) ^ k * w) ^ 3 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hvolA (inv_nonneg.mpr hpos3.le)
      have hsimp : 128 * w * ((2 : ℝ) ^ (k + 1) * w) ^ 2 * (((2 : ℝ) ^ k * w) ^ 3)⁻¹ =
          512 * ((1 / 2 : ℝ) ^ k) := by
        have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        rw [pow_succ, one_div, inv_pow]
        field_simp [h2k, hw_pos.ne']
        ring
      linarith
    · push Not at hk
      have hempty : Aset k = ∅ := by
        ext y
        simp only [Aset, mem_setOf_eq, mem_empty_iff_false, iff_false]
        intro hy
        have h1 : ‖y - x‖ < R / 16 := lt_of_lt_of_le hy.2.2 (min_le_right _ _)
        linarith [hy.2.1]
      rw [hempty, measureReal_empty, zero_mul]
      positivity
  have hgeom : (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) ≤ 2 := by
    have h1 := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) N
    rw [h1]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
    have heq : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
    linarith
  have hA_sum : (∑ k ∈ Finset.range N, ∫ y : X, gA k y) ≤ 1024 := by
    calc
      (∑ k ∈ Finset.range N, ∫ y : X, gA k y) ≤ ∑ k ∈ Finset.range N, 512 * ((1 / 2 : ℝ) ^ k) :=
        Finset.sum_le_sum fun k _ => hA_term k
      _ = 512 * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 512 * 2 := mul_le_mul_of_nonneg_left hgeom (by norm_num)
      _ = 1024 := by norm_num
  linarith


end Tf098

end
