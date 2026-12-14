import Mathlib
import Conjectures.Tfc.Tf095.Response

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Tf096

abbrev X := Tf095.X
abbrev W := Tf095.W
abbrev A := Tf095.A
abbrev B := Tf095.B
abbrev Q := Tf095.Q
abbrev R := Tf095.R
abbrev M := Tf095.M
abbrev G := Tf095.G
abbrev area := Tf095.area
abbrev Ent := Tf095.Ent
abbrev centered := Tf095.centered
abbrev μW := Tf095.μW

def vol (E : Set X) : ℝ := (volume E).toReal

def strong2 (v : ℕ → X → ℝ) (b : X → ℝ) : Prop :=
  Tendsto (fun j => eLpNorm (fun x => v j x - b x) (ENNReal.ofReal 2) volume) atTop (nhds 0)

def conclusions (s : ℕ → ℝ) (f : ℕ → X → ℝ) (h : X → ℝ) : Prop :=
  let level := fun j => {x : X | 1 / 2 < f j x}
  let ind := fun (j : ℕ) (x : X) => if x ∈ level j then (1 : ℝ) else 0
  let shell := fun (j : ℕ) (x : X) => s j * (ind j x - B x)
  let raw := fun (j : ℕ) (x : X) => s j * (f j x - B x)
  Tendsto (fun j => (s j) ^ 2 * (vol (level j) - 1)) atTop (nhds (2 * area h)) ∧
  strong2 (fun j x => s j * (f j x - ind j x)) h ∧
  Tendsto (fun j => area (shell j)) atTop (nhds (2 * area h)) ∧
  (∀ g : X → ℝ, MemLp g 2 volume →
    Tendsto (fun j => ∫ x : X, shell j x * g x) atTop (nhds 0) ∧
    Tendsto (fun j => ∫ x : X, raw j x * g x) atTop (nhds (∫ x : X, h x * g x))) ∧
  Tendsto (fun j => area (fun x => raw j x - h x)) atTop (nhds (2 * area h))

/-! ### Part 1: Elementary bounded multipliers m₁ and m₂ -/

def m1 (t : ℝ) : ℝ :=
  if t = 1 then 1 else if t = 0 then 0 else if 1 / 2 < t then (t - 1) / (t * Real.log t) else 1 / Real.log t

def phi (t : ℝ) : ℝ :=
  2 * t ^ 2 * Real.log t - t ^ 2 + (if 1 / 2 < t then 1 else 0)

def m2 (t : ℝ) : ℝ :=
  if t = 1 then 2 else if t = 0 then 0 else phi t / (t * Real.log t) ^ 2

lemma m1_measurable : Measurable m1 := by
  unfold m1
  refine Measurable.ite (measurableSet_singleton 1) measurable_const ?_
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  refine Measurable.ite measurableSet_Ioi ?_ ?_
  · exact (measurable_id.sub measurable_const).div (measurable_id.mul Real.measurable_log)
  · exact measurable_const.div Real.measurable_log

lemma m2_measurable : Measurable m2 := by
  unfold m2 phi
  refine Measurable.ite (measurableSet_singleton 1) measurable_const ?_
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have hphi : Measurable (fun t : ℝ => 2 * t ^ 2 * Real.log t - t ^ 2 + (if 1 / 2 < t then (1 : ℝ) else 0)) := by
    refine (((measurable_const.mul (measurable_id.pow_const 2)).mul Real.measurable_log).sub
      (measurable_id.pow_const 2)).add ?_
    exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
  exact hphi.div ((measurable_id.mul Real.measurable_log).pow_const 2)

lemma m1_mul_log {t : ℝ} (ht : 0 ≤ t) :
    m1 t * (t * Real.log t) = t - (if 1 / 2 < t then 1 else 0) := by
  unfold m1
  by_cases h1 : t = 1
  · subst h1; simp [Real.log_one]; norm_num
  · rw [if_neg h1]
    by_cases h0 : t = 0
    · subst h0; simp
    · rw [if_neg h0]
      have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
      have hlog_ne : Real.log t ≠ 0 := by
        intro hlog
        rcases Real.log_eq_zero.mp hlog with rfl | rfl | rfl
        · exact h0 rfl
        · exact h1 rfl
        · linarith
      have htl_ne : t * Real.log t ≠ 0 := mul_ne_zero h0 hlog_ne
      by_cases hhalf : 1 / 2 < t
      · rw [if_pos hhalf, if_pos hhalf]
        exact div_mul_cancel₀ (t - 1) htl_ne
      · rw [if_neg hhalf, if_neg hhalf]
        field_simp [hlog_ne]; ring

lemma abs_m1_le {t : ℝ} (ht : 0 ≤ t) : |m1 t| ≤ 2 := by
  unfold m1
  by_cases h1 : t = 1
  · rw [if_pos h1]; norm_num
  · rw [if_neg h1]
    by_cases h0 : t = 0
    · rw [if_pos h0]; norm_num
    · rw [if_neg h0]
      have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
      have hlog_ne : Real.log t ≠ 0 := by
        intro hlog
        rcases Real.log_eq_zero.mp hlog with rfl | rfl | rfl
        · exact h0 rfl
        · exact h1 rfl
        · linarith
      have htl_pos : 0 < |t * Real.log t| := abs_pos.mpr (mul_ne_zero h0 hlog_ne)
      by_cases hhalf : 1 / 2 < t
      · rw [if_pos hhalf, abs_div, div_le_iff₀ htl_pos]
        exact Tf095.abs_sub_one_le_two_mul_log hhalf.le
      · rw [if_neg hhalf]
        have hle : t ≤ 1 / 2 := not_lt.mp hhalf
        have hsm := Tf095.small_le_two_mul_abs_log ht hle
        have hEq : |1 / Real.log t| = t / |t * Real.log t| := by
          rw [abs_div, abs_one, abs_mul, abs_of_pos ht_pos]
          field_simp [ht_pos.ne', (abs_pos.mpr hlog_ne).ne']
        rw [hEq, div_le_iff₀ htl_pos]
        exact hsm

lemma m2_mul_log_sq {t : ℝ} (ht : 0 ≤ t) :
    m2 t * (t * Real.log t) ^ 2 = phi t := by
  unfold m2 phi
  by_cases h1 : t = 1
  · subst h1; simp [Real.log_one]; norm_num
  · rw [if_neg h1]
    by_cases h0 : t = 0
    · subst h0; simp
    · rw [if_neg h0]
      have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
      have hlog_ne : Real.log t ≠ 0 := by
        intro hlog
        rcases Real.log_eq_zero.mp hlog with rfl | rfl | rfl
        · exact h0 rfl
        · exact h1 rfl
        · linarith
      have htl_ne : (t * Real.log t) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero h0 hlog_ne)
      exact div_mul_cancel₀ _ htl_ne

lemma abs_m2_le {t : ℝ} (ht : 0 ≤ t) : |m2 t| ≤ 16 := by
  unfold m2
  by_cases h1 : t = 1
  · rw [if_pos h1]; norm_num
  · rw [if_neg h1]
    by_cases h0 : t = 0
    · rw [if_pos h0]; norm_num
    · rw [if_neg h0]
      have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
      have hlog_ne : Real.log t ≠ 0 := by
        intro hlog
        rcases Real.log_eq_zero.mp hlog with rfl | rfl | rfl
        · exact h0 rfl
        · exact h1 rfl
        · linarith
      have htl_pos : 0 < (t * Real.log t) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero h0 hlog_ne)
      rw [abs_div, abs_of_pos htl_pos, div_le_iff₀ htl_pos]
      unfold phi
      by_cases hhalf : 1 / 2 < t
      · rw [if_pos hhalf]
        have h := Tf095.abs_sq_sub_one_sub_two_ent_le hhalf.le
        have heq : |2 * t ^ 2 * Real.log t - t ^ 2 + 1| = |t ^ 2 - 1 - 2 * (t ^ 2 * Real.log t)| := by
          rw [← abs_neg]; congr 1; ring
        rw [heq]; exact h
      · rw [if_neg hhalf, add_zero]
        have hle : t ≤ 1 / 2 := not_lt.mp hhalf
        have hsq := Tf095.small_sq_le_four_sq_mul_log ht hle
        have hsl := Tf095.small_sq_log_le_two_sq_mul_log ht hle
        have htri : |2 * t ^ 2 * Real.log t - t ^ 2| ≤ 2 * |t ^ 2 * Real.log t| + t ^ 2 := by
          calc |2 * t ^ 2 * Real.log t - t ^ 2|
              ≤ |2 * t ^ 2 * Real.log t| + |t ^ 2| := abs_sub _ _
            _ = 2 * |t ^ 2 * Real.log t| + t ^ 2 := by
                rw [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (sq_nonneg t)]
        linarith

lemma tendsto_m1_one : Tendsto m1 (nhds 1) (nhds 1) := by
  have hslope : Tendsto (fun t : ℝ => (Real.log t - Real.log 1) / (t - 1)) (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
    have hd : HasDerivAt Real.log 1 1 := by
      simpa using Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)
    exact hasDerivAt_iff_tendsto_slope.mp hd |>.congr (fun t => by simp [slope_def_field])
  have hinv_slope : Tendsto (fun t : ℝ => (t - 1) / Real.log t) (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
    have h1 := hslope.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simp only [inv_one] at h1
    refine h1.congr fun t => ?_
    simp [Real.log_one]
  have hprod : Tendsto (fun t : ℝ => (1 / t) * ((t - 1) / Real.log t)) (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
    have ht : Tendsto (fun t : ℝ => (1 : ℝ) / t) (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
      have hdiv : Tendsto (fun t : ℝ => (1 : ℝ) / t) (nhds 1) (nhds ((1 : ℝ) / 1)) :=
        tendsto_const_nhds.div tendsto_id (by norm_num : (1 : ℝ) ≠ 0)
      rw [div_one] at hdiv
      exact hdiv.mono_left nhdsWithin_le_nhds
    simpa using ht.mul hinv_slope
  rw [Metric.tendsto_nhdsWithin_nhds] at hprod
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hprod ε hε
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun t ht => ?_⟩
  by_cases h1 : t = 1
  · subst h1; simp [m1, hε]
  · have ht_lt : dist t 1 < δ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht_half : 1 / 2 < t := by
      rw [Real.dist_eq] at ht
      have := (abs_lt.mp (lt_of_lt_of_le ht (min_le_right _ _))).1
      linarith
    have hm1_eq : m1 t = (1 / t) * ((t - 1) / Real.log t) := by
      unfold m1
      rw [if_neg h1, if_neg (by linarith : t ≠ 0), if_pos ht_half]
      ring
    rw [hm1_eq]
    exact hball (by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using h1) ht_lt

private lemma phi_rem_bound {t : ℝ} (ht : 0 < t) :
    |2 * t ^ 2 * Real.log t - t ^ 2 + 1 - 2 * (t - 1) ^ 2| ≤ (4 / 3 : ℝ) * |t - 1| ^ 3 := by
  let r : ℝ → ℝ := fun s => 2 * s ^ 2 * Real.log s - 3 * s ^ 2 + 4 * s - 1
  have hr_eq : ∀ s : ℝ, 2 * s ^ 2 * Real.log s - s ^ 2 + 1 - 2 * (s - 1) ^ 2 = r s := fun s => by
    dsimp only [r]; ring
  rw [hr_eq]
  have hr_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt r (4 * (s * Real.log s - (s - 1))) s := by
    intro s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    have h1 : HasDerivAt (fun u : ℝ => 2 * u ^ 2) (4 * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul (2 : ℝ) using 1; ring
    have h2 : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs0
    have h12 : HasDerivAt (fun u : ℝ => 2 * u ^ 2 * Real.log u)
        (4 * s * Real.log s + 2 * s ^ 2 * s⁻¹) s := h1.mul h2
    have h3 : HasDerivAt (fun u : ℝ => 3 * u ^ 2) (6 * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul (3 : ℝ) using 1; ring
    have h4 : HasDerivAt (fun u : ℝ => 4 * u) 4 s := by
      simpa using (hasDerivAt_id' s).const_mul (4 : ℝ)
    have hall := ((h12.sub h3).add h4).sub (hasDerivAt_const s (1 : ℝ))
    convert hall using 1
    field_simp [hs0]; ring
  have hr_mono : MonotoneOn r (Set.Ioi (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact fun s hs => (hr_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hr_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 < s := interior_subset hs
      rw [(hr_deriv s hs0).deriv]
      linarith [Tf095.sub_one_le_mul_log hs0]
  let q : ℝ → ℝ := fun s => (4 / 3 : ℝ) * (s - 1) ^ 3 - r s
  have hq_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt q (4 * ((s - 1) ^ 2 - (s * Real.log s - (s - 1)))) s := by
    intro s hs
    have h1 : HasDerivAt (fun u : ℝ => (4 / 3 : ℝ) * (u - 1) ^ 3) (4 * (s - 1) ^ 2) s := by
      have hp : HasDerivAt (fun u : ℝ => (u - 1) ^ 3) (3 * (s - 1) ^ 2) s := by
        have hsub : HasDerivAt (fun u : ℝ => u - 1) 1 s := (hasDerivAt_id' s).sub_const (1 : ℝ)
        convert hsub.pow 3 using 1; ring
      convert hp.const_mul (4 / 3 : ℝ) using 1; ring
    convert h1.sub (hr_deriv s hs) using 1; ring
  have hq_mono : MonotoneOn q (Set.Ioi (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact fun s hs => (hq_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hq_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 < s := interior_subset hs
      rw [(hq_deriv s hs0).deriv]
      linarith [Tf095.mul_log_sub_sub_one_le_sq hs0]
  have hr1 : r 1 = 0 := by dsimp only [r]; simp [Real.log_one]; norm_num
  have hq1 : q 1 = 0 := by dsimp only [q]; rw [hr1]; norm_num
  rcases le_or_gt 1 t with h1t | ht1
  · have hlo : 0 ≤ r t := by rw [← hr1]; exact hr_mono (by norm_num) ht h1t
    have hhi : 0 ≤ q t := by rw [← hq1]; exact hq_mono (by norm_num) ht h1t
    rw [abs_of_nonneg hlo, abs_of_nonneg (by linarith : 0 ≤ t - 1)]
    dsimp only [q] at hhi; linarith
  · have hhi : r t ≤ 0 := by rw [← hr1]; exact hr_mono ht (by norm_num) ht1.le
    have hlo : q t ≤ 0 := by rw [← hq1]; exact hq_mono ht (by norm_num) ht1.le
    rw [abs_of_nonpos hhi, abs_of_nonpos (by linarith : t - 1 ≤ 0)]
    dsimp only [q] at hlo
    have : (-(t - 1)) ^ 3 = -((t - 1) ^ 3) := by ring
    linarith

lemma tendsto_m2_one : Tendsto m2 (nhds 1) (nhds 2) := by
  have h1 : Tendsto (fun t : ℝ => 2 * (m1 t) ^ 2) (nhds 1) (nhds 2) := by
    simpa using (tendsto_m1_one.pow 2).const_mul (2 : ℝ)
  rw [Metric.tendsto_nhds_nhds] at h1 ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := h1 (ε / 2) (half_pos hε)
  refine ⟨min (min δ (1 / 2)) (ε / 16), lt_min (lt_min hδ (by norm_num)) (by positivity), fun t ht => ?_⟩
  by_cases ht1 : t = 1
  · subst ht1; simp [m2, hε]
  · have ht_δ : dist t 1 < δ := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _))
    have ht_half : 1 / 2 < t := by
      rw [Real.dist_eq] at ht
      have := (abs_lt.mp (lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _)))).1
      linarith
    have ht_eps : |t - 1| < ε / 16 := by
      rw [Real.dist_eq] at ht
      exact lt_of_lt_of_le ht (min_le_right _ _)
    have ht0 : 0 < t := by linarith
    have hlog_ne : Real.log t ≠ 0 := by
      intro hlog
      rcases Real.log_eq_zero.mp hlog with h | h | h
      · linarith
      · exact ht1 h
      · linarith
    have htl_ne : t * Real.log t ≠ 0 := mul_ne_zero ht0.ne' hlog_ne
    have hm1_eq : m1 t = (t - 1) / (t * Real.log t) := by
      unfold m1; rw [if_neg ht1, if_neg ht0.ne', if_pos ht_half]
    have hm2_sub : m2 t - 2 * (m1 t) ^ 2 =
        (2 * t ^ 2 * Real.log t - t ^ 2 + 1 - 2 * (t - 1) ^ 2) / (t * Real.log t) ^ 2 := by
      unfold m2 phi
      rw [if_neg ht1, if_neg ht0.ne', if_pos ht_half, hm1_eq]
      field_simp [htl_ne]
    have hrem_abs : |m2 t - 2 * (m1 t) ^ 2| ≤ (16 / 3 : ℝ) * |t - 1| := by
      rw [hm2_sub, abs_div, abs_of_pos (sq_pos_of_ne_zero htl_ne)]
      have hrb := phi_rem_bound ht0
      have hm1_bd : ((t - 1) / (t * Real.log t)) ^ 2 ≤ 4 := by
        have h := abs_m1_le ht0.le
        rw [hm1_eq] at h
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs] at hsq; norm_num at hsq; exact hsq
      have hsq_le : (t - 1) ^ 2 ≤ 4 * (t * Real.log t) ^ 2 := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_ne_zero htl_ne)] at hm1_bd; exact hm1_bd
      rw [div_le_iff₀ (sq_pos_of_ne_zero htl_ne)]
      calc |2 * t ^ 2 * Real.log t - t ^ 2 + 1 - 2 * (t - 1) ^ 2|
          ≤ (4 / 3 : ℝ) * |t - 1| ^ 3 := hrb
        _ = (4 / 3 : ℝ) * |t - 1| * (t - 1) ^ 2 := by rw [pow_succ', sq_abs]; ring
        _ ≤ (4 / 3 : ℝ) * |t - 1| * (4 * (t * Real.log t) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = (16 / 3 : ℝ) * |t - 1| * (t * Real.log t) ^ 2 := by ring
    have h1_dist := hball ht_δ
    rw [Real.dist_eq] at h1_dist ⊢
    calc |m2 t - 2|
        = |(m2 t - 2 * (m1 t) ^ 2) + (2 * (m1 t) ^ 2 - 2)| := by congr 1; ring
      _ ≤ |m2 t - 2 * (m1 t) ^ 2| + |2 * (m1 t) ^ 2 - 2| := abs_add_le _ _
      _ < (16 / 3 : ℝ) * (ε / 16) + ε / 2 := by linarith
      _ < ε := by linarith

/-! ### Part 2: Level sets, radial shell identity, and volume/integral identities -/

lemma level_measure_ne_top {f : X → ℝ} (hf : A f) :
    volume {x : X | 1 / 2 < f x} ≠ ⊤ := by
  let f₀ := hf.1.mk f
  have hmeas : Measurable f₀ := hf.1.measurable_mk
  have hae : f =ᵐ[volume] f₀ := hf.1.ae_eq_mk
  have hset_ae : ({x : X | 1 / 2 < f x} : Set X) =ᵐ[volume] {x : X | 1 / 2 < f₀ x} := by
    filter_upwards [hae] with x hx
    show (1 / 2 < f x) ↔ (1 / 2 < f₀ x)
    rw [hx]
  rw [measure_congr hset_ae]
  have hsq : Integrable (fun x => (f₀ x) ^ 2) volume :=
    (Tf095.A_sq_integrable hf).congr (hae.mono fun x hx => by simp only [hx])
  have hfin : ∫⁻ x : X, ‖(f₀ x) ^ 2‖ₑ ∂volume < ∞ := hsq.hasFiniteIntegral
  have hmset : MeasurableSet {x : X | 1 / 2 < f₀ x} :=
    show MeasurableSet (f₀ ⁻¹' Set.Ioi (1 / 2 : ℝ)) from measurableSet_Ioi.preimage hmeas
  have hle : ENNReal.ofReal (1 / 4 : ℝ) * volume {x : X | 1 / 2 < f₀ x} ≤
      ∫⁻ x : X, ‖(f₀ x) ^ 2‖ₑ ∂volume := by
    calc ENNReal.ofReal (1 / 4 : ℝ) * volume {x : X | 1 / 2 < f₀ x}
        = ∫⁻ _ in {x : X | 1 / 2 < f₀ x}, ENNReal.ofReal (1 / 4 : ℝ) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in {x : X | 1 / 2 < f₀ x}, ‖(f₀ x) ^ 2‖ₑ ∂volume := by
          refine setLIntegral_mono' hmset fun x hx => ?_
          rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [show (1 / 2 : ℝ) < f₀ x from hx])
      _ ≤ ∫⁻ x : X, ‖(f₀ x) ^ 2‖ₑ ∂volume := setLIntegral_le_lintegral _ _
  intro htop
  rw [htop, ENNReal.mul_top (by positivity : ENNReal.ofReal (1 / 4 : ℝ) ≠ 0)] at hle
  exact not_top_lt (lt_of_le_of_lt hle hfin)

lemma ind_integrable {f : X → ℝ} (hf : A f) :
    Integrable (fun x : X => if 1 / 2 < f x then (1 : ℝ) else 0) volume := by
  let f₀ := hf.1.mk f
  have hmeas : Measurable f₀ := hf.1.measurable_mk
  have hae : f =ᵐ[volume] f₀ := hf.1.ae_eq_mk
  have hset_ae : ({x : X | 1 / 2 < f x} : Set X) =ᵐ[volume] {x : X | 1 / 2 < f₀ x} := by
    filter_upwards [hae] with x hx
    show (1 / 2 < f x) ↔ (1 / 2 < f₀ x)
    rw [hx]
  have hmset : MeasurableSet {x : X | 1 / 2 < f₀ x} :=
    show MeasurableSet (f₀ ⁻¹' Set.Ioi (1 / 2 : ℝ)) from measurableSet_Ioi.preimage hmeas
  have hfin : volume {x : X | 1 / 2 < f₀ x} < ∞ := by
    rw [← measure_congr hset_ae]; exact (level_measure_ne_top hf).lt_top
  have hint0 : Integrable ({x : X | 1 / 2 < f₀ x}.indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const hfin.ne).integrable_indicator hmset
  refine hint0.congr ?_
  filter_upwards [hae] with x hx
  simp only [Set.indicator, Set.mem_ofPred_eq, hx]

lemma integral_ind_eq_vol {f : X → ℝ} (hf : A f) :
    (∫ x : X, if 1 / 2 < f x then (1 : ℝ) else 0) = vol {x : X | 1 / 2 < f x} := by
  let f₀ := hf.1.mk f
  have hmeas : Measurable f₀ := hf.1.measurable_mk
  have hae : f =ᵐ[volume] f₀ := hf.1.ae_eq_mk
  have hset_ae : ({x : X | 1 / 2 < f x} : Set X) =ᵐ[volume] {x : X | 1 / 2 < f₀ x} := by
    filter_upwards [hae] with x hx
    show (1 / 2 < f x) ↔ (1 / 2 < f₀ x)
    rw [hx]
  have hmset : MeasurableSet {x : X | 1 / 2 < f₀ x} :=
    show MeasurableSet (f₀ ⁻¹' Set.Ioi (1 / 2 : ℝ)) from measurableSet_Ioi.preimage hmeas
  calc (∫ x : X, if 1 / 2 < f x then (1 : ℝ) else 0)
      = ∫ x : X, ({x : X | 1 / 2 < f₀ x}.indicator (fun _ => (1 : ℝ))) x := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with x hx
        simp only [Set.indicator, Set.mem_ofPred_eq, hx]
    _ = (volume {x : X | 1 / 2 < f₀ x}).toReal := by
        rw [integral_indicator_const _ hmset, smul_eq_mul, mul_one, Measure.real]
    _ = vol {x : X | 1 / 2 < f x} := by
        unfold vol; rw [measure_congr hset_ae]

lemma integral_phi_eq {f : X → ℝ} (hf : A f) :
    (∫ x : X, phi (f x)) = vol {x : X | 1 / 2 < f x} - 1 := by
  have h1 : Integrable (fun x : X => 2 * (f x) ^ 2 * Real.log (f x)) volume := by
    refine (Tf095.A_ent_integrable hf).const_mul 2 |>.congr (.of_forall fun x => by ring)
  have h2 : Integrable (fun x : X => (f x) ^ 2) volume := Tf095.A_sq_integrable hf
  have h12 : Integrable (fun x : X => 2 * (f x) ^ 2 * Real.log (f x) - (f x) ^ 2) volume := h1.sub h2
  have h3 : Integrable (fun x : X => if 1 / 2 < f x then (1 : ℝ) else 0) volume := ind_integrable hf
  have hsplit : (∫ x : X, phi (f x)) =
      (∫ x : X, 2 * (f x) ^ 2 * Real.log (f x)) - (∫ x : X, (f x) ^ 2) +
      (∫ x : X, if 1 / 2 < f x then (1 : ℝ) else 0) := by
    unfold phi
    rw [integral_add h12 h3, integral_sub h1 h2]
  rw [hsplit]
  have hent : (∫ x : X, 2 * (f x) ^ 2 * Real.log (f x)) = 2 * Ent f := by
    calc (∫ x : X, 2 * (f x) ^ 2 * Real.log (f x))
        = ∫ x : X, 2 * ((f x) ^ 2 * Real.log (f x)) := by congr 1; ext x; ring
      _ = 2 * Ent f := integral_const_mul _ _
  have hEnt0 : Ent f = 0 := hf.2.2.2.2.2.1
  rw [hent, hEnt0, mul_zero, zero_sub]
  have harea : (∫ x : X, (f x) ^ 2) = 1 := hf.2.2.2.2.1
  rw [harea, integral_ind_eq_vol hf]
  ring

lemma abs_vol_level_sub_one_le {f : X → ℝ} (hf : A f) :
    |vol {x : X | 1 / 2 < f x} - 1| ≤ 16 * M f := by
  rw [← integral_phi_eq hf]
  have hint : Integrable (fun x : X => 16 * (f x * Real.log (f x)) ^ 2) volume :=
    hf.2.2.2.2.2.2.const_mul 16
  have hphi_int : Integrable (fun x : X => phi (f x)) volume := by
    have h1 : Integrable (fun x : X => 2 * (f x) ^ 2 * Real.log (f x)) volume :=
      (Tf095.A_ent_integrable hf).const_mul 2 |>.congr (.of_forall fun x => by ring)
    exact (h1.sub (Tf095.A_sq_integrable hf)).add (ind_integrable hf)
  calc |∫ x : X, phi (f x)|
      ≤ ∫ x : X, |phi (f x)| := abs_integral_le_integral_abs
    _ ≤ ∫ x : X, 16 * (f x * Real.log (f x)) ^ 2 := by
        refine integral_mono_ae hphi_int.abs hint ?_
        filter_upwards [hf.2.1] with x hx
        rw [← m2_mul_log_sq hx, abs_mul, abs_of_nonneg (sq_nonneg (f x * Real.log (f x)))]
        exact mul_le_mul_of_nonneg_right (abs_m2_le hx) (sq_nonneg _)
    _ = 16 * M f := integral_const_mul _ _

lemma integral_B_eq_one : (∫ x : X, B x) = 1 := by
  have hball : volume.real (ball (0 : X) R) = 1 := by
    rw [Tf095.volume_real_ball_eq R Tf093.R_pos.le, div_self Tf093.R_pos.ne', one_pow]
  have hEq : (fun x : X => B x) = (ball (0 : X) R).indicator (fun _ => (1 : ℝ)) := by
    ext x; unfold B Tf095.B Tf093.B
    simp [Set.indicator, Metric.mem_ball, dist_zero_right]
  rw [hEq, integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one, hball]

lemma B_integrable : Integrable B volume := by
  have hEq : (fun x : X => B x) = (ball (0 : X) R).indicator (fun _ => (1 : ℝ)) := by
    ext x; unfold B Tf095.B Tf093.B
    simp [Set.indicator, Metric.mem_ball, dist_zero_right]
  show Integrable (fun x : X => B x) volume
  rw [hEq]
  exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball

/-- Key radial shell identity: for any centered `f ∈ A`, `∫ (1_{f > 1/2} - B)² = |vol {f > 1/2} - 1|`. -/
lemma integral_ind_sub_B_sq_eq {f : X → ℝ} (hf : A f) (hfc : centered f) :
    (∫ x : X, ((if 1 / 2 < f x then (1 : ℝ) else 0) - B x) ^ 2) =
      |vol {x : X | 1 / 2 < f x} - 1| := by
  obtain ⟨g, hg_anti, hfg⟩ := hfc
  have hI_ind := ind_integrable hf
  have hI_B := B_integrable
  have hR_nn : (0 : ℝ) ≤ R := Tf093.R_pos.le
  by_cases hR : 1 / 2 < g R
  · -- Case 1: {‖x‖ < R} ⊆ {1/2 < g ‖x‖}, so B ≤ ind a.e.
    have hpt : ∀ᵐ x ∂volume, ((if 1 / 2 < f x then (1 : ℝ) else 0) - B x) ^ 2 =
        (if 1 / 2 < f x then (1 : ℝ) else 0) - B x := by
      filter_upwards [hfg] with x hx
      rw [hx]
      by_cases hlt : ‖x‖ < R
      · have hgx : 1 / 2 < g ‖x‖ := lt_of_lt_of_le hR (hg_anti (norm_nonneg x) hR_nn hlt.le)
        have hBx : B x = 1 := by unfold B Tf095.B Tf093.B; rw [if_pos hlt]
        rw [if_pos hgx, hBx]; norm_num
      · have hBx : B x = 0 := by unfold B Tf095.B Tf093.B; rw [if_neg hlt]
        rw [hBx]; split_ifs <;> norm_num
    have hval : (∫ x : X, ((if 1 / 2 < f x then (1 : ℝ) else 0) - B x) ^ 2) =
        vol {x : X | 1 / 2 < f x} - 1 := by
      rw [integral_congr_ae hpt, integral_sub hI_ind hI_B, integral_ind_eq_vol hf, integral_B_eq_one]
    have hnn : 0 ≤ vol {x : X | 1 / 2 < f x} - 1 := by
      rw [← hval]; exact integral_nonneg fun _ => sq_nonneg _
    rw [hval, abs_of_nonneg hnn]
  · -- Case 2: g R ≤ 1/2, so {1/2 < g ‖x‖} ⊆ {‖x‖ < R}, hence ind ≤ B a.e.
    have hleR : g R ≤ 1 / 2 := not_lt.mp hR
    have hpt : ∀ᵐ x ∂volume, ((if 1 / 2 < f x then (1 : ℝ) else 0) - B x) ^ 2 =
        B x - (if 1 / 2 < f x then (1 : ℝ) else 0) := by
      filter_upwards [hfg] with x hx
      rw [hx]
      by_cases hlt : ‖x‖ < R
      · have hBx : B x = 1 := by unfold B Tf095.B Tf093.B; rw [if_pos hlt]
        rw [hBx]; split_ifs <;> norm_num
      · have hge : R ≤ ‖x‖ := not_lt.mp hlt
        have hgx : ¬ (1 / 2 < g ‖x‖) := not_lt.mpr (le_trans (hg_anti hR_nn (norm_nonneg x) hge) hleR)
        have hBx : B x = 0 := by unfold B Tf095.B Tf093.B; rw [if_neg hlt]
        rw [if_neg hgx, hBx]; norm_num
    have hval : (∫ x : X, ((if 1 / 2 < f x then (1 : ℝ) else 0) - B x) ^ 2) =
        1 - vol {x : X | 1 / 2 < f x} := by
      rw [integral_congr_ae hpt, integral_sub hI_B hI_ind, integral_ind_eq_vol hf, integral_B_eq_one]
    have hnp : vol {x : X | 1 / 2 < f x} - 1 ≤ 0 := by
      have hnn : 0 ≤ 1 - vol {x : X | 1 / 2 < f x} := by
        rw [← hval]; exact integral_nonneg fun _ => sq_nonneg _
      linarith
    rw [hval, abs_of_nonpos hnp]; ring

/-! ### Part 3: Subsequence principle & absolute continuity of L² integrals -/

lemma tendsto_real_of_subseq {a : ℕ → ℝ} {L : ℝ}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun j => a (φ (ψ j))) atTop (nhds L)) :
    Tendsto a atTop (nhds L) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ ε ≤ dist (a m) L := fun n => hfreq n
  choose g hg_ge hg_dist using hex
  let φ : ℕ → ℕ := Nat.rec (g 0) (fun _ prev => g (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n => by
    change φ n < g (φ n + 1)
    exact Nat.lt_of_succ_le (hg_ge (φ n + 1))
  have hφ_dist : ∀ n : ℕ, ε ≤ dist (a (φ n)) L := fun n => by
    cases n with
    | zero => exact hg_dist 0
    | succ k => exact hg_dist (φ k + 1)
  obtain ⟨ψ, _, hψ_tend⟩ := h φ hφ_mono
  obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp hψ_tend ε hε
  exact not_lt.mpr (hφ_dist (ψ j)) (hj j le_rfl)

lemma tendsto_eLpNorm_two_zero_iff_integral {u : ℕ → X → ℝ}
    (hu : ∀ j, MemLp (u j) 2 volume) :
    Tendsto (fun j => eLpNorm (u j) (ENNReal.ofReal 2) volume) atTop (nhds 0) ↔
      Tendsto (fun j => ∫ x : X, (u j x) ^ 2) atTop (nhds 0) := by
  have h2eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have heq : ∀ j, eLpNorm (u j) (ENNReal.ofReal 2) volume =
      ENNReal.ofReal (Real.sqrt (∫ x : X, (u j x) ^ 2)) := by
    intro j
    rw [h2eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top (hu j).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)]
    congr 1
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
      (hu j).integrable_sq.aestronglyMeasurable]
    rw [ENNReal.ofReal_toReal]
    · refine lintegral_congr fun x => ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    · exact ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mp
        (hu j).integrable_sq.hasFiniteIntegral).ne
  simp_rw [heq]
  constructor
  · intro ht
    have ht_real : Tendsto (fun j => Real.sqrt (∫ x : X, (u j x) ^ 2)) atTop (nhds 0) := by
      have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
      simp only [Function.comp_def, ENNReal.toReal_zero] at h1
      refine h1.congr fun j => ?_
      exact ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
    have hsq := ht_real.pow 2
    simp only [zero_pow (by norm_num : 2 ≠ 0)] at hsq
    refine hsq.congr fun j => ?_
    exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  · intro ht
    have hsqrt : Tendsto (fun j => Real.sqrt (∫ x : X, (u j x) ^ 2)) atTop (nhds 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp ht
    simpa [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hsqrt

/-- Absolute continuity of `∫_E g²` as `vol E → 0` for any `g ∈ L²`. -/
lemma tendsto_integral_indicator_sq_zero {g : X → ℝ} (hg : MemLp g 2 volume)
    {E : ℕ → Set X} (hE_meas : ∀ j, NullMeasurableSet (E j) volume)
    (hE_vol : Tendsto (fun j => vol (E j)) atTop (nhds 0))
    (hE_fin : ∀ j, volume (E j) ≠ ⊤) :
    Tendsto (fun j => ∫ x : X, (E j).indicator (fun y => (g y) ^ 2) x) atTop (nhds 0) := by
  have hg2 : Integrable (fun x : X => (g x) ^ 2) volume := hg.integrable_sq
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Truncation: ∫ (g² - min g² N) → 0 as N → ∞
  have hmin_asm : ∀ N : ℕ, AEStronglyMeasurable (fun x : X => min ((g x) ^ 2) (N : ℝ)) volume := fun N => by
    have hcont : Continuous (fun y : ℝ => min y (N : ℝ)) := continuous_id.min continuous_const
    exact hcont.comp_aestronglyMeasurable hg2.aestronglyMeasurable
  have htrunc : Tendsto (fun N : ℕ => ∫ x : X, ((g x) ^ 2 - min ((g x) ^ 2) (N : ℝ))) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _ : X, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => (g x) ^ 2) ?_ hg2 ?_ ?_
    · intro N
      exact hg2.aestronglyMeasurable.sub (hmin_asm N)
    · intro N
      refine .of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      have hmin_nn : 0 ≤ min ((g x) ^ 2) (N : ℝ) := le_min (sq_nonneg _) (Nat.cast_nonneg N)
      linarith
    · refine .of_forall fun x => ?_
      have hev : ∀ᶠ N : ℕ in atTop, (g x) ^ 2 - min ((g x) ^ 2) (N : ℝ) = 0 := by
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((g x) ^ 2)
        refine eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
        have hle : (g x) ^ 2 ≤ (N : ℝ) := le_trans hN₀ (Nat.cast_le.mpr hN)
        rw [min_eq_left hle, sub_self]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htrunc (ε / 2) (half_pos hε)
  have hN0 := hN N le_rfl
  have htail_lt : (∫ x : X, ((g x) ^ 2 - min ((g x) ^ 2) (N : ℝ))) < ε / 2 := by
    have hnn : 0 ≤ ∫ x : X, ((g x) ^ 2 - min ((g x) ^ 2) (N : ℝ)) :=
      integral_nonneg fun x => sub_nonneg.mpr (min_le_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hN0
    exact hN0
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hE_vol ((ε / 2) / ((N : ℝ) + 1)) (by positivity)
  refine ⟨J, fun j hj => ?_⟩
  have hvol_lt : vol (E j) < (ε / 2) / ((N : ℝ) + 1) := by
    have h := hJ j hj
    unfold vol at h ⊢
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
    exact h
  have hI_nn : 0 ≤ ∫ x : X, (E j).indicator (fun y => (g y) ^ 2) x :=
    integral_nonneg fun x => Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hI_nn]
  have hint_ind : Integrable ((E j).indicator (fun y => (g y) ^ 2)) volume := by
    have hE0 := (hE_meas j).toMeasurable_ae_eq
    have h1 : Integrable ((toMeasurable volume (E j)).indicator (fun y => (g y) ^ 2)) volume :=
      hg2.indicator (measurableSet_toMeasurable volume (E j))
    refine h1.congr ?_
    filter_upwards [hE0] with x hx
    change (toMeasurable volume (E j)).indicator (fun y => (g y) ^ 2) x =
      (E j).indicator (fun y => (g y) ^ 2) x
    by_cases hmem : x ∈ E j
    · have hm' : x ∈ toMeasurable volume (E j) := by rw [hx]; exact hmem
      simp [hmem, hm']
    · have hm' : x ∉ toMeasurable volume (E j) := by rw [hx]; exact hmem
      simp [hmem, hm']
  have hint_N : Integrable ((E j).indicator (fun _ => (N : ℝ))) volume := by
    have hE0 := (hE_meas j).toMeasurable_ae_eq
    have hfin' : volume (toMeasurable volume (E j)) ≠ ⊤ := by
      rw [measure_toMeasurable]; exact hE_fin j
    have h1 : Integrable ((toMeasurable volume (E j)).indicator (fun _ => (N : ℝ))) volume :=
      (integrableOn_const hfin').integrable_indicator (measurableSet_toMeasurable volume (E j))
    refine h1.congr ?_
    filter_upwards [hE0] with x hx
    by_cases hmem : x ∈ E j
    · have hm' : x ∈ toMeasurable volume (E j) := by rw [hx]; exact hmem
      simp [hmem, hm']
    · have hm' : x ∉ toMeasurable volume (E j) := by rw [hx]; exact hmem
      simp [hmem, hm']
  have hint_tail : Integrable (fun x : X => (g x) ^ 2 - min ((g x) ^ 2) (N : ℝ)) volume := by
    refine hg2.mono' (hg2.aestronglyMeasurable.sub (hmin_asm N)) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    have hmin_nn : 0 ≤ min ((g x) ^ 2) (N : ℝ) := le_min (sq_nonneg _) (Nat.cast_nonneg N)
    linarith
  have hle_pt : ∀ x : X, (E j).indicator (fun y => (g y) ^ 2) x ≤
      ((g x) ^ 2 - min ((g x) ^ 2) (N : ℝ)) + (E j).indicator (fun _ => (N : ℝ)) x := by
    intro x
    by_cases hx : x ∈ E j
    · simp only [Set.indicator_of_mem hx]
      linarith [min_le_right ((g x) ^ 2) (N : ℝ)]
    · simp only [Set.indicator_of_notMem hx, add_zero]
      exact sub_nonneg.mpr (min_le_left _ _)
  have hint_indN_val : (∫ x : X, (E j).indicator (fun _ => (N : ℝ)) x) = (N : ℝ) * vol (E j) := by
    have hE0 := (hE_meas j).toMeasurable_ae_eq
    calc (∫ x : X, (E j).indicator (fun _ => (N : ℝ)) x)
        = ∫ x : X, (toMeasurable volume (E j)).indicator (fun _ => (N : ℝ)) x := by
          refine integral_congr_ae ?_
          filter_upwards [hE0] with x hx
          by_cases hmem : x ∈ E j
          · have hm' : x ∈ toMeasurable volume (E j) := by rw [hx]; exact hmem
            simp [hmem, hm']
          · have hm' : x ∉ toMeasurable volume (E j) := by rw [hx]; exact hmem
            simp [hmem, hm']
      _ = (volume (toMeasurable volume (E j))).toReal * (N : ℝ) := by
          rw [integral_indicator_const _ (measurableSet_toMeasurable volume (E j)), smul_eq_mul, Measure.real]
      _ = (N : ℝ) * vol (E j) := by
          rw [measure_toMeasurable, mul_comm]; rfl
  have hbound : (∫ x : X, (E j).indicator (fun y => (g y) ^ 2) x) ≤
      (∫ x : X, ((g x) ^ 2 - min ((g x) ^ 2) (N : ℝ))) + (N : ℝ) * vol (E j) := by
    rw [← hint_indN_val, ← integral_add hint_tail hint_N]
    exact integral_mono hint_ind (hint_tail.add hint_N) hle_pt
  have hN_vol : (N : ℝ) * vol (E j) < ε / 2 := by
    calc (N : ℝ) * vol (E j)
        ≤ ((N : ℝ) + 1) * vol (E j) :=
          mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
      _ < ((N : ℝ) + 1) * ((ε / 2) / ((N : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hvol_lt hN1_pos
      _ = ε / 2 := mul_div_cancel₀ _ hN1_pos.ne'
  linarith

/-! ### Part 4: Main general theorem (Part 1 of TF-096) -/

theorem tf096_general
    (s : ℕ → ℝ) (f : ℕ → X → ℝ) (h : X → ℝ)
    (hs : Tendsto s atTop atTop)
    (hf : ∀ j, 0 < s j ∧ A (f j) ∧ centered (f j))
    (hh_mem : MemLp h 2 volume)
    (hh_supp : ∀ᵐ x ∂volume, R ≤ ‖x‖ → h x = 0)
    (_hh_ortho : (∫ x : X, B x * h x) = 0)
    (hrate : ∃ C : ℝ, ∀ᶠ j in atTop,
      (eLpNorm (fun x => f j x - B x) 2 μW).toReal ≤ C / s j ∧
      M (f j) ≤ C / (s j) ^ 2 ∧
      |vol {x : X | 1 / 2 < f j x} - 1| ≤ C / (s j) ^ 2)
    (hlog : strong2 (fun j x => s j * f j x * Real.log (f j x)) h) :
    conclusions s f h := by
  let level := fun j => {x : X | 1 / 2 < f j x}
  let ind := fun (j : ℕ) (x : X) => if x ∈ level j then (1 : ℝ) else 0
  let shell := fun (j : ℕ) (x : X) => s j * (ind j x - B x)
  let raw := fun (j : ℕ) (x : X) => s j * (f j x - B x)
  let u := fun (j : ℕ) (x : X) => s j * f j x * Real.log (f j x)
  -- Basic MemLp facts
  have hu_mem : ∀ j, MemLp (u j) 2 volume := fun j => by
    have hfl : MemLp (fun x : X => f j x * Real.log (f j x)) 2 volume :=
      (memLp_two_iff_integrable_sq ((hf j).2.1.1.mul (hf j).2.1.1.log).aestronglyMeasurable).mpr
        (hf j).2.1.2.2.2.2.2.2
    exact (hfl.const_mul (s j)).ae_eq (.of_forall fun x => by dsimp only [u]; ring)
  have hB_mem : MemLp B 2 volume := by
    refine (memLp_two_iff_integrable_sq B_integrable.aestronglyMeasurable).mpr ?_
    refine B_integrable.congr (.of_forall fun x => ?_)
    change B x = (B x) ^ 2
    unfold B Tf095.B Tf093.B; split_ifs <;> norm_num
  have hind_mem : ∀ j, MemLp (ind j) 2 volume := fun j => by
    have hI : Integrable (ind j) volume :=
      (ind_integrable (hf j).2.1).congr (.of_forall fun x => by simp only [ind, level, Set.mem_ofPred_eq])
    refine (memLp_two_iff_integrable_sq hI.aestronglyMeasurable).mpr ?_
    refine hI.congr (.of_forall fun x => ?_)
    change ind j x = (ind j x) ^ 2
    dsimp only [ind]; split_ifs <;> norm_num
  have hf_mem : ∀ j, MemLp (f j) 2 volume := fun j =>
    (memLp_two_iff_integrable_sq (hf j).2.1.1.aestronglyMeasurable).mpr
      (Tf095.A_sq_integrable (hf j).2.1)
  have hdiff_ind_mem : ∀ j, MemLp (fun x => s j * (f j x - ind j x)) 2 volume := fun j =>
    ((hf_mem j).sub (hind_mem j)).const_mul (s j)
  have hdiff_ind_sub_h_mem : ∀ j, MemLp (fun x => s j * (f j x - ind j x) - h x) 2 volume := fun j =>
    (hdiff_ind_mem j).sub hh_mem
  have hshell_mem : ∀ j, MemLp (shell j) 2 volume := fun j =>
    ((hind_mem j).sub hB_mem).const_mul (s j)
  have hraw_mem : ∀ j, MemLp (raw j) 2 volume := fun j =>
    ((hf_mem j).sub hB_mem).const_mul (s j)
  -- Step 1: f j → B in L²(volume), hence in measure
  have hf_L2 : Tendsto (fun j => eLpNorm (fun x => f j x - B x) 2 volume) atTop (nhds 0) := by
    obtain ⟨C, hC⟩ := hrate
    have hW_le : (volume : Measure X) ≤ μW := by
      unfold μW Tf095.μW
      refine Measure.le_iff.mpr fun E hE => ?_
      rw [withDensity_apply _ hE]
      calc volume E
          = ∫⁻ _ in E, (1 : ℝ≥0∞) ∂volume := by rw [setLIntegral_one]
        _ ≤ ∫⁻ x in E, ENNReal.ofReal (W x) ∂volume := by
            refine setLIntegral_mono' hE fun x _ => ?_
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Tf095.W_ge_one x)
    have hμW_fin : ∀ j, eLpNorm (fun x => f j x - B x) 2 μW ≠ ⊤ := fun j => by
      have hEf := Tf095.espace_of_A (hf j).2.1
      have hEh := Tf095.espace_sub hEf Tf095.espace_B
      have hW_int : Integrable (fun x : X => W x * (f j x - B x) ^ 2) volume := by
        refine hEh.2.congr (.of_forall fun x => ?_); unfold W Tf095.W Tf093.W; ring
      have hW_meas : Measurable (fun x : X => ENNReal.ofReal (W x)) :=
        (measurable_const.add (measurable_const.add measurable_norm).log).ennreal_ofReal
      have hW_nn : ∀ x : X, 0 ≤ W x := fun x => by linarith [Tf095.W_ge_one x]
      have hm_μW : AEStronglyMeasurable (fun x => f j x - B x) μW := by
        unfold μW Tf095.μW
        exact ((hf_mem j).sub hB_mem).aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous volume _)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hm_μW]
      simp only [ENNReal.toReal_ofNat, one_div]
      refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
      unfold μW Tf095.μW
      rw [lintegral_withDensity_eq_lintegral_mul₀ hW_meas.aemeasurable]
      swap
      · exact ((hf_mem j).sub hB_mem).aestronglyMeasurable.eNorm.pow_const (2 : ℝ)
      have hpt : (fun x : X => ENNReal.ofReal (W x) * ‖f j x - B x‖ₑ ^ (2 : ℝ)) =
          fun x => ENNReal.ofReal (W x * (f j x - B x) ^ 2) := by
        funext x
        rw [ENNReal.ofReal_mul (hW_nn x)]
        congr 1
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      simp only [Pi.mul_apply]
      rw [hpt]
      exact ((hasFiniteIntegral_iff_ofReal (.of_forall fun x => mul_nonneg (hW_nn x) (sq_nonneg _))).mp
        hW_int.hasFiniteIntegral).ne
    have hzero : Tendsto (fun j => ENNReal.ofReal (C / s j)) atTop (nhds 0) := by
      have h1 : Tendsto (fun j => C / s j) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hs
      simpa [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [hC] with j hj
    calc eLpNorm (fun x => f j x - B x) 2 volume
        ≤ eLpNorm (fun x => f j x - B x) 2 μW := eLpNorm_mono_measure _ hW_le
      _ = ENNReal.ofReal (eLpNorm (fun x => f j x - B x) 2 μW).toReal :=
          (ENNReal.ofReal_toReal (hμW_fin j)).symm
      _ ≤ ENNReal.ofReal (C / s j) := ENNReal.ofReal_le_ofReal hj.1
  -- Subsequence extraction: any subsequence of f has a further subsequence converging a.e. to B
  have hex_ae_subseq : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ x ∂volume, Tendsto (fun j => f (φ (ψ j)) x) atTop (nhds (B x)) := by
    intro φ hφ
    have hL2_sub : Tendsto (fun j => eLpNorm (fun x => f (φ j) x - B x) 2 volume) atTop (nhds 0) :=
      hf_L2.comp hφ.tendsto_atTop
    have hmeas_sub : TendstoInMeasure volume (fun j => f (φ j)) atTop B :=
      tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hL2_sub
    obtain ⟨ψ, hψ_mono, hψ_ae⟩ := hmeas_sub.exists_seq_tendsto_ae
    exact ⟨ψ, hψ_mono, hψ_ae⟩
  -- Strong L² convergence of u j → h in integral form
  have hu_int_zero : Tendsto (fun j => ∫ x : X, (u j x - h x) ^ 2) atTop (nhds 0) :=
    (tendsto_eLpNorm_two_zero_iff_integral (fun j => (hu_mem j).sub hh_mem)).mp hlog
  -- Step 2: Conclusion 1 — s j ^ 2 * (vol (level j) - 1) → 2 * area h
  have hconc1 : Tendsto (fun j => (s j) ^ 2 * (vol (level j) - 1)) atTop (nhds (2 * area h)) := by
    have hrepr : ∀ j, (s j) ^ 2 * (vol (level j) - 1) = ∫ x : X, m2 (f j x) * (u j x) ^ 2 := fun j => by
      rw [← integral_phi_eq (hf j).2.1, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [(hf j).2.1.2.1] with x hx
      rw [← m2_mul_log_sq hx]
      dsimp only [u]; ring
    simp_rw [hrepr]
    have hm2_u_int : ∀ j, Integrable (fun x => m2 (f j x) * (u j x) ^ 2) volume := fun j => by
      refine ((hu_mem j).integrable_sq.const_mul 16).mono'
        ((m2_measurable.comp_aemeasurable (hf j).2.1.1).aestronglyMeasurable.mul
          (hu_mem j).integrable_sq.aestronglyMeasurable) ?_
      filter_upwards [(hf j).2.1.2.1] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (u j x))]
      exact mul_le_mul_of_nonneg_right (abs_m2_le hx) (sq_nonneg _)
    have hm2_h_int : ∀ j, Integrable (fun x => m2 (f j x) * (h x) ^ 2) volume := fun j => by
      refine (hh_mem.integrable_sq.const_mul 16).mono'
        ((m2_measurable.comp_aemeasurable (hf j).2.1.1).aestronglyMeasurable.mul
          hh_mem.integrable_sq.aestronglyMeasurable) ?_
      filter_upwards [(hf j).2.1.2.1] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (h x))]
      exact mul_le_mul_of_nonneg_right (abs_m2_le hx) (sq_nonneg _)
    -- First piece: ∫ m2 (f j) * (u_j² - h²) → 0
    have hpiece1 : Tendsto (fun j => ∫ x : X, m2 (f j x) * ((u j x) ^ 2 - (h x) ^ 2)) atTop (nhds 0) := by
      have hbound_tend : Tendsto (fun j =>
          16 * Real.sqrt (∫ x : X, (u j x - h x) ^ 2) *
            (Real.sqrt (∫ x : X, (u j x - h x) ^ 2) + 2 * Real.sqrt (∫ x : X, (h x) ^ 2))) atTop (nhds 0) := by
        have hsqrt : Tendsto (fun j => Real.sqrt (∫ x : X, (u j x - h x) ^ 2)) atTop (nhds 0) := by
          simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hu_int_zero
        simpa using (hsqrt.const_mul 16).mul (hsqrt.add tendsto_const_nhds)
      refine squeeze_zero_norm' (.of_forall fun j => ?_) hbound_tend
      rw [Real.norm_eq_abs]
      have hsub_int : Integrable (fun x => m2 (f j x) * ((u j x) ^ 2 - (h x) ^ 2)) volume :=
        ((hm2_u_int j).sub (hm2_h_int j)).congr (.of_forall fun x => by simp only [Pi.sub_apply]; ring)
      have hprod_int : Integrable (fun x => 16 * |(u j x - h x) * (u j x + h x)|) volume :=
        (((hu_mem j).sub hh_mem).integrable_mul ((hu_mem j).add hh_mem)).abs.const_mul 16
      have hstep1 : |∫ x : X, m2 (f j x) * ((u j x) ^ 2 - (h x) ^ 2)| ≤
          ∫ x : X, 16 * |(u j x - h x) * (u j x + h x)| := by
        calc |∫ x : X, m2 (f j x) * ((u j x) ^ 2 - (h x) ^ 2)|
            ≤ ∫ x : X, |m2 (f j x) * ((u j x) ^ 2 - (h x) ^ 2)| := abs_integral_le_integral_abs
          _ ≤ ∫ x : X, 16 * |(u j x - h x) * (u j x + h x)| := by
              refine integral_mono_ae hsub_int.abs hprod_int ?_
              filter_upwards [(hf j).2.1.2.1] with x hx
              rw [abs_mul, show (u j x) ^ 2 - (h x) ^ 2 = (u j x - h x) * (u j x + h x) by ring]
              exact mul_le_mul_of_nonneg_right (abs_m2_le hx) (abs_nonneg _)
      have hcs : ∫ x : X, |(u j x - h x) * (u j x + h x)| ≤
          Real.sqrt (∫ x : X, (u j x - h x) ^ 2) * Real.sqrt (∫ x : X, (u j x + h x) ^ 2) :=
        Tf095.integral_mul_le_sqrt_mul_sqrt ((hu_mem j).sub hh_mem) ((hu_mem j).add hh_mem)
      have hplus_le : Real.sqrt (∫ x : X, (u j x + h x) ^ 2) ≤
          Real.sqrt (∫ x : X, (u j x - h x) ^ 2) + 2 * Real.sqrt (∫ x : X, (h x) ^ 2) := by
        have htri : ∫ x : X, (u j x + h x) ^ 2 ≤
            (Real.sqrt (∫ x : X, (u j x - h x) ^ 2) + 2 * Real.sqrt (∫ x : X, (h x) ^ 2)) ^ 2 := by
          have hexp : ∀ x : X, (u j x + h x) ^ 2 =
              (u j x - h x) ^ 2 + 4 * ((u j x - h x) * h x) + 4 * (h x) ^ 2 := fun x => by ring
          simp_rw [hexp]
          have h1 : Integrable (fun x : X => (u j x - h x) ^ 2) volume :=
            ((hu_mem j).sub hh_mem).integrable_sq
          have h2 : Integrable (fun x : X => 4 * ((u j x - h x) * h x)) volume :=
            (((hu_mem j).sub hh_mem).integrable_mul hh_mem).const_mul 4
          have h12 : Integrable (fun x : X => (u j x - h x) ^ 2 + 4 * ((u j x - h x) * h x)) volume :=
            h1.add h2
          have h3 : Integrable (fun x : X => 4 * (h x) ^ 2) volume :=
            hh_mem.integrable_sq.const_mul 4
          rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul]
          have hcs0 : |∫ x : X, (u j x - h x) * h x| ≤
              Real.sqrt (∫ x : X, (u j x - h x) ^ 2) * Real.sqrt (∫ x : X, (h x) ^ 2) :=
            abs_integral_le_integral_abs.trans (Tf095.integral_mul_le_sqrt_mul_sqrt ((hu_mem j).sub hh_mem) hh_mem)
          have hsq1 : (Real.sqrt (∫ x : X, (u j x - h x) ^ 2)) ^ 2 = ∫ x : X, (u j x - h x) ^ 2 :=
            Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
          have hsq2 : (Real.sqrt (∫ x : X, (h x) ^ 2)) ^ 2 = ∫ x : X, (h x) ^ 2 :=
            Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
          nlinarith [abs_le.mp hcs0]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, htri⟩
      rw [integral_const_mul] at hstep1
      calc |∫ x : X, m2 (f j x) * ((u j x) ^ 2 - (h x) ^ 2)|
          ≤ 16 * (Real.sqrt (∫ x : X, (u j x - h x) ^ 2) * Real.sqrt (∫ x : X, (u j x + h x) ^ 2)) := by
            linarith
        _ ≤ 16 * (Real.sqrt (∫ x : X, (u j x - h x) ^ 2) *
              (Real.sqrt (∫ x : X, (u j x - h x) ^ 2) + 2 * Real.sqrt (∫ x : X, (h x) ^ 2))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hplus_le (Real.sqrt_nonneg _)) (by norm_num)
        _ = 16 * Real.sqrt (∫ x : X, (u j x - h x) ^ 2) *
              (Real.sqrt (∫ x : X, (u j x - h x) ^ 2) + 2 * Real.sqrt (∫ x : X, (h x) ^ 2)) := by ring
    -- Second piece: ∫ m2 (f j) * h² → 2 * area h via subsequence + DCT
    have hpiece2 : Tendsto (fun j => ∫ x : X, m2 (f j x) * (h x) ^ 2) atTop (nhds (2 * area h)) := by
      refine tendsto_real_of_subseq fun φ hφ => ?_
      obtain ⟨ψ, hψ_mono, hψ_ae⟩ := hex_ae_subseq φ hφ
      refine ⟨ψ, hψ_mono, ?_⟩
      have hlim_eq : 2 * area h = ∫ x : X, 2 * (h x) ^ 2 := by
        unfold area Tf095.area Tf093.area; rw [integral_const_mul]
      rw [hlim_eq]
      refine tendsto_integral_of_dominated_convergence (fun x => 16 * (h x) ^ 2) ?_
        (hh_mem.integrable_sq.const_mul 16) ?_ ?_
      · intro j
        exact (m2_measurable.comp_aemeasurable (hf (φ (ψ j))).2.1.1).aestronglyMeasurable.mul
          hh_mem.integrable_sq.aestronglyMeasurable
      · intro j
        filter_upwards [(hf (φ (ψ j))).2.1.2.1] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (h x))]
        exact mul_le_mul_of_nonneg_right (abs_m2_le hx) (sq_nonneg _)
      · filter_upwards [hψ_ae, hh_supp] with x hfx hsupp
        by_cases hlt : ‖x‖ < R
        · have hBx : B x = 1 := by unfold B Tf095.B Tf093.B; rw [if_pos hlt]
          rw [hBx] at hfx
          exact (tendsto_m2_one.comp hfx).mul tendsto_const_nhds
        · have hhx : h x = 0 := hsupp (not_lt.mp hlt)
          simp [hhx]
    have hsum := hpiece1.add hpiece2
    rw [zero_add] at hsum
    refine hsum.congr fun j => ?_
    have hsub_int : Integrable (fun x => m2 (f j x) * ((u j x) ^ 2 - (h x) ^ 2)) volume :=
      ((hm2_u_int j).sub (hm2_h_int j)).congr (.of_forall fun x => by simp only [Pi.sub_apply]; ring)
    rw [← integral_add hsub_int (hm2_h_int j)]
    congr 1; ext x; ring
  -- Step 3: Conclusion 2 — strong2 (fun j x => s j * (f j x - ind j x)) h
  have hconc2 : strong2 (fun j x => s j * (f j x - ind j x)) h := by
    rw [strong2, tendsto_eLpNorm_two_zero_iff_integral hdiff_ind_sub_h_mem]
    have hsplit_le : ∀ j, (∫ x : X, (s j * (f j x - ind j x) - h x) ^ 2) ≤
        8 * (∫ x : X, (u j x - h x) ^ 2) + 2 * (∫ x : X, ((m1 (f j x) - 1) * h x) ^ 2) := fun j => by
      have h1 : Integrable (fun x => (m1 (f j x) - 1) ^ 2 * (h x) ^ 2) volume := by
        refine (hh_mem.integrable_sq.const_mul 9).mono'
          (((m1_measurable.comp_aemeasurable (hf j).2.1.1).aestronglyMeasurable.sub
            aestronglyMeasurable_const).pow 2 |>.mul hh_mem.integrable_sq.aestronglyMeasurable) ?_
        filter_upwards [(hf j).2.1.2.1] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have habs : |m1 (f j x) - 1| ≤ 3 := by
          calc |m1 (f j x) - 1| ≤ |m1 (f j x)| + 1 := abs_sub _ _
            _ ≤ 2 + 1 := by linarith [abs_m1_le hx]
            _ = 3 := by norm_num
        have hsq : (m1 (f j x) - 1) ^ 2 ≤ 9 := by
          have := pow_le_pow_left₀ (abs_nonneg _) habs 2; rw [sq_abs] at this; norm_num at this; exact this
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      have h1' : Integrable (fun x => ((m1 (f j x) - 1) * h x) ^ 2) volume :=
        h1.congr (.of_forall fun x => by ring)
      have h8 : Integrable (fun x => 8 * (u j x - h x) ^ 2) volume :=
        ((hu_mem j).sub hh_mem).integrable_sq.const_mul 8
      have h2 : Integrable (fun x => 2 * ((m1 (f j x) - 1) * h x) ^ 2) volume :=
        h1'.const_mul 2
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add h8 h2]
      refine integral_mono_ae (hdiff_ind_sub_h_mem j).integrable_sq (h8.add h2) ?_
      filter_upwards [(hf j).2.1.2.1] with x hx
      have hmul : s j * (f j x - ind j x) = m1 (f j x) * u j x := by
        have hm := m1_mul_log hx
        dsimp only [ind, level, u]
        calc s j * (f j x - if 1 / 2 < f j x then 1 else 0)
            = s j * (m1 (f j x) * (f j x * Real.log (f j x))) := by rw [← hm]
          _ = m1 (f j x) * (s j * f j x * Real.log (f j x)) := by ring
      rw [hmul]
      have hde : m1 (f j x) * u j x - h x = m1 (f j x) * (u j x - h x) + (m1 (f j x) - 1) * h x := by ring
      rw [hde]
      have hm1_sq : (m1 (f j x)) ^ 2 ≤ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (abs_m1_le hx) 2; rw [sq_abs] at this; norm_num at this; exact this
      have h2ab : (m1 (f j x) * (u j x - h x) + (m1 (f j x) - 1) * h x) ^ 2 ≤
          2 * (m1 (f j x) * (u j x - h x)) ^ 2 + 2 * ((m1 (f j x) - 1) * h x) ^ 2 := by
        nlinarith [sq_nonneg (m1 (f j x) * (u j x - h x) - (m1 (f j x) - 1) * h x)]
      have h4 : (m1 (f j x) * (u j x - h x)) ^ 2 ≤ 4 * (u j x - h x) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hm1_sq (sq_nonneg _)
      linarith
    have hm1_term_zero : Tendsto (fun j => ∫ x : X, ((m1 (f j x) - 1) * h x) ^ 2) atTop (nhds 0) := by
      refine tendsto_real_of_subseq fun φ hφ => ?_
      obtain ⟨ψ, hψ_mono, hψ_ae⟩ := hex_ae_subseq φ hφ
      refine ⟨ψ, hψ_mono, ?_⟩
      have h0 : (0 : ℝ) = ∫ _ : X, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun x => 9 * (h x) ^ 2) ?_
        (hh_mem.integrable_sq.const_mul 9) ?_ ?_
      · intro j
        exact (((m1_measurable.comp_aemeasurable (hf (φ (ψ j))).2.1.1).aestronglyMeasurable.sub
          aestronglyMeasurable_const).mul hh_mem.aestronglyMeasurable).pow 2
      · intro j
        filter_upwards [(hf (φ (ψ j))).2.1.2.1] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
        have habs : |m1 (f (φ (ψ j)) x) - 1| ≤ 3 := by
          calc |m1 (f (φ (ψ j)) x) - 1| ≤ |m1 (f (φ (ψ j)) x)| + 1 := abs_sub _ _
            _ ≤ 2 + 1 := by linarith [abs_m1_le hx]
            _ = 3 := by norm_num
        have hsq : (m1 (f (φ (ψ j)) x) - 1) ^ 2 ≤ 9 := by
          have := pow_le_pow_left₀ (abs_nonneg _) habs 2; rw [sq_abs] at this; norm_num at this; exact this
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · filter_upwards [hψ_ae, hh_supp] with x hfx hsupp
        by_cases hlt : ‖x‖ < R
        · have hBx : B x = 1 := by unfold B Tf095.B Tf093.B; rw [if_pos hlt]
          rw [hBx] at hfx
          have hm1_t := (tendsto_m1_one.comp hfx).sub (tendsto_const_nhds (x := (1 : ℝ)))
          rw [sub_self] at hm1_t
          simpa using (hm1_t.mul tendsto_const_nhds).pow 2
        · have hhx : h x = 0 := hsupp (not_lt.mp hlt)
          simp [hhx]
    have hupper : Tendsto (fun j => 8 * (∫ x : X, (u j x - h x) ^ 2) +
        2 * (∫ x : X, ((m1 (f j x) - 1) * h x) ^ 2)) atTop (nhds 0) := by
      simpa using (hu_int_zero.const_mul 8).add (hm1_term_zero.const_mul 2)
    exact squeeze_zero (fun j => integral_nonneg fun _ => sq_nonneg _) hsplit_le hupper
  -- Step 4: Conclusion 3 — area (shell j) → 2 * area h
  have hconc3 : Tendsto (fun j => area (shell j)) atTop (nhds (2 * area h)) := by
    have hshell_eq : ∀ j, area (shell j) = |(s j) ^ 2 * (vol (level j) - 1)| := fun j => by
      unfold area Tf095.area Tf093.area
      have hsq : (fun x : X => (shell j x) ^ 2) = fun x => (s j) ^ 2 * (ind j x - B x) ^ 2 := by
        ext x; dsimp only [shell]; ring
      rw [hsq, integral_const_mul]
      simp only [ind, level, Set.mem_ofPred_eq]
      rw [integral_ind_sub_B_sq_eq (hf j).2.1 (hf j).2.2,
        abs_mul, abs_of_nonneg (sq_nonneg (s j))]
    simp_rw [hshell_eq]
    have hnn : 0 ≤ 2 * area h := by
      unfold area Tf095.area Tf093.area
      exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
    simpa [abs_of_nonneg hnn] using hconc1.abs
  -- Step 5: Conclusion 4 — weak convergence of shell j → 0 and raw j → h
  have hconc4 : ∀ g : X → ℝ, MemLp g 2 volume →
      Tendsto (fun j => ∫ x : X, shell j x * g x) atTop (nhds 0) ∧
      Tendsto (fun j => ∫ x : X, raw j x * g x) atTop (nhds (∫ x : X, h x * g x)) := by
    intro g hg
    let E : ℕ → Set X := fun j => {x : X | ind j x ≠ B x}
    have hE_meas : ∀ j, NullMeasurableSet (E j) volume := fun j => by
      have hae_m : AEMeasurable (fun x => ind j x - B x) volume :=
        ((ind_integrable (hf j).2.1).sub B_integrable).aestronglyMeasurable.aemeasurable
      have hEq : E j = (fun x => ind j x - B x) ⁻¹' ({(0 : ℝ)}ᶜ) := by
        ext x; simp [E, sub_ne_zero]
      rw [hEq]
      exact hae_m.nullMeasurable (measurableSet_singleton 0).compl
    have hE_ind_sq : ∀ j x, (ind j x - B x) ^ 2 = (E j).indicator (fun _ => (1 : ℝ)) x := fun j x => by
      dsimp only [E, ind]; unfold B Tf095.B Tf093.B
      by_cases h1 : x ∈ level j <;> by_cases h2 : ‖x‖ < R <;> simp [h1, h2]
    have hE_fin : ∀ j, volume (E j) ≠ ⊤ := fun j => by
      have hle : volume (E j) ≤ volume (level j) + volume (ball (0 : X) R) := by
        calc volume (E j)
            ≤ volume (level j ∪ ball (0 : X) R) := by
              refine measure_mono fun x hx => ?_
              dsimp only [E, ind] at hx; unfold B Tf095.B Tf093.B at hx
              by_contra hnot
              rw [Set.mem_union, not_or] at hnot
              have h1 : x ∉ level j := hnot.1
              have h2 : ¬ (‖x‖ < R) := by simpa [Metric.mem_ball, dist_zero_right] using hnot.2
              simp [h1, h2] at hx
          _ ≤ volume (level j) + volume (ball (0 : X) R) := measure_union_le _ _
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨level_measure_ne_top (hf j).2.1, measure_ball_lt_top.ne⟩) hle
    have hE_vol_eq : ∀ j, vol (E j) = |vol (level j) - 1| := fun j => by
      have h1 : (∫ x : X, (ind j x - B x) ^ 2) = |vol (level j) - 1| := by
        dsimp only [ind, level]; exact integral_ind_sub_B_sq_eq (hf j).2.1 (hf j).2.2
      simp_rw [hE_ind_sq j] at h1
      have hE0 := (hE_meas j).toMeasurable_ae_eq
      have h2 : (∫ x : X, (E j).indicator (fun _ => (1 : ℝ)) x) = vol (E j) := by
        calc (∫ x : X, (E j).indicator (fun _ => (1 : ℝ)) x)
            = ∫ x : X, (toMeasurable volume (E j)).indicator (fun _ => (1 : ℝ)) x := by
              refine integral_congr_ae ?_
              filter_upwards [hE0] with x hx
              by_cases hmem : x ∈ E j
              · have hm' : x ∈ toMeasurable volume (E j) := by rw [hx]; exact hmem
                simp [hmem, hm']
              · have hm' : x ∉ toMeasurable volume (E j) := by rw [hx]; exact hmem
                simp [hmem, hm']
          _ = (volume (toMeasurable volume (E j))).toReal := by
              rw [integral_indicator_const _ (measurableSet_toMeasurable volume (E j)), smul_eq_mul, mul_one, Measure.real]
          _ = vol (E j) := by rw [measure_toMeasurable]; rfl
      rw [← h2]; exact h1
    have hE_vol_zero : Tendsto (fun j => vol (E j)) atTop (nhds 0) := by
      simp_rw [hE_vol_eq]
      obtain ⟨C, hC⟩ := hrate
      have hzero : Tendsto (fun j => C / (s j) ^ 2) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hs)
      exact squeeze_zero' (.of_forall fun _ => abs_nonneg _) (hC.mono fun _ hj => hj.2.2) hzero
    have hg_tail := tendsto_integral_indicator_sq_zero hg hE_meas hE_vol_zero hE_fin
    have hshell_weak : Tendsto (fun j => ∫ x : X, shell j x * g x) atTop (nhds 0) := by
      have hbound_t : Tendsto (fun j =>
          Real.sqrt (area (shell j)) * Real.sqrt (∫ x : X, (E j).indicator (fun y => (g y) ^ 2) x)) atTop (nhds 0) := by
        have h1 := (Real.continuous_sqrt.tendsto (2 * area h)).comp hconc3
        have h2 : Tendsto (fun j => Real.sqrt (∫ x : X, (E j).indicator (fun y => (g y) ^ 2) x)) atTop (nhds 0) := by
          simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hg_tail
        simpa using h1.mul h2
      refine squeeze_zero_norm' (.of_forall fun j => ?_) hbound_t
      rw [Real.norm_eq_abs]
      have hEq_ind : ∀ x : X, shell j x * g x = shell j x * (E j).indicator g x := fun x => by
        by_cases hx : x ∈ E j
        · simp [Set.indicator_of_mem hx]
        · have heq : ind j x = B x := not_ne_iff.mp hx
          simp [shell, heq, Set.indicator_of_notMem hx]
      simp_rw [hEq_ind]
      have hg_ind_mem : MemLp ((E j).indicator g) 2 volume := by
        have hE0 := (hE_meas j).toMeasurable_ae_eq
        have h1 : MemLp ((toMeasurable volume (E j)).indicator g) 2 volume :=
          hg.indicator (measurableSet_toMeasurable volume (E j)).nullMeasurableSet
        refine h1.ae_eq ?_
        filter_upwards [hE0] with x hx
        by_cases hmem : x ∈ E j
        · have hm' : x ∈ toMeasurable volume (E j) := by rw [hx]; exact hmem
          simp [hmem, hm']
        · have hm' : x ∉ toMeasurable volume (E j) := by rw [hx]; exact hmem
          simp [hmem, hm']
      have hcs := abs_integral_le_integral_abs.trans
        (Tf095.integral_mul_le_sqrt_mul_sqrt (hshell_mem j) hg_ind_mem)
      have hsq_ind : (fun x : X => ((E j).indicator g x) ^ 2) = (E j).indicator (fun y => (g y) ^ 2) := by
        ext x; by_cases hx : x ∈ E j <;> simp [hx]
      rw [hsq_ind] at hcs
      exact hcs
    have hraw_weak : Tendsto (fun j => ∫ x : X, raw j x * g x) atTop (nhds (∫ x : X, h x * g x)) := by
      have hdiff_weak : Tendsto (fun j => ∫ x : X, (s j * (f j x - ind j x) - h x) * g x) atTop (nhds 0) := by
        have h2_int : Tendsto (fun j => ∫ x : X, (s j * (f j x - ind j x) - h x) ^ 2) atTop (nhds 0) :=
          (tendsto_eLpNorm_two_zero_iff_integral hdiff_ind_sub_h_mem).mp hconc2
        have hbound_t : Tendsto (fun j =>
            Real.sqrt (∫ x : X, (s j * (f j x - ind j x) - h x) ^ 2) * Real.sqrt (∫ x : X, (g x) ^ 2)) atTop (nhds 0) := by
          have h1 : Tendsto (fun j => Real.sqrt (∫ x : X, (s j * (f j x - ind j x) - h x) ^ 2)) atTop (nhds 0) := by
            simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h2_int
          simpa using h1.mul tendsto_const_nhds
        refine squeeze_zero_norm' (.of_forall fun j => ?_) hbound_t
        rw [Real.norm_eq_abs]
        exact abs_integral_le_integral_abs.trans
          (Tf095.integral_mul_le_sqrt_mul_sqrt (hdiff_ind_sub_h_mem j) hg)
      have hsum := (hdiff_weak.add hshell_weak).add (tendsto_const_nhds (x := ∫ x : X, h x * g x))
      rw [zero_add, zero_add] at hsum
      refine hsum.congr fun j => ?_
      have hi1 : Integrable (fun x : X => (s j * (f j x - ind j x) - h x) * g x) volume :=
        (hdiff_ind_sub_h_mem j).integrable_mul hg
      have hi2 : Integrable (fun x : X => shell j x * g x) volume :=
        (hshell_mem j).integrable_mul hg
      have hi12 : Integrable (fun x : X => (s j * (f j x - ind j x) - h x) * g x + shell j x * g x) volume :=
        hi1.add hi2
      have hi3 : Integrable (fun x : X => h x * g x) volume :=
        hh_mem.integrable_mul hg
      rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
      congr 1; ext x; dsimp only [raw, shell]; ring
    exact ⟨hshell_weak, hraw_weak⟩
  -- Step 6: Conclusion 5 — area (raw j - h) → 2 * area h
  have hconc5 : Tendsto (fun j => area (fun x => raw j x - h x)) atTop (nhds (2 * area h)) := by
    have h2_int : Tendsto (fun j => ∫ x : X, (s j * (f j x - ind j x) - h x) ^ 2) atTop (nhds 0) :=
      (tendsto_eLpNorm_two_zero_iff_integral hdiff_ind_sub_h_mem).mp hconc2
    have hcross : Tendsto (fun j => ∫ x : X, (s j * (f j x - ind j x) - h x) * shell j x) atTop (nhds 0) := by
      have hbound_t : Tendsto (fun j =>
          Real.sqrt (∫ x : X, (s j * (f j x - ind j x) - h x) ^ 2) * Real.sqrt (area (shell j))) atTop (nhds 0) := by
        have h1 : Tendsto (fun j => Real.sqrt (∫ x : X, (s j * (f j x - ind j x) - h x) ^ 2)) atTop (nhds 0) := by
          simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h2_int
        have h2 := (Real.continuous_sqrt.tendsto (2 * area h)).comp hconc3
        simpa using h1.mul h2
      refine squeeze_zero_norm' (.of_forall fun j => ?_) hbound_t
      rw [Real.norm_eq_abs]
      exact abs_integral_le_integral_abs.trans
        (Tf095.integral_mul_le_sqrt_mul_sqrt (hdiff_ind_sub_h_mem j) (hshell_mem j))
    have htot := (h2_int.add (hcross.const_mul 2)).add hconc3
    simp only [mul_zero, add_zero, zero_add] at htot
    refine htot.congr fun j => ?_
    unfold area Tf095.area Tf093.area
    have hi1 : Integrable (fun x : X => (s j * (f j x - ind j x) - h x) ^ 2) volume :=
      (hdiff_ind_sub_h_mem j).integrable_sq
    have hi2 : Integrable (fun x : X => 2 * ((s j * (f j x - ind j x) - h x) * shell j x)) volume :=
      ((hdiff_ind_sub_h_mem j).integrable_mul (hshell_mem j)).const_mul 2
    have hi12 : Integrable (fun x : X => (s j * (f j x - ind j x) - h x) ^ 2 +
        2 * ((s j * (f j x - ind j x) - h x) * shell j x)) volume := hi1.add hi2
    have hi3 : Integrable (fun x : X => (shell j x) ^ 2) volume :=
      (hshell_mem j).integrable_sq
    rw [← integral_const_mul, ← integral_add hi1 hi2, ← integral_add hi12 hi3]
    congr 1; ext x; dsimp only [raw, shell]; ring
  exact ⟨hconc1, hconc2, hconc3, hconc4, hconc5⟩

/-! ### Part 5: Specialization to actual maximizers (Part 2 of TF-096) -/

theorem tf096_maximizers
    (s : ℕ → ℝ) (f : ℕ → X → ℝ)
    (hs : Tendsto s atTop atTop)
    (hG : ∀ j, 0 < s j ∧ G (s j) (f j)) :
    conclusions s f (fun x => 2 * Q x) := by
  have hQ_mem : MemLp (fun x : X => 2 * Q x) 2 volume := Tf093.Q_memLp.const_mul 2
  have hQ_supp : ∀ᵐ x ∂volume, R ≤ ‖x‖ → 2 * Q x = 0 := .of_forall fun x hx => by
    unfold Q Tf095.Q Tf093.Q Tf093.B
    rw [if_neg (not_lt.mpr hx)]; ring
  have hQ_ortho : (∫ x : X, B x * (2 * Q x)) = 0 := by
    have hpt : (fun x : X => B x * (2 * Q x)) = fun x => 2 * Q x := by
      ext x; unfold B Q Tf095.B Tf095.Q Tf093.Q Tf093.B
      by_cases hlt : ‖x‖ < R <;> simp [hlt]
    rw [hpt, integral_const_mul, Tf093.integral_Q_eq_zero, mul_zero]
  have hrate : ∃ C : ℝ, ∀ᶠ j in atTop,
      (eLpNorm (fun x => f j x - B x) 2 μW).toReal ≤ C / s j ∧
      M (f j) ≤ C / (s j) ^ 2 ∧
      |vol {x : X | 1 / 2 < f j x} - 1| ≤ C / (s j) ^ 2 := by
    obtain ⟨C₁, s₀, hC₁, hs₀, hL2⟩ := Tf095.uniform_weighted_L2_rate
    have hM_lim := Tf095.seq_M_limit hs hG
    have hM_ev : ∀ᶠ j in atTop, (s j) ^ 2 * M (f j) ≤ 4 * Tf093.c + 1 := by
      have hlt := (Metric.tendsto_atTop.mp hM_lim 1 zero_lt_one)
      obtain ⟨N, hN⟩ := hlt
      refine eventually_atTop.mpr ⟨N, fun j hj => ?_⟩
      have h := hN j hj
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).2]
    have hs_ev : ∀ᶠ j in atTop, s₀ ≤ s j := hs.eventually (eventually_ge_atTop s₀)
    let C : ℝ := max C₁ (16 * (4 * Tf093.c + 1))
    refine ⟨C, ?_⟩
    filter_upwards [hs_ev, hM_ev] with j hjs hjM
    have hsj_pos : 0 < s j := (hG j).1
    have h1 : (eLpNorm (fun x => f j x - B x) 2 μW).toReal ≤ C / s j :=
      le_trans (hL2 (s j) hjs (f j) (hG j).2) (div_le_div_of_nonneg_right (le_max_left _ _) hsj_pos.le)
    have hM_le : M (f j) ≤ (4 * Tf093.c + 1) / (s j) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hsj_pos)).mpr (by linarith)
    have hC_ge_M : 4 * Tf093.c + 1 ≤ C :=
      le_trans (by linarith [Tf093.c_pos]) (le_max_right _ _)
    have h2 : M (f j) ≤ C / (s j) ^ 2 :=
      le_trans hM_le (div_le_div_of_nonneg_right hC_ge_M (sq_nonneg _))
    have h3 : |vol {x : X | 1 / 2 < f j x} - 1| ≤ C / (s j) ^ 2 := by
      calc |vol {x : X | 1 / 2 < f j x} - 1|
          ≤ 16 * M (f j) := abs_vol_level_sub_one_le (hG j).2.1
        _ ≤ 16 * ((4 * Tf093.c + 1) / (s j) ^ 2) := mul_le_mul_of_nonneg_left hM_le (by norm_num)
        _ = (16 * (4 * Tf093.c + 1)) / (s j) ^ 2 := by ring
        _ ≤ C / (s j) ^ 2 := div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    exact ⟨h1, h2, h3⟩
  have hlog : strong2 (fun j x => s j * f j x * Real.log (f j x)) (fun x => 2 * Q x) :=
    Tf095.seq_strong_log_limit hs hG
  exact tf096_general s f (fun x => 2 * Q x) hs
    (fun j => ⟨(hG j).1, (hG j).2.1, (hG j).2.2.1⟩) hQ_mem hQ_supp hQ_ortho hrate hlog

end Tf096

end
