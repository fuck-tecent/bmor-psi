import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WSrcSixthGainSource

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WSrcSixthGainOriginal.lean
-/


noncomputable section
namespace WuSource.SrcSixthGain
open Real Set MeasureTheory QuarterTrim DirectFiniteF6 Wu08G6High
open Wu08G6TableGeometryRecovery Wu2008DoubleSieve NodeExtension
open scoped Classical BigOperators

private abbrev regionA : Set (ℝ × ℝ) :=
  Icc alpha beta ×ˢ Icc beta (1 / 2 - 2 * beta)
private abbrev regionB : Set (ℝ × ℝ) :=
  Icc alpha (3 * alpha / 2) ×ˢ Icc (1 / 2 - 2 * beta) (1 / 2 - 3 * alpha)

def envelope : Set (ℝ × ℝ) := Icc alpha beta ×ˢ Icc beta (1/2-3*alpha)
def rawMasked (S : Set (ℝ × ℝ)) (p : ℝ → ℝ) (v : ℝ × ℝ) : ℝ :=
  if v ∈ S then kernel p v.1 v.2 else 0
def denominatorFloor : ℝ := alpha*beta*(3*alpha-beta)

theorem envelope_bounds :
    alpha ≤ beta ∧ beta ≤ 1/2-2*beta ∧
      1/2-2*beta ≤ 1/2-3*alpha ∧ alpha ≤ 3*alpha/2 ∧
      3*alpha/2 ≤ beta ∧ 0 < denominatorFloor := by
  norm_num [alpha,beta,denominatorFloor]

theorem rectangleA_subset : regionA ⊆ envelope := by
  intro v hv
  exact ⟨hv.1,hv.2.1,hv.2.2.trans envelope_bounds.2.2.1⟩

theorem rectangleB_subset : regionB ⊆ envelope := by
  intro v hv
  exact ⟨⟨hv.1.1,hv.1.2.trans envelope_bounds.2.2.2.2.1⟩,
    envelope_bounds.2.1.trans hv.2.1,hv.2.2⟩

theorem published_subset : publishedReducedDomain ⊆ regionA ∪ regionB := by
  rintro ⟨x, y⟩ hv
  change alpha ≤ x ∧ x ≤ beta ∧ beta ≤ y ∧ x + y ≤ 1 / 2 - 2 * alpha at hv
  obtain ⟨hx, hxb, hy, hxy⟩ := hv
  by_cases hya : y ≤ 1 / 2 - 2 * beta
  · exact Or.inl ⟨⟨hx, hxb⟩, ⟨hy, hya⟩⟩
  · have hyb : 1 / 2 - 2 * beta ≤ y := (lt_of_not_ge hya).le
    have hbeta : beta < 7 * alpha / 4 := by norm_num [alpha, beta]
    exact Or.inr ⟨⟨hx, by linarith only [hyb, hxy, hbeta]⟩,
      ⟨hyb, by linarith only [hx, hxy]⟩⟩

theorem envelope_parameter {v : ℝ × ℝ} (hv : v ∈ envelope) :
    1 ≤ u v.1 v.2 ∧ u v.1 v.2 ≤ endpoint := by
  obtain ⟨⟨hx,hxb⟩,hy,hyt⟩ := hv
  norm_num [alpha,beta,u,endpoint] at hx hxb hy hyt ⊢
  constructor <;> linarith

theorem envelope_denominator {v : ℝ × ℝ} (hv : v ∈ envelope) :
    denominatorFloor ≤ v.1*v.2*(1/2-v.1-v.2) := by
  have hx0 := alpha_pos.le.trans hv.1.1
  have hb : 0 ≤ beta := by norm_num [beta]
  have hz : 3*alpha-beta ≤ 1/2-v.1-v.2 := by
    linarith [hv.1.2,hv.2.2]
  have hz0 : 0 ≤ 3*alpha-beta := by norm_num [alpha,beta]
  have hxy := mul_le_mul hv.1.1 hv.2.1 hb hx0
  have hh := mul_le_mul hxy hz hz0 (mul_nonneg hx0 (hb.trans hv.2.1))
  exact hh

theorem raw_integrable {p : ℝ → ℝ} {S : Set (ℝ × ℝ)} {K : ℝ}
    (hp : Measurable p) (hS : MeasurableSet S) (hsub : S ⊆ envelope)
    (hK : 0 ≤ K) (hb : ∀ v ∈ envelope, |p (u v.1 v.2)| ≤ K) :
    Integrable (rawMasked S p) := by
  have hd : 0 < denominatorFloor := envelope_bounds.2.2.2.2.2
  have hm : Measurable (fun v : ℝ × ℝ => kernel p v.1 v.2) := by
    unfold kernel u
    exact (hp.comp (by fun_prop)).div (by fun_prop)
  apply (integrable_indicator_iff hS).mpr
  apply Measure.integrableOn_of_bounded (M := K/denominatorFloor)
    (ne_of_lt (lt_of_le_of_lt (measure_mono hsub)
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top)) hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hS] with v hv
  have hv' := hsub hv
  have hden := envelope_denominator hv'
  rw [Real.norm_eq_abs]
  change |p (u v.1 v.2)/(v.1*v.2*(1/2-v.1-v.2))| ≤ _
  rw [abs_div,abs_of_pos (hd.trans_le hden)]
  exact div_le_div₀ hK (hb v hv') hd hden

theorem rectangle_integral {p : ℝ → ℝ} {a b c d K : ℝ}
    (hp : Measurable p) (hK : 0 ≤ K)
    (hb : ∀ v ∈ envelope, |p (u v.1 v.2)| ≤ K)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hsub : Icc a b ×ˢ Icc c d ⊆ envelope) :
    (∫ v : ℝ × ℝ, rawMasked (Icc a b ×ˢ Icc c d) p v) =
      ∫ x in a..b, ∫ y in c..d, kernel p x y := by
  have hi := raw_integrable hp (measurableSet_Icc.prod measurableSet_Icc) hsub hK hb
  rw [show (∫ v : ℝ × ℝ, rawMasked (Icc a b ×ˢ Icc c d) p v) =
      ∫ x, ∫ y, rawMasked (Icc a b ×ˢ Icc c d) p (x,y) from integral_prod _ hi]
  have hs : Function.support (fun x => ∫ y, rawMasked (Icc a b ×ˢ Icc c d) p (x,y)) ⊆
      Icc a b := by
    intro x hx
    by_contra hn
    apply hx
    have he : (fun y => rawMasked (Icc a b ×ˢ Icc c d) p (x,y)) = 0 := by
      funext y
      exact ite_eq_right (fun hv => hn hv.1)
    change (∫ y, rawMasked (Icc a b ×ˢ Icc c d) p (x,y)) = 0
    rw [he]
    simp
  rw [truncatedSixthMass_integral_eq_interval hab hs]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  have hs' : Function.support (fun y => rawMasked (Icc a b ×ˢ Icc c d) p (x,y)) ⊆
      Icc c d := by
    intro y hy
    by_contra hn
    exact hy (ite_eq_right (fun hv => hn hv.2))
  dsimp only
  rw [truncatedSixthMass_integral_eq_interval hcd hs']
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hcd] at hy
  exact ite_eq_left ⟨hx,hy⟩

theorem raw_source_integrals {p : ℝ → ℝ} {K : ℝ}
    (hp : Measurable p) (hK : 0 ≤ K)
    (hb : ∀ v ∈ envelope, |p (u v.1 v.2)| ≤ K) :
    paperG6 p =
      4*(∫ v : ℝ × ℝ, rawMasked regionA p v) +
      4*(∫ v : ℝ × ℝ, rawMasked regionB p v) := by
  rw [paper_eq_rectangles]
  unfold regionA regionB
  rw [
    rectangle_integral hp hK hb envelope_bounds.1 envelope_bounds.2.1 rectangleA_subset,
    rectangle_integral hp hK hb envelope_bounds.2.2.2.1 envelope_bounds.2.2.1 rectangleB_subset]
  rfl

theorem rawMasked_nonneg {p : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hsub : S ⊆ envelope)
    (hn : ∀ v ∈ envelope, 0 ≤ p (u v.1 v.2)) (v : ℝ × ℝ) :
    0 ≤ rawMasked S p v := by
  unfold rawMasked
  split_ifs with hv
  · have hden : 0 < v.1 * v.2 * (1/2 - v.1 - v.2) :=
      envelope_bounds.2.2.2.2.2.trans_le (envelope_denominator (hsub hv))
    unfold kernel
    exact div_nonneg (hn v (hsub hv)) hden.le
  · exact le_rfl

theorem weighted_source_pointwise {p : ℝ → ℝ} {w : Fin 21 → ℝ}
    (hn : ∀ v ∈ envelope, 0 ≤ p (u v.1 v.2))
    (hw : ∀ v ∈ publishedReducedDomain, profile w (u v.1 v.2) ≤ p (u v.1 v.2)) :
    ∀ v : ℝ × ℝ,
      masked publishedReducedDomain w v ≤
        rawMasked regionA p v + rawMasked regionB p v := by
  intro v
  by_cases hv : v ∈ publishedReducedDomain
  · have hden : 0 ≤ v.1 * v.2 * (1/2 - v.1 - v.2) :=
      (published_denominator (x := v.1) (y := v.2) hv).1.le
    have hkernel : kernel (profile w) v.1 v.2 ≤ kernel p v.1 v.2 := by
      unfold kernel
      exact div_le_div_of_nonneg_right (hw v hv) hden
    have hmasked : masked publishedReducedDomain w v = kernel (profile w) v.1 v.2 := by
      unfold masked
      exact if_pos hv
    rw [hmasked]
    rcases published_subset hv with hA | hB
    · have hrawA : rawMasked regionA p v = kernel p v.1 v.2 := by
        unfold rawMasked
        exact if_pos hA
      rw [hrawA]
      exact hkernel.trans
        (le_add_of_nonneg_right (rawMasked_nonneg rectangleB_subset hn v))
    · have hrawB : rawMasked regionB p v = kernel p v.1 v.2 := by
        unfold rawMasked
        exact if_pos hB
      rw [hrawB]
      exact hkernel.trans
        (le_add_of_nonneg_left (rawMasked_nonneg rectangleA_subset hn v))
  · have hmasked : masked publishedReducedDomain w v = 0 := by
      unfold masked
      exact if_neg hv
    rw [hmasked]
    exact add_nonneg (rawMasked_nonneg rectangleA_subset hn v)
      (rawMasked_nonneg rectangleB_subset hn v)

private theorem rawMasked_regionA_integrable {p : ℝ → ℝ} {K : ℝ}
    (hp : Measurable p) (hK : 0 ≤ K)
    (hb : ∀ v ∈ envelope, |p (u v.1 v.2)| ≤ K) :
    Integrable (rawMasked regionA p) volume :=
  raw_integrable (S := regionA) hp
    (show MeasurableSet (Icc alpha beta ×ˢ Icc beta (1 / 2 - 2 * beta)) from
      measurableSet_Icc.prod measurableSet_Icc)
    rectangleA_subset hK hb

private theorem rawMasked_regionB_integrable {p : ℝ → ℝ} {K : ℝ}
    (hp : Measurable p) (hK : 0 ≤ K)
    (hb : ∀ v ∈ envelope, |p (u v.1 v.2)| ≤ K) :
    Integrable (rawMasked regionB p) volume :=
  raw_integrable (S := regionB) hp
    (show MeasurableSet (Icc alpha (3 * alpha / 2) ×ˢ
      Icc (1 / 2 - 2 * beta) (1 / 2 - 3 * alpha)) from
      measurableSet_Icc.prod measurableSet_Icc)
    rectangleB_subset hK hb

private theorem integral_le_add_integrals {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g₁ g₂ : X → ℝ}
    (hf : Integrable f μ) (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    (h : ∀ x, f x ≤ g₁ x + g₂ x) :
    (∫ x, f x ∂μ) ≤ (∫ x, g₁ x ∂μ) + (∫ x, g₂ x ∂μ) :=
  calc
    (∫ x, f x ∂μ) ≤ ∫ x, g₁ x + g₂ x ∂μ :=
      MeasureTheory.integral_mono_ae (μ := μ) (f := f) (g := fun x => g₁ x + g₂ x)
        hf (hg₁.add hg₂) (Filter.Eventually.of_forall h)
    _ = (∫ x, g₁ x ∂μ) + (∫ x, g₂ x ∂μ) := MeasureTheory.integral_add hg₁ hg₂

theorem weighted_source_integral_comparison {p : ℝ → ℝ} {w : Fin 21 → ℝ} {K : ℝ}
    (hp : Measurable p) (hK : 0 ≤ K)
    (hb : ∀ v ∈ envelope, |p (u v.1 v.2)| ≤ K)
    (hn : ∀ v ∈ envelope, 0 ≤ p (u v.1 v.2))
    (hw : ∀ v ∈ publishedReducedDomain, profile w (u v.1 v.2) ≤ p (u v.1 v.2)) :
    (∫ v : ℝ × ℝ, masked publishedReducedDomain w v) ≤
      (∫ v : ℝ × ℝ, rawMasked regionA p v) +
        (∫ v : ℝ × ℝ, rawMasked regionB p v) :=
  integral_le_add_integrals (μ := (volume : Measure (ℝ × ℝ)))
    (f := Wu08G6High.masked publishedReducedDomain w)
    (g₁ := rawMasked regionA p) (g₂ := rawMasked regionB p)
    (Wu08G6High.published_integrable w)
    (rawMasked_regionA_integrable hp hK hb) (rawMasked_regionB_integrable hp hK hb)
    (weighted_source_pointwise (p := p) (w := w) hn hw)

theorem weighted_source_comparison {p : ℝ → ℝ} {w : Fin 21 → ℝ} {K : ℝ}
    (hp : Measurable p) (hK : 0 ≤ K)
    (hb : ∀ v ∈ envelope, |p (u v.1 v.2)| ≤ K)
    (hn : ∀ v ∈ envelope, 0 ≤ p (u v.1 v.2))
    (hw : ∀ v ∈ publishedReducedDomain, profile w (u v.1 v.2) ≤ p (u v.1 v.2)) :
    8*(∑ j : Fin 21, g6Weight j*w j) ≤ paperG6 p := by
  have hintegral :
      (∫ v : ℝ × ℝ, masked publishedReducedDomain w v) ≤
        (∫ v : ℝ × ℝ, rawMasked regionA p v) +
          (∫ v : ℝ × ℝ, rawMasked regionB p v) :=
    weighted_source_integral_comparison hp hK hb hn hw
  calc
    8*(∑ j : Fin 21, g6Weight j*w j) = published w := (published_twentyone w).symm
    _ = 4*(∫ v : ℝ × ℝ, masked publishedReducedDomain w v) := rfl
    _ ≤ 4*((∫ v : ℝ × ℝ, rawMasked regionA p v) +
        (∫ v : ℝ × ℝ, rawMasked regionB p v)) :=
      mul_le_mul_of_nonneg_left hintegral (by norm_num : (0 : ℝ) ≤ 4)
    _ = 4*(∫ v : ℝ × ℝ, rawMasked regionA p v) +
        4*(∫ v : ℝ × ℝ, rawMasked regionB p v) := by rw [mul_add]
    _ = paperG6 p := (raw_source_integrals hp hK hb).symm


def boundedH (delta s : ℝ) : ℝ :=
  if s ≤ 2 then wuImprovementLimit false delta (max 1 (min 2 s))
  else wuImprovementLimit false delta (max 2 (min 10 s))

theorem boundedH_eq {delta s : ℝ} (hs : s ∈ Icc 1 10) :
    boundedH delta s = wuImprovementLimit false delta s := by
  by_cases h : s ≤ 2
  · rw [boundedH,ite_eq_left h,min_eq_right h,max_eq_right hs.1]
  · rw [boundedH,ite_eq_right h,min_eq_right hs.2,max_eq_right (le_of_not_ge h)]

theorem initial_clamp (s : ℝ) : max 1 (min 2 s) ∈ Icc (1 : ℝ) 2 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem final_clamp (s : ℝ) : max 2 (min 10 s) ∈ Icc (2 : ℝ) 10 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

/-- On the initial branch the classical lower coefficient vanishes. -/
private theorem lower_monotone_initial {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    MonotoneOn (wuImprovementLimit false δ) (Icc 1 2) := by
  intro s hs t ht hst
  have ht10 : t ≤ 10 := ht.2.trans (by norm_num)
  have hmono := Wu2008DoubleSieve.wu_effective_lower_limit_mono hδ hδhi hs.1 hst ht10
  have hzero {r : ℝ} (hr : r ≤ 2) : wuLowerCoefficient r = 0 := by
    simp only [wuLowerCoefficient,
      MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f_initial hr,
      mul_zero, zero_div]
  simpa only [hzero hs.2, hzero ht.2, zero_add] using hmono

theorem boundedH_measurable {delta : ℝ} (hd : 0 < delta) (hdhi : delta ≤ 1/10) :
    Measurable (boundedH delta) := by
  have hm : Monotone (fun s => wuImprovementLimit false delta (max 1 (min 2 s))) :=
    fun s t hst => lower_monotone_initial hd (by linarith)
      (initial_clamp s) (initial_clamp t) (max_le_max le_rfl (min_le_min le_rfl hst))
  have ha : Antitone (fun s => wuImprovementLimit false delta (max 2 (min 10 s))) :=
    fun s t hst => wuImprovementLimit_lower_antitone hd hdhi
      (final_clamp s) (final_clamp t) (max_le_max le_rfl (min_le_min le_rfl hst))
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) hm.measurable ha.measurable

theorem boundedH_bounds {delta : ℝ} (hd : 0 < delta) (hdhi : delta ≤ 1/10) (s : ℝ) :
    0 ≤ boundedH delta s ∧ boundedH delta s ≤ wuImprovementLimit false delta 2 := by
  by_cases h : s ≤ 2
  · rw [boundedH,ite_eq_left h]
    have hc := initial_clamp s
    exact ⟨wuImprovementLimit_nonneg false hd (by linarith) hc.1 (by linarith [hc.2]),
      lower_monotone_initial hd (by linarith) hc
        ⟨by norm_num,le_rfl⟩ hc.2⟩
  · rw [boundedH,ite_eq_right h]
    have hc := final_clamp s
    exact ⟨wuImprovementLimit_nonneg false hd (by linarith) (by linarith [hc.1]) hc.2,
      wuImprovementLimit_lower_antitone hd hdhi ⟨le_rfl,by norm_num⟩ hc hc.1⟩

private theorem rectangle_kernel_congr {p q : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hsub : Icc a b ×ˢ Icc c d ⊆ envelope)
    (h : ∀ v ∈ envelope, p (u v.1 v.2) = q (u v.1 v.2)) :
    (∫ x in a..b, ∫ y in c..d, kernel p x y) =
      ∫ x in a..b, ∫ y in c..d, kernel q x y := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hcd] at hy
  have hxy : (x, y) ∈ Icc a b ×ˢ Icc c d := ⟨hx, hy⟩
  have hpq : p (u x y) = q (u x y) := h (x, y) (hsub hxy)
  exact congrArg (fun n : ℝ => n / (x * y * (1 / 2 - x - y))) hpq

theorem rectangle_congr {p q : ℝ → ℝ}
    (h : ∀ v ∈ envelope, p (u v.1 v.2) = q (u v.1 v.2)) :
    paperG6 p = paperG6 q := by
  have hA := rectangle_kernel_congr (p := p) (q := q)
    envelope_bounds.1 envelope_bounds.2.1 rectangleA_subset h
  have hB := rectangle_kernel_congr (p := p) (q := q)
    envelope_bounds.2.2.2.1 envelope_bounds.2.2.1 rectangleB_subset h
  rw [paper_eq_rectangles p, paper_eq_rectangles q]
  unfold rectangleG6
  rw [hA, hB]

theorem original_whole_source_lower {w : Fin 21 → ℝ} {delta : ℝ}
    (hd : 0 < delta) (hdhi : delta ≤ 1/10)
    (hw : ∀ j, w j ≤ wuImprovementLimit false delta (rNode (j.val+1))) :
    8*(∑ j : Fin 21, g6Weight j*w j) ≤ paperG6 (wuImprovementLimit false delta) := by
  have he : paperG6 (boundedH delta) = paperG6 (wuImprovementLimit false delta) := by
    apply rectangle_congr
    intro v hv
    have hs := envelope_parameter hv
    exact boundedH_eq ⟨hs.1,hs.2.trans (by norm_num [endpoint,alpha,beta])⟩
  rw [← he]
  have hb : ∀ v ∈ envelope,
      |boundedH delta (u v.1 v.2)| ≤ wuImprovementLimit false delta 2 := by
    intro v _
    rw [abs_of_nonneg (boundedH_bounds hd hdhi _).1]
    exact (boundedH_bounds hd hdhi _).2
  have hK : 0 ≤ wuImprovementLimit false delta 2 :=
    (boundedH_bounds hd hdhi 2).1.trans ((boundedH_bounds hd hdhi 2).2)
  refine weighted_source_comparison (boundedH_measurable hd hdhi) hK hb
    (fun v _ => (boundedH_bounds hd hdhi (u v.1 v.2)).1) ?_
  intro v hv
  have hs := envelope_parameter
    ((union_subset rectangleA_subset rectangleB_subset) (published_subset hv))
  have hs2 : 2 ≤ u v.1 v.2 := by
    apply (le_div_iff₀ alpha_pos).mpr
    have hsum : v.1 + v.2 ≤ 1 / 2 - 2 * alpha := hv.2.2.2
    norm_num [alpha, beta, u] at hsum ⊢
    ring_nf at hsum ⊢
    linarith
  rw [boundedH_eq ⟨hs.1,hs.2.trans (by norm_num [endpoint,alpha,beta])⟩]
  exact profile_actual hd hdhi hw ⟨hs2,hs.2⟩

end WuSource.SrcSixthGain
