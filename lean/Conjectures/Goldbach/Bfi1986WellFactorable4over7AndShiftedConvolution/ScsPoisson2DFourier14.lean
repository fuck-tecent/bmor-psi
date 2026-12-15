import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DBridge

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Radius-14 Fourier Inversion & 2D Low-Oscillation Change of Variables (`ScsPoisson2DFourier14`).
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped FourierTransform BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal

/-! ### 1. General Continuity, Telescoping, Harmonic, & Log Helpers -/

theorem continuous_intervalIntegral_of_continuous {α : Type*} [TopologicalSpace α]
    [LocallyCompactSpace α] [FirstCountableTopology α]
    {a b : ℝ} (hab : a ≤ b) {f : α → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ t in a..b, f x t) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨K, hK_comp, hK_mem⟩ := exists_compact_mem_nhds x₀
  have hx₀_K : x₀ ∈ K := mem_of_mem_nhds hK_mem
  have hcomp : IsCompact (K ×ˢ Set.Icc a b) := hK_comp.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  have hM_nn : 0 ≤ M := by
    have := hM (x₀, a) ⟨hx₀_K, Set.left_mem_Icc.mpr hab⟩
    exact (norm_nonneg _).trans this
  have hcont_sub : Continuous (fun x : K =>
      ∫ t in Set.Ioc a b, f x.1 t) := by
    refine MeasureTheory.continuous_of_dominated (bound := fun _ : ℝ => M) ?_ ?_
      (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) ?_
    · intro x
      exact (hf.comp (continuous_const.prodMk continuous_id)).continuousOn.aestronglyMeasurable
        measurableSet_Ioc
    · intro x
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hM (x.1, t) ⟨x.2, Set.Ioc_subset_Icc_self ht⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      exact hf.comp (continuous_subtype_val.prodMk continuous_const)
  have hcon_on : ContinuousOn (fun x => ∫ t in Set.Ioc a b, f x t) K :=
    continuousOn_iff_continuous_domRestrict.mpr hcont_sub
  have hcont_within : ContinuousWithinAt (fun x => ∫ t in a..b, f x t) K x₀ := by
    rw [show (fun x => ∫ t in a..b, f x t) = fun x => ∫ t in Set.Ioc a b, f x t from
      funext fun _ => intervalIntegral.integral_of_le hab]
    exact hcon_on.continuousWithinAt hx₀_K
  exact hcont_within.continuousAt hK_mem

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∑ i ∈ s, ∫ t in a..b, f i t) = ∫ t in a..b, ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hfx : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self _ _)
    have hfs : ∀ i ∈ s, IntervalIntegrable (f i) volume a b := fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    have hsum : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
      have hs := IntervalIntegrable.sum s hfs
      convert hs using 1
      ext t; simp
    rw [Finset.sum_insert hx]
    have hrhs : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t :=
      funext fun t => Finset.sum_insert hx
    rw [hrhs, ih hfs, ← intervalIntegral.integral_add hfx hsum]

private theorem int1_props {ι α : Type*} [TopologicalSpace α]
    [LocallyCompactSpace α] [FirstCountableTopology α]
    (s : Finset ι) {a b : ℝ} (hab : a ≤ b)
    (F : ι → α × ℝ → ℂ) (hF : ∀ i ∈ s, Continuous (F i)) :
    (∀ i ∈ s, Continuous (fun p : α => ∫ t in a..b, F i (p, t))) ∧
      ∀ p : α, (∑ i ∈ s, ∫ t in a..b, F i (p, t)) = ∫ t in a..b, ∑ i ∈ s, F i (p, t) :=
  ⟨fun i hi => continuous_intervalIntegral_of_continuous hab (hF i hi),
   fun p => intervalIntegral_finset_sum' s fun i hi =>
     ((hF i hi).comp ((continuous_const (y := p)).prodMk continuous_id)).intervalIntegrable a b⟩

private theorem int2_props {ι α : Type*} [TopologicalSpace α]
    [LocallyCompactSpace α] [FirstCountableTopology α]
    (s : Finset ι) {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂)
    (F : ι → α × ℝ × ℝ → ℂ) (hF : ∀ i ∈ s, Continuous (F i)) :
    (∀ i ∈ s, Continuous (fun p : α => ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, F i (p, x₁, x₂))) ∧
      ∀ p : α, (∑ i ∈ s, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, F i (p, x₁, x₂)) =
        ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∑ i ∈ s, F i (p, x₁, x₂) := by
  have ⟨hc2, hsum2⟩ := int1_props s h2 (fun i (q : (α × ℝ) × ℝ) => F i (q.1.1, q.1.2, q.2))
    (fun i hi => (hF i hi).comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
  have ⟨hc1, hsum1⟩ := int1_props s h1 (fun i (q : α × ℝ) => ∫ x₂ in a₂..b₂, F i (q.1, q.2, x₂)) hc2
  exact ⟨hc1, fun p => (hsum1 p).trans (intervalIntegral.integral_congr fun x₁ _ => hsum2 (p, x₁))⟩

private theorem int3_props {ι α : Type*} [TopologicalSpace α]
    [LocallyCompactSpace α] [FirstCountableTopology α]
    (s : Finset ι) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃)
    (F : ι → α × ℝ × ℝ × ℝ → ℂ) (hF : ∀ i ∈ s, Continuous (F i)) :
    (∀ i ∈ s, Continuous (fun p : α =>
        ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, F i (p, x₁, x₂, x₃))) ∧
      ∀ p : α, (∑ i ∈ s, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, F i (p, x₁, x₂, x₃)) =
        ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, ∑ i ∈ s, F i (p, x₁, x₂, x₃) := by
  have ⟨hc3, hsum3⟩ := int2_props s h2 h3 (fun i (q : (α × ℝ) × ℝ × ℝ) => F i (q.1.1, q.1.2, q.2))
    (fun i hi => (hF i hi).comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
  have ⟨hc1, hsum1⟩ := int1_props s h1
    (fun i (q : α × ℝ) => ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, F i (q.1, q.2, x₂, x₃)) hc3
  exact ⟨hc1, fun p => (hsum1 p).trans (intervalIntegral.integral_congr fun x₁ _ => hsum3 (p, x₁))⟩

private theorem int4_props {ι α : Type*} [TopologicalSpace α]
    [LocallyCompactSpace α] [FirstCountableTopology α]
    (s : Finset ι) {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (h4 : a₄ ≤ b₄)
    (F : ι → α × ℝ × ℝ × ℝ × ℝ → ℂ) (hF : ∀ i ∈ s, Continuous (F i)) :
    (∀ i ∈ s, Continuous (fun p : α =>
        ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, ∫ x₄ in a₄..b₄, F i (p, x₁, x₂, x₃, x₄))) ∧
      ∀ p : α, (∑ i ∈ s, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, ∫ x₄ in a₄..b₄,
          F i (p, x₁, x₂, x₃, x₄)) =
        ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, ∫ x₄ in a₄..b₄,
          ∑ i ∈ s, F i (p, x₁, x₂, x₃, x₄) := by
  have ⟨hc4, hsum4⟩ := int3_props s h2 h3 h4 (fun i (q : (α × ℝ) × ℝ × ℝ × ℝ) => F i (q.1.1, q.1.2, q.2))
    (fun i hi => (hF i hi).comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
  have ⟨hc1, hsum1⟩ := int1_props s h1
    (fun i (q : α × ℝ) => ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, ∫ x₄ in a₄..b₄, F i (q.1, q.2, x₂, x₃, x₄)) hc4
  exact ⟨hc1, fun p => (hsum1 p).trans (intervalIntegral.integral_congr fun x₁ _ => hsum4 (p, x₁))⟩

private theorem int5_props {ι α : Type*} [TopologicalSpace α]
    [LocallyCompactSpace α] [FirstCountableTopology α]
    (s : Finset ι) {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ : ℝ}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (h4 : a₄ ≤ b₄) (h5 : a₅ ≤ b₅)
    (F : ι → α × ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) (hF : ∀ i ∈ s, Continuous (F i)) :
    (∀ i ∈ s, Continuous (fun p : α =>
        ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, ∫ x₄ in a₄..b₄,
          ∫ x₅ in a₅..b₅, F i (p, x₁, x₂, x₃, x₄, x₅))) ∧
      ∀ p : α, (∑ i ∈ s, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, ∫ x₄ in a₄..b₄,
          ∫ x₅ in a₅..b₅, F i (p, x₁, x₂, x₃, x₄, x₅)) =
        ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, ∫ x₄ in a₄..b₄,
          ∫ x₅ in a₅..b₅, ∑ i ∈ s, F i (p, x₁, x₂, x₃, x₄, x₅) := by
  have ⟨hc5, hsum5⟩ := int4_props s h2 h3 h4 h5
    (fun i (q : (α × ℝ) × ℝ × ℝ × ℝ × ℝ) => F i (q.1.1, q.1.2, q.2))
    (fun i hi => (hF i hi).comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
  have ⟨hc1, hsum1⟩ := int1_props s h1
    (fun i (q : α × ℝ) => ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, ∫ x₄ in a₄..b₄,
      ∫ x₅ in a₅..b₅, F i (q.1, q.2, x₂, x₃, x₄, x₅)) hc5
  exact ⟨hc1, fun p => (hsum1 p).trans (intervalIntegral.integral_congr fun x₁ _ => hsum5 (p, x₁))⟩

private theorem int6_props {ι α : Type*} [TopologicalSpace α]
    [LocallyCompactSpace α] [FirstCountableTopology α]
    (s : Finset ι) {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ : ℝ}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (h4 : a₄ ≤ b₄) (h5 : a₅ ≤ b₅) (h6 : a₆ ≤ b₆)
    (F : ι → α × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) (hF : ∀ i ∈ s, Continuous (F i)) :
    (∀ i ∈ s, Continuous (fun p : α =>
        ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, ∫ x₄ in a₄..b₄,
          ∫ x₅ in a₅..b₅, ∫ x₆ in a₆..b₆, F i (p, x₁, x₂, x₃, x₄, x₅, x₆))) ∧
      ∀ p : α, (∑ i ∈ s, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, ∫ x₄ in a₄..b₄,
          ∫ x₅ in a₅..b₅, ∫ x₆ in a₆..b₆, F i (p, x₁, x₂, x₃, x₄, x₅, x₆)) =
        ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, ∫ x₄ in a₄..b₄,
          ∫ x₅ in a₅..b₅, ∫ x₆ in a₆..b₆, ∑ i ∈ s, F i (p, x₁, x₂, x₃, x₄, x₅, x₆) := by
  have ⟨hc6, hsum6⟩ := int5_props s h2 h3 h4 h5 h6
    (fun i (q : (α × ℝ) × ℝ × ℝ × ℝ × ℝ × ℝ) => F i (q.1.1, q.1.2, q.2))
    (fun i hi => (hF i hi).comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
  have ⟨hc1, hsum1⟩ := int1_props s h1
    (fun i (q : α × ℝ) => ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, ∫ x₄ in a₄..b₄,
      ∫ x₅ in a₅..b₅, ∫ x₆ in a₆..b₆, F i (q.1, q.2, x₂, x₃, x₄, x₅, x₆)) hc6
  exact ⟨hc1, fun p => (hsum1 p).trans (intervalIntegral.integral_congr fun x₁ _ => hsum6 (p, x₁))⟩

theorem finset_sum_seven_intervalIntegrals {ι : Type*} (s : Finset ι)
    {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ a₇ b₇ : ℝ}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (h4 : a₄ ≤ b₄)
    (h5 : a₅ ≤ b₅) (h6 : a₆ ≤ b₆) (h7 : a₇ ≤ b₇)
    (G : ι → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) (hG : ∀ i ∈ s, Continuous (G i)) :
    (∑ i ∈ s, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, ∫ x₄ in a₄..b₄,
        ∫ x₅ in a₅..b₅, ∫ x₆ in a₆..b₆, ∫ x₇ in a₇..b₇, G i (x₁, x₂, x₃, x₄, x₅, x₆, x₇)) =
      ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, ∫ x₄ in a₄..b₄,
        ∫ x₅ in a₅..b₅, ∫ x₆ in a₆..b₆, ∫ x₇ in a₇..b₇,
          ∑ i ∈ s, G i (x₁, x₂, x₃, x₄, x₅, x₆, x₇) := by
  have ⟨hc6, hsum6⟩ := int6_props s h2 h3 h4 h5 h6 h7 G hG
  exact (intervalIntegral_finset_sum' s fun i hi => (hc6 i hi).intervalIntegrable a₁ b₁).trans
    (intervalIntegral.integral_congr fun x₁ _ => hsum6 x₁)

theorem norm_prod5_sub_le {a a₀ b b₀ c c₀ d d₀ e e₀ : ℂ}
    {Ma Mb Mc Md Me Ta Tb Tc Td Te : ℝ}
    (ha : ‖a‖ ≤ Ma) (ha₀ : ‖a₀‖ ≤ Ma) (hda : ‖a - a₀‖ ≤ Ta)
    (hb : ‖b‖ ≤ Mb) (hb₀ : ‖b₀‖ ≤ Mb) (hdb : ‖b - b₀‖ ≤ Tb)
    (hc : ‖c‖ ≤ Mc) (hc₀ : ‖c₀‖ ≤ Mc) (hdc : ‖c - c₀‖ ≤ Tc)
    (hd : ‖d‖ ≤ Md) (hd₀ : ‖d₀‖ ≤ Md) (hdd : ‖d - d₀‖ ≤ Td)
    (he : ‖e‖ ≤ Me) (hde : ‖e - e₀‖ ≤ Te) :
    ‖a * b * c * d * e - a₀ * b₀ * c₀ * d₀ * e₀‖ ≤
      Ta * Mb * Mc * Md * Me + Ma * Tb * Mc * Md * Me +
      Ma * Mb * Tc * Md * Me + Ma * Mb * Mc * Td * Me + Ma * Mb * Mc * Md * Te := by
  have hMa : 0 ≤ Ma := (norm_nonneg _).trans ha
  have hMb : 0 ≤ Mb := (norm_nonneg _).trans hb
  have hMc : 0 ≤ Mc := (norm_nonneg _).trans hc
  have hMd : 0 ≤ Md := (norm_nonneg _).trans hd
  have hMe : 0 ≤ Me := (norm_nonneg _).trans he
  have hsplit : a * b * c * d * e - a₀ * b₀ * c₀ * d₀ * e₀ =
      (a - a₀) * b * c * d * e + a₀ * (b - b₀) * c * d * e +
      a₀ * b₀ * (c - c₀) * d * e + a₀ * b₀ * c₀ * (d - d₀) * e +
      a₀ * b₀ * c₀ * d₀ * (e - e₀) := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hTa : 0 ≤ Ta := (norm_nonneg _).trans hda
  have hTb : 0 ≤ Tb := (norm_nonneg _).trans hdb
  have hTc : 0 ≤ Tc := (norm_nonneg _).trans hdc
  have hTd : 0 ≤ Td := (norm_nonneg _).trans hdd
  have hTe : 0 ≤ Te := (norm_nonneg _).trans hde
  have t1 : ‖(a - a₀) * b * c * d * e‖ ≤ Ta * Mb * Mc * Md * Me := by
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hda hb (norm_nonneg _) hTa) hc (norm_nonneg _) (mul_nonneg hTa hMb))
      hd (norm_nonneg _) (mul_nonneg (mul_nonneg hTa hMb) hMc)) he (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hTa hMb) hMc) hMd)
  have t2 : ‖a₀ * (b - b₀) * c * d * e‖ ≤ Ma * Tb * Mc * Md * Me := by
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul ha₀ hdb (norm_nonneg _) hMa) hc (norm_nonneg _) (mul_nonneg hMa hTb))
      hd (norm_nonneg _) (mul_nonneg (mul_nonneg hMa hTb) hMc)) he (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hMa hTb) hMc) hMd)
  have t3 : ‖a₀ * b₀ * (c - c₀) * d * e‖ ≤ Ma * Mb * Tc * Md * Me := by
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul ha₀ hb₀ (norm_nonneg _) hMa) hdc (norm_nonneg _) (mul_nonneg hMa hMb))
      hd (norm_nonneg _) (mul_nonneg (mul_nonneg hMa hMb) hTc)) he (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hMa hMb) hTc) hMd)
  have t4 : ‖a₀ * b₀ * c₀ * (d - d₀) * e‖ ≤ Ma * Mb * Mc * Td * Me := by
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul ha₀ hb₀ (norm_nonneg _) hMa) hc₀ (norm_nonneg _) (mul_nonneg hMa hMb))
      hdd (norm_nonneg _) (mul_nonneg (mul_nonneg hMa hMb) hMc)) he (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hMa hMb) hMc) hTd)
  have t5 : ‖a₀ * b₀ * c₀ * d₀ * (e - e₀)‖ ≤ Ma * Mb * Mc * Md * Te := by
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul ha₀ hb₀ (norm_nonneg _) hMa) hc₀ (norm_nonneg _) (mul_nonneg hMa hMb))
      hd₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hMa hMb) hMc)) hde (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hMa hMb) hMc) hMd)
  have h12 : ‖(a - a₀) * b * c * d * e + a₀ * (b - b₀) * c * d * e +
      a₀ * b₀ * (c - c₀) * d * e + a₀ * b₀ * c₀ * (d - d₀) * e‖ ≤
      Ta * Mb * Mc * Md * Me + Ma * Tb * Mc * Md * Me +
      Ma * Mb * Tc * Md * Me + Ma * Mb * Mc * Td * Me := by
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans ?_) t4
    refine add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3
  linarith

theorem sum_inv_Icc_le_one_add_log (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (max 1 (N : ℝ)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hratio_pos : (0 : ℝ) < (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have h1 : Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos hratio_pos
        rw [Real.log_div hn_pos.ne' (by positivity)] at h1
        linarith
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      have hm1 : max 1 (n : ℝ) = (n : ℝ) := max_eq_right (by exact_mod_cast hn1)
      have hm2 : max 1 ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (by omega : 1 ≤ n + 1))
      rw [hm1] at ih
      rw [hm2]
      linarith [hlog, hstep, ih]

theorem one_add_log_le_rpow {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    1 + Real.log x ≤ (1 + 1 / δ) * x ^ δ := by
  have hx_pos : 0 < x := by linarith
  have hxδ_pos : 0 < x ^ δ := Real.rpow_pos_of_pos hx_pos δ
  have hxδ_ge1 : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have hlog : Real.log x ≤ (1 / δ) * x ^ δ := by
    have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos hxδ_pos
    rw [Real.log_rpow hx_pos] at h1
    have h2 : δ * Real.log x ≤ x ^ δ := by linarith
    calc Real.log x = (1 / δ) * (δ * Real.log x) := by field_simp [hδ.ne']
      _ ≤ (1 / δ) * x ^ δ := mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith [hxδ_ge1, hlog]

theorem abs_log_four_thirds_le : |Real.log (4 / 3 : ℝ)| ≤ 1 / 3 := by
  rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]
  exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

theorem abs_log_three_fourths_le : |Real.log (3 / 4 : ℝ)| ≤ 1 / 3 := by
  rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, abs_neg]
  exact abs_log_four_thirds_le

theorem log_two_le_three_fourths : Real.log 2 ≤ 3 / 4 := by
  have hexp1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (16 : ℝ) < Real.exp 1 ^ 3 := by
    have h27 : (16 : ℝ) < (2.718 : ℝ) ^ 3 := by norm_num
    exact h27.trans (pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num))
  have hexp3 : (2 : ℝ) ^ 4 < Real.exp 3 := by
    have h3 : Real.exp ((3 : ℕ) * 1) = Real.exp 1 ^ 3 := Real.exp_nat_mul 1 3
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, h3]
    linarith [hpow]
  have hlog : Real.log ((2 : ℝ) ^ 4) < 3 := (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp3
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith

theorem abs_log_le_of_mem_sub {t : ℝ} (ht : t ∈ Set.Icc (3 / 4 : ℝ) (4 / 3)) :
    |Real.log t| ≤ 1 / 3 := by
  have ht_pos : 0 < t := by linarith [ht.1]
  have h1 : Real.log (3 / 4) ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
  have h2 : Real.log t ≤ Real.log (4 / 3) := Real.log_le_log ht_pos ht.2
  have h3 : -(1 / 3 : ℝ) ≤ Real.log (3 / 4) := by linarith [(abs_le.mp abs_log_three_fourths_le).1]
  have h4 : Real.log (4 / 3) ≤ 1 / 3 := (abs_le.mp abs_log_four_thirds_le).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_log_le_of_mem_dyad {t : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) :
    |Real.log t| ≤ 3 / 4 := by
  have ht_pos : 0 < t := by linarith [ht.1]
  have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
  have h2 : Real.log t ≤ Real.log 2 := Real.log_le_log ht_pos ht.2
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  exact abs_le.mpr ⟨by linarith [log_two_le_three_fourths], by linarith [log_two_le_three_fourths]⟩

/-! ### 2. `subWLog` Fourier Inversion & `scsBumpLog2` Exponential Derivative Bound -/

/-- Smooth compactly-supported log-coordinate sub-piece bump `scsBumpLog 4 w * scsSubW r (exp w)`. -/
def scsBumpLog14Osc (α w : ℝ) : ℂ :=
  ((scsBumpLog 14 w : ℝ) : ℂ) * Complex.exp (Complex.I * ((α * Real.exp w : ℝ) : ℂ))

/-- Radius-14 smooth compactly-supported log-step bump. -/
def scsStepSep14 (t₀ w : ℝ) : ℂ :=
  ((scsBumpLog 14 w * scsExpStep (t₀ + w) : ℝ) : ℂ)

/-- Radius-14 smooth compactly-supported sub-piece bump. -/
def scsSubWLog14 (r : Fin 3) (w : ℝ) : ℂ :=
  ((scsBumpLog 14 w * scsSubW r (Real.exp w) : ℝ) : ℂ)

theorem scsBumpLog14Osc_iteratedDeriv_bound (r : ℕ) :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ α w : ℝ,
      ‖iteratedDeriv r (scsBumpLog14Osc α) w‖ ≤ C_r * (1 + |α|) ^ r := by
  have hpre_bd : ∀ (i : ℕ) (α w : ℝ), w ∈ Set.Icc (-15 : ℝ) 15 →
      ‖iteratedDeriv i (fun t : ℝ => Complex.I * ((α * Real.exp t : ℝ) : ℂ)) w‖ ≤
        Real.exp 15 * (1 + |α|) := fun i α w hw => by
    have hfun : (fun t : ℝ => Complex.I * ((α * Real.exp t : ℝ) : ℂ)) =
        fun t : ℝ => (Complex.I * (α : ℂ)) * Complex.exp (t : ℂ) := by
      funext t; simp [Complex.ofReal_exp]; ring
    rw [hfun]
    have heq_i : ∀ (j : ℕ) (t : ℝ),
        iteratedDeriv j (fun u : ℝ => (Complex.I * (α : ℂ)) * Complex.exp (u : ℂ)) t =
          (Complex.I * (α : ℂ)) * Complex.exp (t : ℂ) := fun j => by
      induction j with
      | zero => intro t; simp
      | succ j' ihj =>
        intro t
        rw [iteratedDeriv_succ, show iteratedDeriv j' (fun u : ℝ => (Complex.I * (α : ℂ)) * Complex.exp (u : ℂ)) =
          fun u : ℝ => (Complex.I * (α : ℂ)) * Complex.exp (u : ℂ) from funext ihj]
        exact ((Complex.hasDerivAt_exp (t : ℂ)).comp_ofReal.const_mul _).deriv
    rw [heq_i i w, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos w)]
    calc |α| * Real.exp w ≤ (1 + |α|) * Real.exp 15 :=
          mul_le_mul (by linarith) (Real.exp_le_exp.mpr hw.2) (Real.exp_pos _).le (by positivity)
      _ = Real.exp 15 * (1 + |α|) := by ring
  have hexp_osc : ∀ m : ℕ, ∃ E_m : ℝ, 0 < E_m ∧ ∀ j ≤ m, ∀ α w : ℝ, w ∈ Set.Icc (-15 : ℝ) 15 →
      ‖iteratedDeriv j (fun t : ℝ => Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ))) w‖ ≤
        E_m * (1 + |α|) ^ j := by
    intro m
    induction m with
    | zero =>
      refine ⟨1, one_pos, fun j hj α w _ => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [iteratedDeriv_zero, pow_zero, mul_one]
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    | succ m' ihm =>
      obtain ⟨Em, hEm_pos, hEm⟩ := ihm
      have hderiv_eq : ∀ α : ℝ,
          deriv (fun t : ℝ => Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ))) =
          fun t : ℝ => (Complex.I * ((α * Real.exp t : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ)) := fun α => by
        funext t
        have h1 : HasDerivAt (fun u : ℝ => Complex.I * ((α * Real.exp u : ℝ) : ℂ))
            (Complex.I * ((α * Real.exp t : ℝ) : ℂ)) t :=
          ((Real.hasDerivAt_exp t).const_mul α).ofReal_comp.const_mul Complex.I
        exact (h1.cexp.deriv).trans (by ring)
      let E_next : ℝ := max Em ((2 : ℝ) ^ m' * Real.exp 15 * Em)
      refine ⟨E_next, lt_of_lt_of_le hEm_pos (le_max_left _ _), fun j hj α w hw => ?_⟩
      rcases lt_or_eq_of_le hj with hlt | rfl
      · exact (hEm j (Nat.lt_succ_iff.mp hlt) α w hw).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · rw [iteratedDeriv_succ', hderiv_eq α]
        have hsm1 : ContDiff ℝ ∞ (fun t : ℝ => Complex.I * ((α * Real.exp t : ℝ) : ℂ)) :=
          contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_exp))
        have hsm2 : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ))) := hsm1.cexp
        change ‖iteratedDeriv m' ((fun t : ℝ => Complex.I * ((α * Real.exp t : ℝ) : ℂ)) *
          (fun t : ℝ => Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ)))) w‖ ≤ _
        rw [iteratedDeriv_mul (hsm1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          (hsm2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
        refine (norm_sum_le _ _).trans ?_
        have h1a : (1 : ℝ) ≤ 1 + |α| := by linarith [abs_nonneg α]
        calc ∑ i ∈ Finset.range (m' + 1),
                ‖(m'.choose i : ℂ) *
                  iteratedDeriv i (fun t : ℝ => Complex.I * ((α * Real.exp t : ℝ) : ℂ)) w *
                  iteratedDeriv (m' - i) (fun t : ℝ => Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ))) w‖
            ≤ ∑ i ∈ Finset.range (m' + 1), (m'.choose i : ℝ) * (Real.exp 15 * Em * (1 + |α|) ^ (m' + 1)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              have h1 := hpre_bd i α w hw
              have h2 := (hEm (m' - i) (Nat.sub_le m' i) α w hw).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1a (Nat.sub_le m' i)) hEm_pos.le)
              calc ‖iteratedDeriv i _ w‖ * ‖iteratedDeriv (m' - i) _ w‖
                  ≤ (Real.exp 15 * (1 + |α|)) * (Em * (1 + |α|) ^ m') :=
                    mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
                _ = Real.exp 15 * Em * (1 + |α|) ^ (m' + 1) := by rw [pow_succ']; ring
          _ = ((2 : ℝ) ^ m' * Real.exp 15 * Em) * (1 + |α|) ^ (m' + 1) := by
              rw [← Finset.sum_mul]; have : (∑ i ∈ Finset.range (m' + 1), (m'.choose i : ℝ)) = (2 : ℝ) ^ m' := by
                exact_mod_cast Nat.sum_range_choose m'
              rw [this]; ring
          _ ≤ E_next * (1 + |α|) ^ (m' + 1) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  choose Mb hMb_pos hMb using scsBumpLog_iteratedDeriv_bound
  obtain ⟨Er, hEr_pos, hEr⟩ := hexp_osc r
  let B_max : ℝ := ∑ i ∈ Finset.range (r + 1), (Mb i + 1)
  have hBmax_pos : 0 < B_max := Finset.sum_pos (fun i _ => by linarith [hMb_pos i]) ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨(2 : ℝ) ^ r * B_max * Er, by positivity, fun α w => ?_⟩
  by_cases hw : w ∈ Set.Icc (-15 : ℝ) 15
  · have hsm1 : ContDiff ℝ ∞ (fun t : ℝ => ((scsBumpLog 14 t : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (scsBumpLog_contDiff 14)
    have hsm2 : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ))) :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_exp))).cexp
    change ‖iteratedDeriv r ((fun t : ℝ => ((scsBumpLog 14 t : ℝ) : ℂ)) *
      (fun t : ℝ => Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ)))) w‖ ≤ _
    rw [iteratedDeriv_mul (hsm1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (hsm2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
    refine (norm_sum_le _ _).trans ?_
    have h1a : (1 : ℝ) ≤ 1 + |α| := by linarith [abs_nonneg α]
    calc ∑ i ∈ Finset.range (r + 1),
            ‖(r.choose i : ℂ) *
              iteratedDeriv i (fun t : ℝ => ((scsBumpLog 14 t : ℝ) : ℂ)) w *
              iteratedDeriv (r - i) (fun t : ℝ => Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ))) w‖
        ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * (B_max * (Er * (1 + |α|) ^ r)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have h1 : ‖iteratedDeriv i (fun t : ℝ => ((scsBumpLog 14 t : ℝ) : ℂ)) w‖ ≤ B_max := by
            rw [iteratedDeriv_ofReal_smooth i (scsBumpLog_contDiff 14) w, Complex.norm_real, Real.norm_eq_abs]
            have hm := hMb i 14 w
            have hs := Finset.single_le_sum (f := fun j => Mb j + 1) (fun j _ => by linarith [hMb_pos j])
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le))
            exact hm.trans (by linarith)
          have h2 := (hEr (r - i) (Nat.sub_le r i) α w hw).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1a (Nat.sub_le r i)) hEr_pos.le)
          exact mul_le_mul h1 h2 (norm_nonneg _) hBmax_pos.le
      _ = ((2 : ℝ) ^ r * B_max * Er) * (1 + |α|) ^ r := by
          rw [← Finset.sum_mul]; have : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by
            exact_mod_cast Nat.sum_range_choose r
          rw [this]; ring
  · have hev : scsBumpLog14Osc α =ᶠ[𝓝 w] fun _ => 0 := by
      have hdisj : (Set.Icc (-15 : ℝ) 15)ᶜ ∈ 𝓝 w := isOpen_compl_iff.mpr isClosed_Icc |>.mem_nhds hw
      filter_upwards [hdisj] with t ht
      dsimp only [scsBumpLog14Osc]
      have ht' : t ∉ Set.Icc (-14 - 1 : ℝ) (14 + 1) := fun hmem =>
        ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      rw [scsBumpLog_eq_zero_of_not_mem ht', Complex.ofReal_zero, zero_mul]
    rw [hev.iteratedDeriv_eq r]
    rcases r with _ | r <;> simp <;> positivity

theorem scsBumpLog14Osc_fourier_uniform (k : ℕ) (hk : 2 ≤ k) :
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ α : ℝ,
      Integrable (𝓕 (scsBumpLog14Osc α)) ∧
      (∀ w : ℝ, scsBumpLog14Osc α w =
        ∫ ξ : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ)) * 𝓕 (scsBumpLog14Osc α) ξ) ∧
      (∫ ξ : ℝ, ‖𝓕 (scsBumpLog14Osc α) ξ‖) ≤ C_k * (1 + |α|) ^ 2 ∧
      (∀ Ξ : ℝ, 1 ≤ Ξ →
        (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 (scsBumpLog14Osc α) ξ‖) ≤ C_k * (1 + |α|) ^ k * Ξ ^ (1 - (k : ℝ))) := by
  obtain ⟨C₂, hC2_pos, hC2⟩ := scsBumpLog14Osc_iteratedDeriv_bound 2
  obtain ⟨Ck, hCk_pos, hCk⟩ := scsBumpLog14Osc_iteratedDeriv_bound k
  let D : ℝ := 60 * (1 + C₂ + Ck)
  refine ⟨D, by positivity, fun α => ?_⟩
  have hf_sm : ContDiff ℝ k (scsBumpLog14Osc α) := by
    have h1 : ContDiff ℝ ∞ (scsBumpLog14Osc α) := (Complex.ofRealCLM.contDiff.comp (scsBumpLog_contDiff 14)).mul
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_exp))).cexp)
    exact h1.of_le (WithTop.coe_le_coe.mpr le_top)
  have hf_supp : ∀ w ∉ Set.Icc (-15 : ℝ) 15, scsBumpLog14Osc α w = 0 := fun w hw => by
    dsimp only [scsBumpLog14Osc]
    have hw' : w ∉ Set.Icc (-14 - 1 : ℝ) (14 + 1) := by
      simpa only [show (-14 - 1 : ℝ) = -15 by norm_num, show (14 + 1 : ℝ) = 15 by norm_num] using hw
    rw [scsBumpLog_eq_zero_of_not_mem hw', Complex.ofReal_zero, zero_mul]
  have hb0 : ∀ w : ℝ, ‖scsBumpLog14Osc α w‖ ≤ 1 := fun w => by
    dsimp only [scsBumpLog14Osc]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (scsBumpLog_nonneg _ _)]
    exact scsBumpLog_le_one _ _
  obtain ⟨hint, hinv, hL1, htail⟩ := scs_fourier_L1_and_tail (a := -15) (b := 15) (by norm_num) hk
    zero_le_one (by positivity) (by positivity) hf_sm hf_supp hb0 (fun w => hC2 α w) (fun w => hCk α w)
  have h1a : (1 : ℝ) ≤ (1 + |α|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg α])
  have hL1' : (∫ ξ : ℝ, ‖𝓕 (scsBumpLog14Osc α) ξ‖) ≤ D * (1 + |α|) ^ 2 := by
    refine hL1.trans ?_
    have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have hdiv : C₂ * (1 + |α|) ^ 2 / (2 * Real.pi) ^ 2 ≤ C₂ * (1 + |α|) ^ 2 := div_le_self (by positivity) hpi
    calc 2 * (15 - (-15 : ℝ)) * (1 + C₂ * (1 + |α|) ^ 2 / (2 * Real.pi) ^ 2)
        ≤ 60 * ((1 + |α|) ^ 2 + C₂ * (1 + |α|) ^ 2) := by linarith [h1a, hdiv]
      _ = 60 * (1 + C₂) * (1 + |α|) ^ 2 := by ring
      _ ≤ D * (1 + |α|) ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith [hC2_pos, hCk_pos]) (by positivity)
  have htail' : ∀ Ξ : ℝ, 1 ≤ Ξ →
      (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 (scsBumpLog14Osc α) ξ‖) ≤ D * (1 + |α|) ^ k * Ξ ^ (1 - (k : ℝ)) := fun Ξ hΞ => by
    refine (htail Ξ hΞ).trans ?_
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpi_k : (1 : ℝ) ≤ (2 * Real.pi) ^ k := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have hΞ_pos : 0 < Ξ := by linarith
    have hrpow_inv : (Ξ ^ ((k : ℝ) - 1))⁻¹ = Ξ ^ (1 - (k : ℝ)) := by rw [← Real.rpow_neg hΞ_pos.le]; congr 1; ring
    have hden : 1 ≤ (2 * Real.pi) ^ k * ((k : ℝ) - 1) := by nlinarith
    have h1 : 2 * (15 - (-15 : ℝ)) * (Ck * (1 + |α|) ^ k) / ((2 * Real.pi) ^ k * ((k : ℝ) - 1) * Ξ ^ ((k : ℝ) - 1)) =
        (60 * Ck * (1 + |α|) ^ k / ((2 * Real.pi) ^ k * ((k : ℝ) - 1))) * Ξ ^ (1 - (k : ℝ)) := by
      rw [← hrpow_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring
    rw [h1]
    have h2 : 60 * Ck * (1 + |α|) ^ k / ((2 * Real.pi) ^ k * ((k : ℝ) - 1)) ≤ D * (1 + |α|) ^ k :=
      (div_le_self (by positivity) hden).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith [hC2_pos, hCk_pos]) (by positivity))
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hΞ_pos.le _)
  exact ⟨hint, hinv, hL1', htail'⟩

theorem scsStepSep14_fourier_uniform (k : ℕ) (hk : 2 ≤ k) :
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ t₀ : ℝ,
      Integrable (𝓕 (scsStepSep14 t₀)) ∧
      (∀ w ∈ Set.Icc (-14 : ℝ) 14, (scsExpStep (t₀ + w) : ℂ) =
        ∫ ξ : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ)) * 𝓕 (scsStepSep14 t₀) ξ) ∧
      (∫ ξ : ℝ, ‖𝓕 (scsStepSep14 t₀) ξ‖) ≤ C_k ∧
      (∀ Ξ : ℝ, 1 ≤ Ξ →
        (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 (scsStepSep14 t₀) ξ‖) ≤ C_k * Ξ ^ (1 - (k : ℝ))) := by
  have hstep_deriv : ∀ r : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ t₀ w : ℝ, ‖iteratedDeriv r (scsStepSep14 t₀) w‖ ≤ M := fun r => by
    choose Mb hMb_pos hMb using scsBumpLog_iteratedDeriv_bound
    choose Me hMe_pos hMe using scsExpStep_iteratedDeriv_bound
    let Mmax : ℝ := ∑ j ∈ Finset.range (r + 1), (Mb j + Me j + 1)
    have hMmax_pos : 0 < Mmax := Finset.sum_pos (fun j _ => by linarith [hMb_pos j, hMe_pos j]) ⟨0, Finset.mem_range.mpr (by omega)⟩
    refine ⟨(2 : ℝ) ^ r * Mmax ^ 2, by positivity, fun t₀ w => ?_⟩
    let f1 : ℝ → ℝ := scsBumpLog 14
    let f2 : ℝ → ℝ := fun u => scsExpStep (1 * u + t₀)
    have hf1 : ContDiff ℝ ∞ f1 := scsBumpLog_contDiff 14
    have hf2 : ContDiff ℝ ∞ f2 := scsExpStep_contDiff.comp (by fun_prop)
    have hrew : scsStepSep14 t₀ = fun u => ((f1 u * f2 u : ℝ) : ℂ) := by
      funext u; unfold scsStepSep14; dsimp only [f1, f2]; congr 3; ring
    rw [hrew, iteratedDeriv_ofReal_smooth r (hf1.mul hf2), Complex.norm_real, Real.norm_eq_abs,
      show iteratedDeriv r (fun u => f1 u * f2 u) w = iteratedDeriv r (f1 * f2) w from rfl,
      iteratedDeriv_mul (n := r) (x := w) (hf1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (hf2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
    calc |∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * iteratedDeriv j f1 w * iteratedDeriv (r - j) f2 w|
        ≤ ∑ j ∈ Finset.range (r + 1), |(r.choose j : ℝ) * iteratedDeriv j f1 w * iteratedDeriv (r - j) f2 w| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * Mmax ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hmem2 : r - j ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
          have hb1 : |iteratedDeriv j f1 w| ≤ Mmax := (hMb j 14 w).trans (by
            have := Finset.single_le_sum (f := fun i => Mb i + Me i + 1) (fun i _ => by linarith [hMb_pos i, hMe_pos i]) hj
            linarith [hMe_pos j])
          have hb2 : |iteratedDeriv (r - j) f2 w| ≤ Mmax := by
            dsimp only [f2]
            rw [iteratedDeriv_comp_affine_smooth (r - j) scsExpStep_contDiff, one_pow, one_mul]
            exact (hMe (r - j) _).trans (by
              have := Finset.single_le_sum (f := fun i => Mb i + Me i + 1) (fun i _ => by linarith [hMb_pos i, hMe_pos i]) hmem2
              linarith [hMb_pos (r - j)])
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc, sq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hb1 hb2 (abs_nonneg _) hMmax_pos.le) (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ r * Mmax ^ 2 := by rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose r
  obtain ⟨M₂, hM2_pos, hM2⟩ := hstep_deriv 2
  obtain ⟨Mk, hMk_pos, hMk⟩ := hstep_deriv k
  let D : ℝ := 60 * (1 + M₂ + Mk)
  refine ⟨D, by positivity, fun t₀ => ?_⟩
  have hf_sm : ContDiff ℝ k (scsStepSep14 t₀) := by
    have h1 : ContDiff ℝ ∞ (scsStepSep14 t₀) := Complex.ofRealCLM.contDiff.comp
      ((scsBumpLog_contDiff 14).mul (scsExpStep_contDiff.comp (contDiff_const.add contDiff_id)))
    exact h1.of_le (WithTop.coe_le_coe.mpr le_top)
  have hf_supp : ∀ w ∉ Set.Icc (-15 : ℝ) 15, scsStepSep14 t₀ w = 0 := fun w hw => by
    dsimp only [scsStepSep14]
    have hw' : w ∉ Set.Icc (-14 - 1 : ℝ) (14 + 1) := by
      simpa only [show (-14 - 1 : ℝ) = -15 by norm_num, show (14 + 1 : ℝ) = 15 by norm_num] using hw
    rw [scsBumpLog_eq_zero_of_not_mem hw', zero_mul, Complex.ofReal_zero]
  have hb0 : ∀ w : ℝ, ‖scsStepSep14 t₀ w‖ ≤ 1 := fun w => by
    dsimp only [scsStepSep14]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (scsBumpLog_nonneg _ _) (scsExpStep_nonneg _))]
    exact mul_le_one₀ (scsBumpLog_le_one _ _) (scsExpStep_nonneg _) (scsExpStep_le_one _)
  obtain ⟨hint, hinv, hL1, htail⟩ := scs_fourier_L1_and_tail (a := -15) (b := 15) (by norm_num) hk
    zero_le_one hM2_pos.le hMk_pos.le hf_sm hf_supp hb0 (hM2 t₀) (hMk t₀)
  refine ⟨hint, fun w hw => ?_, ?_, fun Ξ hΞ => ?_⟩
  · have hb1 : scsBumpLog 14 w = 1 := scsBumpLog_eq_one hw.1 hw.2
    have heq : (scsExpStep (t₀ + w) : ℂ) = scsStepSep14 t₀ w := by
      dsimp only [scsStepSep14]; rw [hb1, one_mul]
    rw [heq]; exact hinv w
  · refine hL1.trans ?_
    have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have hdiv : M₂ / (2 * Real.pi) ^ 2 ≤ M₂ := div_le_self hM2_pos.le hpi
    dsimp only [D]; linarith
  · refine (htail Ξ hΞ).trans ?_
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpi_k : (1 : ℝ) ≤ (2 * Real.pi) ^ k := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have hΞ_pos : 0 < Ξ := by linarith
    have hrpow_inv : (Ξ ^ ((k : ℝ) - 1))⁻¹ = Ξ ^ (1 - (k : ℝ)) := by rw [← Real.rpow_neg hΞ_pos.le]; congr 1; ring
    have hden : 1 ≤ (2 * Real.pi) ^ k * ((k : ℝ) - 1) := by nlinarith
    have h1 : 2 * (15 - (-15 : ℝ)) * Mk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1) * Ξ ^ ((k : ℝ) - 1)) =
        (60 * Mk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1))) * Ξ ^ (1 - (k : ℝ)) := by
      rw [← hrpow_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring
    rw [h1]
    have h2 : 60 * Mk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1)) ≤ D :=
      (div_le_self (by positivity) hden).trans (by dsimp only [D]; linarith [hM2_pos, hMk_pos])
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hΞ_pos.le _)

theorem scsSubWLog14_fourier_uniform (k : ℕ) (hk : 2 ≤ k) :
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ r : Fin 3,
      Integrable (𝓕 (scsSubWLog14 r)) ∧
      (∀ w ∈ Set.Icc (-14 : ℝ) 14, (scsSubW r (Real.exp w) : ℂ) =
        ∫ ξ : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ)) * 𝓕 (scsSubWLog14 r) ξ) ∧
      (∫ ξ : ℝ, ‖𝓕 (scsSubWLog14 r) ξ‖) ≤ C_k ∧
      (∀ Ξ : ℝ, 1 ≤ Ξ →
        (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 (scsSubWLog14 r) ξ‖) ≤ C_k * Ξ ^ (1 - (k : ℝ))) := by
  have hsingle : ∀ r : Fin 3, ∃ C_r : ℝ, 0 < C_r ∧
      Integrable (𝓕 (scsSubWLog14 r)) ∧
      (∀ w ∈ Set.Icc (-14 : ℝ) 14, (scsSubW r (Real.exp w) : ℂ) =
        ∫ ξ : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ)) * 𝓕 (scsSubWLog14 r) ξ) ∧
      (∫ ξ : ℝ, ‖𝓕 (scsSubWLog14 r) ξ‖) ≤ C_r ∧
      (∀ Ξ : ℝ, 1 ≤ Ξ →
        (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 (scsSubWLog14 r) ξ‖) ≤ C_r * Ξ ^ (1 - (k : ℝ))) := fun r => by
    have hsm : ContDiff ℝ ∞ (scsSubWLog14 r) :=
      Complex.ofRealCLM.contDiff.comp ((scsBumpLog_contDiff 14).mul ((scsSubW_contDiff r).comp Real.contDiff_exp))
    have hsupp : ∀ w ∉ Set.Icc (-15 : ℝ) 15, scsSubWLog14 r w = 0 := fun w hw => by
      dsimp only [scsSubWLog14]
      have hw' : w ∉ Set.Icc (-14 - 1 : ℝ) (14 + 1) := by
        simpa only [show (-14 - 1 : ℝ) = -15 by norm_num, show (14 + 1 : ℝ) = 15 by norm_num] using hw
      rw [scsBumpLog_eq_zero_of_not_mem hw', zero_mul, Complex.ofReal_zero]
    have hbd_fn : ∀ n : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ w : ℝ, ‖iteratedDeriv n (scsSubWLog14 r) w‖ ≤ M := fun n => by
      obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-16 : ℝ)) (b := 16)).exists_bound_of_continuousOn
        (hsm.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)).continuousOn
      refine ⟨max 1 M₀, by positivity, fun w => ?_⟩
      by_cases hw : w ∈ Set.Icc (-16 : ℝ) 16
      · exact (hM₀ w hw).trans (le_max_right 1 M₀)
      · have hev : scsSubWLog14 r =ᶠ[𝓝 w] 0 := by
          have hdisj : (Set.Icc (-15 : ℝ) 15)ᶜ ∈ 𝓝 w := by
            refine isOpen_compl_iff.mpr isClosed_Icc |>.mem_nhds ?_
            intro hmem; apply hw; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
          filter_upwards [hdisj] with t ht
          exact hsupp t ht
        rw [hev.iteratedDeriv_eq n]
        rcases n with _ | n <;> simp [le_max_left, iteratedDeriv_const]
    obtain ⟨M₂, hM₂_pos, hM₂⟩ := hbd_fn 2
    obtain ⟨Mk, hMk_pos, hMk⟩ := hbd_fn k
    have hb0 : ∀ w : ℝ, ‖scsSubWLog14 r w‖ ≤ 1 := fun w => by
      dsimp only [scsSubWLog14]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (scsBumpLog_nonneg _ _) (scsSubW_nonneg _ _))]
      exact mul_le_one₀ (scsBumpLog_le_one _ _) (scsSubW_nonneg _ _) (scsSubW_le_one _ _)
    obtain ⟨hint, hinv, hL1, htail⟩ := scs_fourier_L1_and_tail (a := -15) (b := 15) (by norm_num) hk
      zero_le_one hM₂_pos.le hMk_pos.le (hsm.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp hb0 hM₂ hMk
    let C_r : ℝ := 60 * (1 + M₂ + Mk)
    refine ⟨C_r, by positivity, hint, fun w hw => ?_, ?_, fun Ξ hΞ => ?_⟩
    · have hb1 : scsBumpLog 14 w = 1 := scsBumpLog_eq_one hw.1 hw.2
      have heq : (scsSubW r (Real.exp w) : ℂ) = scsSubWLog14 r w := by
        dsimp only [scsSubWLog14]; rw [hb1, one_mul]
      rw [heq]; exact hinv w
    · refine hL1.trans ?_
      have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
      have hdiv : M₂ / (2 * Real.pi) ^ 2 ≤ M₂ := div_le_self hM₂_pos.le hpi
      dsimp only [C_r]; linarith
    · refine (htail Ξ hΞ).trans ?_
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hpi_k : (1 : ℝ) ≤ (2 * Real.pi) ^ k := one_le_pow₀ (by linarith [Real.pi_gt_three])
      have hΞ_pos : 0 < Ξ := by linarith
      have hrpow_inv : (Ξ ^ ((k : ℝ) - 1))⁻¹ = Ξ ^ (1 - (k : ℝ)) := by rw [← Real.rpow_neg hΞ_pos.le]; congr 1; ring
      have hden : 1 ≤ (2 * Real.pi) ^ k * ((k : ℝ) - 1) := by nlinarith
      have h1 : 2 * (15 - (-15 : ℝ)) * Mk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1) * Ξ ^ ((k : ℝ) - 1)) =
          (60 * Mk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1))) * Ξ ^ (1 - (k : ℝ)) := by
        rw [← hrpow_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring
      rw [h1]
      have h2 : 60 * Mk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1)) ≤ C_r :=
        (div_le_self (by positivity) hden).trans (by dsimp only [C_r]; linarith)
      exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hΞ_pos.le _)
  choose C_fn hC_pos hC_props using hsingle
  let C_k : ℝ := C_fn 0 + C_fn 1 + C_fn 2
  refine ⟨C_k, by linarith [hC_pos 0, hC_pos 1, hC_pos 2], fun r => ?_⟩
  obtain ⟨hint, hinv, hL1, htail⟩ := hC_props r
  have hle : C_fn r ≤ C_k := by
    dsimp only [C_k]
    fin_cases r <;> simp <;> linarith [hC_pos 0, hC_pos 1, hC_pos 2]
  exact ⟨hint, hinv, hL1.trans hle, fun Ξ hΞ =>
    (htail Ξ hΞ).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by linarith) _))⟩

set_option maxHeartbeats 1200000 in
theorem scsBumpLog7_exp_iteratedDeriv_bound (m : ℕ) :
    ∃ M_φ : ℝ, 0 < M_φ ∧ ∀ (θ : ℝ) (r : ℕ), r ≤ 2 * m → ∀ u ∈ Set.Icc (-8 : ℝ) 8,
      ‖iteratedDeriv r (fun t : ℝ => ((scsBumpLog 7 t : ℝ) : ℂ) *
        Complex.exp ((1 - Complex.I * (2 * Real.pi * θ : ℂ)) * (t : ℂ))) u‖ ≤
        M_φ * (1 + 2 * Real.pi * (1 + |θ|)) ^ r := by
  choose Mb hMb_pos hMb using scsBumpLog_iteratedDeriv_bound
  let M_b_max : ℝ := ∑ i ∈ Finset.range (2 * m + 1), Mb i
  have hMb_max_pos : 0 < M_b_max := by
    have h0 : Mb 0 ≤ M_b_max := Finset.single_le_sum (fun i _ => (hMb_pos i).le)
      (Finset.mem_range.mpr (by omega))
    exact lt_of_lt_of_le (hMb_pos 0) h0
  let M_φ : ℝ := Real.exp 8 * (2 : ℝ) ^ (2 * m) * M_b_max
  refine ⟨M_φ, by positivity, fun θ r hr u hu => ?_⟩
  let f₀ : ℝ → ℂ := fun t => ((scsBumpLog 7 t : ℝ) : ℂ)
  let c₀ : ℂ := 1 - Complex.I * (2 * Real.pi * θ : ℂ)
  let e₀ : ℝ → ℂ := fun t => Complex.exp (c₀ * (t : ℂ))
  have hf₀_sm : ContDiff ℝ ∞ f₀ := Complex.ofRealCLM.contDiff.comp (scsBumpLog_contDiff 7)
  have he₀_sm : ContDiff ℝ ∞ e₀ := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have heq_fun : (fun t : ℝ => ((scsBumpLog 7 t : ℝ) : ℂ) *
      Complex.exp ((1 - Complex.I * (2 * Real.pi * θ : ℂ)) * (t : ℂ))) = f₀ * e₀ := rfl
  rw [heq_fun, iteratedDeriv_mul (hf₀_sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (he₀_sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  have he₀_deriv : ∀ (j : ℕ) (t : ℝ), iteratedDeriv j e₀ t = c₀ ^ j * e₀ t := fun j => by
    induction j with
    | zero => intro t; simp
    | succ j' ihj =>
      intro t
      rw [iteratedDeriv_succ, show iteratedDeriv j' e₀ = fun s => c₀ ^ j' * e₀ s from funext ihj,
        deriv_const_mul]
      · have hd : HasDerivAt e₀ (c₀ * e₀ t) t := by
          dsimp only [e₀]
          have h1 : HasDerivAt (fun s : ℝ => c₀ * (s : ℂ)) c₀ t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c₀
          have h2 := (Complex.hasDerivAt_exp (c₀ * (t : ℂ))).comp t h1
          simpa only [Function.comp_def, mul_comm c₀] using h2
        rw [hd.deriv]; ring
      · exact he₀_sm.differentiable (by simp) t
  have hf₀_deriv : ∀ (i : ℕ) (t : ℝ), ‖iteratedDeriv i f₀ t‖ ≤ Mb i := fun i t => by
    have heq := iteratedDeriv_ofReal_smooth i (scsBumpLog_contDiff 7) t
    change iteratedDeriv i f₀ t = ((iteratedDeriv i (scsBumpLog 7) t : ℝ) : ℂ) at heq
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    exact hMb i 7 t
  have hc₀_le : ‖c₀‖ ≤ 1 + 2 * Real.pi * (1 + |θ|) := by
    dsimp only [c₀]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_I, one_mul,
      show (2 * ↑Real.pi * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    linarith [Real.pi_gt_three]
  have he₀_norm : ‖e₀ u‖ ≤ Real.exp 8 := by
    dsimp only [e₀, c₀]
    have hre : ((1 - Complex.I * (2 * Real.pi * θ : ℂ)) * (u : ℂ)).re = u := by
      simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [Complex.norm_exp, hre]
    exact Real.exp_le_exp.mpr hu.2
  let B_φ : ℝ := 1 + 2 * Real.pi * (1 + |θ|)
  have hBφ_ge1 : 1 ≤ B_φ := by dsimp only [B_φ]; nlinarith [Real.pi_gt_three, abs_nonneg θ]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (r + 1), ‖(r.choose i : ℂ) * iteratedDeriv i f₀ u * iteratedDeriv (r - i) e₀ u‖
    _ ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * M_b_max * (Real.exp 8 * B_φ ^ r) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hi_mem : i ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
        have hMi : Mb i ≤ M_b_max := Finset.single_le_sum (fun j _ => (hMb_pos j).le) hi_mem
        rw [norm_mul, norm_mul, he₀_deriv, norm_mul, norm_pow, Complex.norm_natCast]
        have hc_pow : ‖c₀‖ ^ (r - i) ≤ B_φ ^ r :=
          (pow_le_pow_left₀ (norm_nonneg _) hc₀_le _).trans (pow_le_pow_right₀ hBφ_ge1 (Nat.sub_le r i))
        have h1 : ‖iteratedDeriv i f₀ u‖ ≤ M_b_max := (hf₀_deriv i u).trans hMi
        have h2 : ‖c₀‖ ^ (r - i) * ‖e₀ u‖ ≤ Real.exp 8 * B_φ ^ r := by
          calc ‖c₀‖ ^ (r - i) * ‖e₀ u‖ ≤ B_φ ^ r * Real.exp 8 :=
                mul_le_mul hc_pow he₀_norm (norm_nonneg _) (by positivity)
            _ = Real.exp 8 * B_φ ^ r := by ring
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ r) * (Real.exp 8 * M_b_max * B_φ ^ r) := by
        simp only [mul_assoc]
        rw [← Finset.sum_mul]; have : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by
          exact_mod_cast Nat.sum_range_choose r
        rw [this]; ring
    _ ≤ ((2 : ℝ) ^ (2 * m)) * (Real.exp 8 * M_b_max * B_φ ^ r) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (by positivity)
    _ = M_φ * (1 + 2 * Real.pi * (1 + |θ|)) ^ r := by dsimp only [M_φ, B_φ]; ring

/-! ### 3. 2D Change of Variables `(y, z) ↦ (r₁, v')` & Fourier Separation -/

set_option maxHeartbeats 1200000 in
theorem scsFhat2D_boxSubF_cov_sep {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h)
    {ry rz : Fin 3} {a q' : ℕ} {K_r L_r : ℝ} {k l : ℕ} {sk sl : ℤ}
    (hx_pos : 0 < x) (hKr_pos : 0 < K_r) (hLr_pos : 0 < L_r)
    (ha_dy : (a : ℝ) / p.A ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hq_lo : Real.exp (-9) ≤ (q' : ℝ) / p.Q₀) (hq_hi : (q' : ℝ) / p.Q₀ ≤ Real.exp 9)
    (hk_dy : (k : ℝ) / K_r ∈ Set.Icc (3 / 4 : ℝ) (4 / 3))
    (hl_dy : (l : ℝ) / L_r ∈ Set.Icc (3 / 4 : ℝ) (4 / 3))
    (k_tail : ℕ) (hk_tail : 2 ≤ k_tail) :
    let B_r : ℝ := scsSubCenter ry * p.B
    let C_r : ℝ := scsSubCenter rz * p.C
    let V_lo : ℝ := (1 / 4 : ℝ) * B_r * C_r
    let V_hi : ℝ := 4 * B_r * C_r
    let α_y : ℝ := -2 * Real.pi * (sk : ℝ) * (K_r * B_r / p.Q₀)
    let α_z : ℝ := -2 * Real.pi * (sl : ℝ) * (L_r * C_r / p.Q₀)
    let t_D : ℝ := Real.log (2 * (p.j : ℝ) * p.A * B_r * C_r / (p.Q₀ * Real.sqrt x))
    let f_y : ℝ → ℂ := scsBumpLog14Osc α_y
    let f_z : ℝ → ℂ := scsBumpLog14Osc α_z
    let f_rz : ℝ → ℂ := scsSubWLog14 rz
    let f_D : ℝ → ℂ := if p.isSum2 then scsStepSep14 t_D else scsBumpLog14Osc 0
    scsFhat2D (scsBoxSubF x p ry rz a q') (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ))
      (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) =
      ((p.A / (a : ℝ) : ℝ) : ℂ) *
      ∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi,
        ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
        (∫ η₁ : ℝ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
          ((r₁ + Real.log ((k : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
        (∫ η₂ : ℝ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
          ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
            Real.log ((l : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
        (∫ ξ_rz : ℝ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
          ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
        (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
          ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) := by
  intro B_r C_r V_lo V_hi α_y α_z t_D f_y f_z f_rz f_D
  have hA_pos : 0 < p.A := lt_of_lt_of_le zero_lt_one p.hA_ge
  have hB_pos : 0 < p.B := lt_of_lt_of_le zero_lt_one (p.hA_ge.trans p.hAB)
  have hC_pos : 0 < p.C := lt_of_lt_of_le zero_lt_one ((p.hA_ge.trans p.hAB).trans p.hBC)
  have hQ₀_pos : 0 < p.Q₀ := lt_of_lt_of_le zero_lt_one p.hQ₀_ge
  have hBr_pos : 0 < B_r := mul_pos (scsSubCenter_pos ry) hB_pos
  have hCr_pos : 0 < C_r := mul_pos (scsSubCenter_pos rz) hC_pos
  have ha_pos : (0 : ℝ) < (a : ℝ) := by
    have h1 := (le_div_iff₀ hA_pos).mp ha_dy.1; linarith
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by
    have h0 := (Real.exp_pos (-9)).trans_le hq_lo
    exact (lt_div_iff₀ hQ₀_pos).mp h0 |> fun h => by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have h1 := (le_div_iff₀ hKr_pos).mp hk_dy.1; linarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := by
    have h1 := (le_div_iff₀ hLr_pos).mp hl_dy.1; linarith
  have hj_pos : (0 : ℝ) < (p.j : ℝ) := by exact_mod_cast p.hj_pos
  have hexp_half_gt : (4 / 3 : ℝ) < Real.exp (1 / 2) := by
    have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (4 / 3 : ℝ) ^ 2 < Real.exp (1 / 2) ^ 2 := by
      have : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; linarith
    nlinarith [Real.exp_pos (1 / 2)]
  have hexp_nhalf_lt : Real.exp (-1 / 2 : ℝ) < 3 / 4 := by
    have h1 : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    rw [h1]
    exact (inv_lt_comm₀ (Real.exp_pos (1 / 2)) (by norm_num)).mpr (by linarith)
  have hV_lo_pos : 0 < V_lo := by dsimp only [V_lo]; positivity
  have hV_le : V_lo ≤ V_hi := by dsimp only [V_lo, V_hi]; linarith [mul_pos hBr_pos hCr_pos]
  obtain ⟨_, _, hosc_props⟩ := scsBumpLog14Osc_fourier_uniform k_tail hk_tail
  have hosc_y_inv := fun α w => (hosc_props α).2.1 w
  obtain ⟨_, _, hstep_props⟩ := scsStepSep14_fourier_uniform k_tail hk_tail
  have hstep14_inv := fun t₀ w hw => (hstep_props t₀).2.1 w hw
  obtain ⟨_, _, hsub_props⟩ := scsSubWLog14_fourier_uniform k_tail hk_tail
  have hsub14_inv := fun r w hw => (hsub_props r).2.1 w hw
  -- Rewrite `scsFhat2D` step by step:
  unfold scsFhat2D
  -- 1. Inner `z`-integral: substitute `z = (p.A / (a * y)) * v'` whenever `y ∈ [3/4 B_r, 4/3 B_r]`!
  have hy_eq : ∀ y : ℝ,
      (∫ z : ℝ, scsBoxSubF x p ry rz a q' y z *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
             (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * z) : ℝ) : ℂ))) =
      if y ∈ Set.Icc ((3 / 4 : ℝ) * B_r) ((4 / 3 : ℝ) * B_r) then
        ((p.A / ((a : ℝ) * y) : ℝ) : ℂ) *
          ∫ v' in V_lo..V_hi,
            let z := (p.A / ((a : ℝ) * y)) * v'
            scsBoxSubF x p ry rz a q' y z *
              Complex.exp (-2 * ↑Real.pi * Complex.I *
                ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
                   (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * z) : ℝ) : ℂ))
      else 0 := fun y => by
    by_cases hy : y ∈ Set.Icc ((3 / 4 : ℝ) * B_r) ((4 / 3 : ℝ) * B_r)
    · rw [if_pos hy]
      have hy_pos : 0 < y := by nlinarith [hy.1, hBr_pos]
      let κ : ℝ := p.A / ((a : ℝ) * y)
      have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
      let g : ℝ → ℂ := fun z =>
        scsBoxSubF x p ry rz a q' y z *
          Complex.exp (-2 * ↑Real.pi * Complex.I *
            ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
               (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * z) : ℝ) : ℂ))
      have hsub := Measure.integral_comp_mul_left (g := g) κ
      have h1 : (∫ v' : ℝ, g (κ * v')) = κ⁻¹ • ∫ z : ℝ, g z := by
        simpa [abs_of_pos hκ_pos] using hsub
      have h2 : (∫ z : ℝ, g z) = (κ : ℂ) * ∫ v' : ℝ, g (κ * v') := by
        calc (∫ z : ℝ, g z) = (κ : ℂ) * (κ⁻¹ • ∫ z : ℝ, g z) := by
              rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hκ_pos.ne',
                Complex.ofReal_one, one_mul]
          _ = (κ : ℂ) * ∫ v' : ℝ, g (κ * v') := by rw [← h1]
      rw [h2]
      refine congrArg ((κ : ℂ) * ·) ?_
      have hsupp_v : ∀ v' ∉ Set.Ioc V_lo V_hi, g (κ * v') = 0 := fun v' hv' => by
        have hnot_z : κ * v' / C_r ∉ Set.Icc (3 / 4 : ℝ) (4 / 3) := by
          intro hz
          apply hv'
          have hκv_eq : (a : ℝ) / p.A * y * (κ * v') = v' := by
            dsimp only [κ]; field_simp [hA_pos.ne', ha_pos.ne', hy_pos.ne']
          have hv_lo : V_lo < v' := by
            have h1 : (1 / 2 : ℝ) * ((3 / 4 : ℝ) * B_r) * ((3 / 4 : ℝ) * C_r) ≤ v' := by
              rw [← hκv_eq]
              refine mul_le_mul (mul_le_mul ha_dy.1 hy.1 (by positivity) (by positivity))
                ((le_div_iff₀ hCr_pos).mp hz.1) (by positivity) (by positivity)
            dsimp only [V_lo]; nlinarith [mul_pos hBr_pos hCr_pos]
          have hv_hi : v' ≤ V_hi := by
            by_cases hv_nn : 0 ≤ v'
            · have h1 : v' ≤ (2 : ℝ) * ((4 / 3 : ℝ) * B_r) * ((4 / 3 : ℝ) * C_r) := by
                rw [← hκv_eq]
                refine mul_le_mul (mul_le_mul ha_dy.2 hy.2 (by positivity) (by positivity))
                  ((div_le_iff₀ hCr_pos).mp hz.2) (mul_nonneg hκ_pos.le hv_nn) (by positivity)
              dsimp only [V_hi]; nlinarith [mul_pos hBr_pos hCr_pos]
            · push Not at hv_nn; dsimp only [V_hi]; linarith [mul_pos hBr_pos hCr_pos]
          exact ⟨hv_lo, hv_hi⟩
        dsimp only [g, scsBoxSubF]
        rw [scsSubW_zero_of_not_mem rz hnot_z, mul_zero, zero_mul, zero_mul, Complex.ofReal_zero, zero_mul]
      rw [intervalIntegral.integral_of_le hV_le, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun v' => ?_)
      dsimp only
      by_cases hv' : v' ∈ Set.Ioc V_lo V_hi
      · rw [Set.indicator_of_mem hv']
      · rw [Set.indicator_of_notMem hv', hsupp_v v' hv']
    · rw [if_neg hy]
      have hy_not : y / B_r ∉ Set.Icc (3 / 4 : ℝ) (4 / 3) := fun hmem =>
        hy ⟨(le_div_iff₀ hBr_pos).mp hmem.1, (div_le_iff₀ hBr_pos).mp hmem.2⟩
      have h0 : (fun z : ℝ => scsBoxSubF x p ry rz a q' y z *
          Complex.exp (-2 * ↑Real.pi * Complex.I *
            ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
               (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * z) : ℝ) : ℂ))) = fun _ => 0 := funext fun z => by
        unfold scsBoxSubF; rw [scsSubW_zero_of_not_mem ry hy_not, zero_mul, zero_mul, zero_mul, Complex.ofReal_zero, zero_mul]
      rw [h0, integral_zero]
  simp_rw [hy_eq]
  -- 2. Outer `y`-integral: restrict to `(B_r * exp(-1/2))..(B_r * exp(1/2))`, then apply `integral_comp_mul_deriv'`!
  let y_lo : ℝ := B_r * Real.exp (-1 / 2 : ℝ)
  let y_hi : ℝ := B_r * Real.exp (1 / 2 : ℝ)
  have hy_lo_hi : y_lo ≤ y_hi := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) hBr_pos.le
  have hy_restr : (∫ y : ℝ, if y ∈ Set.Icc ((3 / 4 : ℝ) * B_r) ((4 / 3 : ℝ) * B_r) then
        ((p.A / ((a : ℝ) * y) : ℝ) : ℂ) *
          ∫ v' in V_lo..V_hi,
            scsBoxSubF x p ry rz a q' y ((p.A / ((a : ℝ) * y)) * v') *
              Complex.exp (-2 * ↑Real.pi * Complex.I *
                ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
                   (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * ((p.A / ((a : ℝ) * y)) * v')) : ℝ) : ℂ))
      else 0) =
      ∫ y in y_lo..y_hi,
        ((p.A / ((a : ℝ) * y) : ℝ) : ℂ) *
          ∫ v' in V_lo..V_hi,
            scsBoxSubF x p ry rz a q' y ((p.A / ((a : ℝ) * y)) * v') *
              Complex.exp (-2 * ↑Real.pi * Complex.I *
                ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
                   (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * ((p.A / ((a : ℝ) * y)) * v')) : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_of_le hy_lo_hi, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy_sub : y ∈ Set.Icc ((3 / 4 : ℝ) * B_r) ((4 / 3 : ℝ) * B_r)
    · have hy_ioc : y ∈ Set.Ioc y_lo y_hi := ⟨by dsimp only [y_lo]; nlinarith [hy_sub.1, hBr_pos],
        by dsimp only [y_hi]; nlinarith [hy_sub.2, hBr_pos]⟩
      rw [if_pos hy_sub, Set.indicator_of_mem hy_ioc]
    · rw [if_neg hy_sub]
      by_cases hy_ioc : y ∈ Set.Ioc y_lo y_hi
      · rw [Set.indicator_of_mem hy_ioc]
        have hy_not : y / B_r ∉ Set.Icc (3 / 4 : ℝ) (4 / 3) := fun hmem =>
          hy_sub ⟨(le_div_iff₀ hBr_pos).mp hmem.1, (div_le_iff₀ hBr_pos).mp hmem.2⟩
        have hz : (∫ v' in V_lo..V_hi, scsBoxSubF x p ry rz a q' y ((p.A / ((a : ℝ) * y)) * v') *
            Complex.exp (-2 * ↑Real.pi * Complex.I *
              ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
                 (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * ((p.A / ((a : ℝ) * y)) * v')) : ℝ) : ℂ))) = 0 := by
          rw [intervalIntegral.integral_of_le hV_le]
          have hfn : (fun v' => scsBoxSubF x p ry rz a q' y ((p.A / ((a : ℝ) * y)) * v') *
              Complex.exp (-2 * ↑Real.pi * Complex.I *
                ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
                   (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * ((p.A / ((a : ℝ) * y)) * v')) : ℝ) : ℂ))) = fun _ => 0 := by
            funext v'; unfold scsBoxSubF
            rw [scsSubW_zero_of_not_mem ry hy_not, zero_mul, zero_mul, zero_mul, Complex.ofReal_zero, zero_mul]
          rw [hfn, integral_zero]
        rw [hz, mul_zero]
      · rw [Set.indicator_of_notMem hy_ioc]
  rw [hy_restr]
  let g_r : ℝ → ℝ := fun r₁ => B_r * Real.exp r₁
  have hg_deriv : ∀ r₁ ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt g_r (g_r r₁) r₁ :=
    fun r₁ _ => (Real.hasDerivAt_exp r₁).const_mul B_r
  have hg_cont : Continuous g_r := continuous_const.mul Real.continuous_exp
  have hy_lo'_pos : 0 < y_lo / 2 := by dsimp only [y_lo]; positivity
  let y_cl : ℝ → ℝ := fun y => max (y_lo / 2) y
  have hy_cl_pos : ∀ y : ℝ, 0 < y_cl y := fun y => lt_of_lt_of_le hy_lo'_pos (le_max_left _ _)
  have hy_cl_cont : Continuous y_cl := continuous_const.max continuous_id
  let H_y : ℝ → ℂ := fun y =>
    ((p.A / ((a : ℝ) * y_cl y) : ℝ) : ℂ) *
      ∫ v' in V_lo..V_hi,
        scsBoxSubF x p ry rz a q' (y_cl y) ((p.A / ((a : ℝ) * y_cl y)) * v') *
          Complex.exp (-2 * ↑Real.pi * Complex.I *
            ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y_cl y +
               (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * ((p.A / ((a : ℝ) * y_cl y)) * v')) : ℝ) : ℂ))
  have hH_cont : ContinuousOn H_y (g_r '' Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := by
    have h_inner_cont : Continuous (fun p_yv : ℝ × ℝ =>
        scsBoxSubF x p ry rz a q' (y_cl p_yv.1) ((p.A / ((a : ℝ) * y_cl p_yv.1)) * p_yv.2) *
          Complex.exp (-2 * ↑Real.pi * Complex.I *
            ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y_cl p_yv.1 +
               (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * ((p.A / ((a : ℝ) * y_cl p_yv.1)) * p_yv.2)) : ℝ) : ℂ))) := by
      have hcy : Continuous (fun p_yv : ℝ × ℝ => y_cl p_yv.1) := hy_cl_cont.comp continuous_fst
      have hcz : Continuous (fun p_yv : ℝ × ℝ => (p.A / ((a : ℝ) * y_cl p_yv.1)) * p_yv.2) :=
        (continuous_const.div (continuous_const.mul hcy) fun p_yv =>
          (mul_pos ha_pos (hy_cl_pos p_yv.1)).ne').mul continuous_snd
      have hbox : Continuous (fun p_yv : ℝ × ℝ =>
          scsBoxSubF x p ry rz a q' (y_cl p_yv.1) ((p.A / ((a : ℝ) * y_cl p_yv.1)) * p_yv.2)) := by
        unfold scsBoxSubF
        refine Complex.continuous_ofReal.comp ((((scsSubW_contDiff ry).continuous.comp (hcy.div_const _)).mul
          ((scsSubW_contDiff rz).continuous.comp (hcz.div_const _))).mul
          ((scsCutP_contDiff p.P).continuous.comp (((continuous_const.mul hcy).mul hcz).div_const _)) |>.mul ?_)
        by_cases hsum : p.isSum2
        · simp only [hsum, ↓reduceIte]
          exact scsDyadStep_contDiff.continuous.comp
            (((continuous_const.mul hcy).mul hcz).div_const _)
        · simp only [hsum, Bool.false_eq_true, ↓reduceIte]; exact continuous_const
      refine hbox.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_)))
      exact (continuous_const.mul hcy).add (continuous_const.mul hcz)
    have hint_cont : Continuous (fun y : ℝ => ∫ v' in V_lo..V_hi,
        scsBoxSubF x p ry rz a q' (y_cl y) ((p.A / ((a : ℝ) * y_cl y)) * v') *
          Complex.exp (-2 * ↑Real.pi * Complex.I *
            ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y_cl y +
               (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * ((p.A / ((a : ℝ) * y_cl y)) * v')) : ℝ) : ℂ))) :=
      continuous_intervalIntegral_of_continuous hV_le h_inner_cont
    have hcoeff_cont : Continuous (fun y : ℝ => ((p.A / ((a : ℝ) * y_cl y) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.mul hy_cl_cont)
        fun y => (mul_pos ha_pos (hy_cl_pos y)).ne')
    exact (hcoeff_cont.mul hint_cont).continuousOn
  have hy_eq_Hy : (∫ y in y_lo..y_hi, ((p.A / ((a : ℝ) * y) : ℝ) : ℂ) *
        ∫ v' in V_lo..V_hi,
          scsBoxSubF x p ry rz a q' y ((p.A / ((a : ℝ) * y)) * v') *
            Complex.exp (-2 * ↑Real.pi * Complex.I *
              ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
                 (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * ((p.A / ((a : ℝ) * y)) * v')) : ℝ) : ℂ))) =
      ∫ y in g_r (-1 / 2)..g_r (1 / 2), H_y y := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy_lo_ge : y_lo ≤ y := by
      rw [Set.uIcc_of_le hy_lo_hi] at hy; exact hy.1
    have hy_cl_eq : y_cl y = y := max_eq_right (by linarith)
    dsimp only [H_y]; rw [hy_cl_eq]
  rw [hy_eq_Hy]
  have hsub_r : (∫ y in g_r (-1 / 2)..g_r (1 / 2), H_y y) =
      ∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), g_r r₁ • H_y (g_r r₁) := by
    have hH_int : IntervalIntegrable H_y volume (g_r (-1 / 2)) (g_r (1 / 2)) :=
      (hH_cont.mono (intermediate_value_uIcc hg_cont.continuousOn)).intervalIntegrable
    have hHg_cont : ContinuousOn (fun r₁ : ℝ => g_r r₁ • H_y (g_r r₁)) (Set.uIcc (-1 / 2) (1 / 2)) :=
      (Complex.continuous_ofReal.continuousOn.comp hg_cont.continuousOn (Set.mapsTo_univ _ _)).smul
        (hH_cont.comp hg_cont.continuousOn (Set.mapsTo_image g_r _))
    have hHg_int : IntervalIntegrable (fun r₁ : ℝ => g_r r₁ • H_y (g_r r₁)) volume (-1 / 2) (1 / 2) :=
      hHg_cont.intervalIntegrable
    have hreal : ∀ (part : ℂ →L[ℝ] ℝ),
        (∫ y in g_r (-1 / 2)..g_r (1 / 2), part (H_y y)) =
          ∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), g_r r₁ * part (H_y (g_r r₁)) := fun part => by
      have h1 := intervalIntegral.integral_comp_mul_deriv' (a := -1 / 2) (b := 1 / 2)
        (f := g_r) (f' := g_r) (g := fun y => part (H_y y)) hg_deriv hg_cont.continuousOn
        (part.continuous.comp_continuousOn hH_cont)
      simpa [mul_comm] using h1.symm
    apply Complex.ext
    · change Complex.reCLM (∫ y in g_r (-1 / 2)..g_r (1 / 2), H_y y) =
          Complex.reCLM (∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), g_r r₁ • H_y (g_r r₁))
      rw [← Complex.reCLM.intervalIntegral_comp_comm hH_int, ← Complex.reCLM.intervalIntegral_comp_comm hHg_int]
      simpa [Complex.real_smul, Complex.reCLM_apply] using hreal Complex.reCLM
    · change Complex.imCLM (∫ y in g_r (-1 / 2)..g_r (1 / 2), H_y y) =
          Complex.imCLM (∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), g_r r₁ • H_y (g_r r₁))
      rw [← Complex.imCLM.intervalIntegral_comp_comm hH_int, ← Complex.imCLM.intervalIntegral_comp_comm hHg_int]
      simpa [Complex.real_smul, Complex.imCLM_apply] using hreal Complex.imCLM
  rw [hsub_r]
  have hr_eq : (∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), g_r r₁ • H_y (g_r r₁)) =
      ((p.A / (a : ℝ) : ℝ) : ℂ) *
      ∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi,
        ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
        (∫ η₁ : ℝ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
          ((r₁ + Real.log ((k : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
        (∫ η₂ : ℝ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
          ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
            Real.log ((l : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
        (∫ ξ_rz : ℝ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
          ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
        (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
          ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r₁ hr₁ => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hr₁
    have hgr_pos : 0 < g_r r₁ := mul_pos hBr_pos (Real.exp_pos r₁)
    have hgr_lo : y_lo ≤ g_r r₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr₁.1) hBr_pos.le
    have hy_cl_gr : y_cl (g_r r₁) = g_r r₁ := max_eq_right (by linarith)
    have hjac : (g_r r₁ : ℂ) * ((p.A / ((a : ℝ) * g_r r₁) : ℝ) : ℂ) = ((p.A / (a : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; field_simp [ha_pos.ne', hgr_pos.ne']
    rw [Complex.real_smul]
    dsimp only [H_y]
    rw [hy_cl_gr, ← mul_assoc, hjac]
    congr 1
    refine intervalIntegral.integral_congr fun v' hv' => ?_
    rw [Set.uIcc_of_le hV_le] at hv'
    have hv'_pos : 0 < v' := lt_of_lt_of_le hV_lo_pos hv'.1
    -- Verify the 4 log-arguments are in `[-14, 14]`:
    have hv_log : |Real.log (v' / (B_r * C_r))| ≤ 3 / 2 := by
      have hlo : (1 / 4 : ℝ) ≤ v' / (B_r * C_r) := (le_div_iff₀ (mul_pos hBr_pos hCr_pos)).mpr (by dsimp only [V_lo] at hv'; linarith [hv'.1])
      have hhi : v' / (B_r * C_r) ≤ 4 := (div_le_iff₀ (mul_pos hBr_pos hCr_pos)).mpr (by dsimp only [V_hi] at hv'; linarith [hv'.2])
      have hlog4 : Real.log 4 ≤ 3 / 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [log_two_le_three_fourths]
      have hlog14 : -(3 / 2 : ℝ) ≤ Real.log (1 / 4 : ℝ) := by
        rw [one_div, Real.log_inv]; linarith
      have h1 : Real.log (1 / 4 : ℝ) ≤ Real.log (v' / (B_r * C_r)) := Real.log_le_log (by norm_num) hlo
      have h2 : Real.log (v' / (B_r * C_r)) ≤ Real.log 4 := Real.log_le_log (div_pos hv'_pos (mul_pos hBr_pos hCr_pos)) hhi
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have ha_log : |Real.log ((a : ℝ) / p.A)| ≤ 3 / 4 := abs_log_le_of_mem_dyad ha_dy
    have hk_log : |Real.log ((k : ℝ) / K_r)| ≤ 1 / 3 := abs_log_le_of_mem_sub hk_dy
    have hl_log : |Real.log ((l : ℝ) / L_r)| ≤ 1 / 3 := abs_log_le_of_mem_sub hl_dy
    have hq_log : |Real.log ((q' : ℝ) / p.Q₀)| ≤ 9 := by
      have h1 : (-9 : ℝ) ≤ Real.log ((q' : ℝ) / p.Q₀) := by
        rw [← Real.log_exp (-9)]; exact Real.log_le_log (Real.exp_pos _) hq_lo
      have h2 : Real.log ((q' : ℝ) / p.Q₀) ≤ 9 := by
        rw [← Real.log_exp 9]; exact Real.log_le_log (div_pos hq'_pos hQ₀_pos) hq_hi
      exact abs_le.mpr ⟨h1, h2⟩
    have hr₁_abs : |r₁| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hr₁.1], hr₁.2⟩
    let w_y : ℝ := r₁ + Real.log ((k : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀)
    let w_z : ℝ := Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ + Real.log ((l : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀)
    let w_rz : ℝ := Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁
    let w_D : ℝ := Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀)
    have hwy_mem : w_y ∈ Set.Icc (-14 : ℝ) 14 := abs_le.mp <| by
      dsimp only [w_y]
      calc |r₁ + Real.log ((k : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀)|
          ≤ |r₁ + Real.log ((k : ℝ) / K_r)| + |Real.log ((q' : ℝ) / p.Q₀)| := abs_sub _ _
        _ ≤ |r₁| + |Real.log ((k : ℝ) / K_r)| + |Real.log ((q' : ℝ) / p.Q₀)| := by linarith [abs_add_le r₁ (Real.log ((k : ℝ) / K_r))]
        _ ≤ 14 := by linarith
    have hwz_mem : w_z ∈ Set.Icc (-14 : ℝ) 14 := abs_le.mp <| by
      dsimp only [w_z]
      calc |Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ + Real.log ((l : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀)|
          ≤ |Real.log (v' / (B_r * C_r))| + |Real.log ((a : ℝ) / p.A)| + |r₁| + |Real.log ((l : ℝ) / L_r)| + |Real.log ((q' : ℝ) / p.Q₀)| := by
            have h1 := abs_sub (Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ + Real.log ((l : ℝ) / L_r)) (Real.log ((q' : ℝ) / p.Q₀))
            have h2 := abs_add_le (Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁) (Real.log ((l : ℝ) / L_r))
            have h3 := abs_sub (Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A)) r₁
            have h4 := abs_sub (Real.log (v' / (B_r * C_r))) (Real.log ((a : ℝ) / p.A))
            linarith
        _ ≤ 14 := by linarith
    have hwrz_mem : w_rz ∈ Set.Icc (-14 : ℝ) 14 := abs_le.mp <| by
      dsimp only [w_rz]
      have h1 := abs_sub (Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A)) r₁
      have h2 := abs_sub (Real.log (v' / (B_r * C_r))) (Real.log ((a : ℝ) / p.A))
      linarith
    have hwD_mem : w_D ∈ Set.Icc (-14 : ℝ) 14 := abs_le.mp <| by
      dsimp only [w_D]; linarith [abs_sub (Real.log (v' / (B_r * C_r))) (Real.log ((q' : ℝ) / p.Q₀))]
    -- Substitute Fourier inversions!
    have h_y_inv := hosc_y_inv α_y w_y
    have hb14_y : scsBumpLog 14 w_y = 1 := scsBumpLog_eq_one hwy_mem.1 hwy_mem.2
    have h_osc_y : Complex.exp (Complex.I * ((α_y * Real.exp w_y : ℝ) : ℂ)) =
        ∫ η₁ : ℝ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) * (w_y : ℂ)) := by
      have h1 : scsBumpLog14Osc α_y w_y = Complex.exp (Complex.I * ((α_y * Real.exp w_y : ℝ) : ℂ)) := by
        dsimp only [scsBumpLog14Osc]; rw [hb14_y, Complex.ofReal_one, one_mul]
      rw [← h1, h_y_inv]
      refine integral_congr_ae (Eventually.of_forall fun η₁ => by ring)
    have h_z_inv := hosc_y_inv α_z w_z
    have hb14_z : scsBumpLog 14 w_z = 1 := scsBumpLog_eq_one hwz_mem.1 hwz_mem.2
    have h_osc_z : Complex.exp (Complex.I * ((α_z * Real.exp w_z : ℝ) : ℂ)) =
        ∫ η₂ : ℝ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) * (w_z : ℂ)) := by
      have h1 : scsBumpLog14Osc α_z w_z = Complex.exp (Complex.I * ((α_z * Real.exp w_z : ℝ) : ℂ)) := by
        dsimp only [scsBumpLog14Osc]; rw [hb14_z, Complex.ofReal_one, one_mul]
      rw [← h1, h_z_inv]
      refine integral_congr_ae (Eventually.of_forall fun η₂ => by ring)
    have h_rz_inv := hsub14_inv rz w_rz hwrz_mem
    have h_rz_eq : (scsSubW rz (Real.exp w_rz) : ℂ) =
        ∫ ξ_rz : ℝ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) * (w_rz : ℂ)) := by
      rw [h_rz_inv]; refine integral_congr_ae (Eventually.of_forall fun ξ_rz => by ring)
    have h_D_eq : (if p.isSum2 then (scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * g_r r₁ *
          ((p.A / ((a : ℝ) * g_r r₁)) * v') / ((q' : ℝ) * Real.sqrt x)) : ℂ) else 1) =
        ∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) * (w_D : ℂ)) := by
      by_cases hsum : p.isSum2
      · simp only [hsum, ↓reduceIte, f_D]
        have harg : 2 * ((p.j * a : ℕ) : ℝ) * g_r r₁ * ((p.A / ((a : ℝ) * g_r r₁)) * v') / ((q' : ℝ) * Real.sqrt x) =
            Real.exp (t_D + w_D) := by
          dsimp only [t_D, w_D]
          rw [Real.exp_add, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (div_pos hv'_pos (mul_pos hBr_pos hCr_pos)),
            Real.exp_log (div_pos hq'_pos hQ₀_pos)]
          push_cast; field_simp [ha_pos.ne', hgr_pos.ne', hA_pos.ne', hBr_pos.ne', hCr_pos.ne', hQ₀_pos.ne', hq'_pos.ne', hx_pos.ne']
        have heq_step : scsDyadStep (Real.exp (t_D + w_D)) = scsExpStep (t_D + w_D) := rfl
        rw [harg, heq_step, hstep14_inv t_D w_D hwD_mem]
        refine integral_congr_ae (Eventually.of_forall fun ξ_D => by ring)
      · simp only [hsum, Bool.false_eq_true, ↓reduceIte, f_D]
        have h1 : (1 : ℂ) = scsBumpLog14Osc 0 w_D := by
          dsimp only [scsBumpLog14Osc]; rw [scsBumpLog_eq_one hwD_mem.1 hwD_mem.2]; simp
        rw [h1, hosc_y_inv 0 w_D]
        refine integral_congr_ae (Eventually.of_forall fun ξ_D => by ring)
    -- Rewrite all remaining expressions in the `v'` integrand:
    have hy_div : g_r r₁ / B_r = Real.exp r₁ := by dsimp only [g_r]; field_simp [hBr_pos.ne']
    have hz_div : ((p.A / ((a : ℝ) * g_r r₁)) * v') / C_r = Real.exp w_rz := by
      dsimp only [w_rz]
      rw [Real.exp_sub, Real.exp_sub, Real.exp_log (div_pos hv'_pos (mul_pos hBr_pos hCr_pos)),
        Real.exp_log (div_pos ha_pos hA_pos)]
      dsimp only [g_r]; field_simp [hA_pos.ne', ha_pos.ne', hBr_pos.ne', hCr_pos.ne', (Real.exp_pos r₁).ne']
    have hP_arg : (a : ℝ) * g_r r₁ * ((p.A / ((a : ℝ) * g_r r₁)) * v') / p.Z₀ = p.A * v' / p.Z₀ := by
      field_simp [ha_pos.ne', hgr_pos.ne']
    have hphase : -2 * ↑Real.pi * Complex.I *
          ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * g_r r₁ +
             (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * ((p.A / ((a : ℝ) * g_r r₁)) * v')) : ℝ) : ℂ) =
        Complex.I * ((α_y * Real.exp w_y : ℝ) : ℂ) + Complex.I * ((α_z * Real.exp w_z : ℝ) : ℂ) := by
      have ha_y : -2 * Real.pi * ((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * g_r r₁) = α_y * Real.exp w_y := by
        dsimp only [α_y, w_y, g_r]
        rw [Real.exp_sub, Real.exp_add, Real.exp_log (div_pos hk_pos hKr_pos), Real.exp_log (div_pos hq'_pos hQ₀_pos)]
        push_cast; field_simp [hKr_pos.ne', hQ₀_pos.ne', hq'_pos.ne']
      have ha_z : -2 * Real.pi * ((((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * ((p.A / ((a : ℝ) * g_r r₁)) * v')) = α_z * Real.exp w_z := by
        dsimp only [α_z, w_z, g_r]
        rw [Real.exp_sub, Real.exp_add, Real.exp_sub, Real.exp_sub,
          Real.exp_log (div_pos hv'_pos (mul_pos hBr_pos hCr_pos)),
          Real.exp_log (div_pos ha_pos hA_pos),
          Real.exp_log (div_pos hl_pos hLr_pos),
          Real.exp_log (div_pos hq'_pos hQ₀_pos)]
        push_cast; field_simp [ha_pos.ne', hA_pos.ne', hBr_pos.ne', hCr_pos.ne', hLr_pos.ne', hQ₀_pos.ne', hq'_pos.ne', (Real.exp_pos r₁).ne']
      have hre : -2 * Real.pi * (((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * g_r r₁ +
            (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * ((p.A / ((a : ℝ) * g_r r₁)) * v'))) =
          α_y * Real.exp w_y + α_z * Real.exp w_z := by linarith
      calc -2 * ↑Real.pi * Complex.I *
              ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * g_r r₁ +
                 (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * ((p.A / ((a : ℝ) * g_r r₁)) * v')) : ℝ) : ℂ)
          = Complex.I * ((-2 * Real.pi * (((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * g_r r₁ +
              (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * ((p.A / ((a : ℝ) * g_r r₁)) * v'))) : ℝ) : ℂ) := by
            push_cast; ring
        _ = Complex.I * ((α_y * Real.exp w_y + α_z * Real.exp w_z : ℝ) : ℂ) := by rw [hre]
        _ = Complex.I * ((α_y * Real.exp w_y : ℝ) : ℂ) + Complex.I * ((α_z * Real.exp w_z : ℝ) : ℂ) := by
            push_cast; ring
    unfold scsBoxSubF
    rw [hy_div, hz_div, hP_arg, hphase, Complex.exp_add, h_osc_y, h_osc_z]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, h_rz_eq]
    have hsum_cast : ((if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * g_r r₁ *
        ((p.A / ((a : ℝ) * g_r r₁)) * v') / ((q' : ℝ) * Real.sqrt x)) else 1 : ℝ) : ℂ) =
        if p.isSum2 then (scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * g_r r₁ *
          ((p.A / ((a : ℝ) * g_r r₁)) * v') / ((q' : ℝ) * Real.sqrt x)) : ℂ) else 1 := by
      split_ifs <;> simp
    rw [hsum_cast, h_D_eq]
    conv_rhs => rw [Complex.ofReal_mul]
    dsimp only [w_y, w_z, w_rz, w_D]
    ring
  exact hr_eq

theorem scs_low_osc_w_geom_ratio_exact
    {p_A p_j p_Q₀ K_r L_r : ℝ} {h₁ d r_k r_l r₃ a k' l' c : ℕ}
    (hA : 0 < p_A) (hj : 0 < p_j) (hQ₀ : 0 < p_Q₀) (hKr : 0 < K_r) (hLr : 0 < L_r)
    (hh₁ : 0 < h₁) (hd : 0 < d) (hrk : 0 < r_k) (hrl : 0 < r_l) (hr₃ : 0 < r₃)
    (ha : 0 < a) (hk' : 0 < k') (hl' : 0 < l') (hc : 0 < c) (hrkl3 : r_k * r_l * r₃ ∣ h₁) :
    (4 * Real.pi * Real.sqrt (((h₁ / (r_k * r_l * r₃) : ℕ) : ℝ) * ((k' * l' : ℕ) : ℝ)) /
        ((c : ℝ) * Real.sqrt ((a : ℝ) * p_j * (r₃ : ℝ)))) /
      (2 * Real.pi * Real.sqrt ((2 * K_r) * (2 * L_r) * (h₁ : ℝ) / (p_A * p_j)) / p_Q₀) =
      (p_Q₀ / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)) *
        Real.sqrt (((d * r_k * k' : ℕ) : ℝ) / K_r) *
        Real.sqrt (((d * r_l * l' : ℕ) : ℝ) / L_r) *
        Real.sqrt (p_A / (a : ℝ)) := by
  have hh₁'_cast : ((h₁ / (r_k * r_l * r₃) : ℕ) : ℝ) = (h₁ : ℝ) / ((r_k * r_l * r₃ : ℕ) : ℝ) :=
    Nat.cast_div hrkl3 (by exact_mod_cast (by positivity : r_k * r_l * r₃ ≠ 0))
  rw [hh₁'_cast]
  have hLHS_pos : 0 < (4 * Real.pi * Real.sqrt ((h₁ : ℝ) / ((r_k * r_l * r₃ : ℕ) : ℝ) * ((k' * l' : ℕ) : ℝ)) /
      ((c : ℝ) * Real.sqrt ((a : ℝ) * p_j * (r₃ : ℝ)))) /
      (2 * Real.pi * Real.sqrt ((2 * K_r) * (2 * L_r) * (h₁ : ℝ) / (p_A * p_j)) / p_Q₀) := by positivity
  have hRHS_pos : 0 < (p_Q₀ / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)) *
      Real.sqrt (((d * r_k * k' : ℕ) : ℝ) / K_r) *
      Real.sqrt (((d * r_l * l' : ℕ) : ℝ) / L_r) *
      Real.sqrt (p_A / (a : ℝ)) := by positivity
  have hsq : ((4 * Real.pi * Real.sqrt ((h₁ : ℝ) / ((r_k * r_l * r₃ : ℕ) : ℝ) * ((k' * l' : ℕ) : ℝ)) /
      ((c : ℝ) * Real.sqrt ((a : ℝ) * p_j * (r₃ : ℝ)))) /
      (2 * Real.pi * Real.sqrt ((2 * K_r) * (2 * L_r) * (h₁ : ℝ) / (p_A * p_j)) / p_Q₀)) ^ 2 =
      ((p_Q₀ / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)) *
        Real.sqrt (((d * r_k * k' : ℕ) : ℝ) / K_r) *
        Real.sqrt (((d * r_l * l' : ℕ) : ℝ) / L_r) *
        Real.sqrt (p_A / (a : ℝ))) ^ 2 := by
    simp only [div_pow, mul_pow]
    repeat rw [Real.sq_sqrt (by positivity)]
    push_cast
    field_simp [hA.ne', hj.ne', hQ₀.ne', hKr.ne', hLr.ne',
      (by positivity : (h₁ : ℝ) ≠ 0), (by positivity : (d : ℝ) ≠ 0),
      (by positivity : (r_k : ℝ) ≠ 0), (by positivity : (r_l : ℝ) ≠ 0),
      (by positivity : (r₃ : ℝ) ≠ 0), (by positivity : (a : ℝ) ≠ 0),
      (by positivity : (k' : ℝ) ≠ 0), (by positivity : (l' : ℝ) ≠ 0),
      (by positivity : (c : ℝ) ≠ 0)]
    ring
  nlinarith [sq_nonneg ((4 * Real.pi * Real.sqrt ((h₁ : ℝ) / ((r_k * r_l * r₃ : ℕ) : ℝ) * ((k' * l' : ℕ) : ℝ)) /
      ((c : ℝ) * Real.sqrt ((a : ℝ) * p_j * (r₃ : ℝ)))) /
      (2 * Real.pi * Real.sqrt ((2 * K_r) * (2 * L_r) * (h₁ : ℝ) / (p_A * p_j)) / p_Q₀) -
      (p_Q₀ / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)) *
        Real.sqrt (((d * r_k * k' : ℕ) : ℝ) / K_r) *
        Real.sqrt (((d * r_l * l' : ℕ) : ℝ) / L_r) *
        Real.sqrt (p_A / (a : ℝ)))]


lemma scs_continuous_finset_sum {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
        funext fun x => Finset.sum_insert ha
      rw [hrew]; exact h1.add h2

lemma scsLow_rv_prod5_cont {V_lo B_r C_r K_r L_r p_A p_Z₀ a_arg rk_arg rl_arg q_arg p_Q₀ : ℝ}
    {P : ℝ} {ry : Fin 3} (hV_lo : 0 < V_lo) (hBr : 0 < B_r) (hCr : 0 < C_r)
    {F1 F2 F3 F4 : ℝ → ℂ}
    (hF1 : Continuous F1) (hF2 : Continuous F2) (hF3 : Continuous F3) (hF4 : Continuous F4) :
    Continuous (fun p_rv : ℝ × ℝ =>
      ((scsSubW ry (Real.exp p_rv.1) * scsCutP P (p_A * p_rv.2 / p_Z₀) : ℝ) : ℂ) *
        F1 (p_rv.1 + Real.log (rk_arg / K_r) - Real.log (q_arg / p_Q₀)) *
        F2 (Real.log (max (V_lo / 2) p_rv.2 / (B_r * C_r)) - Real.log (a_arg / p_A) - p_rv.1 +
          Real.log (rl_arg / L_r) - Real.log (q_arg / p_Q₀)) *
        F3 (Real.log (max (V_lo / 2) p_rv.2 / (B_r * C_r)) - Real.log (a_arg / p_A) - p_rv.1) *
        F4 (Real.log (max (V_lo / 2) p_rv.2 / (B_r * C_r)) - Real.log (q_arg / p_Q₀))) := by
  have hcl : Continuous (fun p_rv : ℝ × ℝ => max (V_lo / 2) p_rv.2 / (B_r * C_r)) :=
    (continuous_const.max continuous_snd).div_const _
  have hcl_ne : ∀ p_rv : ℝ × ℝ, max (V_lo / 2) p_rv.2 / (B_r * C_r) ≠ 0 := fun p_rv =>
    (div_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (mul_pos hBr hCr)).ne'
  have hlog_v : Continuous (fun p_rv : ℝ × ℝ => Real.log (max (V_lo / 2) p_rv.2 / (B_r * C_r))) :=
    hcl.log hcl_ne
  have hp1 : Continuous (fun p_rv : ℝ × ℝ => scsSubW ry (Real.exp p_rv.1)) :=
    (scsSubW_contDiff ry).continuous.comp (Real.continuous_exp.comp continuous_fst)
  have hp2 : Continuous (fun p_rv : ℝ × ℝ => scsCutP P (p_A * p_rv.2 / p_Z₀)) :=
    (scsCutP_contDiff P).continuous.comp ((continuous_const.mul continuous_snd).div_const _)
  have hf0 : Continuous (fun p_rv : ℝ × ℝ =>
      ((scsSubW ry (Real.exp p_rv.1) * scsCutP P (p_A * p_rv.2 / p_Z₀) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hp1.mul hp2)
  have hc1 : Continuous (fun p_rv : ℝ × ℝ => p_rv.1) := continuous_fst
  exact (((hf0.mul (hF1.comp ((hc1.add continuous_const).sub continuous_const))).mul
    (hF2.comp ((((hlog_v.sub continuous_const).sub hc1).add continuous_const).sub continuous_const))).mul
    (hF3.comp ((hlog_v.sub continuous_const).sub hc1))).mul
    (hF4.comp (hlog_v.sub continuous_const))

end Bfi47Scs
