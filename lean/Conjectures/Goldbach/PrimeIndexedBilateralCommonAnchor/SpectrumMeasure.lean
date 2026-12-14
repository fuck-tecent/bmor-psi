import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumLimit
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumPositive
import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumSieve
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumGate
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumMap

open Filter
namespace BilateralAnchor

theorem specFrame.weight_nonneg (D : specFrame) (j : Bool) (x : ZMod D.M) :
    0 ≤ D.weight j x := by
  cases j
  · exact (specA_bounds _ _).1
  · exact (specB_bounds _ _ _).1

theorem specFrame.weight_mass (D : specFrame) (j : Bool) :
    (∑ n, D.weight j n) / (D.M : ℝ) ≤ specCoeffBound (.inl j) := by
  have h := D.coeff_bound (.inl j) 0
  rw [specFrame.coeff_inl, map_zero, norm_specHat_zero _ (D.weight_nonneg j)] at h
  exact h

/-- On the selected sequence, the restriction estimate holds simultaneously
for every nonnegative function dominated by the chosen window weight. -/
theorem specSeq.mask {d : ℕ → specFrame} (hd : specSeq d) (j : Bool) :
    ∀ᶠ k in atTop, ∀ f : ZMod (d k).M → ℝ,
      (∀ x, 0 ≤ f x ∧ f x ≤ (d k).weight j x) → specControl f := by
  filter_upwards [hd.1.eventually spec_window_control] with k hk
  have h₁ := (d k).ready.2.1
  have h₂ := (d k).ready.2.2.1
  obtain ⟨ha, hb⟩ := hk (d k).M (d k).t (by omega) (by omega) (hd.2.1 k).2
  intro f hf
  cases j
  · exact ha f fun x => ⟨(hf x).1, (hf x).2.trans (specA_bounds _ _).2⟩
  · exact hb f fun x => ⟨(hf x).1, (hf x).2.trans (specB_bounds _ _ _).2⟩

end BilateralAnchor

open MeasureTheory Filter Topology
namespace BilateralAnchor

abbrev specSpace := specCode → Circle

noncomputable def specPoint (D : specFrame) (n : ZMod D.M) : specSpace :=
  fun c => ZMod.toCircle (n * D.eval c)

def specCoord (c : specCode) (x : specSpace) : ℂ := (x c : ℂ)

theorem specCoord_continuous (c : specCode) : Continuous (specCoord c) := by
  exact continuous_subtype_val.comp (continuous_apply c)

@[simp] theorem norm_specCoord (c : specCode) (x : specSpace) :
    ‖specCoord c x‖ = 1 := Circle.norm_coe _

theorem specCoord_point (D : specFrame) (n : ZMod D.M) (c : specCode) :
    specCoord c (specPoint D n) = ZMod.stdAddChar (n * D.eval c) := rfl

noncomputable def specRep (d : ℕ → specFrame) : specGroup d → specCode :=
  Function.surjInv (specClass_surjective d)

theorem specRep_eq (d : ℕ → specFrame) (x : specGroup d) : specClass d (specRep d x) = x :=
  Function.surjInv_eq (specClass_surjective d) _

noncomputable def specTransform (d : ℕ → specFrame) (μ : Measure specSpace)
    (x : specGroup d) : ℂ := ∫ t, specCoord (specRep d x) t ∂μ

end BilateralAnchor

open Filter MeasureTheory Topology
open scoped NNReal

namespace BilateralAnchor

/-- Extract a common weakly convergent subsequence by taking the mass
and the normalized probability measure together. The decomposition into
mass times probability is valid even for a measure of mass zero. -/
theorem spec_measure_seq {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)] (C : ℝ)
    (hC : ∀ᶠ n in atTop, (μ n).real Set.univ ≤ C) :
    ∃ (σ : ℕ → ℕ) (ν : Measure X), StrictMono σ ∧ IsFiniteMeasure ν ∧
      ∀ f : X → ℂ, Continuous f →
        Tendsto (fun n => ∫ x, f x ∂(μ (σ n))) atTop (𝓝 (∫ x, f x ∂ν)) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    refine ⟨id, 0, strictMono_id, inferInstance, fun f _ => ?_⟩
    simp only [integral_of_isEmpty]
    exact tendsto_const_nhds
  | inr h =>
    let m (n : ℕ) : FiniteMeasure X := ⟨μ n, inferInstance⟩
    let y (n : ℕ) : ℝ≥0 × ProbabilityMeasure X := ((m n).mass, (m n).normalize)
    have hc : 0 ≤ C := by
      obtain ⟨n, hn⟩ := hC.exists
      exact measureReal_nonneg.trans hn
    let K := Set.Icc (0 : ℝ≥0) ⟨C, hc⟩ ×ˢ (Set.univ : Set (ProbabilityMeasure X))
    have hk : IsCompact K := isCompact_Icc.prod isCompact_univ
    have hy : ∀ᶠ n in atTop, y n ∈ K :=
      hC.mono fun n hn => ⟨⟨bot_le, NNReal.coe_le_coe.mp hn⟩, Set.mem_univ _⟩
    obtain ⟨⟨r, p⟩, _, σ, hσ, ht⟩ := hk.tendsto_subseq' hy.frequently
    rw [nhds_prod_eq] at ht
    let ν : FiniteMeasure X := r • p.toFiniteMeasure
    have hm : Tendsto (m ∘ σ) atTop (𝓝 ν) := by
      have hp := (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto p).comp ht.snd
      refine (ht.fst.smul hp).congr' (Eventually.of_forall fun n => ?_)
      exact (m (σ n)).self_eq_mass_smul_normalize.symm
    refine ⟨σ, (ν : Measure X), hσ, inferInstance, fun f hf => ?_⟩
    exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hm
      (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)

end BilateralAnchor

open Finset MeasureTheory

namespace BilateralAnchor

variable {X : Type*} [MeasurableSpace X] {M : ℕ} [NeZero M]

/-- Weighted image of the normalized counting measure of a cyclic group. -/
noncomputable def specAtomic (p : ZMod M → X) (w : ZMod M → ℝ) : Measure X :=
  ∑ n, ENNReal.ofReal (w n / M) • Measure.dirac (p n)

instance specAtomic_finite (p : ZMod M → X) (w : ZMod M → ℝ) :
    IsFiniteMeasure (specAtomic p w) := by
  have : ∀ n : ZMod M, IsFiniteMeasure (ENNReal.ofReal (w n / M) • Measure.dirac (p n)) :=
    fun n => (Measure.dirac (p n)).smul_finite ENNReal.ofReal_ne_top
  unfold specAtomic
  infer_instance

theorem specAtomic_mass (p : ZMod M → X) (w : ZMod M → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (specAtomic p w).real Set.univ = (∑ n, w n) / (M : ℝ) := by
  simp only [measureReal_def, specAtomic, sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), Finset.sum_div]
  exact sum_congr rfl fun n _ => ENNReal.toReal_ofReal (div_nonneg (hw n) (Nat.cast_nonneg _))

theorem specAtomic_add (p : ZMod M → X) (w v : ZMod M → ℝ)
    (hw : ∀ n, 0 ≤ w n) (hv : ∀ n, 0 ≤ v n) :
    specAtomic p (fun n => w n + v n) = specAtomic p w + specAtomic p v := by
  rw [specAtomic, specAtomic, specAtomic, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [add_div, ENNReal.ofReal_add (div_nonneg (hw n) (Nat.cast_nonneg _))
    (div_nonneg (hv n) (Nat.cast_nonneg _)), add_smul]

theorem specAtomic_mono (p : ZMod M → X) {w v : ZMod M → ℝ} (h : ∀ n, w n ≤ v n) :
    specAtomic p w ≤ specAtomic p v := by
  apply Measure.le_iff.mpr
  intro s _
  simp only [specAtomic, sum_apply, smul_apply, smul_eq_mul]
  exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h n) (Nat.cast_nonneg _)))
    bot_le

variable [MeasurableSingletonClass X]

theorem specAtomic_integrable (p : ZMod M → X) (w : ZMod M → ℝ) (f : X → ℂ) :
    Integrable f (specAtomic p w) :=
  integrable_finsetSum_measure.mpr fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem specAtomic_integral (p : ZMod M → X) (w : ZMod M → ℝ) (hw : ∀ n, 0 ≤ w n)
    (f : X → ℂ) :
    (∫ x, f x ∂specAtomic p w) = (∑ n, (w n : ℂ) * f (p n)) / (M : ℂ) := by
  rw [specAtomic, integral_finsetSum_measure (fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top), Finset.sum_div]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
    (div_nonneg (hw n) (Nat.cast_nonneg _)), Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_natCast, div_mul_eq_mul_div]

end BilateralAnchor

open Finset Filter Topology MeasureTheory

namespace BilateralAnchor

noncomputable def specFrame.empirical (D : specFrame) (j : Bool) : Measure specSpace :=
  specAtomic (specPoint D) (D.weight j)

instance specFrame.empirical_finite (D : specFrame) (j : Bool) :
    IsFiniteMeasure (D.empirical j) := by unfold specFrame.empirical; infer_instance

theorem specFrame.empirical_mass (D : specFrame) (j : Bool) :
    (D.empirical j).real Set.univ ≤ specCoeffBound (.inl j) := by
  rw [specFrame.empirical,specAtomic_mass _ _ (D.weight_nonneg j)]
  exact D.weight_mass j

def specWeak (d : ℕ → specFrame) (j : Bool) (μ : Measure specSpace) : Prop :=
  ∀ f : specSpace → ℂ, Continuous f →
    Tendsto (fun k => ∫ t, f t ∂(d k).empirical j) atTop (𝓝 (∫ t, f t ∂μ))

variable {d : ℕ → specFrame} {j : Bool} {μ : Measure specSpace}

theorem specWeak.subseq (h : specWeak d j μ) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    specWeak (d ∘ σ) j μ :=
  fun f hf => (h f hf).comp hσ.tendsto_atTop

theorem spec_weak_seq (d : ℕ → specFrame) (j : Bool) :
    ∃ (σ : ℕ → ℕ) (μ : Measure specSpace), StrictMono σ ∧ IsFiniteMeasure μ ∧
      specWeak (d ∘ σ) j μ :=
  spec_measure_seq (fun k => (d k).empirical j) (specCoeffBound (.inl j))
    (Eventually.of_forall fun k => (d k).empirical_mass j)

theorem spec_weak_pair (d : ℕ → specFrame) :
    ∃ (σ : ℕ → ℕ) (μ : Bool → Measure specSpace), StrictMono σ ∧
      (∀ b, IsFiniteMeasure (μ b)) ∧ ∀ b, specWeak (d ∘ σ) b (μ b) := by
  obtain ⟨σ,u,hσ,hu,ha⟩ := spec_weak_seq d false
  obtain ⟨τ,v,hτ,hv,hb⟩ := spec_weak_seq (d ∘ σ) true
  refine ⟨σ ∘ τ,fun b => if b then v else u,hσ.comp hτ,?_,?_⟩
  · rintro (_ | _) <;> assumption
  · rintro (_ | _)
    · exact ha.subseq hτ
    · exact hb

theorem specWeak.coeff (h : specWeak d j μ) (c : specCode) :
    Tendsto (fun k => (d k).coeff (.inl j) c) atTop (𝓝 (∫ t, specCoord c t ∂μ)) := by
  refine (h _ (specCoord_continuous c)).congr' (Eventually.of_forall fun k => ?_)
  rw [specFrame.empirical,specAtomic_integral _ _ ((d k).weight_nonneg j)]
  rfl

theorem specWeak.transform (h : specWeak d j μ) {A : specData d} (ha : specRepresents d A) :
    specTransform d μ = A (.inl j) := by
  funext x
  have h₁ := ha (.inl j) (specRep d x)
  simp only [specRep_eq] at h₁
  exact tendsto_nhds_unique (h.coeff (specRep d x)) h₁

end BilateralAnchor

open Filter MeasureTheory Topology

namespace BilateralAnchor

/-- The coordinate relations of the finite frames survive the weak limit.
Countability allows all relations to hold on the same set of full measure. -/
theorem spec_chars (d : ℕ → specFrame) (w : ∀ k, ZMod (d k).M → ℝ)
    (hw : ∀ k n, 0 ≤ w k n) (μ : Measure specSpace) [IsFiniteMeasure μ]
    (ht : ∀ f : specSpace → ℂ, Continuous f →
      Tendsto (fun k => ∫ x, f x ∂specAtomic (specPoint (d k)) (w k)) atTop
        (𝓝 (∫ x, f x ∂μ))) :
    ∀ᵐ t ∂μ, (∀ c c' : specCode, specCoord (c+c') t = specCoord c t * specCoord c' t) ∧
      specCoord 0 t = 1 ∧
      (∀ c c', specClass d c = specClass d c' → specCoord c t = specCoord c' t) := by
  have hlim (f g : specSpace → ℂ) (hf : Continuous f) (hg : Continuous g)
      (he : ∀ᶠ k in atTop, ∀ n, f (specPoint (d k) n) = g (specPoint (d k) n)) :
      ∀ᵐ t ∂μ, f t = g t := by
    let u (x : specSpace) := ‖f x - g x‖
    have hu : Continuous u := (hf.sub hg).norm
    have hz : Tendsto (fun k => ∫ x, (u x : ℂ) ∂specAtomic (specPoint (d k)) (w k))
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [he] with k hk
      rw [specAtomic_integral _ _ (hw k)]
      simp [u, hk]
    have heq := tendsto_nhds_unique (ht (fun x => (u x : ℂ))
      (Complex.continuous_ofReal.comp hu)) hz
    rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at heq
    have hi : Integrable u μ :=
      hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hi).mp heq
    exact hae.mono fun _ h => sub_eq_zero.mp (norm_eq_zero.mp h)
  refine Eventually.and ?_ (Eventually.and ?_ ?_)
  · refine ae_all_iff.mpr fun c => ae_all_iff.mpr fun c' => ?_
    apply hlim _ _ (specCoord_continuous (c+c'))
      ((specCoord_continuous c).mul (specCoord_continuous c'))
    exact Eventually.of_forall fun k n => by
      rw [Pi.mul_apply, specCoord_point, specCoord_point, specCoord_point, map_add,
        mul_add, AddChar.map_add_eq_mul]
  · apply hlim _ _ (specCoord_continuous 0) continuous_const
    exact Eventually.of_forall fun k n => by
      rw [specCoord_point, map_zero, mul_zero, AddChar.map_zero_eq_one]
  · refine ae_all_iff.mpr fun c => ae_all_iff.mpr fun c' => ?_
    by_cases he : specClass d c = specClass d c'
    · have hh := hlim _ _ (specCoord_continuous c) (specCoord_continuous c') (by
        filter_upwards [(specClass_eq d c c').mp he] with k hk
        intro n
        rw [specCoord_point, specCoord_point, hk])
      exact hh.mono fun _ ht _ => ht
    · exact ae_of_all μ fun _ h => (he h).elim

end BilateralAnchor

open Filter MeasureTheory Topology
namespace BilateralAnchor

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- Nonnegative continuous tests detect the order on finite Borel measures.
Use regularity to insert one continuous test between two indicators. -/
theorem spec_measure_le (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : X → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν) : μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro A _
  rw [Set.measure_eq_iInf_isOpen A ν]
  refine le_iInf fun U => le_iInf fun hAU => le_iInf fun hU =>
    (measure_mono hAU).trans ?_
  rw [hU.measure_eq_iSup_isClosed μ]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨f, hf, _, hs, hb⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK.isCompact hU hKU
  have hleft (x : X) : K.indicator (1 : X → ℝ) x ≤ f x := by
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, hf hx]
    · rw [Set.indicator_of_notMem hx]
      exact (hb x).1
  have hright (x : X) : f x ≤ U.indicator (1 : X → ℝ) x := by
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      exact (hb x).2
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top ν _)).mp
  change μ.real K ≤ ν.real U
  rw [← integral_indicator_one hK.measurableSet, ← integral_indicator_one hU.measurableSet]
  refine le_trans (integral_mono ?_ ?_ hleft) ((h f f.continuous fun x => (hb x).1).trans
    (integral_mono ?_ ?_ hright))
  · exact (integrable_const _).indicator hK.measurableSet
  · exact f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact (integrable_const _).indicator hU.measurableSet

/-- Eventual measure domination passes to weak limits, with weak convergence
given only for continuous complex-valued tests. -/
theorem spec_weak_le (μs νs : ℕ → Measure X) [∀ k, IsFiniteMeasure (νs k)]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ f : X → ℂ, Continuous f →
      Tendsto (fun k => ∫ x, f x ∂(μs k)) atTop (𝓝 (∫ x, f x ∂μ)))
    (hν : ∀ f : X → ℂ, Continuous f →
      Tendsto (fun k => ∫ x, f x ∂(νs k)) atTop (𝓝 (∫ x, f x ∂ν)))
    (h : ∀ᶠ k in atTop, μs k ≤ νs k) : μ ≤ ν := by
  apply spec_measure_le
  intro f hf hp
  have hfc : Continuous (fun x => (f x : ℂ)) := Complex.continuous_ofReal.comp hf
  have hm := (Complex.continuous_re.tendsto _).comp (hμ _ hfc)
  have hn := (Complex.continuous_re.tendsto _).comp (hν _ hfc)
  simp only [Function.comp_def, integral_complex_ofReal, Complex.ofReal_re] at hm hn
  exact le_of_tendsto_of_tendsto hm hn (h.mono fun k hk =>
    integral_mono_measure hk (ae_of_all _ hp)
      (hf.integrable_of_hasCompactSupport (.of_compactSpace _)))

end BilateralAnchor

open Filter MeasureTheory Topology

namespace BilateralAnchor

private theorem spec_clip_dist {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    |min 1 (max 0 y) - x| ≤ ‖x - y‖ := by
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    exact le_min (by linarith [hx.2, abs_nonneg (x - y)])
      (le_trans (by linarith [le_abs_self (x - y)]) (le_max_right 0 y))
  · rw [sub_le_iff_le_add]
    exact le_trans (min_le_right _ _) (max_le (by linarith [hx.1, abs_nonneg (x - y)])
      (by linarith [neg_le_abs (x - y)]))

/-- Measurable densities in the unit interval have continuous approximants
in the same interval, with respect to the given finite Borel measure. -/
theorem spec_density_approx {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (g : X → ℝ) (hg : Measurable g)
    (hb : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) ∧ (∀ n x, f n x ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto (fun n => ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  have hi : Integrable g μ := Integrable.of_mem_Icc 0 1 hg.aemeasurable (ae_of_all μ hb)
  choose u hu hui using fun n : ℕ =>
    hi.exists_boundedContinuous_integral_sub_le (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  let f (n : ℕ) (x : X) := min 1 (max 0 (u n x))
  have hf (n : ℕ) : Continuous (f n) :=
    continuous_const.min (continuous_const.max (u n).continuous)
  have hfb (n : ℕ) (x : X) : f n x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  refine ⟨f, hf, hfb, squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat⟩
  intro n
  have hfi : Integrable (f n) μ := Integrable.of_mem_Icc 0 1 (hf n).measurable.aemeasurable
    (ae_of_all μ (hfb n))
  exact (integral_mono (hfi.sub hi).abs (hi.sub (hui n)).norm
    (fun x => spec_clip_dist (hb x) (u n x))).trans (hu n)

end BilateralAnchor

open Filter MeasureTheory Topology

namespace BilateralAnchor

/-- A single sequence of continuous densities in the unit interval approximates
the submeasure against all continuous complex tests bounded by one. -/
theorem spec_sub_approx {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ν ≤ μ) :
    ∃ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) ∧ (∀ n x, f n x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ u : X → ℂ, Continuous u → (∀ x, ‖u x‖ ≤ 1) →
        Tendsto (fun n => ∫ x, (f n x : ℂ) * u x ∂μ) atTop (𝓝 (∫ x, u x ∂ν)) := by
  let g (x : X) := min 1 (ν.rnDeriv μ x).toReal
  have hg : Measurable g := measurable_const.min (Measure.measurable_rnDeriv ν μ).ennreal_toReal
  have hb (x : X) : g x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩
  have he : ∀ᵐ x ∂μ, g x = (ν.rnDeriv μ x).toReal := by
    filter_upwards [Measure.rnDeriv_le_one_of_le h] with x hx
    apply min_eq_right
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hx).trans_eq ENNReal.toReal_one
  obtain ⟨f, hf, hfb, ht⟩ := spec_density_approx μ g hg hb
  refine ⟨f, hf, hfb, ?_⟩
  intro u hu hub
  have hi : Integrable g μ := Integrable.of_mem_Icc 0 1 hg.aemeasurable (ae_of_all μ hb)
  have hiu : Integrable (fun x => (ν.rnDeriv μ x).toReal • u x) μ :=
    (integrable_rnDeriv_smul_iff h.absolutelyContinuous).mpr
      (hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  have hfi : Integrable (f n) μ := Integrable.of_mem_Icc 0 1 (hf n).measurable.aemeasurable
    (ae_of_all μ (hfb n))
  have hfu : Integrable (fun x => (f n x : ℂ) * u x) μ :=
    Continuous.integrable_of_hasCompactSupport
      ((Complex.continuous_ofReal.comp (hf n)).mul hu) (HasCompactSupport.of_compactSpace _)
  rw [dist_eq_norm, ← integral_rnDeriv_smul (f := u) h.absolutelyContinuous,
    ← integral_sub hfu hiu]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hfi.sub hi).abs ?_) hn
  filter_upwards [he] with x hx
  change ‖(f n x : ℂ) * u x - (ν.rnDeriv μ x).toReal • u x‖ ≤ |f n x - g x|
  rw [← hx, Complex.real_smul, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hub x)

end BilateralAnchor

open Finset Filter Topology Matrix MeasureTheory
open scoped ComplexOrder

namespace BilateralAnchor

def specAdmissible {G : Type} [AddCommGroup G] (F : G → ℂ) : Prop :=
  specPD F ∧ ∀ S : Finset G, (∑ x ∈ S, ‖F x‖ ^ (5/2:ℝ)) ≤ specRestriction

theorem specAdmissible.cubic {G : Type} [AddCommGroup G] {F : G → ℂ}
    (h : specAdmissible F) : specCubic F :=
  spec_cube_of_restriction (summable_of_sum_le (fun _ => by positivity) h.2)

theorem spec_pd_limit {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (p : G →+ H) (hp : Function.Surjective p)
    (F : ℕ → G → ℂ) (hF : ∀ k, specPD (F k))
    {f : H → ℂ} (h : ∀ c, Tendsto (fun k => F k c) atTop (𝓝 (f (p c)))) :
    specPD f := by
  intro ι _ σ
  choose τ hτ using fun i => hp (σ i)
  let X (k : ℕ) := Matrix.of fun i l => F k (τ i - τ l)
  have ht : Tendsto X atTop (𝓝 (Matrix.of fun i l => f (σ i - σ l))) := by
    change Tendsto (fun k i l => F k (τ i - τ l)) atTop
      (𝓝 (fun i l => f (σ i - σ l)))
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun l => ?_
    simpa only [map_sub,hτ] using h (τ i - τ l)
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto ht
    (Eventually.of_forall fun k => hF k ι τ)

theorem specAdmissible.closed {G : Type} [AddCommGroup G] (F : ℕ → G → ℂ)
    (hF : ∀ k, specAdmissible (F k)) {f : G → ℂ}
    (h : ∀ x, Tendsto (fun k => F k x) atTop (𝓝 (f x))) : specAdmissible f := by
  refine ⟨spec_pd_limit (AddMonoidHom.id G) Function.surjective_id F
    (fun k => (hF k).1) h, ?_⟩
  intro S
  have ht : Tendsto (fun k => ∑ x ∈ S, ‖F k x‖ ^ (5/2:ℝ)) atTop
      (𝓝 (∑ x ∈ S, ‖f x‖ ^ (5/2:ℝ))) :=
    tendsto_finsetSum S fun x _ => (h x).norm.rpow_const (.inr (by norm_num))
  exact le_of_tendsto ht (Eventually.of_forall fun k => (hF k).2 S)

theorem spec_mask_limit {d : ℕ → specFrame} (hd : specSeq d) (hs : specStable d)
    (j : Bool) (w : ∀ k, ZMod (d k).M → ℝ)
    (hw : ∀ k x, 0 ≤ w k x ∧ w k x ≤ (d k).weight j x)
    {f : specGroup d → ℂ} (hf : ∀ c,
      Tendsto (fun k => specHat (w k) ((d k).eval c)) atTop (𝓝 (f (specClass d c)))) :
    specAdmissible f := by
  have hp (k : ℕ) : specPD (fun c => specHat (w k) ((d k).eval c)) :=
    (specHat_pd _ fun x => (hw k x).1).pull (d k).eval (map_sub _)
  refine ⟨spec_pd_limit (specClass d) (specClass_surjective d) _ hp hf, ?_⟩
  have hlim := spec_sum_limits hs (fun k => specHat (w k)) (A := f) hf
    (5/2) specRestriction (by norm_num) ((hd.mask j).mono fun k hk => (hk _ (hw k)).1)
  intro S
  exact (hlim.1.sum_le_tsum S (fun _ _ => by positivity)).trans hlim.2

end BilateralAnchor

open Finset Filter Topology MeasureTheory
namespace BilateralAnchor

variable {d : ℕ → specFrame} {j : Bool} {μ ν : Measure specSpace}

theorem specWeak.mask (h : specWeak d j μ) (hd : specSeq d) (hs : specStable d)
    (g : specSpace → ℝ) (hg : Continuous g) (hb : ∀ t, g t ∈ Set.Icc (0:ℝ) 1) :
    specAdmissible (fun x => ∫ t, (g t:ℂ) * specCoord (specRep d x) t ∂μ) := by
  let w (k : ℕ) (n : ZMod (d k).M) := (d k).weight j n * g (specPoint (d k) n)
  have hw (k : ℕ) (n : ZMod (d k).M) : 0 ≤ w k n ∧ w k n ≤ (d k).weight j n :=
    ⟨mul_nonneg ((d k).weight_nonneg _ _) (hb _).1,
      mul_le_of_le_one_right ((d k).weight_nonneg _ _) (hb _).2⟩
  refine spec_mask_limit hd hs j w hw ?_
  intro c
  let c' := specRep d (specClass d c)
  have he := (specClass_eq d c' c).mp (specRep_eq d _)
  have hc := (Complex.continuous_ofReal.comp hg).mul (specCoord_continuous c')
  refine (h _ hc).congr' ?_
  filter_upwards [he] with k hk
  rw [specFrame.empirical,specAtomic_integral _ _ ((d k).weight_nonneg j)]
  simp only [Pi.mul_apply,Function.comp_apply, specCoord_point, hk, specHat, w, Complex.ofReal_mul, mul_assoc]

theorem specWeak.submeasure [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : specWeak d j μ) (hd : specSeq d) (hs : specStable d) (hle : ν ≤ μ) :
    specAdmissible (specTransform d ν) := by
  obtain ⟨g,hg,hb,ht⟩ := spec_sub_approx μ ν hle
  apply specAdmissible.closed _ (fun k => h.mask hd hs (g k) (hg k) (hb k))
  intro x
  exact ht _ (specCoord_continuous (specRep d x)) (fun _ => (norm_specCoord _ _).le)

end BilateralAnchor

open Filter Topology MeasureTheory

namespace BilateralAnchor

variable {d : ℕ → specFrame} {j : Bool} {μ ν : Measure specSpace}

theorem specWeak.diff [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : specWeak d j μ) (hd : specSeq d) (hs : specStable d) (hle : ν ≤ μ) :
    specAdmissible (fun x => specTransform d μ x - specTransform d ν x) := by
  have he := Measure.sub_add_cancel_of_le hle
  have hl : μ - ν ≤ μ := (Measure.le_add_right (le_refl (μ - ν))).trans_eq he
  have : IsFiniteMeasure (μ-ν) := isFiniteMeasure_of_le μ hl
  have hF (x : specGroup d) : specTransform d μ x - specTransform d ν x =
      specTransform d (μ-ν) x := by
    apply sub_eq_iff_eq_add.mpr
    unfold specTransform
    have hi (ρ : Measure specSpace) [IsFiniteMeasure ρ] :
        Integrable (specCoord (specRep d x)) ρ :=
      (specCoord_continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← integral_add_measure (hi _) (hi _),he]
  simp_rw [hF]
  exact h.submeasure hd hs hl

theorem specWeak.compare {A : specData d} (ha : specRepresents d A)
    (hd : specSeq d) (hs : specStable d)
    (μ ν : Bool → Measure specSpace) [∀ b, IsFiniteMeasure (μ b)] [∀ b, IsFiniteMeasure (ν b)]
    (hw : ∀ b, specWeak d b (μ b)) (hle : ∀ b, ν b ≤ μ b) (b : Bool) :
    Tendsto (fun P => specSeries (specTransform d (ν b)) (specTransform d (ν b))
      (specTransform d (ν (!b))) (A (.inr P))) atTop (𝓝 0) := by
  have hn (i : Bool) := (hw i).submeasure hd hs (hle i)
  refine ha.comparison hd hs (fun i => specTransform d (ν i)) (fun i => (hn i).1) ?_
    (fun i => (hn i).cubic) b
  intro i
  rw [← (hw i).transform ha]
  exact ((hw i).diff hd hs (hle i)).1

/-- The two limiting prime measures are obtained on the same compact space,
with one subsequence for all step weights, orientations and moduli. -/
theorem spec_measure_transfer (h : deficitSequence) (S : ℕ → ℕ → Finset ℕ)
    (hS : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, Even N →
      S k N ⊆ startBand N ∧ δ * N ≤ ((S k N).card : ℝ)) :
    ∃ (d : ℕ → specFrame) (σ : ℕ → ℕ) (μ : Bool → Measure specSpace) (A : specData d),
      StrictMono σ ∧ (∀ k, (d k).t ∈ S (σ k) (d k).N) ∧
      specSeq d ∧ specStable d ∧ specResidues d ∧ specRepresents d A ∧
      (∀ b, IsFiniteMeasure (μ b)) ∧ ∀ b, specWeak d b (μ b) := by
  obtain ⟨w,τ,hw,hτ,ht⟩ := spec_sequence h S hS
  obtain ⟨σ,μ,hσ,hμ,hweak⟩ := spec_weak_pair w
  obtain ⟨ρ,f,hρ,he,hr,hf⟩ := spec_extract (w ∘ σ)
  obtain ⟨A,ha⟩ := spec_descend hf
  exact ⟨w ∘ σ ∘ ρ,τ ∘ σ ∘ ρ,μ,A,hτ.comp (hσ.comp hρ),fun k => ht (σ (ρ k)),
    hw.subseq (hσ.comp hρ),he,hr,ha,hμ,fun b => (hweak b).subseq hρ⟩

end BilateralAnchor
