import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumMeasure
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumLimit
import Mathlib

open MeasureTheory Filter BoundedContinuousFunction
open scoped Pointwise ComplexConjugate

namespace BilateralAnchor

private noncomputable def specCoordBC (c : specCode) : specSpace →ᵇ ℂ :=
  mkOfCompact ⟨specCoord c, specCoord_continuous c⟩

private def specOnChars (t : specSpace) : Prop :=
  (∀ c c' : specCode, specCoord (c+c') t = specCoord c t * specCoord c' t) ∧
    specCoord 0 t = 1

private theorem specCoordBC_sep :
    ((StarAlgebra.adjoin ℂ (Set.range specCoordBC)).map
      (toContinuousMapStarₐ ℂ)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨c, hc⟩ : ∃ c, specCoordBC c x ≠ specCoordBC c y := by
    by_contra! he
    exact hxy (funext fun c => Subtype.ext (he c))
  use specCoordBC c
  simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
    SetLike.mem_coe, exists_exists_and_eq_and, ne_eq]
  exact ⟨⟨specCoordBC c, StarAlgebra.subset_adjoin ℂ _ ⟨c, rfl⟩, rfl⟩, hc⟩

private theorem specCoordBC_gen (g : specSpace →ᵇ ℂ)
    (hg : g ∈ Set.range specCoordBC ∪ star (Set.range specCoordBC)) :
    ∃ b : specCode, ∀ t, specOnChars t → g t = specCoord b t := by
  rcases hg with ⟨b, rfl⟩ | hg
  · exact ⟨b, fun _ _ => rfl⟩
  obtain ⟨b, hb⟩ := Set.mem_star.mp hg
  have he : g = star (specCoordBC b) := by rw [hb, star_star]
  refine ⟨-b, fun t ht => ?_⟩
  rw [he]
  change conj (specCoord b t) = specCoord (-b) t
  apply mul_left_cancel₀ (show specCoord b t ≠ 0 from norm_pos_iff.mp (by simp))
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_specCoord,
    ← ht.1, add_neg_cancel, ht.2]
  simp

variable {μ ν : Measure specSpace} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private def specMatch (μ ν : Measure specSpace) (u : specSpace →ᵇ ℂ) : Prop :=
  ∀ c : specCode, (∫ t, (u * specCoordBC c) t ∂μ) = ∫ t, (u * specCoordBC c) t ∂ν

/-- Matching every frequency persists after multiplication by any polynomial in
the coordinates and their conjugates. -/
private theorem specMatch_mul (hμ : ∀ᵐ t ∂μ, specOnChars t)
    (hν : ∀ᵐ t ∂ν, specOnChars t) (f : specSpace →ᵇ ℂ)
    (hf : f ∈ StarAlgebra.adjoin ℂ (Set.range specCoordBC)) :
    ∀ u, specMatch μ ν u → specMatch μ ν (f*u) := by
  change f ∈ Algebra.adjoin ℂ (Set.range specCoordBC ∪ star (Set.range specCoordBC)) at hf
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨b, hb⟩ := specCoordBC_gen g hg
    intro u hu c
    have shift (m : Measure specSpace) (hm : ∀ᵐ t ∂m, specOnChars t) :
        (∫ t, (g * u * specCoordBC c) t ∂m) = ∫ t, (u * specCoordBC (b+c)) t ∂m := by
      refine integral_congr_ae ?_
      filter_upwards [hm] with t ht
      change g t * u t * specCoord c t = u t * specCoord (b+c) t
      rw [hb t ht, ht.1, mul_comm _ (u t), mul_assoc]
    rw [shift μ hμ, shift ν hν, hu]
  | algebraMap z =>
    intro u hu c
    have scale (m : Measure specSpace) :
        (∫ t, (algebraMap ℂ (specSpace →ᵇ ℂ) z * u * specCoordBC c) t ∂m) =
          z * ∫ t, (u * specCoordBC c) t ∂m := by
      rw [mul_assoc, ← integral_const_mul]
      simp only [mul_apply, BoundedContinuousFunction.algebraMap_apply, smul_eq_mul, mul_one]
    rw [scale μ, scale ν, hu]
  | add f g _ _ ihf ihg =>
    intro u hu c
    have plus (m : Measure specSpace) [IsFiniteMeasure m] :
        (∫ t, ((f+g) * u * specCoordBC c) t ∂m) =
          (∫ t, (f * u * specCoordBC c) t ∂m) + ∫ t, (g * u * specCoordBC c) t ∂m := by
      rw [add_mul, add_mul]
      exact integral_add ((f * u * specCoordBC c).integrable m)
        ((g * u * specCoordBC c).integrable m)
    rw [plus μ, plus ν, ihf u hu c, ihg u hu c]
  | mul f g _ _ ihf ihg =>
    intro u hu
    rw [mul_assoc]
    exact ihf _ (ihg u hu)

/-- On the character locus, the coordinate integrals determine a finite measure. -/
theorem spec_unique
    (hμ : ∀ᵐ t ∂μ, (∀ c c' : specCode, specCoord (c+c') t = specCoord c t * specCoord c' t) ∧
      specCoord 0 t = 1)
    (hν : ∀ᵐ t ∂ν, (∀ c c' : specCode, specCoord (c+c') t = specCoord c t * specCoord c' t) ∧
      specCoord 0 t = 1)
    (he : ∀ c, (∫ t, specCoord c t ∂μ) = ∫ t, specCoord c t ∂ν) : μ = ν := by
  have : PolishSpace specSpace := by constructor
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish specCoordBC_sep
  intro f hf
  have hu : specMatch μ ν 1 := by
    intro c
    rw [one_mul]
    exact he c
  have hm := specMatch_mul hμ hν f hf 1 hu 0
  rw [mul_one] at hm
  have hz (m : Measure specSpace) (h : ∀ᵐ t ∂m, specOnChars t) :
      (∫ t, (f * specCoordBC 0) t ∂m) = ∫ t, f t ∂m := by
    apply integral_congr_ae
    filter_upwards [h] with t ht
    change f t * specCoord 0 t = f t
    rw [ht.2, mul_one]
  exact (hz _ hμ).symm.trans (hm.trans (hz _ hν))

end BilateralAnchor

open MeasureTheory Filter

namespace BilateralAnchor

/-- Forget the ranked generators in a formal frequency. -/
noncomputable def specDrop : specCode →+ specCode :=
  FreeAbelianGroup.lift (fun g : specGenerator => match g with
    | .inl _ => specOne
    | .inr (.inl (a, q)) => specRat a q
    | .inr (.inr _) => 0)

@[simp] theorem specDrop_one : specDrop specOne = specOne := by
  simp [specDrop, specOne]

@[simp] theorem specDrop_rat (a q : ℕ) : specDrop (specRat a q) = specRat a q := by
  simp [specDrop, specRat]

@[simp] theorem specDrop_label (j : Bool) (i : ℕ) : specDrop (specLabel j i) = 0 := by
  simp [specDrop, specLabel]

@[simp] theorem specDrop_idem (c : specCode) : specDrop (specDrop c) = specDrop c := by
  induction c using FreeAbelianGroup.induction_on with
  | zero => simp
  | of g =>
    rcases g with _ | (⟨a, q⟩ | ⟨j, i⟩)
    · exact congrArg specDrop specDrop_one
    · exact congrArg specDrop (specDrop_rat a q)
    · change specDrop (specDrop (specLabel j i)) = specDrop (specLabel j i)
      simp
  | neg _ ih => rw [map_neg, map_neg, ih]
  | add _ _ ih ig => rw [map_add, map_add, ih, ig]

theorem specDrop_mem {d : ℕ → specFrame} (hd : specSeq d) (c : specCode) :
    specClass d (specDrop c) ∈ specBase d hd := by
  induction c using FreeAbelianGroup.induction_on with
  | zero =>
    rw [map_zero, map_zero]
    exact (specBase d hd).zero_mem
  | of g =>
    rcases g with _ | (⟨a, q⟩ | ⟨j, i⟩)
    · change specClass d (specDrop specOne) ∈ specBase d hd
      rw [specDrop_one]
      refine mem_specBase.mpr ⟨1, 0, 1, by decide, (specClass_eq d _ _).mpr ?_⟩
      exact Eventually.of_forall fun k => by simp
    · change specClass d (specDrop (specRat a q)) ∈ specBase d hd
      rw [specDrop_rat]
      rcases q.eq_zero_or_pos with rfl | hq
      · have hz : specClass d (specRat a 0) = 0 :=
          (specClass_eq_zero d _).mpr (Eventually.of_forall fun k => by simp)
        rw [hz]
        exact (specBase d hd).zero_mem
      · exact mem_specBase.mpr ⟨0, a, q, hq, by simp⟩
    · change specClass d (specDrop (specLabel j i)) ∈ specBase d hd
      rw [specDrop_label, map_zero]
      exact (specBase d hd).zero_mem
  | neg _ ih =>
    rw [map_neg, map_neg]
    exact (specBase d hd).neg_mem ih
  | add _ _ ih ig =>
    rw [map_add, map_add]
    exact (specBase d hd).add_mem ih ig

noncomputable def specProject (t : specSpace) (c : specCode) : Circle := t (specDrop c)

theorem specProject_continuous : Continuous specProject :=
  continuous_pi fun c => continuous_apply (specDrop c)

@[simp] theorem specCoord_project (c : specCode) (t : specSpace) :
    specCoord c (specProject t) = specCoord (specDrop c) t := rfl

@[simp] theorem specProject_idem (t : specSpace) : specProject (specProject t) = specProject t := by
  funext c
  simp [specProject]

theorem specProject_chars {μ : Measure specSpace}
    (hμ : ∀ᵐ t ∂μ, (∀ c c' : specCode, specCoord (c+c') t = specCoord c t * specCoord c' t) ∧
      specCoord 0 t = 1) :
    ∀ᵐ t ∂μ.map specProject, (∀ c c' : specCode,
      specCoord (c+c') t = specCoord c t * specCoord c' t) ∧ specCoord 0 t = 1 := by
  have hp := specProject_continuous.measurable.aemeasurable (μ := μ)
  refine Eventually.and ?_ ?_
  · refine ae_all_iff.mpr fun c => ae_all_iff.mpr fun c' => ?_
    refine (ae_map_iff hp (isClosed_eq (specCoord_continuous (c+c'))
      ((specCoord_continuous c).mul (specCoord_continuous c'))).measurableSet).mpr ?_
    filter_upwards [hμ] with t ht
    rw [specCoord_project, map_add, ht.1, Pi.mul_apply, specCoord_project, specCoord_project]
  · refine (ae_map_iff hp (isClosed_eq (specCoord_continuous 0)
      (continuous_const (y := (1 : ℂ)))).measurableSet).mpr ?_
    filter_upwards [hμ] with t ht
    rw [specCoord_project, map_zero, ht.2]

theorem specProject_map_eq {d : ℕ → specFrame} (hd : specSeq d)
    {μ ν : Measure specSpace} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ t ∂μ, (∀ c c' : specCode, specCoord (c+c') t = specCoord c t * specCoord c' t) ∧
      specCoord 0 t = 1)
    (hν : ∀ᵐ t ∂ν, (∀ c c' : specCode, specCoord (c+c') t = specCoord c t * specCoord c' t) ∧
      specCoord 0 t = 1)
    (he : ∀ c, specClass d c ∈ specBase d hd →
      (∫ t, specCoord c t ∂μ) = ∫ t, specCoord c t ∂ν) :
    μ.map specProject = ν.map specProject := by
  refine spec_unique (specProject_chars hμ) (specProject_chars hν) fun c => ?_
  rw [integral_map specProject_continuous.measurable.aemeasurable
        (specCoord_continuous c).aestronglyMeasurable,
      integral_map specProject_continuous.measurable.aemeasurable
        (specCoord_continuous c).aestronglyMeasurable]
  exact he _ (specDrop_mem hd c)

end BilateralAnchor

open MeasureTheory Filter

namespace BilateralAnchor

variable {X : Type*} [MeasurableSpace X]

theorem spec_meet (μ ρ ε : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ε]
    (m : ℝ) (_hm : 0 ≤ m) (h : μ ≤ ENNReal.ofReal m • ρ + ε) :
    ∃ ν : Measure X, ν ≤ μ ∧ ν ≤ ENNReal.ofReal m • ρ ∧ μ ≤ ν + ε :=
  ⟨μ - ε, Measure.sub_le, Measure.sub_le_of_le_add h,
    Measure.sub_le_iff_le_add.mp le_rfl⟩

theorem spec_meet_density (ν ρ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (m : ℝ) (hm : 0 ≤ m) (h : ν ≤ ENNReal.ofReal m • ρ) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ m) ∧
      ν = ρ.withDensity (fun x => ENNReal.ofReal (g x)) := by
  have hd : ν.rnDeriv ρ ≤ᵐ[ρ] fun _ => ENNReal.ofReal m := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (ν.measurable_rnDeriv ρ) fun s _ _ => ?_
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le s).trans (h s)
  let g (x : X) := min m (ν.rnDeriv ρ x).toReal
  have hg : Measurable g := measurable_const.min (ν.measurable_rnDeriv ρ).ennreal_toReal
  refine ⟨g, hg, fun x => ⟨le_min hm ENNReal.toReal_nonneg, min_le_left _ _⟩, ?_⟩
  have he : ν.rnDeriv ρ =ᵐ[ρ] fun x => ENNReal.ofReal (g x) := by
    filter_upwards [hd] with x hx
    have hxm : (ν.rnDeriv ρ x).toReal ≤ m :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq (ENNReal.toReal_ofReal hm)
    have hx' : ν.rnDeriv ρ x ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hx ENNReal.ofReal_lt_top)
    dsimp only [g]
    rw [min_eq_right hxm, ENNReal.ofReal_toReal hx']
  exact (Measure.withDensity_rnDeriv_eq ν ρ
    (Measure.absolutelyContinuous_of_le_smul h)).symm.trans (withDensity_congr_ae he)

end BilateralAnchor

open MeasureTheory
open scoped ENNReal

namespace BilateralAnchor

/-- A deficit bound on a projected error measure gives a lower bound on the
remaining projected mass, including when the bound exceeds one. -/
theorem spec_push {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν E : Measure X) (ρ : Measure Y) [IsFiniteMeasure ρ]
    (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (p : X → Y) (hp : Measurable p)
    (h : μ ≤ ν + E) (hm : μ.map p = ρ) (he : E.map p ≤ ENNReal.ofReal ℓ • ρ) :
    ENNReal.ofReal (1 - ℓ) • ρ ≤ ν.map p := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_sub _ hℓ, ENNReal.ofReal_one,
    ENNReal.sub_mul (fun _ _ => measure_ne_top ρ s), one_mul, tsub_le_iff_right]
  calc
    ρ s = μ (p ⁻¹' s) := by rw [← hm, Measure.map_apply hp hs]
    _ ≤ (ν + E) (p ⁻¹' s) := h _
    _ = ν.map p s + E.map p s := by
      rw [add_apply, Measure.map_apply hp hs, Measure.map_apply hp hs]
    _ ≤ _ := add_le_add le_rfl (he s)

/-- A lower bound for a measure with density holds pointwise almost everywhere
for the density. Only the constant lower density needs measurability. -/
theorem spec_push_density {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y)
    [SigmaFinite ρ] (ℓ : ℝ) (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y)
    (h : ENNReal.ofReal (1 - ℓ) • ρ ≤ ρ.withDensity (fun y => ENNReal.ofReal (f y))) :
    ∀ᵐ y ∂ρ, 1 - ℓ ≤ f y := by
  rw [← withDensity_const] at h
  have ht : (fun _ : Y => ENNReal.ofReal (1 - ℓ)) ≤ᵐ[ρ] (fun y => ENNReal.ofReal (f y)) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun s hs _ => ?_
    simpa only [withDensity_apply _ hs] using h s
  exact ht.mono fun y hy => (ENNReal.ofReal_le_ofReal_iff (hf y)).mp hy

end BilateralAnchor

open MeasureTheory
open scoped ENNReal

namespace BilateralAnchor

/-- A lower bound after projection through a measurable embedding gives
the same lower bound on almost every fibre average. -/
theorem spec_fibre_density {X G Y : Type*}
    [MeasurableSpace X] [MeasurableSpace G] [MeasurableSpace Y]
    (ρ : Measure X) (α : Measure G) [IsFiniteMeasure ρ] [IsFiniteMeasure α]
    (p : X → Y) (hp : MeasurableEmbedding p) (h : X × G → ℝ) (hh : Measurable h)
    (h₀ : ∀ z, 0 ≤ h z) (m : ℝ) (hm : ∀ z, h z ≤ m) (ℓ : ℝ)
    (he : ENNReal.ofReal (1 - ℓ) • ρ.map p ≤
      ((ρ.prod α).withDensity (fun z => ENNReal.ofReal (h z))).map (p ∘ Prod.fst)) :
    ∀ᵐ x ∂ρ, 1 - ℓ ≤ ∫ g, h (x, g) ∂α := by
  have hi (x : X) : Integrable (fun g => h (x, g)) α :=
    Integrable.of_mem_Icc 0 m (hh.comp measurable_prodMk_left).aemeasurable
      (ae_of_all α fun _ => ⟨h₀ _, hm _⟩)
  have hconv (x : X) :
      ENNReal.ofReal (∫ g, h (x, g) ∂α) = ∫⁻ g, ENNReal.ofReal (h (x, g)) ∂α :=
    ofReal_integral_eq_lintegral_ofReal (hi x) (ae_of_all α fun _ => h₀ _)
  refine spec_push_density ρ ℓ (fun x => ∫ g, h (x, g) ∂α)
    (fun _ => integral_nonneg fun _ => h₀ _) ?_
  refine Measure.le_iff.mpr fun s hs => ?_
  have him := hp.measurableSet_image.mpr hs
  have hpre : (p ∘ Prod.fst : X × G → Y) ⁻¹' (p '' s) = s ×ˢ (Set.univ : Set G) := by
    change Prod.fst ⁻¹' (p ⁻¹' (p '' s)) = _
    rw [Set.preimage_image_eq _ hp.injective]
    ext z
    simp
  have hset := he (p '' s)
  rw [smul_apply, Measure.map_apply hp.measurable him, Set.preimage_image_eq _ hp.injective,
    Measure.map_apply (hp.measurable.comp measurable_fst) him, hpre,
    withDensity_apply _ (hs.prod MeasurableSet.univ),
    setLIntegral_prod _ hh.ennreal_ofReal.aemeasurable, Measure.restrict_univ] at hset
  rw [smul_apply, withDensity_apply _ hs]
  simpa only [hconv] using hset

end BilateralAnchor

open Filter Topology MeasureTheory
open scoped ENNReal

namespace BilateralAnchor

abbrev specArray (d : ℕ → specFrame) := ∀ k, ZMod (d k).M → ℝ

variable {d : ℕ → specFrame}

def specCharMeasure (μ : Measure specSpace) : Prop :=
  ∀ᵐ t ∂μ, (∀ c c', specCoord (c+c') t = specCoord c t * specCoord c' t) ∧
    specCoord 0 t = 1

def specAverage (d : ℕ → specFrame) (u : specArray d) (μ : Measure specSpace) : Prop :=
  ∀ f : specSpace → ℂ, Continuous f →
    Tendsto (fun k => ∫ x, f x ∂specAtomic (specPoint (d k)) (u k)) atTop
      (𝓝 (∫ x, f x ∂μ))

theorem specAverage.char {u : specArray d} {μ : Measure specSpace} [IsFiniteMeasure μ]
    (h : specAverage d u μ) (hu : ∀ k n, 0 ≤ u k n) : specCharMeasure μ :=
  (spec_chars d u hu μ h).mono fun _ ht => ⟨ht.1,ht.2.1⟩

theorem specAverage.coeff {u : specArray d} {μ : Measure specSpace}
    (h : specAverage d u μ) (hu : ∀ k n, 0 ≤ u k n) (c : specCode) :
    Tendsto (fun k => specHat (u k) ((d k).eval c)) atTop (𝓝 (∫ t, specCoord c t ∂μ)) := by
  refine (h _ (specCoord_continuous c)).congr' (Eventually.of_forall fun k => ?_)
  rw [specAtomic_integral _ _ (hu k)]
  rfl

theorem specAverage.subseq {u : specArray d} {μ : Measure specSpace}
    (h : specAverage d u μ) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    specAverage (d ∘ σ) (fun k => u (σ k)) μ :=
  fun f hf => (h f hf).comp hσ.tendsto_atTop

theorem spec_average_seq (d : ℕ → specFrame) (u : specArray d)
    (hu : ∀ k n, 0 ≤ u k n) (z : ℂ)
    (hz : Tendsto (fun k => specHat (u k) ((d k).eval 0)) atTop (𝓝 z)) :
    ∃ (σ : ℕ → ℕ) (μ : Measure specSpace), StrictMono σ ∧ IsFiniteMeasure μ ∧
      specAverage (d ∘ σ) (fun k => u (σ k)) μ := by
  apply spec_measure_seq (fun k => specAtomic (specPoint (d k)) (u k)) (‖z‖+1)
  filter_upwards [hz.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))] with k hk
  rw [specAtomic_mass _ _ (hu k)]
  simp only [map_zero, norm_specHat_zero _ (hu k)] at hk
  exact hk.le

theorem specCharMeasure.add {μ ν : Measure specSpace} (hμ : specCharMeasure μ)
    (hν : specCharMeasure ν) : specCharMeasure (μ+ν) :=
  ae_add_measure_iff.mpr ⟨hμ,hν⟩

theorem specCharMeasure.smul {μ : Measure specSpace} (hμ : specCharMeasure μ) (r : ℝ≥0∞) :
    specCharMeasure (r • μ) := Measure.ae_smul_measure hμ r

end BilateralAnchor

open Filter Topology MeasureTheory
open scoped ENNReal
namespace BilateralAnchor

variable {d : ℕ → specFrame} {μ ρ : Measure specSpace} {j : Bool}

noncomputable def specMoment (ρ : Measure specSpace) (c : specCode) : ℂ :=
  ∫ t, specCoord c t ∂ρ

theorem specMoment_add (ρ ε : Measure specSpace) [IsFiniteMeasure ρ] [IsFiniteMeasure ε]
    (c : specCode) : specMoment (ρ + ε) c = specMoment ρ c + specMoment ε c :=
  integral_add_measure
    ((specCoord_continuous _).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((specCoord_continuous _).integrable_of_hasCompactSupport (.of_compactSpace _))

theorem specMoment_smul (ρ : Measure specSpace) (r : ℝ) (hr : 0 ≤ r)
    (c : specCode) : specMoment (ENNReal.ofReal r • ρ) c = (r:ℂ) * specMoment ρ c := by
  unfold specMoment
  rw [integral_smul_measure, ENNReal.toReal_ofReal hr, Complex.real_smul]

/-- The majorant and the negative part are nonnegative. Their difference
has a prescribed full spectrum, but the negative part requires only base
moments. No estimate off the base is imposed on the primes. -/
structure specSieveInput (d : ℕ → specFrame) (hd : specSeq d) (j : Bool)
    (ρ : Measure specSpace) (m l : ℝ) (u e : specArray d) : Prop where
  upper : ∀ᶠ k in atTop, ∀ x, (d k).weight j x ≤ u k x
  pos : ∀ k x, 0 ≤ u k x
  neg : ∀ k x, 0 ≤ e k x
  primes : ∀ c, specClass d c ∈ specBase d hd →
    Tendsto (fun k => (d k).coeff (.inl j) c) atTop (𝓝 (specMoment ρ c))
  error : ∀ c, specClass d c ∈ specBase d hd →
    Tendsto (fun k => specHat (e k) ((d k).eval c)) atTop (𝓝 ((l:ℂ) * specMoment ρ c))
  signed : ∀ c, Tendsto (fun k => specHat (u k) ((d k).eval c) - specHat (e k) ((d k).eval c))
    atTop (𝓝 ((m:ℂ) * specMoment ρ c))

variable {hd : specSeq d} {m l : ℝ} {u e : specArray d}

theorem specSieveInput.extract (h : specSieveInput d hd j ρ m l u e) :
    ∃ (σ : ℕ → ℕ) (U E : Measure specSpace), StrictMono σ ∧
      IsFiniteMeasure U ∧ IsFiniteMeasure E ∧
      specAverage (d ∘ σ) (fun k => u (σ k)) U ∧
      specAverage (d ∘ σ) (fun k => e (σ k)) E := by
  have he := h.error 0 (by rw [map_zero]; exact (specBase d hd).zero_mem)
  have hu := (h.signed 0).add he
  simp only [sub_add_cancel] at hu
  obtain ⟨τ,U,hτ,hU,ht⟩ := spec_average_seq d u h.pos _ hu
  obtain ⟨σ,E,hσ,hE,hs⟩ := spec_average_seq (d ∘ τ) (fun k => e (τ k))
    (fun k => h.neg (τ k)) _ (he.comp hτ.tendsto_atTop)
  exact ⟨τ ∘ σ,U,E,hτ.comp hσ,hU,hE,ht.subseq hσ,hs⟩

theorem specSieveInput.upper_limit [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (h : specSieveInput d hd j ρ m l u e) (hw : specWeak d j μ)
    (hr : specCharMeasure ρ) (hm : 0 ≤ m) :
    ∃ E : Measure specSpace, IsFiniteMeasure E ∧ specCharMeasure E ∧
      (∀ c, specClass d c ∈ specBase d hd → specMoment E c = (l:ℂ) * specMoment ρ c) ∧
      μ ≤ ENNReal.ofReal m • ρ + E := by
  obtain ⟨σ,U,E,hσ,hU,hE,hu,he⟩ := h.extract
  have hcu := hu.char (fun k => h.pos (σ k))
  have hce := he.char (fun k => h.neg (σ k))
  refine ⟨E,hE,hce,fun c hc => tendsto_nhds_unique (he.coeff (fun k => h.neg (σ k)) c)
    ((h.error c hc).comp hσ.tendsto_atTop),?_⟩
  have : IsFiniteMeasure (ENNReal.ofReal m • ρ) := ρ.smul_finite ENNReal.ofReal_ne_top
  have hEq : U = ENNReal.ofReal m • ρ + E := by
    refine spec_unique hcu ((hr.smul _).add hce) fun c => ?_
    change specMoment U c = specMoment _ c
    rw [specMoment_add,specMoment_smul ρ m hm,← sub_eq_iff_eq_add]
    exact tendsto_nhds_unique
      ((hu.coeff (fun k => h.pos (σ k)) c).sub (he.coeff (fun k => h.neg (σ k)) c))
      ((h.signed c).comp hσ.tendsto_atTop)
  rw [← hEq]
  exact spec_weak_le (fun k => (d (σ k)).empirical j)
    (fun k => specAtomic (specPoint (d (σ k))) (u (σ k))) μ U (hw.subseq hσ) hu
    ((hσ.tendsto_atTop.eventually h.upper).mono fun k hk => specAtomic_mono _ hk)

end BilateralAnchor

open Filter Topology MeasureTheory

namespace BilateralAnchor

variable {d : ℕ → specFrame} {hd : specSeq d} {μ ρ : Measure specSpace}
  [IsFiniteMeasure μ] [IsFiniteMeasure ρ] {j : Bool} {m l : ℝ} {u e : specArray d}

theorem specWeak.char (hw : specWeak d j μ) : specCharMeasure μ :=
  specAverage.char (d := d) (u := fun k => (d k).weight j) hw
    (fun k => (d k).weight_nonneg j)

theorem specSieveInput.project (h : specSieveInput d hd j ρ m l u e)
    (hw : specWeak d j μ) (hr : specCharMeasure ρ) :
    μ.map specProject = ρ.map specProject :=
  specProject_map_eq hd hw.char hr
    (fun c hc => tendsto_nhds_unique (hw.coeff c) (h.primes c hc))

/-- Keep a bounded density dominated by the primes, retaining an explicit
lower bound after projection to the base. -/
theorem specSieveInput.retain (h : specSieveInput d hd j ρ m l u e)
    (hw : specWeak d j μ) (hr : specCharMeasure ρ) (hm : 0 ≤ m) (hl : 0 ≤ l) :
    ∃ (ν : Measure specSpace) (g : specSpace → ℝ),
      ν ≤ μ ∧ Measurable g ∧ (∀ t, 0 ≤ g t ∧ g t ≤ m) ∧
      ν = ρ.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      ENNReal.ofReal (1 - l) • ρ.map specProject ≤ ν.map specProject := by
  obtain ⟨E,hE,hc,ht,hu⟩ := h.upper_limit hw hr hm
  obtain ⟨ν,hν,hν',hμ⟩ := spec_meet μ ρ E m hm hu
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hν
  obtain ⟨g,hg,hg',he⟩ := spec_meet_density ν ρ m hm hν'
  refine ⟨ν,g,hν,hg,hg',he,?_⟩
  have hp := specProject_continuous.measurable
  apply spec_push μ ν E _ l hl specProject hp hμ (h.project hw hr)
  have : IsFiniteMeasure (ENNReal.ofReal l • ρ) := ρ.smul_finite ENNReal.ofReal_ne_top
  rw [← Measure.map_smul _ hp.aemeasurable]
  apply le_of_eq
  refine specProject_map_eq hd hc (hr.smul _) ?_
  intro c hcc
  exact (ht c hcc).trans (specMoment_smul ρ l hl c).symm

end BilateralAnchor

open Filter Topology MeasureTheory

namespace BilateralAnchor

variable {X G : Type} [MeasurableSpace X] [MeasurableSpace G]

theorem spec_density_pull (ρ : Measure X) (F : X → specSpace) (hF : Measurable F)
    (g : specSpace → ℝ) (hg : Measurable g) :
    (ρ.map F).withDensity (fun t => ENNReal.ofReal (g t)) =
      (ρ.withDensity (fun x => ENNReal.ofReal (g (F x)))).map F := by
  ext s hs
  rw [Measure.map_apply hF hs,withDensity_apply _ hs,withDensity_apply _ (hF hs),
    setLIntegral_map hs hg.ennreal_ofReal hF]

/-- There is no need for a unique lift from the character space to the
product. Only the base projection must be a measurable embedding. -/
theorem spec_pull_fibres (ρ : Measure X) (α : Measure G)
    [IsFiniteMeasure ρ] [IsProbabilityMeasure α]
    (F : X × G → specSpace) (hF : Measurable F)
    (p : X → specSpace) (hp : MeasurableEmbedding p)
    (hproj : specProject ∘ F = p ∘ Prod.fst)
    (g : specSpace → ℝ) (hg : Measurable g) (m l : ℝ)
    (hb : ∀ t, 0 ≤ g t ∧ g t ≤ m)
    (h : ENNReal.ofReal (1 - l) • ((ρ.prod α).map F).map specProject ≤
      (((ρ.prod α).map F).withDensity (fun t => ENNReal.ofReal (g t))).map specProject) :
    ∀ᵐ x ∂ρ, 1-l ≤ ∫ y, g (F (x,y)) ∂α := by
  have h₁ : ((ρ.prod α).map F).map specProject = ρ.map p := by
    rw [Measure.map_map specProject_continuous.measurable hF,hproj,
      ← Measure.map_map hp.measurable measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  rw [h₁, spec_density_pull _ F hF g hg,
    Measure.map_map specProject_continuous.measurable hF, hproj] at h
  exact spec_fibre_density ρ α p hp (fun z => g (F z)) (hg.comp hF)
    (fun _ => (hb _).1) m (fun _ => (hb _).2) l h

end BilateralAnchor
