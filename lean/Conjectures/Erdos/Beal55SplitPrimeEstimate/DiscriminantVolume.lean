import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3

/-!
# Discriminant covolume and functional equation on the line Re(s) = -1/2

For every number field `K`, we compute the product of local finite-place volumes
`∏ᶠ w, (fin w).dx.real (closedBall 0 1) = (Real.sqrt |discr K|)⁻¹` from Tate's
Poisson summation formula and Mathlib's Minkowski covolume formula.
Combined with self-duality of the archimedean standard Gaussian tests, this gives
the exact norm identity `‖Z (standard) 1 (-1/2 + I*t)‖ = |discr K| * ‖Z (standard) 1 (3/2 - I*t)‖`
and a zero-Stirling bound on `‖g (-1/2 + I*t)‖` for the pole-removed Dedekind zeta function `g`.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology NumberField
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith.CFT
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith.Thesis
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical BigOperators ENNReal NNReal FourierTransform Pointwise

namespace Beal55Split

section Covolume

variable (K : Type) [Field K] [NumberField K]

/-- Helper: scaling every factor in a finite product measure by `c`. -/
lemma measure_pi_const_smul {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    Measure.pi (fun i => c • μ i) = (c ^ Fintype.card ι) • Measure.pi μ := by
  have hsf : ∀ i, SigmaFinite (c • μ i) := fun i =>
    ⟨⟨{ set := spanningSets (μ i)
        set_mem := fun _ => trivial
        finite := fun n => ENNReal.mul_lt_top hc.lt_top (measure_spanningSets_lt_top (μ i) n)
        spanning := iUnion_spanningSets (μ i) }⟩⟩
  refine (@Measure.pi_eq _ _ _ _ (fun i => c • μ i) hsf _ fun s hs => ?_)
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

/-- The real linear equivalence between `ArchPart K` and `NumberField.mixedEmbedding.MixedSpace K`. -/
def archToMixed : ArchPart K ≃ₗ[ℝ]
    ({w : InfinitePlace K // w.IsReal} → ℝ) × ({w : InfinitePlace K // w.IsComplex} → ℂ) where
  toFun x := (fun w => Place.Infinity.equivReal w.2 (x w.1),
    fun w => Place.Infinity.equivComplex w.2 (x w.1))
  invFun y w :=
    if h : w.IsReal then (Place.Infinity.equivReal h).symm (y.1 ⟨w, h⟩)
    else (Place.Infinity.equivComplex (InfinitePlace.not_isReal_iff_isComplex.mp h)).symm
      (y.2 ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp h⟩)
  map_add' x y := by
    apply Prod.ext <;> funext w <;> simp [map_add]
  map_smul' r x := by
    apply Prod.ext
    · funext w
      change Place.Infinity.equivReal w.2 (r • x w.1) = r • Place.Infinity.equivReal w.2 (x w.1)
      exact map_smul (Place.Infinity.equivReal w.2).toLinearEquiv r (x w.1)
    · funext w
      change Place.Infinity.equivComplex w.2 (r • x w.1) = r • Place.Infinity.equivComplex w.2 (x w.1)
      exact map_smul (Place.Infinity.equivComplex w.2).toLinearEquiv r (x w.1)
  left_inv x := by
    funext w
    by_cases h : w.IsReal <;> simp [h]
  right_inv y := by
    apply Prod.ext
    · funext w; simp [w.2]
    · funext w
      have hn : ¬ w.1.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr w.2
      simp [hn]

lemma archToMixed_algebraMap (x : K) :
    archToMixed K (algebraMap K (ArchPart K) x) = NumberField.mixedEmbedding K x := by
  apply Prod.ext
  · funext w
    simp [archToMixed, NumberField.mixedEmbedding]
  · funext w
    simp [archToMixed, NumberField.mixedEmbedding]

/-- Product archimedean self-dual measure on `ArchPart K`. -/
def archDx : Measure (ArchPart K) :=
  Measure.pi fun w : InfinitePlace K => (Place.inf w).dx

lemma archToMixed_map_archDx :
    Measure.map (archToMixed K) (archDx K) =
      ((2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces K) •
        (volume : Measure (({w : InfinitePlace K // w.IsReal} → ℝ) ×
          ({w : InfinitePlace K // w.IsComplex} → ℂ))) := by
  let eqv : ({w : InfinitePlace K // w.IsReal} ⊕ {w : InfinitePlace K // w.IsComplex}) ≃
      InfinitePlace K :=
    { toFun := fun z => Sum.elim Subtype.val Subtype.val z
      invFun := fun w => if h : w.IsReal then Sum.inl ⟨w, h⟩
        else Sum.inr ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp h⟩
      left_inv := fun z => by
        cases z with
        | inl w => simp [w.2]
        | inr w =>
          have hn : ¬ w.1.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr w.2
          simp [hn]
      right_inv := fun w => by by_cases h : w.IsReal <;> simp [h] }
  let c1 := MeasurableEquiv.piCongrLeft (fun w : InfinitePlace K => (Place.inf w).Completion) eqv
  let e1 := MeasurableEquiv.sumPiEquivProdPi (fun z => (Place.inf (eqv z)).Completion)
  let f1 : ArchPart K →
      (∀ w : {w : InfinitePlace K // w.IsReal}, (Place.inf w.1).Completion) ×
      (∀ w : {w : InfinitePlace K // w.IsComplex}, (Place.inf w.1).Completion) :=
    fun x => (fun w => x w.1, fun w => x w.1)
  have hf1 : Measurable f1 :=
    (measurable_pi_iff.mpr fun w => measurable_pi_apply w.1).prodMk
      (measurable_pi_iff.mpr fun w => measurable_pi_apply w.1)
  let μR : Measure (∀ w : {w : InfinitePlace K // w.IsReal}, (Place.inf w.1).Completion) :=
    Measure.pi fun w => (Place.inf w.1).dx
  let μC : Measure (∀ w : {w : InfinitePlace K // w.IsComplex}, (Place.inf w.1).Completion) :=
    Measure.pi fun w => (Place.inf w.1).dx
  have h1 : Measure.map f1 (archDx K) = μR.prod μC := by
    have hmp_c := MeasureTheory.measurePreserving_piCongrLeft
      (fun w : InfinitePlace K => (Place.inf w).dx) eqv
    have hmp_e := MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun z => (Place.inf (eqv z)).dx)
    exact (hmp_e.comp hmp_c.symm).map_eq
  let fR : (∀ w : {w : InfinitePlace K // w.IsReal}, (Place.inf w.1).Completion) →
      ({w : InfinitePlace K // w.IsReal} → ℝ) :=
    fun x w => Place.Infinity.equivReal w.2 (x w)
  let fC : (∀ w : {w : InfinitePlace K // w.IsComplex}, (Place.inf w.1).Completion) →
      ({w : InfinitePlace K // w.IsComplex} → ℂ) :=
    fun x w => Place.Infinity.equivComplex w.2 (x w)
  have hfR : Measurable fR := measurable_pi_iff.mpr fun w =>
    (Place.Infinity.isometry_equivReal w.2).continuous.measurable.comp (measurable_pi_apply w)
  have hfC : Measurable fC := measurable_pi_iff.mpr fun w =>
    (Place.Infinity.isometry_equivComplex w.2).continuous.measurable.comp (measurable_pi_apply w)
  have hmapR : Measure.map fR μR = volume := by
    have hmp : MeasurePreserving fR μR (Measure.pi fun _ : {w : InfinitePlace K // w.IsReal} => volume) := by
      refine MeasureTheory.measurePreserving_pi _ _ (fun w => ?_)
      have hdx := Place.dx_real w.2
      rw [hdx]
      have hcsym : Continuous (Place.Infinity.equivReal w.2).symm :=
        (Place.Infinity.equivReal w.2).toLinearEquiv.toContinuousLinearEquiv.symm.continuous
      refine ⟨(Place.Infinity.isometry_equivReal w.2).continuous.measurable, ?_⟩
      rw [Measure.map_map (Place.Infinity.isometry_equivReal w.2).continuous.measurable hcsym.measurable]
      have hid : (⇑(Place.Infinity.equivReal w.2) ∘ ⇑(Place.Infinity.equivReal w.2).symm) = id := by
        funext z; exact (Place.Infinity.equivReal w.2).apply_symm_apply z
      rw [hid, Measure.map_id]
    exact hmp.map_eq
  have hmapC : Measure.map fC μC =
      ((2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces K) •
        (volume : Measure ({w : InfinitePlace K // w.IsComplex} → ℂ)) := by
    have _ : SigmaFinite ((2 : ℝ≥0∞) • (volume : Measure ℂ)) :=
      ⟨⟨{ set := spanningSets (volume : Measure ℂ)
          set_mem := fun _ => trivial
          finite := fun n => ENNReal.mul_lt_top (by norm_num) (measure_spanningSets_lt_top volume n)
          spanning := iUnion_spanningSets volume }⟩⟩
    have hmp : MeasurePreserving fC μC
        (Measure.pi fun _ : {w : InfinitePlace K // w.IsComplex} => (2 : ℝ≥0∞) • (volume : Measure ℂ)) := by
      refine MeasureTheory.measurePreserving_pi _ _ (fun w => ?_)
      have hdx := Place.dx_complex w.2
      rw [hdx]
      have hcsym : Continuous (Place.Infinity.equivComplex w.2).symm :=
        (Place.Infinity.equivComplex w.2).toLinearEquiv.toContinuousLinearEquiv.symm.continuous
      refine ⟨(Place.Infinity.isometry_equivComplex w.2).continuous.measurable, ?_⟩
      rw [Measure.map_map (Place.Infinity.isometry_equivComplex w.2).continuous.measurable hcsym.measurable]
      have hid : (⇑(Place.Infinity.equivComplex w.2) ∘ ⇑(Place.Infinity.equivComplex w.2).symm) = id := by
        funext z; exact (Place.Infinity.equivComplex w.2).apply_symm_apply z
      rw [hid, Measure.map_id]
    rw [hmp.map_eq, measure_pi_const_smul _ (2 : ℝ≥0∞) (by norm_num)]
    rfl
  have hcomp : (archToMixed K : ArchPart K → _) = Prod.map fR fC ∘ f1 := by
    funext x
    apply Prod.ext
    · funext w
      rfl
    · funext w
      rfl
  rw [hcomp, ← Measure.map_map (hfR.prodMap hfC) hf1, h1,
    ← Measure.map_prod_map μR μC hfR hfC, hmapR, hmapC, Measure.prod_smul_right,
    Measure.volume_eq_prod]

/-- The fundamental domain of `𝒪 K` inside `ArchPart K` pulled back from `mixedEmbedding`. -/
def archFund : Set (ArchPart K) :=
  (archToMixed K) ⁻¹' (ZSpan.fundamentalDomain (NumberField.mixedEmbedding.latticeBasis K))

lemma archFund_measurable : MeasurableSet (archFund K) := by
  have hc : Continuous (archToMixed K) := LinearMap.continuous_of_finiteDimensional _
  exact (ZSpan.fundamentalDomain_measurableSet _).preimage hc.measurable

lemma archDx_archFund :
    archDx K (archFund K) = ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
  have hc : Continuous (archToMixed K) := LinearMap.continuous_of_finiteDimensional _
  have hm := ZSpan.fundamentalDomain_measurableSet (NumberField.mixedEmbedding.latticeBasis K)
  have hmap := archToMixed_map_archDx K
  have hval := congrArg (fun μ => μ (ZSpan.fundamentalDomain (NumberField.mixedEmbedding.latticeBasis K))) hmap
  rw [Measure.map_apply hc.measurable hm, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    NumberField.mixedEmbedding.volume_fundamentalDomain_latticeBasis] at hval
  change archDx K (archFund K) = _ at hval
  rw [hval, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_pow, one_mul, ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg _)]
  congr 1
  ext
  simp [Int.norm_eq_abs]

lemma archFund_unique (x : ArchPart K) :
    ∃! a : 𝓞 K, x - algebraMap K (ArchPart K) (a : K) ∈ archFund K := by
  have h1 := ZSpan.exist_unique_vadd_mem_fundamentalDomain
    (NumberField.mixedEmbedding.latticeBasis K) (archToMixed K x)
  obtain ⟨⟨g, hg⟩, hmem, huniq⟩ := h1
  have hrange : (Submodule.span ℤ (Set.range (NumberField.mixedEmbedding.latticeBasis K)) : Set _) =
      Set.range (fun a : 𝓞 K => NumberField.mixedEmbedding K (a : K)) := by
    ext y
    simp only [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun, Set.mem_range]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨∑ i, c i • (RingOfIntegers.basis K) i, ?_⟩
      simp [map_sum, NumberField.mixedEmbedding.latticeBasis_apply]
    · rintro ⟨a, rfl⟩
      refine ⟨(RingOfIntegers.basis K).repr a, ?_⟩
      have ha := (RingOfIntegers.basis K).sum_repr a
      conv_rhs => rw [← ha]
      simp [map_sum, NumberField.mixedEmbedding.latticeBasis_apply]
  have hmem' : g ∈ Set.range (fun a : 𝓞 K => NumberField.mixedEmbedding K (a : K)) := by
    rw [← hrange]; exact hg
  obtain ⟨a, ha⟩ := hmem'
  dsimp only at ha
  refine ⟨-a, ?_, ?_⟩
  · show archToMixed K (x - algebraMap K (ArchPart K) ((-a : 𝓞 K) : K)) ∈
        ZSpan.fundamentalDomain (NumberField.mixedEmbedding.latticeBasis K)
    have hcoe : ((-a : 𝓞 K) : K) = -(a : K) := by simp
    rw [hcoe, map_neg, map_sub, map_neg, sub_neg_eq_add, add_comm, archToMixed_algebraMap, ha]
    exact hmem
  · intro b hb
    have hb' : archToMixed K (x - algebraMap K (ArchPart K) (b : K)) ∈
        ZSpan.fundamentalDomain (NumberField.mixedEmbedding.latticeBasis K) := hb
    rw [map_sub, archToMixed_algebraMap, sub_eq_neg_add] at hb'
    have hbg : -NumberField.mixedEmbedding K (b : K) ∈
        Submodule.span ℤ (Set.range (NumberField.mixedEmbedding.latticeBasis K)) := by
      have hne : -NumberField.mixedEmbedding K (b : K) =
          NumberField.mixedEmbedding K (((-b : 𝓞 K) : K)) := by simp
      rw [hne]
      exact (Set.ext_iff.mp hrange _).mpr ⟨-b, rfl⟩
    have heq := huniq ⟨-NumberField.mixedEmbedding K (b : K), hbg⟩ hb'
    have heq' : -NumberField.mixedEmbedding K (b : K) = NumberField.mixedEmbedding K (a : K) :=
      (congrArg Subtype.val heq).trans ha.symm
    have hneg : NumberField.mixedEmbedding K (((-b : 𝓞 K) : K)) = NumberField.mixedEmbedding K (a : K) := by
      simpa using heq'
    have hinj : Function.Injective (NumberField.mixedEmbedding K) := by
      have hnt : Nontrivial (({w : InfinitePlace K // w.IsReal} → ℝ) ×
          ({w : InfinitePlace K // w.IsComplex} → ℂ)) := by
        obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
        by_cases hw : w.IsReal
        · refine ⟨(fun _ => 0, fun _ => 0), (fun _ => 1, fun _ => 0), fun h => ?_⟩
          have h0 := congrArg (fun p => p.1 ⟨w, hw⟩) h
          norm_num at h0
        · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
          refine ⟨(fun _ => 0, fun _ => 0), (fun _ => 0, fun _ => 1), fun h => ?_⟩
          have h0 := congrArg (fun p => p.2 ⟨w, hc⟩) h
          norm_num at h0
      exact RingHom.injective (NumberField.mixedEmbedding K)
    have hk : ((-b : 𝓞 K) : K) = (a : K) := hinj hneg
    have hok : -b = a := Subtype.ext hk
    exact neg_eq_iff_eq_neg.mp hok

/-- Explicit fundamental domain of `K` in `Adele K`: `archFund K × ∏_w 𝒪_w`. -/
def adeleFund : Set (Adele K) :=
  {x : Adele K | Adele.archPart x ∈ archFund K ∧ Adele.FinIntegral x}

lemma adeleFund_isAddFundamentalDomain :
    IsAddFundamentalDomain (Adele.principal K) (adeleFund K) (Adele.dx K) := by
  have hm_arch : MeasurableSet {x : Adele K | Adele.archPart x ∈ archFund K} := by
    have hc : Continuous (Adele.archPart (K := K)) :=
      continuous_pi fun w => RestrictedProduct.continuous_eval (Place.inf w)
    exact (archFund_measurable K).preimage hc.measurable
  let S_inf : Finset (Place K) := Finset.univ.image Place.inf
  have hm_fin : MeasurableSet {x : Adele K | Adele.FinIntegral x} := by
    have heq : {x : Adele K | Adele.FinIntegral x} =
        RProd.slice (A := fun v : Place K => (v.subring : Set v.Completion)) S_inf := by
      ext x
      simp only [Set.mem_ofPred_eq, Adele.FinIntegral, RProd.slice, S_inf, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · intro hx v hv
        cases v with
        | inf w => exact (hv ⟨w, rfl⟩).elim
        | fin w => exact (Place.mem_subring_fin w _).mpr (hx w)
      · intro hx w
        exact (Place.mem_subring_fin w _).mp (hx (.fin w) (by rintro ⟨u, hu⟩; cases hu))
    rw [heq]
    exact (Adele.projective K).slice S_inf
  refine IsAddFundamentalDomain.mk' (hm_arch.inter hm_fin).nullMeasurableSet fun x => ?_
  obtain ⟨a, ha⟩ := Adele.exists_finIntegral x
  obtain ⟨b, hb, hbuniq⟩ := archFund_unique K (Adele.archPart (x - algebraMap K (Adele K) a))
  refine ⟨-(Adele.principalEquiv K (a + (b : K))), ?_, ?_⟩
  · change -(algebraMap K (Adele K) (a + (b : K))) + x ∈ adeleFund K
    rw [add_comm, ← sub_eq_add_neg, map_add, ← sub_sub]
    refine ⟨?_, ha.sub (Adele.finIntegral_diag b)⟩
    simpa [map_sub] using hb
  · rintro g hg
    obtain ⟨_, c, rfl⟩ := g
    change algebraMap K (Adele K) c + x ∈ adeleFund K at hg
    have hdiff_fin : Adele.FinIntegral (algebraMap K (Adele K) (c + a)) := by
      have heq : algebraMap K (Adele K) (c + a) =
          (algebraMap K (Adele K) c + x) - (x - algebraMap K (Adele K) a) := by
        rw [map_add]; abel
      rw [heq]
      exact hg.2.sub ha
    have hval : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), v.valuation K (c + a) ≤ 1 := by
      intro v
      rw [← FinPlace.abv_le_one_iff]
      have hv := hdiff_fin v
      change ‖algebraMap K (Place.fin v).Completion (c + a)‖ ≤ 1 at hv
      rwa [Place.norm_algebraMap] at hv
    obtain ⟨d, hd_eq⟩ :=
      IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K (c + a) hval
    have hd : (-d : 𝓞 K) = b := by
      apply hbuniq
      have hcomm (y : K) : Adele.archPart (algebraMap K (Adele K) y) = algebraMap K (ArchPart K) y :=
        Adele.archPart.commutes y
      have hcoe : ((-d : 𝓞 K) : K) = -(c + a) := by
        calc
          ((-d : 𝓞 K) : K) = -((d : 𝓞 K) : K) := by simp
          _ = -(c + a) := by rw [← hd_eq]
      have heq : Adele.archPart (x - algebraMap K (Adele K) a) -
          algebraMap K (ArchPart K) ((-d : 𝓞 K) : K) =
          Adele.archPart (algebraMap K (Adele K) c + x) := by
        rw [hcoe, map_neg, sub_neg_eq_add, map_sub, map_add, map_add, hcomm, hcomm]
        abel
      rw [heq]
      exact hg.1
    have hca : -(c + a) = (b : K) := by
      have h1 := congrArg (fun z : 𝓞 K => (z : K)) hd
      simpa [← hd_eq] using h1
    apply Subtype.ext
    change algebraMap K (Adele K) c = -(algebraMap K (Adele K) (a + (b : K)))
    rw [← map_neg]
    congr 1
    linear_combination -hca

/-- The adelic measure of `adeleFund K` is the product of the archimedean covolume and all
finite-place unit-ball volumes. -/
lemma adeleDx_adeleFund :
    Adele.dx K (adeleFund K) =
      ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) *
        ∏ᶠ w : FinPlace K, (Place.fin w).dx (closedBall 0 1) := by
  have hev_dx : ∀ᶠ w : FinPlace K in cofinite, (Place.fin w).dx (closedBall 0 1) = 1 :=
    Place.eventually_dx
  have hfin_bad : ({w : FinPlace K | (Place.fin w).dx (closedBall 0 1) ≠ 1}).Finite :=
    Filter.eventually_cofinite.mp hev_dx
  let S0 : Finset (Place K) :=
    (Finset.univ.image Place.inf) ∪ (hfin_bad.toFinset.image Place.fin)
  have hfilter := ((Adele.projective K).eventually.and (eventually_ge_atTop S0)).exists
  obtain ⟨S, hmp, hS0⟩ := hfilter
  have hinf_mem : ∀ w : InfinitePlace K, Place.inf w ∈ S := fun w =>
    hS0 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w)))
  let Fset : Finset (FinPlace K) := S.preimage Place.fin (fun _ _ _ _ h => Place.fin.inj h)
  have hF_iff (w : FinPlace K) : w ∈ Fset ↔ Place.fin w ∈ S :=
    Finset.mem_preimage
  let E : Set (∀ v : S, v.val.Completion) :=
    {y | (fun w : InfinitePlace K => y ⟨Place.inf w, hinf_mem w⟩) ∈ archFund K ∧
      ∀ (w : FinPlace K) (hw : Place.fin w ∈ S), y ⟨Place.fin w, hw⟩ ∈ closedBall (0 : (Place.fin w).Completion) 1}
  have hE_meas : MeasurableSet E := by
    have h1 : MeasurableSet {y : ∀ v : S, v.val.Completion |
        (fun w : InfinitePlace K => y ⟨Place.inf w, hinf_mem w⟩) ∈ archFund K} :=
      (archFund_measurable K).preimage (measurable_pi_iff.mpr fun w => measurable_pi_apply _)
    have h2 : MeasurableSet {y : ∀ v : S, v.val.Completion |
        ∀ (w : FinPlace K) (hw : Place.fin w ∈ S), y ⟨Place.fin w, hw⟩ ∈ closedBall (0 : (Place.fin w).Completion) 1} := by
      have heq : {y : ∀ v : S, v.val.Completion |
          ∀ (w : FinPlace K) (hw : Place.fin w ∈ S), y ⟨Place.fin w, hw⟩ ∈ closedBall (0 : (Place.fin w).Completion) 1} =
          ⋂ w : Fset, {y : ∀ v : S, v.val.Completion |
            y ⟨Place.fin w.1, (hF_iff w.1).mp w.2⟩ ∈ closedBall (0 : (Place.fin w.1).Completion) 1} := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro hy w; exact hy w.1 ((hF_iff w.1).mp w.2)
        · intro hy w hw; exact hy (⟨w, (hF_iff w).mpr hw⟩ : Fset)
      rw [heq]
      refine MeasurableSet.iInter fun w => ?_
      exact measurableSet_closedBall.preimage
        (measurable_pi_apply (⟨Place.fin w.1, (hF_iff w.1).mp w.2⟩ : S))
    exact h1.inter h2
  have hpre : RProd.block S ⁻¹' E ∩ RProd.slice (A := fun v : Place K => (v.subring : Set v.Completion)) S =
      adeleFund K := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, E, RProd.block, RProd.slice, adeleFund,
      Set.mem_ofPred_eq, Adele.FinIntegral, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨⟨harch, hfinIn⟩, hfinOut⟩
      refine ⟨harch, fun w => ?_⟩
      by_cases hw : Place.fin w ∈ S
      · exact hfinIn w hw
      · exact (Place.mem_subring_fin w _).mp (hfinOut (Place.fin w) hw)
    · rintro ⟨harch, hfin⟩
      refine ⟨⟨harch, fun w _ => hfin w⟩, fun v hv => ?_⟩
      cases v with
      | inf w => exact (hv (hinf_mem w)).elim
      | fin w => exact (Place.mem_subring_fin w _).mpr (hfin w)
  have hmeas_eq : Adele.dx K (adeleFund K) =
      (Measure.pi fun v : S => v.val.dx) E := by
    rw [← hmp.measure_preimage hE_meas.nullMeasurableSet,
      Measure.restrict_apply (hmp.measurable hE_meas), hpre]
  rw [hmeas_eq]
  let eqvS : (InfinitePlace K ⊕ Fset) ≃ S :=
    { toFun := fun z => match z with
        | .inl w => ⟨Place.inf w, hinf_mem w⟩
        | .inr w => ⟨Place.fin w.1, (hF_iff w.1).mp w.2⟩
      invFun := fun v => match hv : v.val with
        | .inf w => .inl w
        | .fin w => .inr ⟨w, (hF_iff w).mpr (hv ▸ v.2)⟩
      left_inv := fun z => by cases z <;> simp
      right_inv := fun ⟨v, hv⟩ => by cases v <;> simp }
  let cS := MeasurableEquiv.piCongrLeft (fun v : S => v.val.Completion) eqvS
  let eS := MeasurableEquiv.sumPiEquivProdPi (fun z : InfinitePlace K ⊕ Fset => (eqvS z).val.Completion)
  have hmp_cS := MeasureTheory.measurePreserving_piCongrLeft
    (fun v : S => v.val.dx) eqvS
  have hmp_eS := MeasureTheory.measurePreserving_sumPiEquivProdPi
    (fun z : InfinitePlace K ⊕ Fset => (eqvS z).val.dx)
  have hmp_tot : MeasurePreserving (eS ∘ cS.symm)
      (Measure.pi fun v : S => v.val.dx)
      ((archDx K).prod (Measure.pi fun w : Fset => (Place.fin w.1).dx)) := by
    exact hmp_eS.comp hmp_cS.symm
  let Bfin : Set (∀ w : Fset, (Place.fin w.1).Completion) :=
    Set.univ.pi fun w : Fset => closedBall (0 : (Place.fin w.1).Completion) 1
  have hBfin_meas : MeasurableSet Bfin :=
    MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  have hpreE : (eS ∘ cS.symm) ⁻¹' (archFund K ×ˢ Bfin) = E := by
    ext y
    simp only [Set.mem_preimage, Set.mem_prod, Function.comp_apply, Bfin, Set.mem_univ_pi, E,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ha, hf⟩
      refine ⟨ha, fun w hw => hf ⟨w, (hF_iff w).mpr hw⟩⟩
    · rintro ⟨ha, hf⟩
      exact ⟨ha, fun w => hf w.1 ((hF_iff w.1).mp w.2)⟩
  rw [← hpreE, hmp_tot.measure_preimage ((archFund_measurable K).prod hBfin_meas).nullMeasurableSet,
    Measure.prod_prod, archDx_archFund, Measure.pi_pi]
  congr 1
  rw [Finset.prod_coe_sort Fset (fun w => (Place.fin w).dx (closedBall 0 1))]
  symm
  refine finprod_eq_prod_of_mulSupport_subset _ fun w hw => ?_
  by_contra hnot
  apply hw
  have hbad : w ∉ hfin_bad.toFinset := fun hmem =>
    hnot ((hF_iff w).mpr (hS0 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem))))
  simpa [hfin_bad] using hbad

/-- The adelic covolume of `K` in `Adele K` for the self-dual measure `Adele.dx K` equals `1`. -/
lemma adeleDx_real_adeleFund_eq_one :
    (Adele.dx K).real (adeleFund K) = 1 := by
  have hvol_lt : Adele.dx K (adeleFund K) < ⊤ := by
    rw [adeleDx_adeleFund]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hfin_bad : ({w : FinPlace K | (Place.fin w).dx (closedBall 0 1) ≠ 1}).Finite :=
      Filter.eventually_cofinite.mp (Place.eventually_dx (K := K))
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin_bad.toFinset) (fun w hw => by
      simpa [hfin_bad] using hw)]
    exact ENNReal.prod_lt_top fun w _ => (isCompact_closedBall (0 : (Place.fin w).Completion) 1).measure_lt_top
  let f := (1 : Hecke K).standard
  have hf : Thesis.Test f := (1 : Hecke K).test_standard
  have h1 := Thesis.traceSum_hat (adeleFund_isAddFundamentalDomain K) hvol_lt.ne hf
  have h2 := Thesis.poisson hf
  have hnonneg : ∀ x : K, 0 ≤ (Thesis.tensor f (algebraMap K (Adele K) x)).re := by
    intro x
    have hpt : ∀ v : Place K, 0 ≤ (f v (algebraMap K v.Completion x)).re ∧
        (f v (algebraMap K v.Completion x)).im = 0 := by
      intro v
      cases v with
      | inf w =>
        dsimp only [f]
        by_cases hw : w.IsReal
        · rw [Hecke.standard_real _ hw, Hecke.parityBit_one]
          simp only [Place.Infinity.wave, Wave.G, Wave.H_zero, Wave.gaussian, one_mul,
            Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨by positivity, trivial⟩
        · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
          rw [Hecke.standard_complex _ hc]
          simp only [Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨(Real.exp_pos _).le, trivial⟩
      | fin w =>
        have hu : (1 : Hecke K).Unramified w := Hecke.unramified_one
        simp only [f, Hecke.standard, hu, ite_true, Place.basic_eq_closedBall, indicator]
        split_ifs <;> simp
    have hfin : (Function.mulSupport (fun v : Place K => f v (algebraMap K v.Completion x))).Finite :=
      hf.finite (algebraMap K (Adele K) x)
    rw [Thesis.tensor, finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (fun v hv => by
      simpa using hv)]
    have hprod_re : ∀ (T : Finset (Place K)),
        0 ≤ (∏ v ∈ T, f v (algebraMap K v.Completion x)).re ∧
        (∏ v ∈ T, f v (algebraMap K v.Completion x)).im = 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert v T hv ih =>
        rw [Finset.prod_insert hv, Complex.mul_re, Complex.mul_im, (hpt v).2, ih.2]
        exact ⟨by nlinarith [(hpt v).1, ih.1], by ring⟩
    exact (hprod_re _).1
  have h0 : (Thesis.tensor f (algebraMap K (Adele K) 0)).re = 1 := by
    rw [map_zero, Thesis.tensor]
    have hall : ∀ v : Place K, f v 0 = 1 := by
      intro v
      cases v with
      | inf w =>
        dsimp only [f]
        by_cases hw : w.IsReal
        · rw [Hecke.standard_real _ hw, Hecke.parityBit_one]
          simp [Place.Infinity.wave, Wave.G, Wave.H_zero, Wave.gaussian]
        · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
          rw [Hecke.standard_complex _ hc]
          simp
      | fin w =>
        have hu : (1 : Hecke K).Unramified w := Hecke.unramified_one
        simp [f, Hecke.standard, hu, Place.basic_eq_closedBall]
    simp [hall]
  have hre_pos : 0 < (Thesis.traceSum f).re := by
    rw [Thesis.traceSum, Complex.re_tsum hf.summable]
    have hsum_re : Summable (fun x : K => (Thesis.tensor f (algebraMap K (Adele K) x)).re) :=
      Complex.reCLM.summable hf.summable
    have hle : (Thesis.tensor f (algebraMap K (Adele K) 0)).re ≤
        ∑' x : K, (Thesis.tensor f (algebraMap K (Adele K) x)).re :=
      hsum_re.le_tsum 0 fun x _ => hnonneg x
    linarith
  have hne : Thesis.traceSum f ≠ 0 := fun hz => by
    rw [hz, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  have heq : ((Adele.dx K).real (adeleFund K) : ℂ) * Thesis.traceSum f = 1 * Thesis.traceSum f := by
    rw [one_mul, ← h1, h2]
  exact_mod_cast mul_right_cancel₀ hne heq

/-- Exact product formula for the local finite-place unit-ball volumes. -/
theorem finDx_prod_eq_inv_sqrt_discr :
    ∏ᶠ w : FinPlace K, (Place.fin w).dx.real (closedBall 0 1) =
      (Real.sqrt |(NumberField.discr K : ℝ)|)⁻¹ := by
  have h1 := adeleDx_real_adeleFund_eq_one K
  rw [Measure.real_def, adeleDx_adeleFund, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h1
  have hfin_bad : ({w : FinPlace K | (Place.fin w).dx (closedBall 0 1) ≠ 1}).Finite :=
    Filter.eventually_cofinite.mp (Place.eventually_dx (K := K))
  have htoReal : (∏ᶠ w : FinPlace K, (Place.fin w).dx (closedBall 0 1)).toReal =
      ∏ᶠ w : FinPlace K, (Place.fin w).dx.real (closedBall 0 1) := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin_bad.toFinset) (fun w hw => by
      simpa [hfin_bad] using hw)]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin_bad.toFinset) (fun w hw => by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      intro h
      exact hw (by dsimp only; rw [Measure.real_def, h, ENNReal.toReal_one]))]
    rw [ENNReal.toReal_prod]
    rfl
  rw [htoReal] at h1
  exact eq_inv_of_mul_eq_one_right h1

end Covolume

section FunctionalEq

variable (K : Type) [Field K] [NumberField K]

/-- Self-duality of `(1 : Hecke K).standard` at every infinite place (real or complex). -/
lemma hat_standard_inf (w : InfinitePlace K) :
    Thesis.hat (1 : Hecke K).standard (Place.inf w) = (1 : Hecke K).standard (Place.inf w) := by
  change (Place.inf w).fourier ((1 : Hecke K).standard (Place.inf w)) = _
  by_cases hw : w.IsReal
  · rw [Hecke.standard_real _ hw, Hecke.parityBit_one,
      Place.Infinity.fourier_wave_small hw (Or.inl rfl)]
    simp
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [Hecke.standard_complex _ hc]
    let g : ℂ → ℂ := fun z => Complex.exp (-(2 * (Real.pi : ℂ)) * (‖z‖ : ℂ) ^ 2)
    have hge : (fun x : (Place.inf w).Completion =>
        (Real.exp (-(2 * Real.pi) * ‖Place.Infinity.equivComplex hc x‖ ^ 2) : ℂ)) =
        fun x => g (Place.Infinity.equivComplex hc x) := by
      funext x
      simp only [g, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_ofNat, Complex.ofReal_pow]
    rw [hge, Place.Infinity.fourier_complex hc g]
    funext x
    have hb : (0 : ℝ) < (2 * (Real.pi : ℂ)).re := by
      simp [Real.pi_pos]
    have hfg := fourier_gaussian_innerProductSpace (V := ℂ) hb
      (starRingEnd ℂ (Place.Infinity.equivComplex hc (2 * x)))
    change 2 * 𝓕 g (starRingEnd ℂ (Place.Infinity.equivComplex hc (2 * x))) =
      g (Place.Infinity.equivComplex hc x)
    rw [show 𝓕 g _ = _ from hfg, Complex.finrank_real_complex]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnorm : ‖starRingEnd ℂ (Place.Infinity.equivComplex hc (2 * x))‖ =
        2 * ‖Place.Infinity.equivComplex hc x‖ := by
      rw [Complex.norm_conj, map_mul, map_ofNat, norm_mul, Complex.norm_ofNat]
    rw [hnorm]
    have hdiv : (Real.pi : ℂ) / (2 * (Real.pi : ℂ)) = (2 : ℂ)⁻¹ := by
      field_simp [hpi]
    rw [hdiv, show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num, Complex.cpow_one, ← mul_assoc,
      mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
    simp only [g]
    congr 1
    push_cast
    field_simp [hpi]

/-- At every finite place `w`, the local zeta integral of `hat standard` is
`(dx_w)^(1 - 2s) * localZeta basic`. -/
lemma localZeta_hat_standard_fin (w : FinPlace K) {s : ℂ} (hs : 0 < s.re) :
    (1 : Hecke K).localZeta (Place.fin w) (Thesis.hat (1 : Hecke K).standard (Place.fin w)) s =
      (((Place.fin w).dx.real (closedBall 0 1) : ℂ) ^ (1 - 2 * s)) *
        (1 : Hecke K).localZeta (Place.fin w) ((1 : Hecke K).standard (Place.fin w)) s := by
  have hu : (1 : Hecke K).Unramified w := Hecke.unramified_one
  have hstd : (1 : Hecke K).standard (Place.fin w) = (Place.fin w).basic := by
    simp [Hecke.standard, hu]
  change (1 : Hecke K).localZeta (Place.fin w) ((Place.fin w).fourier ((1 : Hecke K).standard (Place.fin w))) s = _
  rw [hstd]
  obtain ⟨a, ha⟩ := Place.exists_dual_radius w
  have hfourier : (Place.fin w).fourier (Place.fin w).basic =
      fun x => ((Place.fin w).dx.real (closedBall 0 1) : ℂ) * (Place.fin w).basic ((a⁻¹).val * x) := by
    funext x
    rw [Place.fourier_basic_fin, ha, Units.val_inv_eq_inv_val, Place.basic_scaled]
    simp [indicator]
  rw [hfourier, Hecke.localZeta_mul, Hecke.localZeta_dilate, inv_inv]
  have hmc_pos : 0 < (Place.fin w).moduleCharacter a := (Place.fin w).moduleCharacter_pos a
  have hdx_pos : 0 < (Place.fin w).dx.real (closedBall 0 1) := by
    have h1 := Place.dx_dualBall w
    have hnn : 0 ≤ (Place.fin w).dx.real (closedBall 0 1) := measureReal_nonneg
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, zero_mul] at h1; norm_num at h1
    · exact hpos
  -- Relate `moduleCharacter a` to `(dx.real (closedBall 0 1))⁻²` via `dx_dualBall`.
  have hscale : (Place.fin w).dx.real (Place.fin w).dualBall =
      (Place.fin w).moduleCharacter a * (Place.fin w).dx.real (closedBall 0 1) := by
    have hdual_img : (Place.fin w).dualBall = a • (closedBall (0 : (Place.fin w).Completion) 1) := by
      rw [ha]
      ext x
      simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
      constructor
      · intro hx
        refine ⟨a.val⁻¹ * x, ?_, mul_inv_cancel_left₀ a.ne_zero x⟩
        rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr a.ne_zero), mul_one]
        exact hx
      · rintro ⟨y, hy, rfl⟩
        change ‖a.val * y‖ ≤ ‖a.val‖
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) hy
    rw [hdual_img, Measure.real_def, Place.dx_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hmc_pos.le, Measure.real_def]
  have hmc_eq : (Place.fin w).moduleCharacter a = ((Place.fin w).dx.real (closedBall 0 1)) ^ (-2 : ℝ) := by
    have h1 := Place.dx_dualBall w
    rw [hscale] at h1
    have h2 : (Place.fin w).moduleCharacter a * ((Place.fin w).dx.real (closedBall 0 1)) ^ 2 = 1 := by
      linarith [show (Place.fin w).dx.real (closedBall 0 1) *
          ((Place.fin w).moduleCharacter a * (Place.fin w).dx.real (closedBall 0 1)) =
          (Place.fin w).moduleCharacter a * ((Place.fin w).dx.real (closedBall 0 1)) ^ 2 by ring]
    rw [Real.rpow_neg hdx_pos.le, Real.rpow_two]
    exact eq_inv_of_mul_eq_one_left h2
  have htwist : (1 : Hecke K).localTwist (Place.fin w) s a =
      (((Place.fin w).moduleCharacter a : ℝ) : ℂ) ^ s := by
    rw [Hecke.localTwist_apply]
    simp
  rw [htwist, ← mul_assoc]
  congr 1
  rw [hmc_eq, ← Complex.cpow_mul_ofReal_nonneg hdx_pos.le]
  have h1 : (((Place.fin w).dx.real (closedBall 0 1) : ℂ)) =
      (((Place.fin w).dx.real (closedBall 0 1) : ℂ)) ^ (1 : ℂ) := (Complex.cpow_one _).symm
  conv_lhs => arg 1; rw [h1]
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hdx_pos.ne')]
  congr 1
  push_cast
  ring

/-- Global ratio between `Z (hat standard) 1 s` and `Z standard 1 s` for `1 < s.re`. -/
lemma Z_hat_standard_eq {s : ℂ} (hs : 1 < s.re) :
    Thesis.Z (Thesis.hat (1 : Hecke K).standard) 1 s =
      ((((|(NumberField.discr K : ℝ)| : ℝ) : ℂ)) ^ (s - 1 / 2)) *
        Thesis.Z (1 : Hecke K).standard 1 s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hprod1 := (1 : Hecke K).test_standard.Z_hasProd (ψ := 1) hs
  have hprod2 := (1 : Hecke K).test_standard.hat.Z_hasProd (ψ := 1) hs
  let factor : Place K → ℂ := fun v => match v with
    | .inf _ => 1
    | .fin w => (((Place.fin w).dx.real (closedBall 0 1) : ℂ) ^ (1 - 2 * s))
  have hfin_bad : ({w : FinPlace K | (Place.fin w).dx (closedBall 0 1) ≠ 1}).Finite :=
    Filter.eventually_cofinite.mp (Place.eventually_dx (K := K))
  let S : Finset (Place K) := hfin_bad.toFinset.image Place.fin
  have hfac_one : ∀ v : Place K, v ∉ S → factor v = 1 := by
    intro v hv
    cases v with
    | inf _ => rfl
    | fin w =>
      have hw : (Place.fin w).dx (closedBall 0 1) = 1 := by
        by_contra hne
        exact hv (Finset.mem_image_of_mem _ (hfin_bad.mem_toFinset.mpr hne))
      simp [factor, Measure.real_def, hw]
  have hprod_fac : HasProd factor (∏ v ∈ S, factor v) :=
    hasProd_prod_of_ne_finset_one hfac_one
  have hprod_eq : HasProd (fun v => (1 : Hecke K).localZeta v (Thesis.hat (1 : Hecke K).standard v) s)
      ((∏ v ∈ S, factor v) * Thesis.Z (1 : Hecke K).standard 1 s) := by
    convert hprod_fac.mul hprod1 using 1
    funext v
    cases v with
    | inf w =>
      simp only [factor, one_mul, hat_standard_inf K w]
    | fin w =>
      exact localZeta_hat_standard_fin K w hs0
  have hZeq := hprod2.unique hprod_eq
  rw [hZeq]
  congr 1
  -- Evaluate `∏ v ∈ S, factor v = |discr K|^(s - 1/2)`.
  have hprod_S : ∏ v ∈ S, factor v =
      ∏ w ∈ hfin_bad.toFinset, (((Place.fin w).dx.real (closedBall 0 1) : ℂ) ^ (1 - 2 * s)) := by
    rw [Finset.prod_image (fun _ _ _ _ h => Place.fin.inj h)]
  rw [hprod_S]
  have hdx_pos (w : FinPlace K) : 0 < (Place.fin w).dx.real (closedBall 0 1) := by
    have h1 := Place.dx_dualBall w
    have hnn : 0 ≤ (Place.fin w).dx.real (closedBall 0 1) := measureReal_nonneg
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, zero_mul] at h1; norm_num at h1
    · exact hpos
  have hprod_cpow : ∀ (T : Finset (FinPlace K)),
      (∏ w ∈ T, (((Place.fin w).dx.real (closedBall 0 1) : ℂ) ^ (1 - 2 * s))) =
        ((∏ w ∈ T, (Place.fin w).dx.real (closedBall 0 1) : ℝ) : ℂ) ^ (1 - 2 * s) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert w T hw ih =>
      rw [Finset.prod_insert hw, ih, Finset.prod_insert hw, Complex.ofReal_mul]
      rw [Complex.mul_cpow_ofReal_nonneg (hdx_pos w).le (Finset.prod_nonneg fun u _ => (hdx_pos u).le)]
  rw [hprod_cpow]
  have hfp : ∏ w ∈ hfin_bad.toFinset, (Place.fin w).dx.real (closedBall 0 1) =
      (Real.sqrt |(NumberField.discr K : ℝ)|)⁻¹ := by
    rw [← finDx_prod_eq_inv_sqrt_discr K]
    symm
    refine finprod_eq_prod_of_mulSupport_subset _ fun w hw => ?_
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro h
    exact hw (by dsimp only; rw [Measure.real_def, h, ENNReal.toReal_one])
  rw [hfp]
  have hd_pos : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hsq : ((Real.sqrt |(NumberField.discr K : ℝ)|)⁻¹ : ℝ) =
      |(NumberField.discr K : ℝ)| ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hd_pos.le]
  rw [hsq, ← Complex.cpow_mul_ofReal_nonneg hd_pos.le]
  congr 1
  push_cast
  ring

/-- Exact norm identity for Tate's zeta integral on the line `Re(s) = -1/2`. -/
theorem norm_Z_standard_neg_half (t : ℝ) :
    ‖Thesis.Z (1 : Hecke K).standard 1 (⟨-1 / 2, t⟩ : ℂ)‖ =
      |(NumberField.discr K : ℝ)| * ‖Thesis.Z (1 : Hecke K).standard 1 (⟨3 / 2, -t⟩ : ℂ)‖ := by
  have hfe := (1 : Hecke K).test_standard.Z_fe (ψ := 1) (⟨-1 / 2, t⟩ : ℂ)
  have h1sub : (1 : ℂ) - (⟨-1 / 2, t⟩ : ℂ) = (⟨3 / 2, -t⟩ : ℂ) := by
    apply Complex.ext
    · simp; norm_num
    · simp
  rw [hfe, inv_one, h1sub, Z_hat_standard_eq K (by simp; norm_num : (1 : ℝ) < (⟨3 / 2, -t⟩ : ℂ).re),
    norm_mul]
  have hd_pos : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hd_pos,
    show ((⟨3 / 2, -t⟩ : ℂ) - 1 / 2).re = 1 by simp; norm_num, Real.rpow_one]

/-- Zero-Stirling exact Gamma ratio bound at `s = -1/2 + I * t`. -/
lemma norm_gammaFactor_ratio_neg_half (w : InfinitePlace K) (t : ℝ) :
    ‖(1 : Hecke K).gammaFactor w (⟨3 / 2, -t⟩ : ℂ)‖ /
      ‖(1 : Hecke K).gammaFactor w (⟨-1 / 2, t⟩ : ℂ)‖ ≤ (1 + |t|) ^ w.mult := by
  have hgamma_conj (z : ℂ) : ‖Complex.Gamma (starRingEnd ℂ z)‖ = ‖Complex.Gamma z‖ := by
    rw [Complex.Gamma_conj, Complex.norm_conj]
  by_cases hw : w.IsReal
  · have hmult : w.mult = 1 := by simp [InfinitePlace.mult, hw]
    rw [hmult, pow_one]
    simp only [Hecke.gammaFactor, hw, ite_true, Hecke.parityBit_one, Nat.cast_zero, add_zero,
      Complex.Gammaℝ_def, norm_mul]
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hpi1 : ‖(Real.pi : ℂ) ^ (-(⟨3 / 2, -t⟩ : ℂ) / 2)‖ = Real.pi ^ (-(3 / 4 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpi]
      congr 1; simp; norm_num
    have hpi2 : ‖(Real.pi : ℂ) ^ (-(⟨-1 / 2, t⟩ : ℂ) / 2)‖ = Real.pi ^ (1 / 4 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpi]
      congr 1; simp; norm_num
    rw [hpi1, hpi2]
    have hshift : (⟨3 / 2, -t⟩ : ℂ) / 2 = starRingEnd ℂ ((⟨-1 / 2, t⟩ : ℂ) / 2) + 1 := by
      rw [map_div₀, map_ofNat]
      apply Complex.ext <;> simp <;> ring
    have hne : starRingEnd ℂ ((⟨-1 / 2, t⟩ : ℂ) / 2) ≠ 0 := by
      intro h0
      rw [map_div₀, map_ofNat] at h0
      have := congrArg Complex.re h0
      simp at this
    rw [hshift, Complex.Gamma_add_one _ hne, norm_mul, hgamma_conj]
    have hg_ne : ‖Complex.Gamma ((⟨-1 / 2, t⟩ : ℂ) / 2)‖ ≠ 0 := by
      apply norm_ne_zero_iff.mpr
      apply Complex.Gamma_ne_zero
      intro m hm
      have hre := congrArg Complex.re hm
      simp at hre
      rcases m with _ | m
      · simp at hre
      · push_cast at hre; linarith
    have hpi_ratio : Real.pi ^ (-(3 / 4 : ℝ)) / Real.pi ^ (1 / 4 : ℝ) = Real.pi⁻¹ := by
      rw [← Real.rpow_sub hpi, show -(3 / 4 : ℝ) - 1 / 4 = -1 by norm_num, Real.rpow_neg_one]
    have hdiv : Real.pi ^ (-(3 / 4 : ℝ)) * (‖starRingEnd ℂ ((⟨-1 / 2, t⟩ : ℂ) / 2)‖ *
        ‖Complex.Gamma ((⟨-1 / 2, t⟩ : ℂ) / 2)‖) /
        (Real.pi ^ (1 / 4 : ℝ) * ‖Complex.Gamma ((⟨-1 / 2, t⟩ : ℂ) / 2)‖) =
        Real.pi⁻¹ * ‖(⟨-1 / 2, t⟩ : ℂ) / 2‖ := by
      rw [Complex.norm_conj, ← hpi_ratio]
      calc
        Real.pi ^ (-(3 / 4 : ℝ)) * (‖(⟨-1 / 2, t⟩ : ℂ) / 2‖ * ‖Complex.Gamma ((⟨-1 / 2, t⟩ : ℂ) / 2)‖) /
            (Real.pi ^ (1 / 4 : ℝ) * ‖Complex.Gamma ((⟨-1 / 2, t⟩ : ℂ) / 2)‖)
          = (Real.pi ^ (-(3 / 4 : ℝ)) / Real.pi ^ (1 / 4 : ℝ)) *
              (‖(⟨-1 / 2, t⟩ : ℂ) / 2‖ * ‖Complex.Gamma ((⟨-1 / 2, t⟩ : ℂ) / 2)‖ /
                ‖Complex.Gamma ((⟨-1 / 2, t⟩ : ℂ) / 2)‖) := by ring
        _ = Real.pi ^ (-(3 / 4 : ℝ)) / Real.pi ^ (1 / 4 : ℝ) * ‖(⟨-1 / 2, t⟩ : ℂ) / 2‖ := by
            rw [mul_div_cancel_right₀ _ hg_ne]
    rw [hdiv]
    have hnorm_le : ‖(⟨-1 / 2, t⟩ : ℂ) / 2‖ ≤ 1 + |t| := by
      have h1 : ‖(⟨-1 / 2, t⟩ : ℂ)‖ ≤ |-1 / 2| + |t| := Complex.norm_le_abs_re_add_abs_im _
      rw [norm_div, Complex.norm_ofNat]
      norm_num at h1
      linarith [abs_nonneg t]
    have hpi_inv : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    nlinarith [norm_nonneg ((⟨-1 / 2, t⟩ : ℂ) / 2)]
  · have hmult : w.mult = 2 := by simp [InfinitePlace.mult, hw]
    rw [hmult]
    simp only [Hecke.gammaFactor, hw, ite_false, Complex.Gammaℂ_def, norm_mul]
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h2 : (‖(Real.pi : ℂ)‖ * (‖(2 : ℂ)‖ * ‖(2 * (Real.pi : ℂ)) ^ (-(⟨3 / 2, -t⟩ : ℂ))‖ *
        ‖Complex.Gamma (⟨3 / 2, -t⟩ : ℂ)‖)) /
        (‖(Real.pi : ℂ)‖ * (‖(2 : ℂ)‖ * ‖(2 * (Real.pi : ℂ)) ^ (-(⟨-1 / 2, t⟩ : ℂ))‖ *
        ‖Complex.Gamma (⟨-1 / 2, t⟩ : ℂ)‖)) =
        ((2 * Real.pi) ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) ^ (1 / 2 : ℝ)) *
          (‖Complex.Gamma (⟨3 / 2, -t⟩ : ℂ)‖ / ‖Complex.Gamma (⟨-1 / 2, t⟩ : ℂ)‖) := by
      have hp1 : ‖(2 * (Real.pi : ℂ)) ^ (-(⟨3 / 2, -t⟩ : ℂ))‖ = (2 * Real.pi) ^ (-(3 / 2 : ℝ)) := by
        rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos h2pi]
        simp
      have hp2 : ‖(2 * (Real.pi : ℂ)) ^ (-(⟨-1 / 2, t⟩ : ℂ))‖ = (2 * Real.pi) ^ (1 / 2 : ℝ) := by
        rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos h2pi]
        congr 1; simp; norm_num
      rw [hp1, hp2]
      have hne1 : ‖(Real.pi : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hne2 : ‖(2 : ℂ)‖ ≠ 0 := by norm_num
      field_simp [hne1, hne2]
    rw [h2]
    have hshift1 : (⟨3 / 2, -t⟩ : ℂ) = (⟨1 / 2, -t⟩ : ℂ) + 1 := by
      apply Complex.ext <;> simp <;> norm_num
    have hshift2 : (⟨1 / 2, -t⟩ : ℂ) = starRingEnd ℂ (⟨-1 / 2, t⟩ : ℂ) + 1 := by
      apply Complex.ext <;> simp <;> norm_num
    have hne1 : (⟨1 / 2, -t⟩ : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    have hne2 : starRingEnd ℂ (⟨-1 / 2, t⟩ : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    rw [hshift1, Complex.Gamma_add_one _ hne1, hshift2, Complex.Gamma_add_one _ hne2,
      norm_mul, norm_mul, hgamma_conj]
    have hg_ne : ‖Complex.Gamma (⟨-1 / 2, t⟩ : ℂ)‖ ≠ 0 := by
      apply norm_ne_zero_iff.mpr
      apply Complex.Gamma_ne_zero
      intro m hm
      have hre := congrArg Complex.re hm
      simp at hre
      rcases m with _ | m
      · simp at hre
      · push_cast at hre; linarith
    have hmul_div : ‖starRingEnd ℂ (⟨-1 / 2, t⟩ : ℂ) + 1‖ *
        (‖starRingEnd ℂ (⟨-1 / 2, t⟩ : ℂ)‖ * ‖Complex.Gamma (⟨-1 / 2, t⟩ : ℂ)‖) /
        ‖Complex.Gamma (⟨-1 / 2, t⟩ : ℂ)‖ =
        ‖(⟨1 / 2, -t⟩ : ℂ)‖ * ‖(⟨-1 / 2, t⟩ : ℂ)‖ := by
      rw [← hshift2, Complex.norm_conj, ← mul_assoc, mul_div_cancel_right₀ _ hg_ne]
    rw [hmul_div]
    have hpi_ratio : (2 * Real.pi) ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) ^ (1 / 2 : ℝ) ≤ 1 := by
      rw [← Real.rpow_sub h2pi, show -(3 / 2 : ℝ) - 1 / 2 = -2 by norm_num,
        Real.rpow_neg h2pi.le, Real.rpow_two]
      exact inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
    have hb1 : ‖(⟨1 / 2, -t⟩ : ℂ)‖ ≤ 1 + |t| := by
      have h := Complex.norm_le_abs_re_add_abs_im (⟨1 / 2, -t⟩ : ℂ)
      simp at h; linarith
    have hb2 : ‖(⟨-1 / 2, t⟩ : ℂ)‖ ≤ 1 + |t| := by
      have h := Complex.norm_le_abs_re_add_abs_im (⟨-1 / 2, t⟩ : ℂ)
      simp at h; linarith
    have hprod_le : ‖(⟨1 / 2, -t⟩ : ℂ)‖ * ‖(⟨-1 / 2, t⟩ : ℂ)‖ ≤ (1 + |t|) ^ 2 := by
      rw [sq]
      exact mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
    exact (mul_le_of_le_one_left (by positivity) hpi_ratio).trans hprod_le

/-- Product of Gamma ratios over all infinite places is bounded by `(1 + |t|)^n`. -/
theorem norm_invArch_ratio_neg_half (t : ℝ) :
    ‖(1 : Hecke K).invArch (⟨-1 / 2, t⟩ : ℂ) / (1 : Hecke K).invArch (⟨3 / 2, -t⟩ : ℂ)‖ ≤
      (1 + |t|) ^ Module.finrank ℚ K := by
  unfold Hecke.invArch
  rw [norm_div, norm_prod, norm_prod, ← Finset.prod_div_distrib]
  have hterm (w : InfinitePlace K) :
      ‖((1 : Hecke K).gammaFactor w (⟨-1 / 2, t⟩ : ℂ))⁻¹‖ /
        ‖((1 : Hecke K).gammaFactor w (⟨3 / 2, -t⟩ : ℂ))⁻¹‖ =
      ‖(1 : Hecke K).gammaFactor w (⟨3 / 2, -t⟩ : ℂ)‖ /
        ‖(1 : Hecke K).gammaFactor w (⟨-1 / 2, t⟩ : ℂ)‖ := by
    simp only [norm_inv]
    rw [div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
  simp_rw [hterm]
  calc
    ∏ w : InfinitePlace K, ‖(1 : Hecke K).gammaFactor w (⟨3 / 2, -t⟩ : ℂ)‖ /
        ‖(1 : Hecke K).gammaFactor w (⟨-1 / 2, t⟩ : ℂ)‖
      ≤ ∏ w : InfinitePlace K, (1 + |t|) ^ w.mult := by
        gcongr with w _
        exact norm_gammaFactor_ratio_neg_half K w t
    _ = (1 + |t|) ^ (∑ w : InfinitePlace K, w.mult) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ = (1 + |t|) ^ Module.finrank ℚ K := by
        rw [InfinitePlace.sum_mult_eq]

end FunctionalEq

end Beal55Split
