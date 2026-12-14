import Mathlib
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.BruijnPrimeAverages
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.BruijnPrimeIntervals

-- Adapted from Conjectures.Goldbach.DeBruijn1951DickmanSmoothAsymptotic.PrimeMeasure.
-- Apache-2.0. Local module and namespace names keep the Dickman proof separate
-- from the declarations used in the short-interval variance estimate.

-- Adapted from OpenAI, openai/math, revision 231fff3d84657fd4e36282e32c099d048bbe6b68, Apache-2.0.
-- Ported to the 4.36 toolchain.

-- PrimeLogMeasure
section
namespace OAI

namespace SlimDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

noncomputable def finiteDirac (t : ℝ) : FiniteMeasure ℝ :=
  ⟨Measure.dirac t, inferInstance⟩

noncomputable def primeLogMeasure (c x : ℝ) : FiniteMeasure ℝ :=
  ∑ p ∈ largePrimeSet x (x^c),
    (Real.toNNReal (1/(p : ℝ))) • finiteDirac (Real.log p/Real.log x)

open Classical in
theorem primeLogMeasure_apply (c x : ℝ) (s : Set ℝ) :
    ((primeLogMeasure c x) s : ℝ) =
      ∑ p ∈ largePrimeSet x (x^c),
        if Real.log p/Real.log x ∈ s then 1/(p : ℝ) else 0 := by
  classical
  unfold primeLogMeasure
  induction largePrimeSet x (x^c) using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    simp only [sum_insert hp, FunLike.coe_add, Pi.add_apply,
      NNReal.coe_add, smul_apply, smul_eq_mul, NNReal.coe_mul, ih]
    congr 1
    by_cases h : Real.log p/Real.log x ∈ s <;>
      simp [finiteDirac, Measure.dirac_apply, h]

theorem logPrimeLocation_mem_Ioc {x : ℝ} (hx : 1 < x) {p : ℕ}
    (hp : 0 < p) (a b : ℝ) :
    Real.log p/Real.log x ∈ Set.Ioc a b ↔ x^a < p ∧ (p : ℝ) ≤ x^b := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hlog : 0 < Real.log x := Real.log_pos hx
  rw [Set.mem_Ioc, lt_div_iff₀ hlog, div_le_iff₀ hlog]
  constructor
  · rintro ⟨ha,hb⟩
    constructor
    · apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hx0 a) hp0).mp
      simpa only [Real.log_rpow hx0, mul_comm] using ha
    · apply (Real.log_le_log_iff hp0 (Real.rpow_pos_of_pos hx0 b)).mp
      simpa only [Real.log_rpow hx0, mul_comm] using hb
  · rintro ⟨ha,hb⟩
    constructor
    · have := (Real.log_lt_log_iff (Real.rpow_pos_of_pos hx0 a) hp0).mpr ha
      simpa only [Real.log_rpow hx0, mul_comm] using this
    · have := (Real.log_le_log_iff hp0 (Real.rpow_pos_of_pos hx0 b)).mpr hb
      simpa only [Real.log_rpow hx0, mul_comm] using this

theorem primeLogMeasure_Ioc {c x a b : ℝ} (hx : 1 < x)
    (hca : c ≤ a) (hb : b ≤ 1) :
    ((primeLogMeasure c x) (Set.Ioc a b) : ℝ) =
      ∑ p ∈ largePrimeSet (x^b) (x^a), 1/(p : ℝ) := by
  classical
  rw [primeLogMeasure_apply]
  trans ∑ p ∈ (largePrimeSet x (x^c)).filter (fun p : ℕ => Real.log p/Real.log x ∈ Set.Ioc a b), 1/(p : ℝ)
  · symm
    convert sum_filter (s := largePrimeSet x (x^c)) (p := fun p : ℕ => Real.log p/Real.log x ∈ Set.Ioc a b) (f := fun p => 1/(p : ℝ)) using 1
    congr 3
    funext p
    split_ifs <;> rfl
  apply sum_congr
  · ext p
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hcb : x^c ≤ x^a := Real.rpow_le_rpow_of_exponent_le hx.le hca
    have hbx : x^b ≤ x := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le hb
    simp only [mem_filter, largePrimeSet, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨hpN,hp⟩,hpc⟩,hloc⟩
      obtain ⟨hpa,hpb⟩ := (logPrimeLocation_mem_Ioc hx hp.pos a b).mp hloc
      exact ⟨⟨Nat.le_floor hpb,hp⟩,hpa⟩
    · rintro ⟨⟨hpN,hp⟩,hpa⟩
      have hpb : (p : ℝ) ≤ x^b := (Nat.le_floor_iff (Real.rpow_nonneg hx0.le b)).mp hpN
      exact ⟨⟨⟨Nat.le_floor (hpb.trans hbx),hp⟩,hcb.trans_lt hpa⟩,
        (logPrimeLocation_mem_Ioc hx hp.pos a b).mpr ⟨hpa,hpb⟩⟩
  · intros; rfl

theorem primeLogMeasure_interval_tendsto {c a b : ℝ}
    (ha : 0 < a) (hca : c ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun x => ((primeLogMeasure c x) (Set.Ioc a b) : ℝ))
      atTop (𝓝 (Real.log b-Real.log a)) := by
  apply (prime_power_interval_tendsto ha hab).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (primeLogMeasure_Ioc hx hca hb).symm

noncomputable def logIntervalVolume (c : ℝ) : FiniteMeasure ℝ :=
  ⟨volume.restrict (Set.Ioc (Real.log c) 0), inferInstance⟩

noncomputable def logarithmicPrimeMeasure (c : ℝ) : FiniteMeasure ℝ :=
  (logIntervalVolume c).map Real.exp

theorem logarithmicPrimeMeasure_Ioc {c a b : ℝ}
    (hc : 0 < c) (hca : c ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ((logarithmicPrimeMeasure c) (Set.Ioc a b) : ℝ) = Real.log b-Real.log a := by
  have ha : 0 < a := hc.trans_le hca
  have hb0 : 0 < b := ha.trans_le hab
  have hpre : Real.exp ⁻¹' Set.Ioc a b = Set.Ioc (Real.log a) (Real.log b) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioc, ← Real.log_lt_iff_lt_exp ha,
      ← Real.le_log_iff_exp_le hb0]
  have hsub : Set.Ioc (Real.log a) (Real.log b) ⊆ Set.Ioc (Real.log c) 0 := by
    intro t ht
    exact ⟨(Real.log_le_log hc hca).trans_lt ht.1,
      ht.2.trans (Real.log_nonpos hb0.le hb)⟩
  rw [logarithmicPrimeMeasure, FiniteMeasure.map_apply _ Real.measurable_exp measurableSet_Ioc,
    hpre, logIntervalVolume, FiniteMeasure.mk_apply, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr hsub, Real.volume_Ioc]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha hab))

end SlimDickman

end OAI
end

-- PrimeMeasureSupport
section
namespace OAI

namespace SlimDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem primeLogMeasure_support (c : ℝ) {x : ℝ} (hx : 1 < x) :
    primeLogMeasure c x (Set.Ioc c 1)ᶜ = 0 := by
  apply NNReal.coe_injective
  rw [primeLogMeasure_apply, NNReal.coe_zero]
  apply sum_eq_zero
  intro p hp
  obtain ⟨hpm,hpc⟩ := mem_filter.mp hp
  obtain ⟨hpN,hp⟩ := Nat.mem_primesLE.mp hpm
  have hpx : (p : ℝ) ≤ x := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hpN
  have hloc := (logPrimeLocation_mem_Ioc hx hp.pos c 1).mpr
    (show x^c < p ∧ (p : ℝ) ≤ x^1 by simpa using And.intro hpc hpx)
  exact ite_eq_right (by simpa only [Set.mem_compl_iff, not_not] using hloc)

theorem finiteMeasure_inter_of_support (μ : FiniteMeasure ℝ) {s : Set ℝ}
    (hμ : μ sᶜ = 0) {t : Set ℝ} (ht : MeasurableSet t) : μ (t ∩ s) = μ t := by
  have hnull : (μ : Measure ℝ) sᶜ = 0 := (μ.null_iff_toMeasure_null _).mp hμ
  have hr : (μ : Measure ℝ).restrict s = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    convert hnull using 1
  apply (ENNReal.coe_inj).mp
  simp only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [← Measure.restrict_apply ht, hr]

theorem finiteMeasure_Ioc_clip (μ : FiniteMeasure ℝ) {c : ℝ}
    (hμ : μ (Set.Ioc c 1)ᶜ = 0) (a b : ℝ) :
    μ (Set.Ioc a b) = μ (Set.Ioc (max a c) (min b 1)) := by
  rw [← Set.Ioc_inter_Ioc]
  exact (finiteMeasure_inter_of_support μ hμ measurableSet_Ioc).symm

theorem primeLogMeasure_mass (c x : ℝ) :
    ((primeLogMeasure c x).mass : ℝ) = ∑ p ∈ largePrimeSet x (x^c), 1/(p : ℝ) := by
  rw [FiniteMeasure.mass, primeLogMeasure_apply]
  simp

theorem logarithmicPrimeMeasure_support {c : ℝ} (hc : 0 < c) :
    logarithmicPrimeMeasure c (Set.Ioc c 1)ᶜ = 0 := by
  rw [logarithmicPrimeMeasure,
    FiniteMeasure.map_apply _ Real.measurable_exp measurableSet_Ioc.compl,
    logIntervalVolume, FiniteMeasure.mk_apply,
    Measure.restrict_apply (Real.measurable_exp measurableSet_Ioc.compl)]
  have he : (Real.exp ⁻¹' (Set.Ioc c 1)ᶜ) ∩ Set.Ioc (Real.log c) 0 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro t ⟨ht,htc,ht0⟩
    apply ht
    change c < Real.exp t ∧ Real.exp t ≤ 1
    exact ⟨(Real.log_lt_iff_lt_exp hc).mp htc, by simpa using Real.exp_le_exp.mpr ht0⟩
  rw [he]
  simp

theorem logarithmicPrimeMeasure_mass {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ((logarithmicPrimeMeasure c).mass : ℝ) = -Real.log c := by
  have he := finiteMeasure_inter_of_support (logarithmicPrimeMeasure c)
    (logarithmicPrimeMeasure_support hc) MeasurableSet.univ
  simp only [Set.univ_inter] at he
  rw [FiniteMeasure.mass, ← he,
    logarithmicPrimeMeasure_Ioc hc le_rfl hc1 le_rfl, Real.log_one, zero_sub]

theorem primeLogMeasure_mass_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun x => ((primeLogMeasure c x).mass : ℝ)) atTop
      (𝓝 ((logarithmicPrimeMeasure c).mass : ℝ)) := by
  rw [logarithmicPrimeMeasure_mass hc hc1]
  apply (largePrimeSet_reciprocal_tendsto primeReciprocalMertensInput hc hc1).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (primeLogMeasure_mass c x).symm

theorem primeLogMeasure_all_intervals_tendsto {c : ℝ} (hc : 0 < c)
    (a b : ℝ) :
    Tendsto (fun x => ((primeLogMeasure c x) (Set.Ioc a b) : ℝ)) atTop
      (𝓝 ((logarithmicPrimeMeasure c) (Set.Ioc a b) : ℝ)) := by
  have he : (fun x => ((primeLogMeasure c x) (Set.Ioc a b) : ℝ)) =ᶠ[atTop]
      (fun x => ((primeLogMeasure c x) (Set.Ioc (max a c) (min b 1)) : ℝ)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact congrArg ((↑) : ℝ≥0 → ℝ)
      (finiteMeasure_Ioc_clip _ (primeLogMeasure_support c hx) a b)
  rw [finiteMeasure_Ioc_clip _ (logarithmicPrimeMeasure_support hc) a b]
  by_cases hab : max a c ≤ min b 1
  · rw [logarithmicPrimeMeasure_Ioc hc (le_max_right _ _) hab (min_le_right _ _)]
    exact (primeLogMeasure_interval_tendsto (hc.trans_le (le_max_right _ _))
      (le_max_right _ _) hab (min_le_right _ _)).congr' he.symm
  · have hempty : Set.Ioc (max a c) (min b 1) = ∅ := Set.Ioc_eq_empty_of_le (le_of_not_ge hab)
    have ht : Tendsto (fun x => ((primeLogMeasure c x) (Set.Ioc (max a c) (min b 1)) : ℝ))
        atTop (𝓝 ((logarithmicPrimeMeasure c) (Set.Ioc (max a c) (min b 1)) : ℝ)) := by
      simp only [hempty, FiniteMeasure.coeFn_def, measure_empty, ENNReal.toNNReal_zero, NNReal.coe_zero]
      exact tendsto_const_nhds
    exact ht.congr' he.symm

end SlimDickman

end OAI
end

-- PrimeMeasureWeak
section
namespace OAI

namespace SlimDickman
open Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem finiteMeasure_tendsto_of_Ioc {μ : ℝ → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ}
    (hν : ν ≠ 0)
    (hm : Tendsto (fun x => (μ x).mass) atTop (𝓝 ν.mass))
    (hi : ∀ a b : ℝ, Tendsto (fun x => μ x (Set.Ioc a b)) atTop (𝓝 (ν (Set.Ioc a b)))) :
    Tendsto μ atTop (𝓝 ν) := by
  have hm0 : ν.mass ≠ 0 := ν.mass_ne_zero_iff.mpr hν
  have hnz : ∀ᶠ x in atTop, μ x ≠ 0 := by
    filter_upwards [hm.eventually (eventually_ne_nhds hm0)] with x hx
    exact (μ x).mass_ne_zero_iff.mp hx
  have hn : Tendsto (fun x => (μ x).normalize) atTop (𝓝 ν.normalize) := by
    apply (isPiSystem_Ioc (id : ℝ → ℝ) (id : ℝ → ℝ)).tendsto_probabilityMeasure_of_tendsto_of_mem
    · rintro s ⟨a,b,hab,rfl⟩
      exact measurableSet_Ioc
    · intro u hu x hx
      obtain ⟨a,b,hx',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds hx)
      let b' := (x+b)/2
      have hxb : x < b' := by dsimp [b']; linarith [hx'.2]
      have hbb : b' < b := by dsimp [b']; linarith [hx'.2]
      refine ⟨Set.Ioc a b', ⟨a,b',hx'.1.trans hxb,rfl⟩, Ioc_mem_nhds hx'.1 hxb, ?_⟩
      intro y hy
      exact hsub ⟨hy.1,hy.2.trans_lt hbb⟩
    · rintro s ⟨a,b,hab,rfl⟩
      have ht := (hm.inv₀ hm0).mul (hi a b)
      rw [← ν.normalize_eq_of_ne_zero hν] at ht
      apply ht.congr'
      filter_upwards [hnz] with x hx
      exact ((μ x).normalize_eq_of_ne_zero hx _).symm
  exact (FiniteMeasure.tendsto_normalize_iff_tendsto hν).mp ⟨hn,hm⟩

theorem primeLogMeasure_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    Tendsto (primeLogMeasure c) atTop (𝓝 (logarithmicPrimeMeasure c)) := by
  have hm0 : (logarithmicPrimeMeasure c).mass ≠ 0 := by
    intro h
    have hz := congrArg ((↑) : ℝ≥0 → ℝ) h
    rw [logarithmicPrimeMeasure_mass hc hc1.le, NNReal.coe_zero] at hz
    have : Real.log c < 0 := Real.log_neg hc hc1
    linarith
  apply finiteMeasure_tendsto_of_Ioc ((logarithmicPrimeMeasure c).mass_ne_zero_iff.mp hm0)
  · exact NNReal.tendsto_coe.mp (primeLogMeasure_mass_tendsto hc hc1.le)
  · intro a b
    exact NNReal.tendsto_coe.mp (primeLogMeasure_all_intervals_tendsto hc a b)

end SlimDickman

end OAI
end

-- PrimeProductMeasure
section
namespace OAI

namespace SlimDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem finiteMeasure_pi_mass_normalize {ι : Type*} [Fintype ι]
    (μ : ι → FiniteMeasure ℝ) :
    FiniteMeasure.pi μ = (∏ i, (μ i).mass) •
      (ProbabilityMeasure.pi (fun i => (μ i).normalize)).toFiniteMeasure := by
  apply FiniteMeasure.toMeasure_injective
  apply Measure.pi_eq
  intro s hs
  have he : (∏ i, (μ i).mass) * (∏ i, (μ i).normalize (s i)) = ∏ i, μ i (s i) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => ((μ i).self_eq_mass_mul_normalize (s i)).symm)
  simp only [FiniteMeasure.toMeasure_smul, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    ProbabilityMeasure.toMeasure_pi, Measure.coe_nnreal_smul_apply, Measure.pi_pi,
    ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact_mod_cast he

theorem primeLogProduct_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (h : ℕ) :
    Tendsto (fun x => FiniteMeasure.pi (fun _ : Fin h => primeLogMeasure c x)) atTop
      (𝓝 (FiniteMeasure.pi (fun _ : Fin h => logarithmicPrimeMeasure c))) := by
  have ht := primeLogMeasure_tendsto hc hc1
  have hm0 : logarithmicPrimeMeasure c ≠ 0 := by
    intro hz
    have hm := logarithmicPrimeMeasure_mass hc hc1.le
    rw [hz, FiniteMeasure.zero_mass, NNReal.coe_zero] at hm
    linarith [Real.log_neg hc hc1]
  have hn := FiniteMeasure.tendsto_normalize_of_tendsto ht hm0
  have hp : Tendsto (fun x => ProbabilityMeasure.pi (fun _ : Fin h => (primeLogMeasure c x).normalize))
      atTop (𝓝 (ProbabilityMeasure.pi (fun _ : Fin h => (logarithmicPrimeMeasure c).normalize))) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr (fun _ => hn))
  have hm := tendsto_finsetProd (univ : Finset (Fin h)) (fun _ _ => ht.mass)
  have hh := hm.smul (ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp hp)
  simpa only [Function.comp_apply, ← finiteMeasure_pi_mass_normalize] using hh

theorem finiteMeasure_set_tendsto {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω] [Nonempty Ω]
    {F : Filter ι} {μ : ι → FiniteMeasure Ω} {ν : FiniteMeasure Ω}
    (hμ : Tendsto μ F (𝓝 ν)) (hν : ν ≠ 0) {s : Set Ω}
    (hs : ν (frontier s) = 0) : Tendsto (fun x => μ x s) F (𝓝 (ν s)) := by
  have hs' : ν.normalize (frontier s) = 0 := by
    rw [ν.normalize_eq_of_ne_zero hν, hs, mul_zero]
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
    (FiniteMeasure.tendsto_normalize_of_tendsto hμ hν) hs'
  have hh := hμ.mass.mul ht
  simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using hh

end SlimDickman

end OAI
end

-- PrimeProductBoundary
section
namespace OAI

namespace SlimDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

instance logarithmicPrimeMeasure_nullSingletons (c : ℝ) :
    NullSingletonClass (logarithmicPrimeMeasure c : Measure ℝ) := by
  constructor
  intro t
  change (Measure.map Real.exp (volume.restrict (Set.Ioc (Real.log c) 0))) {t} = 0
  rw [Measure.map_apply Real.measurable_exp (measurableSet_singleton t),
    Measure.restrict_apply (Real.measurable_exp (measurableSet_singleton t))]
  apply measure_mono_null (t := {Real.log t}) _ (measure_singleton _)
  rintro y ⟨hy,_⟩
  have he : Real.exp y = t := hy
  simpa only [Real.log_exp, Set.mem_singleton_iff] using (congrArg Real.log he)

theorem pi_sum_level_null (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n : ℕ) (a : ℝ) :
    (Measure.pi (fun _ : Fin (n+1) => μ)) {t | ∑ i, t i = a} = 0 := by
  let E : Set (ℝ × (Fin n → ℝ)) := {t | t.1 + ∑ i, t.2 i = a}
  have hE : MeasurableSet E := by
    apply isClosed_eq _ continuous_const |>.measurableSet
    exact continuous_fst.add (continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).comp continuous_snd))
  have he : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0) ⁻¹' E =
      {t | ∑ i, t i = a} := by
    ext t
    change t 0 + ∑ i : Fin n, t ((0 : Fin (n+1)).succAbove i) = a ↔ ∑ i, t i = a
    rw [Fin.sum_univ_succAbove t 0]
  rw [← he, (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply_symm hE]
  have hf : ∀ t : Fin n → ℝ, (fun x : ℝ => (x,t)) ⁻¹' E = {a - ∑ i, t i} := by
    intro t
    ext x
    change x + ∑ i, t i = a ↔ x = a - ∑ i, t i
    constructor <;> intro h <;> linarith
  simp only [hf, measure_singleton, lintegral_zero]

theorem pi_sum_sublevel_null_frontier (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n : ℕ) (a : ℝ) :
    (Measure.pi (fun _ : Fin (n+1) => μ)) (frontier {t | ∑ i, t i ≤ a}) = 0 := by
  have hcont : Continuous (fun t : Fin (n+1) → ℝ => ∑ i, t i) :=
    continuous_finsetSum _ (fun i _ => continuous_apply i)
  apply measure_mono_null (t := {t | ∑ i, t i = a}) _ (pi_sum_level_null μ n a)
  intro t ht
  have hh := hcont.frontier_preimage_subset (Set.Iic a) ht
  change ∑ i, t i = a
  simpa only [frontier_Iic, Set.mem_preimage, Set.mem_singleton_iff] using hh

theorem primeLogProduct_sublevel_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (n : ℕ) (a : ℝ) :
    Tendsto (fun x => ((FiniteMeasure.pi (fun _ : Fin (n+1) => primeLogMeasure c x))
      {t | ∑ i, t i ≤ a} : ℝ)) atTop
      (𝓝 ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
        {t | ∑ i, t i ≤ a} : ℝ)) := by
  have hmass : (logarithmicPrimeMeasure c).mass ≠ 0 := by
    intro h
    have he := congrArg ((↑) : ℝ≥0 → ℝ) h
    rw [logarithmicPrimeMeasure_mass hc hc1.le, NNReal.coe_zero] at he
    linarith [Real.log_neg hc hc1]
  have hp : (FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c)) ≠ 0 := by
    apply (FiniteMeasure.mass_ne_zero_iff _).mp
    rw [FiniteMeasure.mass_pi]
    exact prod_ne_zero_iff.mpr (fun _ _ => hmass)
  apply NNReal.tendsto_coe.mpr
  apply finiteMeasure_set_tendsto (primeLogProduct_tendsto hc hc1 (n+1)) hp
  apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
  exact pi_sum_sublevel_null_frontier _ n a

end SlimDickman

end OAI
end

-- PrimeTupleDiagonals
section
namespace OAI

namespace SlimDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem pi_coordinate_diagonal_null (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {n : ℕ} (i j : Fin (n+1)) (hij : i ≠ j) :
    (Measure.pi (fun _ : Fin (n+1) => μ)) {t | t i = t j} = 0 := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let E : Set (ℝ × (Fin n → ℝ)) := {t | t.1 = t.2 k}
  have hE : MeasurableSet E := by
    have h1 : Continuous (fun t : ℝ × (Fin n → ℝ) => t.1) := continuous_fst
    have h2 : Continuous (fun t : ℝ × (Fin n → ℝ) => t.2 k) :=
      (continuous_apply k).comp continuous_snd
    exact (isClosed_eq h1 h2).measurableSet
  have he : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i) ⁻¹' E =
      {t | t i = t (i.succAbove k)} := by
    ext t
    rfl
  rw [← he, (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply_symm hE]
  have hf (t : Fin n → ℝ) : (fun x : ℝ => (x,t)) ⁻¹' E = {t k} := rfl
  simp only [hf, measure_singleton, lintegral_zero]

noncomputable def tupleDiagonal (n : ℕ) : Set (Fin n → ℝ) :=
  {t | ¬Function.Injective t}

theorem tupleDiagonal_eq_union (n : ℕ) :
    tupleDiagonal n = ⋃ i : Fin n, ⋃ j : Fin n,
      if i = j then ∅ else {t | t i = t j} := by
  classical
  ext t
  simp only [tupleDiagonal, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro ht
    obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp ht
    exact ⟨i,j,by simp [hne,hij]⟩
  · rintro ⟨i,j,ht⟩
    by_cases hij : i = j
    · simp [hij] at ht
    · simp only [hij, ite_false, Set.mem_ofPred_eq] at ht
      exact fun hinj => hij (hinj ht)

theorem tupleDiagonal_isClosed (n : ℕ) : IsClosed (tupleDiagonal n) := by
  classical
  rw [tupleDiagonal_eq_union]
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iUnion_of_finite
  intro j
  split_ifs
  · exact isClosed_empty
  · exact isClosed_eq (continuous_apply i) (continuous_apply j)

theorem pi_tupleDiagonal_null (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n : ℕ) : (Measure.pi (fun _ : Fin (n+1) => μ)) (tupleDiagonal (n+1)) = 0 := by
  classical
  rw [tupleDiagonal_eq_union]
  apply measure_iUnion_null
  intro i
  apply measure_iUnion_null
  intro j
  split_ifs with hij
  · exact measure_empty
  · exact pi_coordinate_diagonal_null μ i j hij

theorem primeLogProduct_diagonal_tendsto_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (n : ℕ) :
    Tendsto (fun x => ((FiniteMeasure.pi (fun _ : Fin (n+1) => primeLogMeasure c x))
      (tupleDiagonal (n+1)) : ℝ)) atTop (𝓝 0) := by
  have hm0 : (logarithmicPrimeMeasure c).mass ≠ 0 := by
    intro h
    have he := congrArg ((↑) : ℝ≥0 → ℝ) h
    rw [logarithmicPrimeMeasure_mass hc hc1.le, NNReal.coe_zero] at he
    linarith [Real.log_neg hc hc1]
  have hne : (FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c)) ≠ 0 := by
    apply (FiniteMeasure.mass_ne_zero_iff _).mp
    rw [FiniteMeasure.mass_pi]
    exact prod_ne_zero_iff.mpr (fun _ _ => hm0)
  have hnull : (FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
      (tupleDiagonal (n+1)) = 0 := by
    apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
    exact pi_tupleDiagonal_null _ n
  have hfront : (FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
      (frontier (tupleDiagonal (n+1))) = 0 := by
    apply le_antisymm _ bot_le
    exact (FiniteMeasure.apply_mono _ (frontier_subset_iff_isClosed.mpr (tupleDiagonal_isClosed _))).trans_eq hnull
  have ht := NNReal.tendsto_coe.mpr (finiteMeasure_set_tendsto
    (primeLogProduct_tendsto hc hc1 (n+1)) hne hfront)
  simpa only [hnull,NNReal.coe_zero] using ht

end SlimDickman

end OAI
end

-- AtomicProductMeasure
section
namespace OAI

namespace SlimDickman
open Finset MeasureTheory
open scoped NNReal ENNReal

noncomputable def finitePointMeasure {Ω : Type*} [MeasurableSpace Ω] (t : Ω) : FiniteMeasure Ω :=
  ⟨Measure.dirac t, inferInstance⟩

open Classical in
theorem finitePointMeasure_apply {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (t : Ω) (s : Set Ω) : finitePointMeasure t s = if t ∈ s then 1 else 0 := by
  by_cases h : t ∈ s <;> simp [finitePointMeasure, Measure.dirac_apply, h]

theorem finiteMeasure_sum_apply {Ω β : Type*} [MeasurableSpace Ω]
    (P : Finset β) (μ : β → FiniteMeasure Ω) (s : Set Ω) :
    (∑ p ∈ P, μ p) s = ∑ p ∈ P, μ p s := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih => simp only [sum_insert hp, FunLike.coe_add, Pi.add_apply, ih]

noncomputable def finiteAtomicMeasure (P : Finset ℕ) (w : ℕ → ℝ≥0) (f : ℕ → ℝ) : FiniteMeasure ℝ :=
  ∑ p ∈ P, w p • finitePointMeasure (f p)

noncomputable def atomicTupleMeasure (P : Finset ℕ) (w : ℕ → ℝ≥0) (f : ℕ → ℝ) (h : ℕ) :
    FiniteMeasure (Fin h → ℝ) :=
  ∑ v ∈ Fintype.piFinset (fun _ : Fin h => P),
    (∏ i, w (v i)) • finitePointMeasure (fun i => f (v i))

open Classical in
theorem finiteAtomicMeasure_apply (P : Finset ℕ) (w : ℕ → ℝ≥0) (f : ℕ → ℝ) (s : Set ℝ) :
    finiteAtomicMeasure P w f s = ∑ p ∈ P, if f p ∈ s then w p else 0 := by
  rw [finiteAtomicMeasure, finiteMeasure_sum_apply]
  apply sum_congr rfl
  intro p hp
  rw [smul_apply, smul_eq_mul, finitePointMeasure_apply]
  split_ifs <;> simp

open Classical in
theorem atomicTupleMeasure_apply (P : Finset ℕ) (w : ℕ → ℝ≥0) (f : ℕ → ℝ)
    (h : ℕ) (s : Set (Fin h → ℝ)) :
    atomicTupleMeasure P w f h s = ∑ v ∈ Fintype.piFinset (fun _ : Fin h => P),
      if (fun i => f (v i)) ∈ s then ∏ i, w (v i) else 0 := by
  rw [atomicTupleMeasure, finiteMeasure_sum_apply]
  apply sum_congr rfl
  intro v hv
  rw [smul_apply, smul_eq_mul, finitePointMeasure_apply]
  split_ifs <;> simp

theorem finiteAtomicMeasure_pi (P : Finset ℕ) (w : ℕ → ℝ≥0) (f : ℕ → ℝ) (h : ℕ) :
    FiniteMeasure.pi (fun _ : Fin h => finiteAtomicMeasure P w f) = atomicTupleMeasure P w f h := by
  classical
  apply FiniteMeasure.toMeasure_injective
  apply Measure.pi_eq
  intro s hs
  have he : atomicTupleMeasure P w f h (Set.pi Set.univ s) =
      ∏ i, finiteAtomicMeasure P w f (s i) := by
    rw [atomicTupleMeasure_apply]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
    calc
      _ = ∑ v ∈ Fintype.piFinset (fun _ : Fin h => P),
          ∏ i, if f (v i) ∈ s i then w (v i) else 0 := by
        apply sum_congr rfl
        intro v hv
        rw [Fintype.prod_ite_zero]
        split_ifs <;> rfl
      _ = ∏ i : Fin h, ∑ p ∈ P, if f p ∈ s i then w p else 0 :=
        by
          symm
          rw [prod_univ_sum]
      _ = _ := by simp only [finiteAtomicMeasure_apply]
  simp only [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact_mod_cast he

end SlimDickman

end OAI
end

-- PrimeBoxBoundary
section
namespace OAI

namespace SlimDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem null_frontier_finset_inter {Ω ι : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (E : ι → Set Ω)
    (hE : ∀ i ∈ s, μ (frontier (E i)) = 0) :
    μ (frontier (⋂ i ∈ s, E i)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [mem_insert, forall_eq_or_imp] at hE
    rw [show (⋂ j ∈ insert i s, E j) = E i ∩ ⋂ j ∈ s, E j by ext x; simp]
    exact null_frontier_inter hE.1 (ih hE.2)

theorem pi_box_null_frontier (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (h : ℕ) (a b : Fin h → ℝ) :
    (Measure.pi (fun _ : Fin h => μ))
      (frontier (Set.pi Set.univ (fun i => Set.Ioc (a i) (b i)))) = 0 := by
  have hsingle (i : Fin h) : μ (frontier (Set.Ioc (a i) (b i))) = 0 := by
    by_cases hab : a i < b i
    · rw [frontier_Ioc hab]
      exact Set.Countable.measure_zero (Set.Finite.countable (Set.toFinite ({a i, b i} : Set ℝ))) μ
    · rw [Set.Ioc_eq_empty_of_le (le_of_not_gt hab)]
      simp
  have hi (i : Fin h) : (Measure.pi (fun _ : Fin h => μ))
      (frontier ((fun t : Fin h → ℝ => t i) ⁻¹' Set.Ioc (a i) (b i))) = 0 := by
    apply measure_mono_null ((continuous_apply i).frontier_preimage_subset _) _
    exact Measure.pi_eval_preimage_null _ (hsingle i)
  have he : Set.pi Set.univ (fun i => Set.Ioc (a i) (b i)) =
      ⋂ i ∈ (univ : Finset (Fin h)), (fun t : Fin h → ℝ => t i) ⁻¹' Set.Ioc (a i) (b i) := by
    ext t
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_iInter, mem_univ,
      Set.mem_preimage]
  rw [he]
  exact null_frontier_finset_inter _ _ _ (fun i _ => hi i)

noncomputable def primeBoxCutoff (h : ℕ) (a b : Fin h → ℝ) (u : ℝ) : Set (Fin h → ℝ) :=
  Set.pi Set.univ (fun i => Set.Ioc (a i) (b i)) ∩ {t | ∑ i, t i ≤ u}

theorem primeBoxCutoff_null_frontier (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n : ℕ) (a b : Fin (n+1) → ℝ) (u : ℝ) :
    (Measure.pi (fun _ : Fin (n+1) => μ)) (frontier (primeBoxCutoff (n+1) a b u)) = 0 :=
  null_frontier_inter (pi_box_null_frontier μ (n+1) a b) (pi_sum_sublevel_null_frontier μ n u)

theorem primeLogProduct_box_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (n : ℕ) (a b : Fin (n+1) → ℝ) (u : ℝ) :
    Tendsto (fun x => ((FiniteMeasure.pi (fun _ : Fin (n+1) => primeLogMeasure c x))
      (primeBoxCutoff (n+1) a b u) : ℝ)) atTop
      (𝓝 ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
        (primeBoxCutoff (n+1) a b u) : ℝ)) := by
  have hm0 : (logarithmicPrimeMeasure c).mass ≠ 0 := by
    intro h
    have he := congrArg ((↑) : ℝ≥0 → ℝ) h
    rw [logarithmicPrimeMeasure_mass hc hc1.le, NNReal.coe_zero] at he
    linarith [Real.log_neg hc hc1]
  have hne : (FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c)) ≠ 0 := by
    apply (FiniteMeasure.mass_ne_zero_iff _).mp
    rw [FiniteMeasure.mass_pi]
    exact prod_ne_zero_iff.mpr (fun _ _ => hm0)
  apply NNReal.tendsto_coe.mpr
  apply finiteMeasure_set_tendsto (primeLogProduct_tendsto hc hc1 (n+1)) hne
  apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
  exact primeBoxCutoff_null_frontier _ n a b u

end SlimDickman

end OAI
end

-- PrimeTupleIntegral
section
namespace OAI

namespace SlimDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

open Classical in
theorem primeLogProduct_apply (c x : ℝ) (h : ℕ) (s : Set (Fin h → ℝ)) :
    ((FiniteMeasure.pi (fun _ : Fin h => primeLogMeasure c x)) s : ℝ) =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin h => largePrimeSet x (x^c)),
        if (fun i => Real.log (v i)/Real.log x) ∈ s then
          ∏ i, 1/(v i : ℝ) else 0 := by
  have he : primeLogMeasure c x = finiteAtomicMeasure (largePrimeSet x (x^c))
      (fun p => Real.toNNReal (1/(p : ℝ))) (fun p => Real.log p/Real.log x) := rfl
  simp only [he, finiteAtomicMeasure_pi, atomicTupleMeasure_apply, NNReal.coe_sum]
  apply sum_congr rfl
  intro v hv
  split_ifs <;> simp

theorem logPrimeTuple_sum_le {x : ℝ} (hx : 1 < x) {h : ℕ}
    (v : Fin h → ℕ) (hv : ∀ i, 0 < v i) (u : ℝ) :
    (∑ i, Real.log (v i)/Real.log x) ≤ u ↔ (∏ i, (v i : ℝ)) ≤ x^u := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hp : ∀ i, (0 : ℝ) < v i := fun i => by exact_mod_cast hv i
  have hprod : 0 < ∏ i, (v i : ℝ) := prod_pos (fun i _ => hp i)
  rw [← sum_div, div_le_iff₀ (Real.log_pos hx)]
  rw [← Real.log_prod (fun i _ => (hp i).ne')]
  rw [← Real.log_rpow hx0, Real.log_le_log_iff hprod (Real.rpow_pos_of_pos hx0 u)]

open Classical in
theorem primeLogProduct_box_apply {c x : ℝ} (hx : 1 < x) (h : ℕ)
    (a b : Fin h → ℝ) (u : ℝ) :
    ((FiniteMeasure.pi (fun _ : Fin h => primeLogMeasure c x)) (primeBoxCutoff h a b u) : ℝ) =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin h => largePrimeSet x (x^c)),
        if (∀ i, x^(a i) < v i ∧ (v i : ℝ) ≤ x^(b i)) ∧
            (∏ i, (v i : ℝ)) ≤ x^u then ∏ i, 1/(v i : ℝ) else 0 := by
  rw [primeLogProduct_apply]
  apply sum_congr rfl
  intro v hv
  have hp : ∀ i, 0 < v i := by
    intro i
    have hvi := Fintype.mem_piFinset.mp hv i
    exact (Nat.mem_primesLE.mp (mem_filter.mp hvi).1).2.pos
  have he : (fun i => Real.log (v i)/Real.log x) ∈ primeBoxCutoff h a b u ↔
      (∀ i, x^(a i) < v i ∧ (v i : ℝ) ≤ x^(b i)) ∧
        (∏ i, (v i : ℝ)) ≤ x^u := by
    simp only [primeBoxCutoff, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_ofPred_eq, logPrimeLocation_mem_Ioc hx (hp _),
      logPrimeTuple_sum_le hx v hp u]
  rw [he]
  split_ifs <;> rfl

open Classical in
theorem reciprocalPrimeTuple_box_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (n : ℕ) (a b : Fin (n+1) → ℝ) (u : ℝ) :
    Tendsto (fun x : ℝ =>
      ∑ v ∈ Fintype.piFinset (fun _ : Fin (n+1) => largePrimeSet x (x^c)),
        if (∀ i, x^(a i) < v i ∧ (v i : ℝ) ≤ x^(b i)) ∧
            (∏ i, (v i : ℝ)) ≤ x^u then ∏ i, 1/(v i : ℝ) else 0) atTop
      (𝓝 ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
        (primeBoxCutoff (n+1) a b u) : ℝ)) := by
  apply (primeLogProduct_box_tendsto hc hc1 n a b u).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact primeLogProduct_box_apply hx (n+1) a b u

end SlimDickman

end OAI
end

-- SublevelContinuity
section
namespace OAI

namespace SlimDickman
open Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem sublevel_measure_continuousAt {Ω : Type*} [MeasurableSpace Ω]
    (μ : FiniteMeasure Ω) {R : Set Ω} (hR : MeasurableSet R)
    {f : Ω → ℝ} (hf : Measurable f) {u : ℝ}
    (hu : (μ : Measure Ω) {t | f t = u} = 0) :
    ContinuousAt (fun v : ℝ => (μ (R ∩ {t | f t ≤ v}) : ℝ)) u := by
  classical
  let g (v : ℝ) : Ω → ℝ := (R ∩ {t | f t ≤ v}).indicator 1
  have hgmeas (v : ℝ) : AEStronglyMeasurable (g v) (μ : Measure Ω) :=
    (measurable_const.indicator (hR.inter (hf measurableSet_Iic))).aestronglyMeasurable
  have hbound (v : ℝ) (t : Ω) : ‖g v t‖ ≤ 1 := by
    simp only [g, Set.indicator_apply, Pi.one_apply]
    split_ifs <;> norm_num
  have hne : ∀ᵐ t ∂(μ : Measure Ω), f t ≠ u := by
    rw [ae_iff]
    simpa only [not_not] using hu
  have hlim : ∀ᵐ t ∂(μ : Measure Ω), Tendsto (fun v => g v t) (𝓝 u) (𝓝 (g u t)) := by
    filter_upwards [hne] with t ht
    by_cases htR : t ∈ R
    · rcases lt_or_gt_of_ne ht with htu | hut
      · have he : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 u] (fun v => g v t) := by
          filter_upwards [eventually_gt_nhds htu] with v hv
          simp [g, htR, hv.le]
        simpa [g, htR, htu.le] using tendsto_const_nhds.congr' he
      · have he : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 u] (fun v => g v t) := by
          filter_upwards [eventually_lt_nhds hut] with v hv
          simp [g, htR, not_le.mpr hv]
        simpa [g, htR, not_le.mpr hut] using tendsto_const_nhds.congr' he
    · simp [g, htR]
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (μ : Measure Ω))
    (fun _ => (1 : ℝ)) (.of_forall hgmeas)
    (.of_forall (fun v => .of_forall (hbound v))) (integrable_const 1) hlim
  have he (v : ℝ) : (∫ t, g v t ∂(μ : Measure Ω)) = (μ (R ∩ {t | f t ≤ v}) : ℝ) := by
    exact integral_indicator_one (hR.inter (hf measurableSet_Iic))
  simpa only [ContinuousAt, he] using h

theorem primeBoxCutoff_measure_continuous {c : ℝ} (n : ℕ)
    (a b : Fin (n+1) → ℝ) :
    Continuous (fun u : ℝ => ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
      (primeBoxCutoff (n+1) a b u) : ℝ)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply sublevel_measure_continuousAt _ (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc))
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
  exact pi_sum_level_null _ n u

end SlimDickman

end OAI
end

-- MovingMonotoneLimit
section
namespace OAI

namespace SlimDickman
open Filter
open scoped Topology

theorem moving_monotone_tendsto {ι : Type*} {L : Filter ι}
    {F : ι → ℝ → ℝ} {G : ℝ → ℝ} {v : ι → ℝ} {u : ℝ}
    (hF : ∀ x, Monotone (F x)) (hlim : ∀ t, Tendsto (fun x => F x t) L (𝓝 (G t)))
    (hG : ContinuousAt G u) (hv : Tendsto v L (𝓝 u)) :
    Tendsto (fun x => F x (v x)) L (𝓝 (G u)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hg : ∀ᶠ t in 𝓝[<] u, a < G t :=
      nhdsWithin_le_nhds (hG.tendsto.eventually (eventually_gt_nhds ha))
    obtain ⟨t,htg,htu⟩ := (hg.and self_mem_nhdsWithin).exists
    filter_upwards [(hlim t).eventually (eventually_gt_nhds htg),
      hv.eventually (eventually_gt_nhds htu)] with x hxa hxt
    exact hxa.trans_le (hF x hxt.le)
  · intro b hb
    have hg : ∀ᶠ t in 𝓝[>] u, G t < b :=
      nhdsWithin_le_nhds (hG.tendsto.eventually (eventually_lt_nhds hb))
    obtain ⟨t,htg,hut⟩ := (hg.and self_mem_nhdsWithin).exists
    filter_upwards [(hlim t).eventually (eventually_lt_nhds htg),
      hv.eventually (eventually_lt_nhds hut)] with x hxb hxt
    exact (hF x hxt.le).trans_lt hxb

end SlimDickman

end OAI
end

-- MovingPrimeTuple
section
namespace OAI

namespace SlimDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem primeLogProduct_moving_box_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (n : ℕ) (a b : Fin (n+1) → ℝ) {v : ℝ → ℝ} {u : ℝ}
    (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun x => ((FiniteMeasure.pi (fun _ : Fin (n+1) => primeLogMeasure c x))
      (primeBoxCutoff (n+1) a b (v x)) : ℝ)) atTop
      (𝓝 ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
        (primeBoxCutoff (n+1) a b u) : ℝ)) := by
  apply moving_monotone_tendsto _ (primeLogProduct_box_tendsto hc hc1 n a b)
    (primeBoxCutoff_measure_continuous n a b).continuousAt hv
  intro x s t hst
  apply NNReal.coe_le_coe.mpr
  apply FiniteMeasure.apply_mono
  rintro y ⟨hy,hys⟩
  exact ⟨hy,hys.trans hst⟩

theorem log_scaled_ratio_tendsto {A : ℝ} (hA : 0 < A) :
    Tendsto (fun x : ℝ => Real.log (A*x)/Real.log x) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop :
    Tendsto (fun x : ℝ => Real.log A/Real.log x) atTop (𝓝 0)).const_add 1
  apply (show Tendsto (fun x : ℝ => 1+Real.log A/Real.log x) atTop (𝓝 1) by simpa using ht).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [Real.log_mul hA.ne' (zero_lt_one.trans hx).ne']
  have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  field_simp
  ring

theorem rpow_log_ratio {x y : ℝ} (hx : 1 < x) (hy : 0 < y) :
    x^(Real.log y/Real.log x) = y := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx)]
  have he : Real.log x*(Real.log y/Real.log x) = Real.log y := by
    field_simp [(Real.log_pos hx).ne']
  rw [he, Real.exp_log hy]

open Classical in
theorem reciprocalPrimeTuple_scaled_box_tendsto {c A : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hA : 0 < A) (n : ℕ) (a b : Fin (n+1) → ℝ) :
    Tendsto (fun x : ℝ =>
      ∑ v ∈ Fintype.piFinset (fun _ : Fin (n+1) => largePrimeSet x (x^c)),
        if (∀ i, x^(a i) < v i ∧ (v i : ℝ) ≤ x^(b i)) ∧
            (∏ i, (v i : ℝ)) ≤ A*x then ∏ i, 1/(v i : ℝ) else 0) atTop
      (𝓝 ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
        (primeBoxCutoff (n+1) a b 1) : ℝ)) := by
  apply (primeLogProduct_moving_box_tendsto hc hc1 n a b (log_scaled_ratio_tendsto hA)).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [primeLogProduct_box_apply hx, rpow_log_ratio hx (mul_pos hA (zero_lt_one.trans hx))]

end SlimDickman

end OAI
end

-- OrderedPrimeBoundary
section
namespace OAI

namespace SlimDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem strictMono_isOpen (n : ℕ) : IsOpen {t : Fin n → ℝ | StrictMono t} := by
  classical
  have he : {t : Fin n → ℝ | StrictMono t} =
      ⋂ i : Fin n, ⋂ j : Fin n, if i < j then {t | t i < t j} else Set.univ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro ht i j
      split_ifs with hij
      · exact ht hij
      · exact Set.mem_univ _
    · intro ht i j hij
      simpa only [hij, ite_true, Set.mem_ofPred_eq] using ht i j
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  split_ifs
  · exact isOpen_lt (continuous_apply i) (continuous_apply j)
  · exact isOpen_univ

theorem strictMono_frontier_subset (n : ℕ) :
    frontier {t : Fin n → ℝ | StrictMono t} ⊆ tupleDiagonal n := by
  have hcl : closure {t : Fin n → ℝ | StrictMono t} ⊆ {t | Monotone t} :=
    closure_minimal (fun _ ht => ht.monotone) isClosed_monotone
  intro t ht hinj
  have hm : Monotone t := hcl (frontier_subset_closure ht)
  have hs := hm.strictMono_of_injective hinj
  have hnot : t ∉ interior {t : Fin n → ℝ | StrictMono t} := ht.2
  exact hnot (by rw [(strictMono_isOpen n).interior_eq]; exact hs)

theorem orderedPrimeRegion_null_frontier (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n : ℕ) : (Measure.pi (fun _ : Fin (n+1) => μ))
      (frontier {t | StrictMono t}) = 0 :=
  measure_mono_null (strictMono_frontier_subset (n+1)) (pi_tupleDiagonal_null μ n)

noncomputable def orderedPrimeBox (h : ℕ) (a b : Fin h → ℝ) (u : ℝ) : Set (Fin h → ℝ) :=
  {t | StrictMono t} ∩ primeBoxCutoff h a b u

theorem orderedPrimeBox_null_frontier (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n : ℕ) (a b : Fin (n+1) → ℝ) (u : ℝ) :
    (Measure.pi (fun _ : Fin (n+1) => μ)) (frontier (orderedPrimeBox (n+1) a b u)) = 0 :=
  null_frontier_inter (orderedPrimeRegion_null_frontier μ n)
    (primeBoxCutoff_null_frontier μ n a b u)

theorem orderedPrimeBox_measure_continuous {c : ℝ} (n : ℕ)
    (a b : Fin (n+1) → ℝ) :
    Continuous (fun u : ℝ => ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
      (orderedPrimeBox (n+1) a b u) : ℝ)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have he (u : ℝ) : orderedPrimeBox (n+1) a b u =
      ({t | StrictMono t} ∩ Set.pi Set.univ (fun i => Set.Ioc (a i) (b i))) ∩
        {t | ∑ i, t i ≤ u} := by
    exact (Set.inter_assoc _ _ _).symm
  simp only [he]
  apply sublevel_measure_continuousAt _
    ((strictMono_isOpen (n+1)).measurableSet.inter (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)))
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
  exact pi_sum_level_null _ n u

end SlimDickman

end OAI
end

-- OrderedPrimeTupleLimit
section
namespace OAI

namespace SlimDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem orderedPrimeLogProduct_box_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (n : ℕ) (a b : Fin (n+1) → ℝ) {v : ℝ → ℝ} {u : ℝ}
    (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun x => ((FiniteMeasure.pi (fun _ : Fin (n+1) => primeLogMeasure c x))
      (orderedPrimeBox (n+1) a b (v x)) : ℝ)) atTop
      (𝓝 ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
        (orderedPrimeBox (n+1) a b u) : ℝ)) := by
  have hm0 : (logarithmicPrimeMeasure c).mass ≠ 0 := by
    intro h
    have he := congrArg ((↑) : ℝ≥0 → ℝ) h
    rw [logarithmicPrimeMeasure_mass hc hc1.le, NNReal.coe_zero] at he
    linarith [Real.log_neg hc hc1]
  have hne : (FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c)) ≠ 0 := by
    apply (FiniteMeasure.mass_ne_zero_iff _).mp
    rw [FiniteMeasure.mass_pi]
    exact prod_ne_zero_iff.mpr (fun _ _ => hm0)
  apply moving_monotone_tendsto
    (F := fun x t => ((FiniteMeasure.pi (fun _ : Fin (n+1) => primeLogMeasure c x))
      (orderedPrimeBox (n+1) a b t) : ℝ)) _ _
    (orderedPrimeBox_measure_continuous (c := c) n a b).continuousAt hv
  · intro x s t hst
    apply NNReal.coe_le_coe.mpr
    apply FiniteMeasure.apply_mono
    rintro y ⟨hym,hyb,hys⟩
    exact ⟨hym,hyb,hys.trans hst⟩
  · intro t
    apply NNReal.tendsto_coe.mpr
    apply finiteMeasure_set_tendsto (primeLogProduct_tendsto hc hc1 (n+1)) hne
    apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
    exact orderedPrimeBox_null_frontier _ n a b t

theorem strictMono_logPrimeTuple_iff {x : ℝ} (hx : 1 < x) {h : ℕ}
    (v : Fin h → ℕ) (hv : ∀ i, 0 < v i) :
    StrictMono (fun i => Real.log (v i)/Real.log x) ↔ StrictMono v := by
  have he (i j : Fin h) : Real.log (v i)/Real.log x < Real.log (v j)/Real.log x ↔ v i < v j := by
    rw [div_lt_div_iff_of_pos_right (Real.log_pos hx),
      Real.log_lt_log_iff (by exact_mod_cast hv i) (by exact_mod_cast hv j)]
    exact_mod_cast (Iff.rfl : v i < v j ↔ v i < v j)
  constructor <;> intro hm i j hij
  · exact (he i j).mp (hm hij)
  · exact (he i j).mpr (hm hij)

open Classical in
theorem orderedPrimeLogProduct_box_apply {c x : ℝ} (hx : 1 < x) (h : ℕ)
    (a b : Fin h → ℝ) (u : ℝ) :
    ((FiniteMeasure.pi (fun _ : Fin h => primeLogMeasure c x)) (orderedPrimeBox h a b u) : ℝ) =
      ∑ v ∈ orderedPrimeTuples (largePrimeSet x (x^c)) h,
        if (∀ i, x^(a i) < v i ∧ (v i : ℝ) ≤ x^(b i)) ∧
            (∏ i, (v i : ℝ)) ≤ x^u then ∏ i, 1/(v i : ℝ) else 0 := by
  rw [primeLogProduct_apply, orderedPrimeTuples, sum_filter]
  apply sum_congr rfl
  intro v hv
  have hp : ∀ i, 0 < v i := by
    intro i
    have hvi := Fintype.mem_piFinset.mp hv i
    exact (Nat.mem_primesLE.mp (mem_filter.mp hvi).1).2.pos
  have hm := strictMono_logPrimeTuple_iff hx v hp
  have hb : (fun i => Real.log (v i)/Real.log x) ∈ primeBoxCutoff h a b u ↔
      (∀ i, x^(a i) < v i ∧ (v i : ℝ) ≤ x^(b i)) ∧
        (∏ i, (v i : ℝ)) ≤ x^u := by
    simp only [primeBoxCutoff, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_ofPred_eq, logPrimeLocation_mem_Ioc hx (hp _),
      logPrimeTuple_sum_le hx v hp u]
  simp only [orderedPrimeBox, Set.mem_inter_iff, Set.mem_ofPred_eq, hm, hb]
  split_ifs <;> simp_all

open Classical in
theorem orderedReciprocalPrimeTuple_scaled_box_tendsto {c A : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hA : 0 < A) (n : ℕ) (a b : Fin (n+1) → ℝ) :
    Tendsto (fun x : ℝ =>
      ∑ v ∈ orderedPrimeTuples (largePrimeSet x (x^c)) (n+1),
        if (∀ i, x^(a i) < v i ∧ (v i : ℝ) ≤ x^(b i)) ∧
            (∏ i, (v i : ℝ)) ≤ A*x then ∏ i, 1/(v i : ℝ) else 0) atTop
      (𝓝 ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
        (orderedPrimeBox (n+1) a b 1) : ℝ)) := by
  apply (orderedPrimeLogProduct_box_tendsto hc hc1 n a b (log_scaled_ratio_tendsto hA)).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [orderedPrimeLogProduct_box_apply hx, rpow_log_ratio hx (mul_pos hA (zero_lt_one.trans hx))]

end SlimDickman

end OAI
end
