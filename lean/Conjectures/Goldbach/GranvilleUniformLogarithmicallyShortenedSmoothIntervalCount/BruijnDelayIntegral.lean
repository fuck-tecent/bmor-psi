import Mathlib
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.BruijnDickmanEquation
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.BruijnPrimeMeasure

-- Adapted from Conjectures.Goldbach.DeBruijn1951DickmanSmoothAsymptotic.DelayIntegral.
-- Apache-2.0. Local module and namespace names keep the Dickman proof separate
-- from the declarations used in the short-interval variance estimate.

-- Adapted from OpenAI, openai/math, revision 231fff3d84657fd4e36282e32c099d048bbe6b68, Apache-2.0.
-- Ported to the 4.36 toolchain.

-- OrderedSimplex
section
namespace OAI

namespace SlimDickman
open Finset MeasureTheory
open scoped ENNReal

noncomputable def orderedTupleRegion (n : ℕ) (u : ℝ) : Set (Fin n → ℝ) :=
  {t | StrictMono t} ∩ {t | ∑ i, t i ≤ u}

theorem orderedTupleRegion_measurable (n : ℕ) (u : ℝ) :
    MeasurableSet (orderedTupleRegion n u) :=
  (strictMono_isOpen n).measurableSet.inter
    (measurableSet_le (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)) measurable_const)

theorem orderedTupleRegion_cons (n : ℕ) (s u : ℝ) (t : Fin n → ℝ) :
    Fin.cons s t ∈ orderedTupleRegion (n+1) u ↔
      t ∈ orderedTupleRegion n (u-s) ∩ Set.pi Set.univ (fun _ => Set.Ioi s) := by
  simp only [orderedTupleRegion, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Fin.strictMono_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioi]
  constructor
  · rintro ⟨⟨hmin, hmono⟩, hsum⟩
    exact ⟨⟨hmono, by linarith⟩, hmin⟩
  · rintro ⟨⟨hmono, hsum⟩, hmin⟩
    exact ⟨⟨hmin, hmono⟩, by linarith⟩

noncomputable def orderedSimplexMass (μ : Measure ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (Measure.pi (fun _ : Fin n => μ)).real (orderedTupleRegion n u)

theorem orderedSimplexMass_succ (μ : Measure ℝ) [IsFiniteMeasure μ]
    (n : ℕ) (u : ℝ) :
    orderedSimplexMass μ (n+1) u =
      ∫ s, orderedSimplexMass (μ.restrict (Set.Ioi s)) n (u-s) ∂μ := by
  let E : Set (ℝ × (Fin n → ℝ)) :=
    (fun z => Fin.cons z.1 z.2) ⁻¹' orderedTupleRegion (n+1) u
  have hcons : Measurable (fun z : ℝ × (Fin n → ℝ) =>
      (Fin.cons z.1 z.2 : Fin (n+1) → ℝ)) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  have hE : MeasurableSet E := (orderedTupleRegion_measurable _ _).preimage hcons
  have he : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0) ⁻¹' E =
      orderedTupleRegion (n+1) u := by
    ext t
    change (Fin.cons (t 0) (fun i : Fin n => t i.succ) : Fin (n+1) → ℝ) ∈ orderedTupleRegion (n+1) u ↔ t ∈ orderedTupleRegion (n+1) u
    have ht : (Fin.cons (t 0) (fun i : Fin n => t i.succ) : Fin (n+1) → ℝ) = t := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [ht]
  unfold orderedSimplexMass
  rw [measureReal_def, ← he,
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply hE]
  rw [← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable]
  · apply integral_congr_ae
    filter_upwards [] with s
    change ((Measure.pi (fun _ : Fin n => μ)) ((fun t => (s,t)) ⁻¹' E)).toReal = _
    have hs : (fun t => (s,t)) ⁻¹' E =
        orderedTupleRegion n (u-s) ∩ Set.pi Set.univ (fun _ => Set.Ioi s) := by
      ext t
      exact orderedTupleRegion_cons n s u t
    rw [hs, ← Measure.restrict_apply (orderedTupleRegion_measurable _ _), Measure.restrict_pi_pi]
    rfl
  · filter_upwards [] with s
    exact measure_lt_top _ _

end SlimDickman

end OAI
end

-- LogarithmicMeasureCalculus
section
namespace OAI

namespace SlimDickman
open MeasureTheory Set

 theorem logarithmicPrimeMeasure_restrict_Ioi {c s : ℝ}
    (hc : 0 < c) (hcs : c ≤ s) :
    (logarithmicPrimeMeasure c : Measure ℝ).restrict (Ioi s) =
      (logarithmicPrimeMeasure s : Measure ℝ) := by
  have hs : 0 < s := hc.trans_le hcs
  change (Measure.map Real.exp (volume.restrict (Ioc (Real.log c) 0))).restrict (Ioi s) =
    Measure.map Real.exp (volume.restrict (Ioc (Real.log s) 0))
  rw [Measure.restrict_map Real.measurable_exp measurableSet_Ioi, Measure.restrict_restrict]
  · congr 2
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioc, ← Real.log_lt_iff_lt_exp hs]
    constructor
    · rintro ⟨hst, hct, ht⟩
      exact ⟨hst, ht⟩
    · rintro ⟨hst, ht⟩
      exact ⟨hst, (Real.log_le_log hc hcs).trans_lt hst, ht⟩
  · exact Real.measurable_exp measurableSet_Ioi

 theorem logarithmicPrimeMeasure_integral {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (f : ℝ → ℝ) :
    (∫ t, f t ∂(logarithmicPrimeMeasure c : Measure ℝ)) = ∫ t in c..1, f t / t := by
  change (∫ t, f t ∂Measure.map Real.exp (volume.restrict (Ioc (Real.log c) 0))) = _
  rw [Real.isOpenEmbedding_exp.measurableEmbedding.integral_map]
  rw [intervalIntegral.integral_of_le hc1]
  have hj := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (fun t (_ : t ∈ Ioc (Real.log c) 0) => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn (fun t => f t / t)
  rw [Real.image_exp_Ioc, Real.exp_log hc, Real.exp_zero] at hj
  rw [hj]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [abs_of_pos (Real.exp_pos t), smul_eq_mul]
  field_simp

end SlimDickman

end OAI
end

-- LogarithmicMeasureScaling
section
namespace OAI

namespace SlimDickman
open MeasureTheory Set

 theorem logarithmicPrimeMeasure_restrict_Iic {c u : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1) :
    (logarithmicPrimeMeasure c : Measure ℝ).restrict (Iic u) =
      Measure.map Real.exp (volume.restrict (Ioc (Real.log c) (Real.log u))) := by
  change (Measure.map Real.exp (volume.restrict (Ioc (Real.log c) 0))).restrict (Iic u) = _
  rw [Measure.restrict_map Real.measurable_exp measurableSet_Iic, Measure.restrict_restrict]
  · congr 2
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, ← Real.le_log_iff_exp_le hu]
    constructor
    · rintro ⟨htu, hct, _⟩
      exact ⟨hct, htu⟩
    · rintro ⟨hct, htu⟩
      exact ⟨htu, hct, htu.trans (Real.log_nonpos hu.le hu1)⟩
  · exact Real.measurable_exp measurableSet_Iic

 theorem logarithmicPrimeMeasure_scale {c u : ℝ}
    (hc : 0 < c) (hu : 0 < u) (hu1 : u ≤ 1) :
    Measure.map (fun t : ℝ => t/u)
      ((logarithmicPrimeMeasure c : Measure ℝ).restrict (Iic u)) =
        (logarithmicPrimeMeasure (c/u) : Measure ℝ) := by
  rw [logarithmicPrimeMeasure_restrict_Iic hu hu1,
    Measure.map_map (by fun_prop : Measurable (fun t : ℝ => t/u)) Real.measurable_exp]
  have hp : (fun t : ℝ => t-Real.log u) ⁻¹' Ioc (Real.log (c/u)) 0 =
      Ioc (Real.log c) (Real.log u) := by
    ext t
    simp only [mem_preimage, mem_Ioc, Real.log_div hc.ne' hu.ne']
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have hm := (measurePreserving_sub_right (volume : Measure ℝ) (Real.log u)).restrict_preimage
    (s := Ioc (Real.log (c/u)) 0) measurableSet_Ioc
  rw [hp] at hm
  change Measure.map (fun t : ℝ => Real.exp t/u) _ =
    Measure.map Real.exp (volume.restrict (Ioc (Real.log (c/u)) 0))
  rw [← hm.map_eq, Measure.map_map Real.measurable_exp (by fun_prop : Measurable (fun t : ℝ => t-Real.log u))]
  congr 1
  funext t
  simp [Real.exp_sub, Real.exp_log hu]

end SlimDickman

end OAI
end

-- LogarithmicSimplexScaling
section
namespace OAI

namespace SlimDickman
open Finset MeasureTheory Filter

 theorem orderedSimplexMass_restrict_upper (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, 0 ≤ t) (n : ℕ) (u : ℝ) :
    orderedSimplexMass (μ.restrict (Set.Iic u)) n u = orderedSimplexMass μ n u := by
  unfold orderedSimplexMass
  rw [← Measure.restrict_pi_pi, measureReal_def, measureReal_def,
    Measure.restrict_apply (orderedTupleRegion_measurable _ _)]
  congr 1
  apply measure_congr
  have hp : ∀ᵐ t : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => μ), ∀ i, 0 ≤ t i :=
    eventually_all.mpr (fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually hμ)
  filter_upwards [hp] with t ht
  constructor
  · exact And.left
  · intro hr
    refine ⟨hr, ?_⟩
    intro i _
    exact (single_le_sum (fun j _ => ht j) (mem_univ i)).trans hr.2

 theorem orderedTupleRegion_div {u : ℝ} (hu : 0 < u) (n : ℕ) :
    (fun t : Fin n → ℝ => fun i => t i/u) ⁻¹' orderedTupleRegion n 1 =
      orderedTupleRegion n u := by
  ext t
  have hm : StrictMono (fun i => t i/u) ↔ StrictMono t := by
    constructor
    · intro h i j hij
      exact (div_lt_div_iff_of_pos_right hu).mp (h hij)
    · intro h i j hij
      exact (div_lt_div_iff_of_pos_right hu).mpr (h hij)
  simp only [orderedTupleRegion, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
    hm, ← sum_div, div_le_one hu]

 theorem logarithmicSimplexMass_scale {c u : ℝ}
    (hc : 0 < c) (hu : 0 < u) (hu1 : u ≤ 1) (n : ℕ) :
    orderedSimplexMass (logarithmicPrimeMeasure c) n u =
      orderedSimplexMass (logarithmicPrimeMeasure (c/u)) n 1 := by
  have hμ : ∀ᵐ t ∂(logarithmicPrimeMeasure c : Measure ℝ), 0 ≤ t := by
    have hs : ∀ᵐ t ∂(logarithmicPrimeMeasure c : Measure ℝ), t ∈ Set.Ioc c 1 := by
      rw [ae_iff]
      exact (FiniteMeasure.null_iff_toMeasure_null _ _).mp (logarithmicPrimeMeasure_support hc)
    exact hs.mono (fun t ht => (hc.trans ht.1).le)
  rw [← orderedSimplexMass_restrict_upper _ hμ n u]
  have hm : Measure.map (fun t : Fin n → ℝ => fun i => t i/u)
      (Measure.pi (fun _ : Fin n => (logarithmicPrimeMeasure c : Measure ℝ).restrict (Set.Iic u))) =
      Measure.pi (fun _ : Fin n => (logarithmicPrimeMeasure (c/u) : Measure ℝ)) := by
    rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun t : ℝ => t/u)).aemeasurable)]
    congr 1
    funext i
    exact logarithmicPrimeMeasure_scale hc hu hu1
  unfold orderedSimplexMass
  rw [measureReal_def, measureReal_def, ← hm,
    Measure.map_apply (by fun_prop) (orderedTupleRegion_measurable _ _), orderedTupleRegion_div hu]

end SlimDickman

end OAI
end

-- OrderedSimplexIntegrable
section
namespace OAI

namespace SlimDickman
open MeasureTheory Filter

 theorem orderedSimplexMass_succ_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (n : ℕ) (u : ℝ) :
    Integrable (fun s => orderedSimplexMass (μ.restrict (Set.Ioi s)) n (u-s)) μ := by
  let E : Set (ℝ × (Fin n → ℝ)) :=
    (fun z => (Fin.cons z.1 z.2 : Fin (n+1) → ℝ)) ⁻¹' orderedTupleRegion (n+1) u
  have hcons : Measurable (fun z : ℝ × (Fin n → ℝ) =>
      (Fin.cons z.1 z.2 : Fin (n+1) → ℝ)) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  have hE : MeasurableSet E := (orderedTupleRegion_measurable _ _).preimage hcons
  have he (s : ℝ) : orderedSimplexMass (μ.restrict (Set.Ioi s)) n (u-s) =
      (Measure.pi (fun _ : Fin n => μ)).real ((fun t => (s,t)) ⁻¹' E) := by
    unfold orderedSimplexMass
    rw [← Measure.restrict_pi_pi, measureReal_def,
      Measure.restrict_apply (orderedTupleRegion_measurable _ _)]
    congr 2
    ext t
    exact (orderedTupleRegion_cons n s u t).symm
  simp_rw [he]
  apply Integrable.of_bound (measurable_measure_prodMk_left hE).ennreal_toReal.aestronglyMeasurable
    ((Measure.pi (fun _ : Fin n => μ)).real Set.univ)
  filter_upwards [] with s
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact measureReal_mono (Set.subset_univ _)

end SlimDickman

end OAI
end

-- LogarithmicMeasureIntegrable
section
namespace OAI

namespace SlimDickman
open MeasureTheory Set

 theorem logarithmicPrimeMeasure_integrable_iff {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (f : ℝ → ℝ) :
    Integrable f (logarithmicPrimeMeasure c : Measure ℝ) ↔
      IntervalIntegrable (fun t => f t / t) volume c 1 := by
  change Integrable f (Measure.map Real.exp (volume.restrict (Ioc (Real.log c) 0))) ↔ _
  rw [Real.isOpenEmbedding_exp.measurableEmbedding.integrable_map_iff,
    intervalIntegrable_iff_integrableOn_Ioc_of_le hc1]
  have hj := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
    (fun t (_ : t ∈ Ioc (Real.log c) 0) => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn (fun t => f t / t)
  rw [Real.image_exp_Ioc, Real.exp_log hc, Real.exp_zero] at hj
  rw [hj]
  unfold IntegrableOn
  have he : (fun x : ℝ => |Real.exp x| • (f (Real.exp x) / Real.exp x)) = f ∘ Real.exp := by
    funext t
    simp only [Function.comp_apply, abs_of_pos (Real.exp_pos t), smul_eq_mul]
    field_simp
  rw [he]

end SlimDickman

end OAI
end

-- LogarithmicSimplexRecurrence
section
namespace OAI

namespace SlimDickman
open MeasureTheory Set

noncomputable def logarithmicSimplex (n : ℕ) (c : ℝ) : ℝ :=
  orderedSimplexMass (logarithmicPrimeMeasure c) n 1

 theorem logarithmicSimplex_slice {c s : ℝ} (hc : 0 < c) (hcs : c ≤ s) (hs : s < 1)
    (n : ℕ) :
    orderedSimplexMass ((logarithmicPrimeMeasure c : Measure ℝ).restrict (Ioi s)) n (1-s) =
      logarithmicSimplex n (s/(1-s)) := by
  rw [logarithmicPrimeMeasure_restrict_Ioi hc hcs]
  exact logarithmicSimplexMass_scale (hc.trans_le hcs) (by linarith) (by linarith [hc.trans_le hcs]) n

 theorem logarithmicSimplex_succ {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (n : ℕ) :
    logarithmicSimplex (n+1) c =
      ∫ s in c..1, logarithmicSimplex n (s/(1-s))/s := by
  rw [logarithmicSimplex, orderedSimplexMass_succ, logarithmicPrimeMeasure_integral hc hc1]
  apply intervalIntegral.integral_congr_Ioo_of_le hc1
  intro s hs
  dsimp only
  rw [logarithmicSimplex_slice hc hs.1.le hs.2]

 theorem logarithmicSimplex_integrable {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (n : ℕ) :
    IntervalIntegrable (fun s => logarithmicSimplex n (s/(1-s))/s) volume c 1 := by
  have hi := (logarithmicPrimeMeasure_integrable_iff hc hc1 _).mp
    (orderedSimplexMass_succ_integrable (logarithmicPrimeMeasure c) n 1)
  apply hi.congr_uIoo
  intro s hs
  rw [uIoo_of_le hc1] at hs
  dsimp only
  rw [logarithmicSimplex_slice hc hs.1.le hs.2]

 theorem logarithmicSimplex_zero (c : ℝ) : logarithmicSimplex 0 c = 1 := by
  have he : orderedTupleRegion 0 1 = Set.univ := by
    ext t
    simp [orderedTupleRegion, StrictMono]
  simp [logarithmicSimplex, orderedSimplexMass, he, measureReal_def]

end SlimDickman

end OAI
end

-- LogarithmicSimplexCutoff
section
namespace OAI

namespace SlimDickman
open Finset Filter MeasureTheory

 theorem logarithmicSimplex_eq_zero {c : ℝ} (hc : 0 < c) (n : ℕ)
    (hnc : 1 ≤ ((n+1 : ℕ) : ℝ)*c) : logarithmicSimplex (n+1) c = 0 := by
  have hs : ∀ᵐ t ∂(logarithmicPrimeMeasure c : Measure ℝ), c < t := by
    have hs' : ∀ᵐ t ∂(logarithmicPrimeMeasure c : Measure ℝ), t ∈ Set.Ioc c 1 := by
      rw [ae_iff]
      exact (FiniteMeasure.null_iff_toMeasure_null _ _).mp (logarithmicPrimeMeasure_support hc)
    exact hs'.mono (fun _ ht => ht.1)
  have hp : ∀ᵐ t : Fin (n+1) → ℝ ∂Measure.pi (fun _ : Fin (n+1) =>
      (logarithmicPrimeMeasure c : Measure ℝ)), ∀ i, c < t i :=
    eventually_all.mpr (fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually hs)
  have hz : (Measure.pi (fun _ : Fin (n+1) => (logarithmicPrimeMeasure c : Measure ℝ)))
      (orderedTupleRegion (n+1) 1) = 0 := by
    have ha : ∀ᵐ t : Fin (n+1) → ℝ ∂Measure.pi (fun _ : Fin (n+1) =>
        (logarithmicPrimeMeasure c : Measure ℝ)), t ∉ orderedTupleRegion (n+1) 1 := by
      filter_upwards [hp] with t ht hmem
      have hh := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin (n+1))))
        univ_nonempty (fun i _ => ht i)
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
      exact (not_lt_of_ge hnc) (hh.trans_le hmem.2)
    simpa only [not_not, Set.ofPred_mem_eq] using (ae_iff.mp ha)
  simp only [logarithmicSimplex, orderedSimplexMass, measureReal_def, hz, ENNReal.toReal_zero]

noncomputable def logarithmicAvoidance (N : ℕ) (c : ℝ) : ℝ :=
  ∑ n ∈ range (N+1), (-1 : ℝ)^n * logarithmicSimplex n c

 theorem logarithmicAvoidance_zero (c : ℝ) : logarithmicAvoidance 0 c = 1 := by
  simp [logarithmicAvoidance, logarithmicSimplex_zero]

 theorem logarithmicAvoidance_initial {c : ℝ} (hc : 1 ≤ c) (N : ℕ) :
    logarithmicAvoidance N c = 1 := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  induction N with
  | zero => exact logarithmicAvoidance_zero c
  | succ N ih =>
    rw [logarithmicAvoidance, sum_range_succ]
    change logarithmicAvoidance N c + _ = 1
    rw [ih, logarithmicSimplex_eq_zero hc0 N, mul_zero, add_zero]
    have hN : (1 : ℝ) ≤ (N+1 : ℕ) := by exact_mod_cast (Nat.succ_pos N)
    exact hc.trans (le_mul_of_one_le_left hc0.le hN)

end SlimDickman

end OAI
end

-- LogarithmicAvoidanceRecurrence
section
namespace OAI

namespace SlimDickman
open Finset MeasureTheory

 theorem logarithmicAvoidance_succ {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (N : ℕ) :
    logarithmicAvoidance (N+1) c =
      1 - ∫ s in c..1, logarithmicAvoidance N (s/(1-s))/s := by
  have hi (n : ℕ) : IntervalIntegrable
      (fun s => (-1 : ℝ)^n * (logarithmicSimplex n (s/(1-s))/s)) volume c 1 :=
    (logarithmicSimplex_integrable hc hc1 n).const_mul _
  have hs : (∫ s in c..1, logarithmicAvoidance N (s/(1-s))/s) =
      ∑ n ∈ range (N+1), (-1 : ℝ)^n * logarithmicSimplex (n+1) c := by
    simp only [logarithmicAvoidance, sum_div]
    simp_rw [mul_div_assoc]
    rw [intervalIntegral.integral_finsetSum (fun n _ => hi n)]
    apply sum_congr rfl
    intro n _
    rw [intervalIntegral.integral_const_mul, ← logarithmicSimplex_succ hc hc1]
  rw [hs, logarithmicAvoidance, sum_range_succ']
  simp only [pow_zero, logarithmicSimplex_zero, one_mul]
  have he : (∑ k ∈ range (N+1), (-1 : ℝ)^(k+1)*logarithmicSimplex (k+1) c) =
      -(∑ k ∈ range (N+1), (-1 : ℝ)^k*logarithmicSimplex (k+1) c) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    rw [pow_succ]
    ring
  rw [he]
  ring

end SlimDickman

end OAI
end

-- DickmanReciprocalIntegral
section
namespace OAI

namespace SlimDickman
open MeasureTheory Set SlimErdos970.NumberTheoryLean

 theorem dickman_reciprocal_integral {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Dickman.rho (1/c) = 1 - ∫ s in c..1, Dickman.rho (1/s-1)/s := by
  have hu : 1 ≤ 1/c := (le_div_iff₀ hc).mpr (by simpa using hc1)
  rw [Dickman.rho_integral hu]
  congr 1
  rw [intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le hc1,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  have he : (fun s : ℝ => s⁻¹) '' Icc c 1 = Icc 1 (1/c) := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs0 : 0 < s := hc.trans_le hs.1
      exact ⟨by simpa only [one_div, inv_one] using (one_div_le_one_div_of_le hs0 hs.2),
        by simpa only [one_div] using one_div_le_one_div_of_le hc hs.1⟩
    · intro ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht.1
      refine ⟨t⁻¹, ⟨?_, ?_⟩, inv_inv t⟩
      · have := one_div_le_one_div_of_le ht0 ht.2
        simpa only [one_div, inv_inv] using this
      · simpa only [one_div, inv_one] using one_div_le_one_div_of_le zero_lt_one ht.1
  have hj := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun s (hs : s ∈ Icc c 1) => (hasDerivAt_inv (ne_of_gt (hc.trans_le hs.1))).hasDerivWithinAt)
    inv_injective.injOn (fun t => Dickman.rho (t-1)/t)
  rw [he] at hj
  rw [hj]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  have hs0 : 0 < s := hc.trans_le hs.1
  simp only [abs_neg, abs_inv, abs_of_nonneg (sq_nonneg s), smul_eq_mul, one_div]
  field_simp

end SlimDickman

end OAI
end

-- LogarithmicAvoidanceDickman
section
namespace OAI

namespace SlimDickman
open MeasureTheory SlimErdos970.NumberTheoryLean

 theorem logarithmicAvoidance_eq_dickman (N : ℕ) {c : ℝ} (hc : 0 < c)
    (hN : 1/c ≤ (N : ℝ)+1) :
    logarithmicAvoidance N c = Dickman.rho (1/c) := by
  induction N generalizing c with
  | zero =>
    rw [logarithmicAvoidance_zero, Dickman.rho_initial (by simpa using hN)]
  | succ N ih =>
    by_cases hc1 : 1 ≤ c
    · rw [logarithmicAvoidance_initial hc1, Dickman.rho_initial]
      exact (div_le_one hc).mpr hc1
    · have hc1' : c ≤ 1 := (lt_of_not_ge hc1).le
      rw [logarithmicAvoidance_succ hc hc1', dickman_reciprocal_integral hc hc1']
      congr 1
      apply intervalIntegral.integral_congr_Ioo_of_le hc1'
      intro s hs
      dsimp only
      have hs0 : 0 < s := hc.trans hs.1
      have hd : 0 < 1-s := sub_pos.mpr hs.2
      have he : 1/(s/(1-s)) = 1/s-1 := by
        field_simp
      have hb : 1/(s/(1-s)) ≤ (N : ℝ)+1 := by
        rw [he]
        have hinv := one_div_le_one_div_of_le hc hs.1.le
        push_cast at hN
        linarith
      rw [ih (div_pos hs0 hd) hb, he]

end SlimDickman

end OAI
end
