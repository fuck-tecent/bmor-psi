import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.KcDeviationAdditiveStructure.P0
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B1
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B2
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B4

namespace KCDevAdd

open Complex Real Finset MeasureTheory Set Filter ArithmeticFunction DirichletCharacter
open scoped BigOperators Topology Interval Classical

/-! ### Reusable algebraic, sum, integral, and bump helpers for B3 -/

lemma b3_two_sq_add {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

lemma b3_two_sq_sub {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

lemma b3_continuous_sum {ι α E : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α => (0 : E))
  | @insert a t ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have h2 : Continuous (fun x => ∑ i ∈ t, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

lemma b3_continuousOn_sum {ι α E : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (u : Set α) (f : ι → α → E) (hf : ∀ i ∈ s, ContinuousOn (f i) u) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) u := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : α => (0 : E)) u)
  | @insert a t ha ih =>
    have h1 : ContinuousOn (f a) u := hf a (Finset.mem_insert_self a t)
    have h2 : ContinuousOn (fun x => ∑ i ∈ t, f i x) u :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

lemma b3_intervalIntegrable_sum {ι E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact intervalIntegrable_const
  | @insert i t hi ih =>
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i t)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ t, f j x) volume a b :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x => ∑ j ∈ insert i t, f j x) = fun x => f i x + ∑ j ∈ t, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [heq]
    exact h1.add h2

lemma b3_intervalIntegral_finset_sum {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i t)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ t, f j x) volume a b :=
      b3_intervalIntegrable_sum t f fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x => ∑ j ∈ insert i t, f j x) = fun x => f i x + ∑ j ∈ t, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [heq, intervalIntegral.integral_add h1 h2, Finset.sum_insert hi,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

lemma b3_tsum_int_split {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℤ → E} (hf : Summable f) :
    (∑' k : ℤ, f k) = (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (-(n + 1 : ℕ) : ℤ)) := by
  have h1 : Summable (fun n : ℕ => f (n : ℤ)) :=
    (summable_int_iff_summable_nat_and_neg.mp hf).1
  rw [tsum_int_eq_zero_add_tsum_pnat hf]
  have hp1 : (∑' n : ℕ+, f (n : ℤ)) = ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
    simpa [PNat.mk_coe] using (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => f (n : ℤ)))
  have hp2 : (∑' n : ℕ+, f (-(n : ℤ))) = ∑' n : ℕ, f (-(n + 1 : ℕ) : ℤ) := by
    simpa [PNat.mk_coe] using (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => f (-(n : ℤ))))
  rw [hp1, hp2]
  have h0 : f 0 + ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) = ∑' n : ℕ, f (n : ℤ) := by
    simpa using (h1.tsum_eq_zero_add).symm
  rw [h0]

lemma b3_intervalIntegral_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → E)
    (hf : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d)))) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  have hL : (∫ x in a..b, ∫ y in c..d, f x y) =
      ∫ x in Set.Ioc a b, ∫ y in Set.Ioc c d, f x y := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun x _ => intervalIntegral.integral_of_le hcd
  have hR : (∫ y in c..d, ∫ x in a..b, f x y) =
      ∫ y in Set.Ioc c d, ∫ x in Set.Ioc a b, f x y := by
    rw [intervalIntegral.integral_of_le hcd]
    exact setIntegral_congr_fun measurableSet_Ioc fun y _ => intervalIntegral.integral_of_le hab
  rw [hL, hR]
  exact MeasureTheory.integral_integral_swap hf

lemma b3_triple_fubini_norm_bound {t0 t1 M0 : ℝ} (ht01 : t0 ≤ t1) (hM0 : 0 ≤ M0)
    (K : ℝ → ℝ → ℝ → ℂ)
    (hK_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2)
      (Set.Icc t0 t1 ×ˢ (Set.Icc (0 : ℝ) M0 ×ˢ Set.Icc (0 : ℝ) M0)))
    (g : ℝ → ℝ → ℝ) (hg_cont : Continuous (Function.uncurry g))
    (hinner : ∀ a ∈ Set.Icc (0 : ℝ) M0, ∀ b ∈ Set.Icc (0 : ℝ) M0,
      ‖∫ t in t0..t1, K t a b‖ ≤ g a b) :
    ‖∫ t in t0..t1, ∫ a in (0 : ℝ)..M0, ∫ b in (0 : ℝ)..M0, K t a b‖ ≤
      ∫ a in (0 : ℝ)..M0, ∫ b in (0 : ℝ)..M0, g a b := by
  have hcomp : IsCompact (Set.Icc t0 t1 ×ˢ (Set.Icc (0 : ℝ) M0 ×ˢ Set.Icc (0 : ℝ) M0)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨CKb, hCKb⟩ := hcomp.exists_bound_of_continuousOn hK_cont
  let CKp : ℝ := max CKb 0
  have hCKp_bd : ∀ t ∈ Set.Icc t0 t1, ∀ a ∈ Set.Icc (0 : ℝ) M0, ∀ b ∈ Set.Icc (0 : ℝ) M0,
      ‖K t a b‖ ≤ CKp := fun t ht a ha b hb =>
    (hCKb (t, a, b) ⟨ht, ha, hb⟩).trans (le_max_left _ _)
  let μt : Measure ℝ := volume.restrict (Set.Ioc t0 t1)
  let μM : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) M0)
  have _ : IsFiniteMeasure μt := ⟨by dsimp [μt]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have _ : IsFiniteMeasure μM := ⟨by dsimp [μM]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hprod_tM : μt.prod μM = volume.restrict (Set.Ioc t0 t1 ×ˢ Set.Ioc (0 : ℝ) M0) := by
    dsimp [μt, μM]; rw [Measure.prod_restrict]; rfl
  have hprod_Mt : μM.prod μt = volume.restrict (Set.Ioc (0 : ℝ) M0 ×ˢ Set.Ioc t0 t1) := by
    dsimp [μt, μM]; rw [Measure.prod_restrict]; rfl
  have hprod_tMM : (μt.prod μM).prod μM =
      volume.restrict ((Set.Ioc t0 t1 ×ˢ Set.Ioc (0 : ℝ) M0) ×ˢ Set.Ioc (0 : ℝ) M0) := by
    rw [hprod_tM]; dsimp [μM]; rw [Measure.prod_restrict]; rfl
  have hprod_MMt : (μM.prod μM).prod μt =
      volume.restrict ((Set.Ioc (0 : ℝ) M0 ×ˢ Set.Ioc (0 : ℝ) M0) ×ˢ Set.Ioc t0 t1) := by
    dsimp [μt, μM]; rw [Measure.prod_restrict, Measure.prod_restrict]; rfl
  have hK_meas3 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => K q.1.1 q.1.2 q.2) ((μt.prod μM).prod μM) := by
    have hmap : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2))
        ((Set.Ioc t0 t1 ×ˢ Set.Ioc (0 : ℝ) M0) ×ˢ Set.Ioc (0 : ℝ) M0) :=
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn
    have hmaps : Set.MapsTo (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2))
        ((Set.Ioc t0 t1 ×ˢ Set.Ioc (0 : ℝ) M0) ×ˢ Set.Ioc (0 : ℝ) M0)
        (Set.Icc t0 t1 ×ˢ (Set.Icc (0 : ℝ) M0 ×ˢ Set.Icc (0 : ℝ) M0)) :=
      fun q hq => ⟨Set.Ioc_subset_Icc_self hq.1.1, Set.Ioc_subset_Icc_self hq.1.2, Set.Ioc_subset_Icc_self hq.2⟩
    rw [hprod_tMM]
    exact (hK_cont.comp hmap hmaps).aestronglyMeasurable
      ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc)
  have hswap1 :
      (∫ t in t0..t1, ∫ a in (0 : ℝ)..M0, ∫ b in (0 : ℝ)..M0, K t a b) =
      ∫ a in (0 : ℝ)..M0, ∫ t in t0..t1, ∫ b in (0 : ℝ)..M0, K t a b := by
    refine b3_intervalIntegral_swap ht01 hM0 _ ?_
    have hfn_eq : (Function.uncurry fun t a => ∫ b in (0 : ℝ)..M0, K t a b) =
        fun p : ℝ × ℝ => ∫ b, K p.1 p.2 b ∂μM := by
      funext p; dsimp [Function.uncurry, μM]; exact intervalIntegral.integral_of_le hM0
    change Integrable (Function.uncurry fun t a => ∫ b in (0 : ℝ)..M0, K t a b) (μt.prod μM)
    rw [hfn_eq]
    have hmeas2 : AEStronglyMeasurable (fun p : ℝ × ℝ => ∫ b, K p.1 p.2 b ∂μM) (μt.prod μM) :=
      hK_meas3.integral_prod_right'
    refine (MeasureTheory.MemLp.of_bound hmeas2 (CKp * M0) ?_).integrable le_rfl
    rw [hprod_tM]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    dsimp [μM]; rw [← intervalIntegral.integral_of_le hM0]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := CKp) (fun b hb => by
      rw [Set.uIoc_of_le hM0] at hb
      exact hCKp_bd p.1 (Set.Ioc_subset_Icc_self hp.1) p.2 (Set.Ioc_subset_Icc_self hp.2) b (Set.Ioc_subset_Icc_self hb))
    simpa [abs_of_nonneg hM0] using hbd
  have hswap2 : ∀ a ∈ Set.Icc (0 : ℝ) M0,
      (∫ t in t0..t1, ∫ b in (0 : ℝ)..M0, K t a b) =
      ∫ b in (0 : ℝ)..M0, ∫ t in t0..t1, K t a b := by
    intro a ha
    refine b3_intervalIntegral_swap ht01 hM0 (fun t b => K t a b) ?_
    change Integrable (Function.uncurry fun t b => K t a b) (μt.prod μM)
    have hca : ContinuousOn (fun p : ℝ × ℝ => K p.1 a p.2) (Set.Ioc t0 t1 ×ˢ Set.Ioc (0 : ℝ) M0) :=
      hK_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
        (fun p hp => ⟨Set.Ioc_subset_Icc_self hp.1, ha, Set.Ioc_subset_Icc_self hp.2⟩)
    have hmeas_tb : AEStronglyMeasurable (Function.uncurry fun t b => K t a b) (μt.prod μM) := by
      rw [hprod_tM]; exact hca.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
    refine (MeasureTheory.MemLp.of_bound hmeas_tb CKp ?_).integrable le_rfl
    rw [hprod_tM]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    exact hCKp_bd p.1 (Set.Ioc_subset_Icc_self hp.1) a ha p.2 (Set.Ioc_subset_Icc_self hp.2)
  have hswap_full :
      (∫ t in t0..t1, ∫ a in (0 : ℝ)..M0, ∫ b in (0 : ℝ)..M0, K t a b) =
      ∫ a in (0 : ℝ)..M0, ∫ b in (0 : ℝ)..M0, ∫ t in t0..t1, K t a b := by
    rw [hswap1]
    apply intervalIntegral.integral_congr
    intro a ha; rw [Set.uIcc_of_le hM0] at ha; exact hswap2 a ha
  rw [hswap_full]
  have h1 : ‖∫ a in (0 : ℝ)..M0, ∫ b in (0 : ℝ)..M0, ∫ t in t0..t1, K t a b‖ ≤
      ∫ a in (0 : ℝ)..M0, ‖∫ b in (0 : ℝ)..M0, ∫ t in t0..t1, K t a b‖ :=
    intervalIntegral.norm_integral_le_integral_norm hM0
  refine h1.trans ?_
  have hmeas_a : IntervalIntegrable (fun a => ‖∫ b in (0 : ℝ)..M0, ∫ t in t0..t1, K t a b‖) volume 0 M0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hM0]
    have hK_swap : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => K q.2 q.1.1 q.1.2) ((μM.prod μM).prod μt) := by
      have hmap : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.1, q.1.2))
          ((Set.Ioc (0 : ℝ) M0 ×ˢ Set.Ioc (0 : ℝ) M0) ×ˢ Set.Ioc t0 t1) :=
        (continuous_snd.prodMk ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst))).continuousOn
      have hmaps : Set.MapsTo (fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.1, q.1.2))
          ((Set.Ioc (0 : ℝ) M0 ×ˢ Set.Ioc (0 : ℝ) M0) ×ˢ Set.Ioc t0 t1)
          (Set.Icc t0 t1 ×ˢ (Set.Icc (0 : ℝ) M0 ×ˢ Set.Icc (0 : ℝ) M0)) :=
        fun q hq => ⟨Set.Ioc_subset_Icc_self hq.2, Set.Ioc_subset_Icc_self hq.1.1, Set.Ioc_subset_Icc_self hq.1.2⟩
      rw [hprod_MMt]
      exact (hK_cont.comp hmap hmaps).aestronglyMeasurable
        ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc)
    have hmeas_a' : AEStronglyMeasurable (fun a : ℝ => ‖∫ b, (∫ t, K t a b ∂μt) ∂μM‖) μM :=
      hK_swap.integral_prod_right'.integral_prod_right'.norm
    have heq_fn : (fun a : ℝ => ‖∫ b in (0 : ℝ)..M0, ∫ t in t0..t1, K t a b‖) =
        fun a => ‖∫ b, (∫ t, K t a b ∂μt) ∂μM‖ := by
      funext a; dsimp [μt, μM]
      rw [intervalIntegral.integral_of_le hM0]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun b _ => intervalIntegral.integral_of_le ht01
    rw [heq_fn]
    refine (MeasureTheory.MemLp.of_bound hmeas_a' (CKp * (t1 - t0) * M0) ?_).integrable le_rfl
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    dsimp [μM]; rw [← intervalIntegral.integral_of_le hM0]
    have hbd1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := CKp * (t1 - t0)) (fun b hb => by
      rw [Set.uIoc_of_le hM0] at hb
      change ‖∫ t in Set.Ioc t0 t1, K t a b‖ ≤ CKp * (t1 - t0)
      rw [← intervalIntegral.integral_of_le ht01]
      have hbd2 := intervalIntegral.norm_integral_le_of_norm_le_const (C := CKp) (fun t ht => by
        rw [Set.uIoc_of_le ht01] at ht
        exact hCKp_bd t (Set.Ioc_subset_Icc_self ht) a (Set.Ioc_subset_Icc_self ha) b (Set.Ioc_subset_Icc_self hb))
      simpa [abs_of_nonneg (sub_nonneg.mpr ht01)] using hbd2)
    simpa [abs_of_nonneg hM0] using hbd1
  have hcont_rhs : Continuous (fun a : ℝ => ∫ b in (0 : ℝ)..M0, g a b) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont 0 M0
  apply intervalIntegral.integral_mono_on hM0 hmeas_a (hcont_rhs.intervalIntegrable _ _)
  intro a ha
  refine (intervalIntegral.norm_integral_le_integral_norm hM0).trans ?_
  have hmeas_b : IntervalIntegrable (fun b => ‖∫ t in t0..t1, K t a b‖) volume 0 M0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hM0]
    have hca : ContinuousOn (fun p : ℝ × ℝ => K p.2 a p.1) (Set.Ioc (0 : ℝ) M0 ×ˢ Set.Ioc t0 t1) :=
      hK_cont.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst)).continuousOn
        (fun p hp => ⟨Set.Ioc_subset_Icc_self hp.2, ha, Set.Ioc_subset_Icc_self hp.1⟩)
    have hmb : AEStronglyMeasurable (fun b => ‖∫ t, K t a b ∂μt‖) μM :=
      ((hprod_Mt ▸ hca.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)).integral_prod_right').norm
    have heqb : (fun b => ‖∫ t in t0..t1, K t a b‖) = fun b => ‖∫ t, K t a b ∂μt‖ := by
      funext b; dsimp [μt]; rw [intervalIntegral.integral_of_le ht01]
    rw [heqb]
    refine (MeasureTheory.MemLp.of_bound hmb (CKp * (t1 - t0)) ?_).integrable le_rfl
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    dsimp [μt]; rw [← intervalIntegral.integral_of_le ht01]
    have hbd2 := intervalIntegral.norm_integral_le_of_norm_le_const (C := CKp) (fun t ht => by
      rw [Set.uIoc_of_le ht01] at ht
      exact hCKp_bd t (Set.Ioc_subset_Icc_self ht) a ha b (Set.Ioc_subset_Icc_self hb))
    simpa [abs_of_nonneg (sub_nonneg.mpr ht01)] using hbd2
  have hcb : Continuous (fun b => g a b) := hg_cont.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_mono_on hM0 hmeas_b (hcb.intervalIntegrable _ _) (fun b hb => hinner a ha b hb)

lemma b3_LVal_ge_two {N : ℝ} (hN : 9 ≤ N) : (2 : ℝ) ≤ LVal N := by
  unfold LVal
  have he2 : Real.exp 2 < 27 := by
    have h := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  rw [← Real.log_exp 2]
  exact (Real.log_lt_log (Real.exp_pos 2) (by linarith)).le

lemma b3_log_sq_le_N {N : ℝ} (hN : 9 ≤ N) : (LVal N) ^ 2 ≤ 16 * N := by
  have hN0 : 0 < 3 * N := by linarith
  have hlog : LVal N ≤ 4 * (3 * N) ^ (1 / 4 : ℝ) := by
    unfold LVal
    have := Real.log_le_rpow_div hN0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    linarith
  have hlog_nn : 0 ≤ LVal N := Real.log_nonneg (by linarith)
  have hsq : (LVal N) ^ 2 ≤ 16 * Real.sqrt (3 * N) := by
    have h := pow_le_pow_left₀ hlog_nn hlog 2
    rw [mul_pow, ← Real.rpow_natCast ((3 * N) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hN0.le] at h
    norm_num at h
    rwa [← Real.sqrt_eq_rpow] at h
  have hsqrt : Real.sqrt (3 * N) ≤ N := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

lemma b3_wLap_re (N u : ℝ) : (wLap N u).re = N⁻¹ := by
  simp [wLap, Complex.mul_re, Complex.mul_im]

lemma b3_wLap_im (N u : ℝ) : (wLap N u).im = -(2 * Real.pi * u) := by
  simp [wLap, Complex.mul_re, Complex.mul_im]

lemma b3_wLap_continuous (N : ℝ) : Continuous (wLap N) := by
  unfold wLap
  exact continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)

lemma b3_wLap_cpow_const_continuous {N : ℝ} (hN : 0 < N) (s : ℂ) :
    Continuous (fun u : ℝ => (wLap N u) ^ s) := by
  rw [continuous_iff_continuousAt]
  intro u
  have hw_re : 0 < (wLap N u).re := by rw [b3_wLap_re]; exact inv_pos.mpr hN
  exact ContinuousAt.cpow (b3_wLap_continuous N).continuousAt continuousAt_const (Or.inl hw_re)

lemma b3_wLap_cpow_line_continuous {N σ : ℝ} (hN : 0 < N) :
    Continuous (fun p : ℝ × ℝ => (wLap N p.1) ^ (-(((σ : ℂ) + (p.2 : ℂ) * I)))) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hw_re : 0 < (wLap N p.1).re := by rw [b3_wLap_re]; exact inv_pos.mpr hN
  have hexp : Continuous (fun q : ℝ × ℝ => -(((σ : ℂ) + (q.2 : ℂ) * I))) :=
    (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).neg
  exact ContinuousAt.cpow ((b3_wLap_continuous N).comp continuous_fst).continuousAt
    hexp.continuousAt (Or.inl hw_re)

lemma b3_wLap_norm_sq (N u : ℝ) :
    ‖wLap N u‖ ^ 2 = (N⁻¹) ^ 2 + (2 * Real.pi * u) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, b3_wLap_re, b3_wLap_im]
  ring

lemma b3_wLap_angle_central {N u : ℝ} (hN : 0 < N) (hu : |u| ≤ N⁻¹) :
    N⁻¹ ≤ ‖wLap N u‖ ∧ (1 / 7 : ℝ) ≤ (wLap N u).re / ‖wLap N u‖ := by
  have hre : (wLap N u).re = N⁻¹ := b3_wLap_re N u
  have h1 : N⁻¹ ≤ ‖wLap N u‖ := by
    have := Complex.re_le_norm (wLap N u); rwa [hre] at this
  have hnorm_pos : 0 < ‖wLap N u‖ := lt_of_lt_of_le (inv_pos.mpr hN) h1
  have hnorm_sq : ‖wLap N u‖ ^ 2 = (N⁻¹) ^ 2 + (2 * Real.pi * u) ^ 2 := b3_wLap_norm_sq N u
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hu2 : u ^ 2 ≤ (N⁻¹) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hsq_le : ‖wLap N u‖ ^ 2 ≤ (7 * N⁻¹) ^ 2 := by
    rw [hnorm_sq, mul_pow]
    have h4pi : (2 * Real.pi) ^ 2 ≤ 48 := by nlinarith [Real.pi_pos]
    nlinarith [sq_nonneg N⁻¹]
  have hnorm_le : ‖wLap N u‖ ≤ 7 * N⁻¹ :=
    (sq_le_sq₀ hnorm_pos.le (by positivity)).mp hsq_le
  refine ⟨h1, ?_⟩
  rw [hre, div_le_div_iff₀ (by norm_num) hnorm_pos]
  linarith

lemma b3_log_shift_bound {q : ℕ} [NeZero q] {N T a : ℝ}
    (hN : 9 ≤ N) (hqN : (q : ℝ) ≤ N) (hT : 1 ≤ T) (hTN : T ≤ N) (ha : 0 ≤ a) :
    Real.log (2 * (q : ℝ) * (2 + a)) ≤ 3 * (1 + a / T) * LVal N := by
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_neZero q
  have hT_pos : 0 < T := by linarith
  have hL_ge2 : (2 : ℝ) ≤ LVal N := b3_LVal_ge_two hN
  have hprod : 2 * (q : ℝ) * (2 + a) ≤ (3 * N) ^ 2 * (1 + a / T) := by
    have h2a : 2 + a ≤ (2 + T) * (1 + a / T) := by
      have : (2 + T) * (1 + a / T) = 2 + T + 2 * a / T + a := by field_simp [hT_pos.ne']; ring
      have hnn : 0 ≤ T + 2 * a / T := by positivity
      linarith
    have h2q : 2 * (q : ℝ) * (2 + T) ≤ (3 * N) ^ 2 := by nlinarith
    calc
      2 * (q : ℝ) * (2 + a) ≤ 2 * (q : ℝ) * ((2 + T) * (1 + a / T)) :=
        mul_le_mul_of_nonneg_left h2a (by positivity)
      _ = (2 * (q : ℝ) * (2 + T)) * (1 + a / T) := by ring
      _ ≤ (3 * N) ^ 2 * (1 + a / T) := mul_le_mul_of_nonneg_right h2q (by positivity)
  have hlog := Real.log_le_log (by positivity) hprod
  have hrhs : Real.log ((3 * N) ^ 2 * (1 + a / T)) = 2 * LVal N + Real.log (1 + a / T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; rfl
  rw [hrhs] at hlog
  have h1a : Real.log (1 + a / T) ≤ a / T := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + a / T by positivity)]
  nlinarith [hL_ge2, div_nonneg ha hT_pos.le]

lemma b3_kappaBump_continuous : Continuous kappaBump := by
  have hqs : Continuous quinticStep := by
    unfold quinticStep
    refine Continuous.if_le continuous_const
      (Continuous.if_le continuous_const (by fun_prop) continuous_const continuous_id
        (fun x hx => by rw [← hx]; norm_num))
      continuous_id continuous_const (fun x hx => by rw [hx]; norm_num)
  have ha_neg : Real.log (53 / 100 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hb_pos : 0 < Real.log (201 / 100 : ℝ) := Real.log_pos (by norm_num)
  have hbc : Real.log (201 / 100 : ℝ) < Real.log (3 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hq1 : quinticStep 1 = 1 := by unfold quinticStep; norm_num
  unfold kappaBump
  refine Continuous.if_le (hqs.comp (by fun_prop))
    (Continuous.if_le continuous_const (hqs.comp (by fun_prop)) continuous_id continuous_const
      (fun x hx => by
        rw [hx, div_self (by linarith : Real.log 3 - Real.log (201 / 100 : ℝ) ≠ 0), hq1]))
    continuous_id continuous_const (fun x hx => by
      rw [hx]
      simp only [hb_pos.le, ite_true]
      rw [div_self (by linarith : (0 : ℝ) - Real.log (53 / 100 : ℝ) ≠ 0), hq1])

lemma b3_uOf_and_wt_props {N U T : ℝ} (hN : 0 < N) (hU : 0 < U)
    (hTU : T = N * U) (hT : 1 ≤ T) :
    ContinuousOn (fun t : ℝ => uOf U T t) (Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) ∧
    (∀ t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)), |uOf U T t| ≤ 3 * U) ∧
    (∀ t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)),
      0 ≤ kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t)) ∧
    (∀ t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)),
      kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) ≤ 6 * Real.pi * U) ∧
    ContinuousOn (fun t : ℝ => kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t))
      (Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) := by
  have hT0 : 0 < T := by linarith
  have hU_cont : ContinuousOn (fun t : ℝ => uOf U T t)
      (Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) := by
    unfold uOf
    exact continuousOn_const.mul
      (ContinuousOn.sqrt ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.sub continuousOn_const))
  have hU_mem : ∀ t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)), |uOf U T t| ≤ 3 * U := by
    intro t ht
    obtain ⟨hu_pos, hnorm_p, _, _, _, _, _, _, _⟩ := wLap_uOf_props hN hU hTU hT ht
    rw [abs_of_pos hu_pos]
    have h1 : 2 * Real.pi * uOf U T t ≤ ‖wLap N (uOf U T t)‖ := by
      have := Complex.abs_im_le_norm (wLap N (uOf U T t))
      rw [b3_wLap_im, abs_neg, abs_of_pos (by positivity)] at this
      exact this
    rw [hnorm_p] at h1
    have het : Real.exp t ≤ 3 := by
      have := Real.exp_le_exp.mpr ht.2; rwa [Real.exp_log (by norm_num)] at this
    have h2 : 2 * Real.pi * U * Real.exp t ≤ 2 * Real.pi * (3 * U) := by
      have hpos : 0 < 2 * Real.pi * U := by positivity
      nlinarith
    nlinarith [Real.pi_pos]
  have hwt_nn : ∀ t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)),
      0 ≤ kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) := by
    intro t ht
    obtain ⟨_, _, _, _, _, _, _, hjac_pos, _⟩ := wLap_uOf_props hN hU hTU hT ht
    have hk := (kappaBump_props t).1
    positivity
  have hwt_le : ∀ t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)),
      kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) ≤ 6 * Real.pi * U := by
    intro t ht
    obtain ⟨_, _, _, _, _, _, _, hjac_pos, hjac_le1⟩ := wLap_uOf_props hN hU hTU hT ht
    have hk := kappaBump_props t
    have het : Real.exp t ≤ 3 := by
      have := Real.exp_le_exp.mpr ht.2; rwa [Real.exp_log (by norm_num)] at this
    have h1 : 2 * Real.pi * U * Real.exp t ≤ 6 * Real.pi * U := by
      have : 0 ≤ 2 * Real.pi * U := by positivity
      nlinarith
    have h2 : 2 * Real.pi * U * Real.exp t * hJac T t ≤ 6 * Real.pi * U := by
      have hpos : 0 ≤ 2 * Real.pi * U * Real.exp t := by positivity
      calc
        2 * Real.pi * U * Real.exp t * hJac T t ≤ 2 * Real.pi * U * Real.exp t * 1 :=
          mul_le_mul_of_nonneg_left hjac_le1 hpos
        _ = 2 * Real.pi * U * Real.exp t := mul_one _
        _ ≤ 6 * Real.pi * U := h1
    have hpos2 : 0 ≤ 2 * Real.pi * U * Real.exp t * hJac T t := by positivity
    calc
      kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t)
          ≤ 1 * (2 * Real.pi * U * Real.exp t * hJac T t) := mul_le_mul_of_nonneg_right hk.2.1 hpos2
      _ = 2 * Real.pi * U * Real.exp t * hJac T t := one_mul _
      _ ≤ 6 * Real.pi * U := h2
  have hjac_cont : ContinuousOn (fun t : ℝ => hJac T t)
      (Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) := by
    unfold hJac xVar
    refine ContinuousOn.inv₀ ?_ ?_
    · exact continuousOn_const.mul (ContinuousOn.sqrt (continuousOn_const.sub
        ((ContinuousOn.inv₀ (continuous_const.mul Real.continuous_exp).continuousOn
          (fun t _ => (by positivity : (0 : ℝ) < 2 * Real.pi * T * Real.exp t).ne')).pow 2)))
    · intro t ht
      have het_lo : (53 / 100 : ℝ) ≤ Real.exp t := by
        have := Real.exp_le_exp.mpr ht.1; rwa [Real.exp_log (by norm_num)] at this
      have hden_gt1 : 1 < 2 * Real.pi * T * Real.exp t := by
        have h1 : 6 * (53 / 100 : ℝ) < 2 * Real.pi * (53 / 100 : ℝ) := by nlinarith [Real.pi_gt_three]
        have h2 : 2 * Real.pi * (53 / 100 : ℝ) ≤ 2 * Real.pi * T * Real.exp t := by
          have hT1 : (53 / 100 : ℝ) ≤ T * Real.exp t := by nlinarith
          nlinarith [Real.pi_pos]
        linarith
      have hinv_lt1 : (2 * Real.pi * T * Real.exp t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hden_gt1
      have hinv_pos : 0 < (2 * Real.pi * T * Real.exp t)⁻¹ := inv_pos.mpr (by linarith)
      have hsub_pos : 0 < 1 - ((2 * Real.pi * T * Real.exp t)⁻¹) ^ 2 := by nlinarith
      have hsqrt_pos : 0 < Real.sqrt (1 - ((2 * Real.pi * T * Real.exp t)⁻¹) ^ 2) := Real.sqrt_pos.mpr hsub_pos
      exact (mul_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hsqrt_pos).ne'
  have hwt_cont : ContinuousOn (fun t : ℝ => kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t))
      (Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) :=
    b3_kappaBump_continuous.continuousOn.mul
      ((continuous_const.mul Real.continuous_exp).continuousOn.mul hjac_cont)
  exact ⟨hU_cont, hU_mem, hwt_nn, hwt_le, hwt_cont⟩

lemma b3_cpow_conj_mul {z : ℂ} (hz : 0 < z.re) {σ γ1 γ2 : ℝ} :
    z ^ (-(((σ : ℂ) + (γ1 : ℂ) * I))) *
      starRingEnd ℂ (z ^ (-(((σ : ℂ) + (γ2 : ℂ) * I)))) =
    ((‖z‖ ^ (-2 * σ) * Real.exp ((γ1 + γ2) * z.arg) : ℝ) : ℂ) *
      Complex.exp ((((γ2 - γ1) * Real.log ‖z‖ : ℝ) : ℂ) * I) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; linarith
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.cpow_def_of_ne_zero hz0,
    ← Complex.exp_conj, ← Complex.exp_add,
    Real.rpow_def_of_pos hznorm, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp,
    mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  apply Complex.ext
  · simp [Complex.log_re, Complex.log_im]; ring
  · simp [Complex.log_re, Complex.log_im]; ring

lemma b3_cpow_norm_opp {z : ℂ} (hz : 0 < z.re) {σ γ : ℝ} (hsign : γ * z.arg ≤ 0) :
    ‖z ^ (-(((σ : ℂ) + (γ : ℂ) * I)))‖ ≤ ‖z‖ ^ (-σ) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; linarith
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.norm_exp, Real.rpow_def_of_pos hznorm]
  apply Real.exp_le_exp.mpr
  have hre : (Complex.log z * -((σ : ℂ) + (γ : ℂ) * I)).re = -σ * Real.log ‖z‖ + γ * z.arg := by
    simp [Complex.log_re, Complex.log_im]; ring
  rw [hre]
  linarith

lemma b3_same_sign_pair_pos {N U T σ a b : ℝ} (hN : 0 < N) (hU : 0 < U)
    (hTU : T = N * U) (hT : 1 ≤ T) (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    (∫ t : ℝ in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
      ((kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) : ℝ) : ℂ) *
        (wLap N (uOf U T t) ^ (-(((σ : ℂ) + ((-a : ℝ) : ℂ) * I))) *
          starRingEnd ℂ (wLap N (uOf U T t) ^ (-(((σ : ℂ) + ((-b : ℝ) : ℂ) * I)))))) =
      (((2 * Real.pi * U) ^ (1 - 2 * σ) * Real.exp (Real.pi * (a + b) / 2) : ℝ) : ℂ) *
        Complex.exp ((((a - b) * Real.log (2 * Real.pi * U) : ℝ) : ℂ) * I) *
          crossKernel (1 - 2 * σ) T a b := by
  have h2piU : 0 < 2 * Real.pi * U := by positivity
  have hlo_le_hi : Real.log (53 / 100 : ℝ) ≤ Real.log (3 : ℝ) :=
    Real.log_le_log (by norm_num) (by norm_num)
  let cfac : ℂ :=
    (((2 * Real.pi * U) ^ (1 - 2 * σ) * Real.exp (Real.pi * (a + b) / 2) : ℝ) : ℂ) *
      Complex.exp ((((a - b) * Real.log (2 * Real.pi * U) : ℝ) : ℂ) * I)
  have hcongr : EqOn
      (fun t : ℝ =>
        ((kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) : ℝ) : ℂ) *
          (wLap N (uOf U T t) ^ (-(((σ : ℂ) + ((-a : ℝ) : ℂ) * I))) *
            starRingEnd ℂ (wLap N (uOf U T t) ^ (-(((σ : ℂ) + ((-b : ℝ) : ℂ) * I))))))
      (fun t : ℝ =>
        cfac * (((kappaTilt (1 - 2 * σ) t * hJac T t * Real.exp (-(a + b) * yAng T t) : ℝ) : ℂ) *
          Complex.exp (((a - b) * t : ℝ) * I)))
      (Set.uIcc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) := by
    intro t ht
    dsimp only
    rw [Set.uIcc_of_le hlo_le_hi] at ht
    obtain ⟨_, hnorm_p, _, harg_p, _, _, _, _, _⟩ := wLap_uOf_props hN hU hTU hT ht
    have hzre : 0 < (wLap N (uOf U T t)).re := by rw [b3_wLap_re]; exact inv_pos.mpr hN
    rw [b3_cpow_conj_mul hzre, hnorm_p, harg_p]
    have hlog_norm : Real.log (2 * Real.pi * U * Real.exp t) = Real.log (2 * Real.pi * U) + t := by
      rw [Real.log_mul h2piU.ne' (Real.exp_pos t).ne', Real.log_exp]
    have hrpow_norm :
        (2 * Real.pi * U * Real.exp t) * (2 * Real.pi * U * Real.exp t) ^ (-2 * σ) =
          (2 * Real.pi * U) ^ (1 - 2 * σ) * Real.exp ((1 - 2 * σ) * t) := by
      rw [Real.mul_rpow h2piU.le (Real.exp_pos t).le,
        ← Real.exp_mul, show t * (-2 * σ) = (-2 * σ) * t by ring]
      have h1 : (2 * Real.pi * U) * (2 * Real.pi * U) ^ (-2 * σ) = (2 * Real.pi * U) ^ (1 - 2 * σ) := by
        rw [show (1 - 2 * σ : ℝ) = 1 + (-2 * σ) by ring, Real.rpow_add h2piU, Real.rpow_one]
      have h2 : Real.exp t * Real.exp ((-2 * σ) * t) = Real.exp ((1 - 2 * σ) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        (2 * Real.pi * U * Real.exp t) * ((2 * Real.pi * U) ^ (-2 * σ) * Real.exp ((-2 * σ) * t))
            = ((2 * Real.pi * U) * (2 * Real.pi * U) ^ (-2 * σ)) *
                (Real.exp t * Real.exp ((-2 * σ) * t)) := by ring
        _ = (2 * Real.pi * U) ^ (1 - 2 * σ) * Real.exp ((1 - 2 * σ) * t) := by rw [h1, h2]
    have hexp_ang :
        Real.exp ((-a + -b) * -(Real.pi / 2 - yAng T t)) =
          Real.exp (Real.pi * (a + b) / 2) * Real.exp (-(a + b) * yAng T t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_osc :
        Complex.exp ((((-b - -a) * (Real.log (2 * Real.pi * U) + t) : ℝ) : ℂ) * I) =
          Complex.exp ((((a - b) * Real.log (2 * Real.pi * U) : ℝ) : ℂ) * I) *
            Complex.exp (((a - b) * t : ℝ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hlog_norm, hexp_ang, hexp_osc]
    dsimp only [cfac, kappaTilt]
    have hreal :
        kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) *
          ((2 * Real.pi * U * Real.exp t) ^ (-2 * σ) *
            (Real.exp (Real.pi * (a + b) / 2) * Real.exp (-(a + b) * yAng T t))) =
        ((2 * Real.pi * U) ^ (1 - 2 * σ) * Real.exp (Real.pi * (a + b) / 2)) *
          (kappaBump t * Real.exp ((1 - 2 * σ) * t) * hJac T t * Real.exp (-(a + b) * yAng T t)) := by
      calc
        kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) *
            ((2 * Real.pi * U * Real.exp t) ^ (-2 * σ) *
              (Real.exp (Real.pi * (a + b) / 2) * Real.exp (-(a + b) * yAng T t)))
            = kappaBump t * hJac T t *
                ((2 * Real.pi * U * Real.exp t) * (2 * Real.pi * U * Real.exp t) ^ (-2 * σ)) *
                Real.exp (Real.pi * (a + b) / 2) * Real.exp (-(a + b) * yAng T t) := by ring
        _ = kappaBump t * hJac T t *
              ((2 * Real.pi * U) ^ (1 - 2 * σ) * Real.exp ((1 - 2 * σ) * t)) *
              Real.exp (Real.pi * (a + b) / 2) * Real.exp (-(a + b) * yAng T t) := by rw [hrpow_norm]
        _ = _ := by ring
    have hrealC :
        ((kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) : ℝ) : ℂ) *
          (((2 * Real.pi * U * Real.exp t) ^ (-2 * σ) *
            (Real.exp (Real.pi * (a + b) / 2) * Real.exp (-(a + b) * yAng T t)) : ℝ) : ℂ) =
        (((2 * Real.pi * U) ^ (1 - 2 * σ) * Real.exp (Real.pi * (a + b) / 2) : ℝ) : ℂ) *
          ((kappaBump t * Real.exp ((1 - 2 * σ) * t) * hJac T t * Real.exp (-(a + b) * yAng T t) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hreal]
    calc
      ((kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) : ℝ) : ℂ) *
          ((((2 * Real.pi * U * Real.exp t) ^ (-2 * σ) *
            (Real.exp (Real.pi * (a + b) / 2) * Real.exp (-(a + b) * yAng T t)) : ℝ) : ℂ) *
            (Complex.exp ((((a - b) * Real.log (2 * Real.pi * U) : ℝ) : ℂ) * I) *
              Complex.exp (((a - b) * t : ℝ) * I)))
          = (((kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) : ℝ) : ℂ) *
              (((2 * Real.pi * U * Real.exp t) ^ (-2 * σ) *
                (Real.exp (Real.pi * (a + b) / 2) * Real.exp (-(a + b) * yAng T t)) : ℝ) : ℂ)) *
              (Complex.exp ((((a - b) * Real.log (2 * Real.pi * U) : ℝ) : ℂ) * I) *
                Complex.exp (((a - b) * t : ℝ) * I)) := by ring
      _ = ((((2 * Real.pi * U) ^ (1 - 2 * σ) * Real.exp (Real.pi * (a + b) / 2) : ℝ) : ℂ) *
            ((kappaBump t * Real.exp ((1 - 2 * σ) * t) * hJac T t * Real.exp (-(a + b) * yAng T t) : ℝ) : ℂ)) *
            (Complex.exp ((((a - b) * Real.log (2 * Real.pi * U) : ℝ) : ℂ) * I) *
              Complex.exp (((a - b) * t : ℝ) * I)) := by rw [hrealC]
      _ = _ := by ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  rfl

lemma b3_same_sign_pair_neg {N U T σ a b : ℝ} (hN : 0 < N) (hU : 0 < U)
    (hTU : T = N * U) (hT : 1 ≤ T) (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    (∫ t : ℝ in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
      ((kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) : ℝ) : ℂ) *
        (wLap N (-(uOf U T t)) ^ (-(((σ : ℂ) + (a : ℂ) * I))) *
          starRingEnd ℂ (wLap N (-(uOf U T t)) ^ (-(((σ : ℂ) + (b : ℂ) * I)))))) =
      (((2 * Real.pi * U) ^ (1 - 2 * σ) * Real.exp (Real.pi * (a + b) / 2) : ℝ) : ℂ) *
        Complex.exp ((((b - a) * Real.log (2 * Real.pi * U) : ℝ) : ℂ) * I) *
          crossKernel (1 - 2 * σ) T b a := by
  have h2piU : 0 < 2 * Real.pi * U := by positivity
  have hlo_le_hi : Real.log (53 / 100 : ℝ) ≤ Real.log (3 : ℝ) :=
    Real.log_le_log (by norm_num) (by norm_num)
  let cfac : ℂ :=
    (((2 * Real.pi * U) ^ (1 - 2 * σ) * Real.exp (Real.pi * (a + b) / 2) : ℝ) : ℂ) *
      Complex.exp ((((b - a) * Real.log (2 * Real.pi * U) : ℝ) : ℂ) * I)
  have hcongr : EqOn
      (fun t : ℝ =>
        ((kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) : ℝ) : ℂ) *
          (wLap N (-(uOf U T t)) ^ (-(((σ : ℂ) + (a : ℂ) * I))) *
            starRingEnd ℂ (wLap N (-(uOf U T t)) ^ (-(((σ : ℂ) + (b : ℂ) * I))))))
      (fun t : ℝ =>
        cfac * (((kappaTilt (1 - 2 * σ) t * hJac T t * Real.exp (-(b + a) * yAng T t) : ℝ) : ℂ) *
          Complex.exp (((b - a) * t : ℝ) * I)))
      (Set.uIcc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) := by
    intro t ht
    dsimp only
    rw [Set.uIcc_of_le hlo_le_hi] at ht
    obtain ⟨_, _, hnorm_n, _, harg_n, _, _, _, _⟩ := wLap_uOf_props hN hU hTU hT ht
    have hzre : 0 < (wLap N (-(uOf U T t))).re := by rw [b3_wLap_re]; exact inv_pos.mpr hN
    rw [b3_cpow_conj_mul hzre, hnorm_n, harg_n]
    have hlog_norm : Real.log (2 * Real.pi * U * Real.exp t) = Real.log (2 * Real.pi * U) + t := by
      rw [Real.log_mul h2piU.ne' (Real.exp_pos t).ne', Real.log_exp]
    have hrpow_norm :
        (2 * Real.pi * U * Real.exp t) * (2 * Real.pi * U * Real.exp t) ^ (-2 * σ) =
          (2 * Real.pi * U) ^ (1 - 2 * σ) * Real.exp ((1 - 2 * σ) * t) := by
      rw [Real.mul_rpow h2piU.le (Real.exp_pos t).le,
        ← Real.exp_mul, show t * (-2 * σ) = (-2 * σ) * t by ring]
      have h1 : (2 * Real.pi * U) * (2 * Real.pi * U) ^ (-2 * σ) = (2 * Real.pi * U) ^ (1 - 2 * σ) := by
        rw [show (1 - 2 * σ : ℝ) = 1 + (-2 * σ) by ring, Real.rpow_add h2piU, Real.rpow_one]
      have h2 : Real.exp t * Real.exp ((-2 * σ) * t) = Real.exp ((1 - 2 * σ) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        (2 * Real.pi * U * Real.exp t) * ((2 * Real.pi * U) ^ (-2 * σ) * Real.exp ((-2 * σ) * t))
            = ((2 * Real.pi * U) * (2 * Real.pi * U) ^ (-2 * σ)) *
                (Real.exp t * Real.exp ((-2 * σ) * t)) := by ring
        _ = (2 * Real.pi * U) ^ (1 - 2 * σ) * Real.exp ((1 - 2 * σ) * t) := by rw [h1, h2]
    have hexp_ang :
        Real.exp ((a + b) * (Real.pi / 2 - yAng T t)) =
          Real.exp (Real.pi * (a + b) / 2) * Real.exp (-(b + a) * yAng T t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_osc :
        Complex.exp ((((b - a) * (Real.log (2 * Real.pi * U) + t) : ℝ) : ℂ) * I) =
          Complex.exp ((((b - a) * Real.log (2 * Real.pi * U) : ℝ) : ℂ) * I) *
            Complex.exp (((b - a) * t : ℝ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hlog_norm, hexp_ang, hexp_osc]
    dsimp only [cfac, kappaTilt]
    have hreal :
        kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) *
          ((2 * Real.pi * U * Real.exp t) ^ (-2 * σ) *
            (Real.exp (Real.pi * (a + b) / 2) * Real.exp (-(b + a) * yAng T t))) =
        ((2 * Real.pi * U) ^ (1 - 2 * σ) * Real.exp (Real.pi * (a + b) / 2)) *
          (kappaBump t * Real.exp ((1 - 2 * σ) * t) * hJac T t * Real.exp (-(b + a) * yAng T t)) := by
      calc
        kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) *
            ((2 * Real.pi * U * Real.exp t) ^ (-2 * σ) *
              (Real.exp (Real.pi * (a + b) / 2) * Real.exp (-(b + a) * yAng T t)))
            = kappaBump t * hJac T t *
                ((2 * Real.pi * U * Real.exp t) * (2 * Real.pi * U * Real.exp t) ^ (-2 * σ)) *
                Real.exp (Real.pi * (a + b) / 2) * Real.exp (-(b + a) * yAng T t) := by ring
        _ = kappaBump t * hJac T t *
              ((2 * Real.pi * U) ^ (1 - 2 * σ) * Real.exp ((1 - 2 * σ) * t)) *
              Real.exp (Real.pi * (a + b) / 2) * Real.exp (-(b + a) * yAng T t) := by rw [hrpow_norm]
        _ = _ := by ring
    have hrealC :
        ((kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) : ℝ) : ℂ) *
          (((2 * Real.pi * U * Real.exp t) ^ (-2 * σ) *
            (Real.exp (Real.pi * (a + b) / 2) * Real.exp (-(b + a) * yAng T t)) : ℝ) : ℂ) =
        (((2 * Real.pi * U) ^ (1 - 2 * σ) * Real.exp (Real.pi * (a + b) / 2) : ℝ) : ℂ) *
          ((kappaBump t * Real.exp ((1 - 2 * σ) * t) * hJac T t * Real.exp (-(b + a) * yAng T t) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hreal]
    calc
      ((kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) : ℝ) : ℂ) *
          ((((2 * Real.pi * U * Real.exp t) ^ (-2 * σ) *
            (Real.exp (Real.pi * (a + b) / 2) * Real.exp (-(b + a) * yAng T t)) : ℝ) : ℂ) *
            (Complex.exp ((((b - a) * Real.log (2 * Real.pi * U) : ℝ) : ℂ) * I) *
              Complex.exp (((b - a) * t : ℝ) * I)))
          = (((kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) : ℝ) : ℂ) *
              (((2 * Real.pi * U * Real.exp t) ^ (-2 * σ) *
                (Real.exp (Real.pi * (a + b) / 2) * Real.exp (-(b + a) * yAng T t)) : ℝ) : ℂ)) *
              (Complex.exp ((((b - a) * Real.log (2 * Real.pi * U) : ℝ) : ℂ) * I) *
                Complex.exp (((b - a) * t : ℝ) * I)) := by ring
      _ = ((((2 * Real.pi * U) ^ (1 - 2 * σ) * Real.exp (Real.pi * (a + b) / 2) : ℝ) : ℂ) *
            ((kappaBump t * Real.exp ((1 - 2 * σ) * t) * hJac T t * Real.exp (-(b + a) * yAng T t) : ℝ) : ℂ)) *
            (Complex.exp ((((b - a) * Real.log (2 * Real.pi * U) : ℝ) : ℂ) * I) *
              Complex.exp (((b - a) * t : ℝ) * I)) := by rw [hrealC]
      _ = _ := by ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  rfl

lemma b3_int_inv_one_add_sq_sum :
    Summable (fun d : ℤ => (1 : ℝ) / (1 + (d : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ) ^ 2)) := by
    have h2 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    rw [← summable_nat_add_iff 1]
    refine (h2.comp_injective (add_left_injective 1)).of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    dsimp only [Function.comp_def]
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, hnat.congr fun n => by simp⟩

lemma b3_finite_double_sum_cauchy_conv (M : ℕ) {m : ℕ → ℝ} (_hm_nn : ∀ n, 0 ≤ m n) :
    (∑ n ∈ Finset.range M, ∑ k ∈ Finset.range M, m n * m k / (1 + ((n : ℝ) - (k : ℝ)) ^ 2)) ≤
      (∑' d : ℤ, (1 : ℝ) / (1 + (d : ℝ) ^ 2)) * (∑ n ∈ Finset.range M, (m n) ^ 2) := by
  let S_int : ℝ := ∑' d : ℤ, (1 : ℝ) / (1 + (d : ℝ) ^ 2)
  have hS_sum := b3_int_inv_one_add_sq_sum
  have hrow_sum : ∀ n : ℕ, (∑ k ∈ Finset.range M, (1 : ℝ) / (1 + ((n : ℝ) - (k : ℝ)) ^ 2)) ≤ S_int := by
    intro n
    let f : ℕ → ℤ := fun k => (n : ℤ) - (k : ℤ)
    have hf_inj : Function.Injective f := fun k1 k2 h => by dsimp [f] at h; omega
    have heq : (∑ k ∈ Finset.range M, (1 : ℝ) / (1 + ((n : ℝ) - (k : ℝ)) ^ 2)) =
        ∑ d ∈ (Finset.range M).image f, (1 : ℝ) / (1 + (d : ℝ) ^ 2) := by
      rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
      apply Finset.sum_congr rfl; intro k _; dsimp [f]; push_cast; rfl
    rw [heq]
    exact hS_sum.sum_le_tsum _ (fun _ _ => by positivity)
  have hstep1 :
      (∑ n ∈ Finset.range M, ∑ k ∈ Finset.range M, m n * m k / (1 + ((n : ℝ) - (k : ℝ)) ^ 2)) ≤
        (1 / 2) * (∑ n ∈ Finset.range M, ∑ k ∈ Finset.range M, (m n) ^ 2 / (1 + ((n : ℝ) - (k : ℝ)) ^ 2)) +
        (1 / 2) * (∑ n ∈ Finset.range M, ∑ k ∈ Finset.range M, (m k) ^ 2 / (1 + ((n : ℝ) - (k : ℝ)) ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro n _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro k _
    have h1 : m n * m k ≤ (1 / 2) * (m n) ^ 2 + (1 / 2) * (m k) ^ 2 := by
      nlinarith [sq_nonneg (m n - m k)]
    have hpos : 0 < 1 + ((n : ℝ) - (k : ℝ)) ^ 2 := by positivity
    have h2 := div_le_div_of_nonneg_right h1 hpos.le
    rw [add_div] at h2
    linarith [show (1 / 2) * ((m n) ^ 2 / (1 + ((n : ℝ) - (k : ℝ)) ^ 2)) =
        (1 / 2) * (m n) ^ 2 / (1 + ((n : ℝ) - (k : ℝ)) ^ 2) by ring,
      show (1 / 2) * ((m k) ^ 2 / (1 + ((n : ℝ) - (k : ℝ)) ^ 2)) =
        (1 / 2) * (m k) ^ 2 / (1 + ((n : ℝ) - (k : ℝ)) ^ 2) by ring]
  have hpart1 :
      (∑ n ∈ Finset.range M, ∑ k ∈ Finset.range M, (m n) ^ 2 / (1 + ((n : ℝ) - (k : ℝ)) ^ 2)) ≤
        S_int * ∑ n ∈ Finset.range M, (m n) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro n _
    have heq : (∑ k ∈ Finset.range M, (m n) ^ 2 / (1 + ((n : ℝ) - (k : ℝ)) ^ 2)) =
        (m n) ^ 2 * ∑ k ∈ Finset.range M, (1 : ℝ) / (1 + ((n : ℝ) - (k : ℝ)) ^ 2) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    rw [heq, mul_comm S_int]
    exact mul_le_mul_of_nonneg_left (hrow_sum n) (sq_nonneg _)
  have hpart2 :
      (∑ n ∈ Finset.range M, ∑ k ∈ Finset.range M, (m k) ^ 2 / (1 + ((n : ℝ) - (k : ℝ)) ^ 2)) ≤
        S_int * ∑ k ∈ Finset.range M, (m k) ^ 2 := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun k _ => ?_).trans hpart1
    apply le_of_eq; apply Finset.sum_congr rfl; intro n _; congr 1; ring
  linarith

lemma b3_geom_weighted_sum {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    Summable (fun n : ℕ => (1 + (n : ℝ) / T) ^ 2 * Real.exp (-2 * c * (n : ℝ) / T)) ∧
    (∑' n : ℕ, (1 + (n : ℝ) / T) ^ 2 * Real.exp (-2 * c * (n : ℝ) / T)) ≤
      (1 + 2 / c) ^ 2 * (1 + T / c) := by
  have hT_pos : 0 < T := by linarith
  have hstep : ∀ n : ℕ,
      (1 + (n : ℝ) / T) ^ 2 * Real.exp (-2 * c * (n : ℝ) / T) ≤
        (1 + 2 / c) ^ 2 * Real.exp (-c * (n : ℝ) / T) := by
    intro n
    let r : ℝ := c * (n : ℝ) / T
    have hr_nn : 0 ≤ r := by dsimp [r]; positivity
    have h1 : 1 + (n : ℝ) / T ≤ (1 + 2 / c) * Real.exp (r / 2) := by
      have hex := Real.add_one_le_exp (r / 2)
      have h1e : 1 ≤ Real.exp (r / 2) := Real.one_le_exp (by linarith)
      have heq : (n : ℝ) / T = (2 / c) * (r / 2) := by dsimp [r]; field_simp [hc.ne']
      nlinarith [div_pos (show (0 : ℝ) < 2 by norm_num) hc]
    have h2 : (1 + (n : ℝ) / T) ^ 2 ≤ (1 + 2 / c) ^ 2 * Real.exp r := by
      have h := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, show 2 * (r / 2) = r by ring] at h
      exact h
    have he2 : Real.exp (-2 * c * (n : ℝ) / T) = Real.exp (-r) * Real.exp (-r) := by
      rw [← Real.exp_add]; congr 1; dsimp [r]; ring
    rw [he2, show -c * (n : ℝ) / T = -r by dsimp [r]; ring]
    calc
      (1 + (n : ℝ) / T) ^ 2 * (Real.exp (-r) * Real.exp (-r))
          ≤ ((1 + 2 / c) ^ 2 * Real.exp r) * (Real.exp (-r) * Real.exp (-r)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (1 + 2 / c) ^ 2 * Real.exp (-r) := by
            rw [mul_assoc, ← mul_assoc (Real.exp r), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  let q_r : ℝ := Real.exp (-c / T)
  have hq_pos : 0 < q_r := Real.exp_pos _
  have hq_lt1 : q_r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hT_pos)
  have hgeom : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) / T)) := by
    refine (summable_geometric_of_lt_one hq_pos.le hq_lt1).congr fun n => ?_
    dsimp [q_r]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hsum : Summable (fun n : ℕ => (1 + (n : ℝ) / T) ^ 2 * Real.exp (-2 * c * (n : ℝ) / T)) :=
    (hgeom.mul_left ((1 + 2 / c) ^ 2)).of_nonneg_of_le (fun _ => by positivity) hstep
  refine ⟨hsum, ?_⟩
  have hle := hsum.tsum_le_tsum hstep (hgeom.mul_left ((1 + 2 / c) ^ 2))
  rw [tsum_mul_left] at hle
  have hgeom_val : (∑' n : ℕ, Real.exp (-c * (n : ℝ) / T)) ≤ 1 + T / c := by
    have heq : (fun n : ℕ => Real.exp (-c * (n : ℝ) / T)) = fun n => q_r ^ n := by
      funext n; dsimp [q_r]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq, tsum_geometric_of_lt_one hq_pos.le hq_lt1]
    have hex : 1 + c / T ≤ Real.exp (c / T) := by linarith [Real.add_one_le_exp (c / T)]
    have hq_inv : q_r = (Real.exp (c / T))⁻¹ := by dsimp [q_r]; rw [neg_div, Real.exp_neg]
    have h1mq : (c / T) / (1 + c / T) ≤ 1 - q_r := by
      rw [hq_inv, div_le_iff₀ (by positivity)]
      have hpos := Real.exp_pos (c / T)
      have h1 : (1 - (Real.exp (c / T))⁻¹) * Real.exp (c / T) = Real.exp (c / T) - 1 := by
        field_simp [hpos.ne']
      have h2 : (1 + c / T) * (Real.exp (c / T))⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ hpos]; linarith
      nlinarith
    have hinv_le : (1 - q_r)⁻¹ ≤ ((c / T) / (1 + c / T))⁻¹ :=
      inv_anti₀ (by positivity) h1mq
    refine hinv_le.trans_eq ?_
    field_simp [hc.ne', hT_pos.ne']
    ring
  exact hle.trans (mul_le_mul_of_nonneg_left hgeom_val (sq_nonneg _))

lemma b3_dyadic_cover_bound {N ξ C : ℝ} (hN : 9 ≤ N) (hξ0 : 0 < ξ) (hξhalf : ξ ≤ 1 / 2)
    (hC : 0 ≤ C) (g : ℝ → ℝ) (hg_nn : ∀ u, 0 ≤ g u) (hg_cont : Continuous g)
    (hcent : ∀ u : ℝ, |u| ≤ N⁻¹ → g u ≤ C * N * (LVal N) ^ 2)
    (hdyad : ∀ U : ℝ, N⁻¹ ≤ U → U ≤ 1 / 2 →
      (∫ u in U..(2 * U), g u) + (∫ u in (-(2 * U))..(-U), g u) ≤ C * (N * U) * (LVal N) ^ 2) :
    (∫ u in (-ξ)..ξ, g u) ≤ 6 * C * N * ξ * (LVal N) ^ 2 := by
  have hN0 : 0 < N := by linarith
  by_cases hsmall : ξ ≤ N⁻¹
  · have hmono := intervalIntegral.integral_mono_on (by linarith : -ξ ≤ ξ)
      (hg_cont.intervalIntegrable (-ξ) ξ (μ := volume)) intervalIntegrable_const
      (fun u hu => hcent u (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have : (ξ - -ξ) * (C * N * (LVal N) ^ 2) = 2 * C * N * ξ * (LVal N) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg hC hN0.le) (mul_nonneg hξ0.le (sq_nonneg (LVal N)))]
  · push Not at hsmall
    have hNξ_gt1 : 1 < N * ξ := by
      have := mul_lt_mul_of_pos_left hsmall hN0
      rwa [mul_inv_cancel₀ hN0.ne'] at this
    have hsplit :
        (∫ u in (-ξ)..ξ, g u) =
          (∫ u in (-N⁻¹)..(N⁻¹), g u) + (∫ u in (N⁻¹)..ξ, g u) + (∫ u in (-ξ)..(-N⁻¹), g u) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-ξ) (-N⁻¹) (μ := volume))
        (hg_cont.intervalIntegrable (-N⁻¹) (N⁻¹) (μ := volume))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-ξ) (N⁻¹) (μ := volume))
        (hg_cont.intervalIntegrable (N⁻¹) ξ (μ := volume))
      linarith
    have hcent_int : (∫ u in (-N⁻¹)..(N⁻¹), g u) ≤ 2 * C * N * ξ * (LVal N) ^ 2 := by
      have h1 := intervalIntegral.integral_mono_on (by linarith [inv_pos.mpr hN0] : -N⁻¹ ≤ N⁻¹)
        (hg_cont.intervalIntegrable (-N⁻¹) (N⁻¹) (μ := volume)) intervalIntegrable_const
        (fun u hu => hcent u (abs_le.mpr hu))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have h2 : (N⁻¹ - -N⁻¹) * (C * N * (LVal N) ^ 2) = 2 * C * (LVal N) ^ 2 := by
        field_simp [hN0.ne']; ring
      rw [h2] at h1
      have h3 : 1 ≤ N * ξ := hNξ_gt1.le
      nlinarith [mul_nonneg hC (sq_nonneg (LVal N))]
    let i0 : ℕ := Nat.log 2 (Nat.floor (N * ξ))
    have hfl_pos : 1 ≤ Nat.floor (N * ξ) := Nat.le_floor hNξ_gt1.le
    have hpow_le : (2 : ℝ) ^ i0 ≤ N * ξ := by
      have h1 : 2 ^ i0 ≤ Nat.floor (N * ξ) := Nat.pow_log_le_self 2 (by omega)
      have h2 : ((2 ^ i0 : ℕ) : ℝ) ≤ (Nat.floor (N * ξ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      exact h2.trans (Nat.floor_le (by positivity))
    have hpow_gt : N * ξ < (2 : ℝ) ^ (i0 + 1) := by
      have h1 : Nat.floor (N * ξ) < 2 ^ (i0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : (Nat.floor (N * ξ) : ℝ) + 1 ≤ ((2 ^ (i0 + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith [Nat.lt_floor_add_one (N * ξ)]
    have hpos_cover :
        (∫ u in (N⁻¹)..ξ, g u) + (∫ u in (-ξ)..(-N⁻¹), g u) ≤
          ∑ i ∈ Finset.range (i0 + 1),
            ((∫ u in ((2 : ℝ) ^ i / N)..(2 * ((2 : ℝ) ^ i / N)), g u) +
             (∫ u in (-(2 * ((2 : ℝ) ^ i / N)))..(-((2 : ℝ) ^ i / N)), g u)) := by
      have hsum_pos :
          (∑ i ∈ Finset.range (i0 + 1), ∫ u in ((2 : ℝ) ^ i / N)..(2 * ((2 : ℝ) ^ i / N)), g u) =
            ∫ u in (N⁻¹)..((2 : ℝ) ^ (i0 + 1) / N), g u := by
        have hgen : ∀ r : ℕ,
            (∑ i ∈ Finset.range r, ∫ u in ((2 : ℝ) ^ i / N)..(2 * ((2 : ℝ) ^ i / N)), g u) =
              ∫ u in (N⁻¹)..((2 : ℝ) ^ r / N), g u := by
          intro r
          induction r with
          | zero => simp [one_div]
          | succ r ih =>
            rw [Finset.sum_range_succ, ih,
              show 2 * ((2 : ℝ) ^ r / N) = (2 : ℝ) ^ (r + 1) / N by rw [pow_succ]; ring,
              intervalIntegral.integral_add_adjacent_intervals
                (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
        exact hgen (i0 + 1)
      have hsum_neg :
          (∑ i ∈ Finset.range (i0 + 1), ∫ u in (-(2 * ((2 : ℝ) ^ i / N)))..(-((2 : ℝ) ^ i / N)), g u) =
            ∫ u in (-((2 : ℝ) ^ (i0 + 1) / N))..(-N⁻¹), g u := by
        have hgen : ∀ r : ℕ,
            (∑ i ∈ Finset.range r, ∫ u in (-(2 * ((2 : ℝ) ^ i / N)))..(-((2 : ℝ) ^ i / N)), g u) =
              ∫ u in (-((2 : ℝ) ^ r / N))..(-N⁻¹), g u := by
          intro r
          induction r with
          | zero => simp [one_div]
          | succ r ih =>
            rw [Finset.sum_range_succ, ih,
              show 2 * ((2 : ℝ) ^ r / N) = (2 : ℝ) ^ (r + 1) / N by rw [pow_succ]; ring, add_comm,
              intervalIntegral.integral_add_adjacent_intervals
                (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
        exact hgen (i0 + 1)
      rw [Finset.sum_add_distrib, hsum_pos, hsum_neg]
      have hξ_le : ξ ≤ (2 : ℝ) ^ (i0 + 1) / N := (le_div_iff₀ hN0).mpr (by linarith)
      have hp : (∫ u in (N⁻¹)..ξ, g u) ≤ ∫ u in (N⁻¹)..((2 : ℝ) ^ (i0 + 1) / N), g u := by
        rw [intervalIntegral.integral_of_le hsmall.le, intervalIntegral.integral_of_le (hsmall.le.trans hξ_le)]
        exact setIntegral_mono_set hg_cont.integrableOn_Ioc (Eventually.of_forall hg_nn)
          (Eventually.of_forall fun u hu => ⟨hu.1, hu.2.trans hξ_le⟩)
      have hn : (∫ u in (-ξ)..(-N⁻¹), g u) ≤ ∫ u in (-((2 : ℝ) ^ (i0 + 1) / N))..(-N⁻¹), g u := by
        rw [intervalIntegral.integral_of_le (by linarith : -ξ ≤ -N⁻¹),
          intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_mono_set hg_cont.integrableOn_Ioc (Eventually.of_forall hg_nn)
          (Eventually.of_forall fun u hu => ⟨by linarith [hu.1], hu.2⟩)
      linarith
    have hdyad_sum :
        (∑ i ∈ Finset.range (i0 + 1),
          ((∫ u in ((2 : ℝ) ^ i / N)..(2 * ((2 : ℝ) ^ i / N)), g u) +
           (∫ u in (-(2 * ((2 : ℝ) ^ i / N)))..(-((2 : ℝ) ^ i / N)), g u))) ≤
          4 * C * N * ξ * (LVal N) ^ 2 := by
      have hterm : ∀ i ∈ Finset.range (i0 + 1),
          (∫ u in ((2 : ℝ) ^ i / N)..(2 * ((2 : ℝ) ^ i / N)), g u) +
            (∫ u in (-(2 * ((2 : ℝ) ^ i / N)))..(-((2 : ℝ) ^ i / N)), g u) ≤
            C * (2 : ℝ) ^ i * (LVal N) ^ 2 := by
        intro i hi
        have hi_le : i ≤ i0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hUi_lo : N⁻¹ ≤ (2 : ℝ) ^ i / N := by
          rw [← one_div]; exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) hN0.le
        have hUi_hi : (2 : ℝ) ^ i / N ≤ 1 / 2 := by
          have h1 : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ i0 := pow_le_pow_right₀ (by norm_num) hi_le
          have h2 : (2 : ℝ) ^ i / N ≤ ξ := (div_le_iff₀ hN0).mpr (by linarith)
          exact h2.trans hξhalf
        have h := hdyad ((2 : ℝ) ^ i / N) hUi_lo hUi_hi
        rwa [mul_div_cancel₀ _ hN0.ne'] at h
      refine (Finset.sum_le_sum hterm).trans ?_
      have hfactor : (∑ i ∈ Finset.range (i0 + 1), C * (2 : ℝ) ^ i * (LVal N) ^ 2) =
          (C * (LVal N) ^ 2) * ∑ i ∈ Finset.range (i0 + 1), (2 : ℝ) ^ i := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      have hgeom : (∑ i ∈ Finset.range (i0 + 1), (2 : ℝ) ^ i) = (2 : ℝ) ^ (i0 + 1) - 1 := by
        have := geom_sum_mul (2 : ℝ) (i0 + 1); linarith
      rw [hfactor, hgeom]
      have h2i1 : (2 : ℝ) ^ (i0 + 1) ≤ 2 * (N * ξ) := by rw [pow_succ]; linarith
      nlinarith [mul_nonneg hC (sq_nonneg (LVal N))]
    linarith [hsplit, hcent_int, hpos_cover, hdyad_sum]

/-! ### Zero-sum L2 bound (`ZChar`) -/

lemma b3_zeroSliceSum_eq_finset {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (z : ℂ) (k : ℤ) (hfin : (zeroSlice χ k).Finite) :
    zeroSliceSum χ z k =
      ∑ ρ ∈ hfin.toFinset,
        (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℂ) * GoldbachDensity.gammaKernel z ρ := by
  unfold zeroSliceSum
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)]
  · apply Finset.sum_congr rfl; intro ρ hρ
    rw [Set.indicator_of_mem (hfin.mem_toFinset.mp hρ)]
  · intro ρ hρ
    rw [Finset.mem_coe, hfin.mem_toFinset]
    by_contra hnot
    exact hρ (Set.indicator_of_notMem hnot _)

lemma b3_zeroSliceCount_eq_finset {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (k : ℤ) (hfin : (zeroSlice χ k).Finite) :
    (∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℝ)) =
      ∑ᶠ ρ : ℂ, (zeroSlice χ k).indicator
        (fun ρ => (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℝ)) ρ := by
  symm
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)]
  · apply Finset.sum_congr rfl; intro ρ hρ
    rw [Set.indicator_of_mem (hfin.mem_toFinset.mp hρ)]
  · intro ρ hρ
    rw [Finset.mem_coe, hfin.mem_toFinset]
    by_contra hnot
    exact hρ (Set.indicator_of_notMem hnot _)

lemma b3_zeroSliceSum_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N : ℝ} (hN : 0 < N) (k : ℤ) (hfin : (zeroSlice χ k).Finite) :
    Continuous (fun u : ℝ => zeroSliceSum χ (wLap N u) k) := by
  have heq : (fun u : ℝ => zeroSliceSum χ (wLap N u) k) =
      fun u => ∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℂ) *
        GoldbachDensity.gammaKernel (wLap N u) ρ := by
    funext u; exact b3_zeroSliceSum_eq_finset χ (wLap N u) k hfin
  rw [heq]
  apply b3_continuous_sum
  intro ρ _
  unfold GoldbachDensity.gammaKernel
  exact continuous_const.mul (continuous_const.mul (b3_wLap_cpow_const_continuous hN (-ρ)))

lemma b3_zeroSlice_local_dom {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N M0 Kz : ℝ} (hN : 0 < N) (hM0 : 0 ≤ M0)
    (hSlice : ∀ k : ℤ, (zeroSlice χ k).Finite ∧
      (∑ᶠ ρ : ℂ, (zeroSlice χ k).indicator
        (fun ρ => (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℝ)) ρ) ≤
        Kz * Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|))) :
    let c0 : ℝ := N⁻¹ / (N⁻¹ + 2 * Real.pi * M0)
    (∀ k : ℤ, ∀ u : ℝ, |u| ≤ M0 →
      ‖zeroSliceSum χ (wLap N u) k‖ ≤
        (Real.sqrt (2 * Real.pi) * Real.sqrt N * Real.exp 1) *
          (Kz * Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|))) * Real.exp (-c0 * |(k : ℝ)|)) ∧
    Summable (fun k : ℤ =>
      (Real.sqrt (2 * Real.pi) * Real.sqrt N * Real.exp 1) *
        (Kz * Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|))) * Real.exp (-c0 * |(k : ℝ)|)) := by
  intro c0
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_neZero q
  constructor
  · intro k u hu
    have hre : (wLap N u).re = N⁻¹ := b3_wLap_re N u
    have hz_pos : 0 < (wLap N u).re := by rw [hre]; exact inv_pos.mpr hN
    have hnorm_lo : N⁻¹ ≤ ‖wLap N u‖ := by have := Complex.re_le_norm (wLap N u); rwa [hre] at this
    have hnorm_hi : ‖wLap N u‖ ≤ N⁻¹ + 2 * Real.pi * M0 := by
      have h := norm_sub_le ((N⁻¹ : ℝ) : ℂ) (2 * (Real.pi : ℂ) * (u : ℂ) * I)
      change ‖wLap N u‖ ≤ _ at h
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN), norm_mul,
        Complex.norm_ofNat, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one] at h
      nlinarith [Real.pi_pos]
    have hcz_ge : c0 ≤ (wLap N u).re / ‖wLap N u‖ := by
      rw [hre]; exact div_le_div_of_nonneg_left (inv_pos.mpr hN).le (lt_of_lt_of_le (inv_pos.mpr hN) hnorm_lo) hnorm_hi
    have hcz_le1 : (wLap N u).re / ‖wLap N u‖ ≤ 1 :=
      (div_le_one (lt_of_lt_of_le (inv_pos.mpr hN) hnorm_lo)).mpr (Complex.re_le_norm _)
    have hpow_le : ‖wLap N u‖ ^ (-(1 / 2) : ℝ) ≤ Real.sqrt N := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
      have h1 : (N⁻¹) ^ (1 / 2 : ℝ) ≤ ‖wLap N u‖ ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (inv_pos.mpr hN).le hnorm_lo (by norm_num)
      refine (inv_anti₀ (Real.rpow_pos_of_pos (inv_pos.mpr hN) _) h1).trans_eq ?_
      rw [Real.inv_rpow hN.le, inv_inv]
    obtain ⟨hfin, hcnt⟩ := hSlice k
    rw [b3_zeroSliceSum_eq_finset χ (wLap N u) k hfin]
    refine (norm_sum_le _ _).trans ?_
    let Mk := Real.sqrt (2 * Real.pi) * Real.sqrt N * Real.exp 1 * Real.exp (-c0 * |(k : ℝ)|)
    have hstep : ∑ ρ ∈ hfin.toFinset, ‖(analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℂ) *
        GoldbachDensity.gammaKernel (wLap N u) ρ‖ ≤
        (∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℝ)) * Mk := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum; intro ρ hρ
      have hmem := hfin.mem_toFinset.mp hρ
      have hreρ := Goldbach.regularizedL_zero_line χ LFunction_eq_zero_re hmem.1 hmem.2.2.2.2
      have hgm := GoldbachDensity.gamma_half_mellin_decay hreρ hz_pos
      have him_lb : |(k : ℝ)| - 1 ≤ |ρ.im| := by
        have h1 : |ρ.im - (k : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.2.2.1], by linarith [hmem.2.2.2.1]⟩
        have h2 : |(k : ℝ)| - |ρ.im| ≤ |(k : ℝ) - ρ.im| := abs_sub_abs_le_abs_sub _ _
        rw [abs_sub_comm] at h2; linarith
      have hexp : Real.exp (-((wLap N u).re / ‖wLap N u‖) * |ρ.im|) ≤ Real.exp 1 * Real.exp (-c0 * |(k : ℝ)|) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hc0_le1 : c0 ≤ 1 := hcz_ge.trans hcz_le1
        nlinarith [hcz_ge, him_lb, abs_nonneg ρ.im]
      rw [norm_mul, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hgm' : ‖GoldbachDensity.gammaKernel (wLap N u) ρ‖ ≤
          Real.sqrt (2 * Real.pi) * ‖wLap N u‖ ^ (-(1 / 2) : ℝ) *
            Real.exp (-((wLap N u).re / ‖wLap N u‖) * |ρ.im|) := by
        simpa only [GoldbachDensity.gammaKernel] using hgm
      calc
        ‖GoldbachDensity.gammaKernel (wLap N u) ρ‖
            ≤ Real.sqrt (2 * Real.pi) * Real.sqrt N * (Real.exp 1 * Real.exp (-c0 * |(k : ℝ)|)) := by
              refine hgm'.trans ?_
              have h1 := mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg (2 * Real.pi))
              exact mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
        _ = Mk := by dsimp [Mk]; ring
    refine hstep.trans ?_
    rw [b3_zeroSliceCount_eq_finset χ k hfin]
    calc
      (∑ᶠ ρ : ℂ, (zeroSlice χ k).indicator (fun ρ => (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℝ)) ρ) * Mk
          ≤ (Kz * Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|))) * Mk :=
            mul_le_mul_of_nonneg_right hcnt (by dsimp [Mk]; positivity)
      _ = _ := by dsimp [Mk]; ring
  · let T0 : ℝ := max 1 (1 / c0)
    have hT0 : 1 ≤ T0 := le_max_left _ _
    have hT0_pos : 0 < T0 := by linarith
    have hdom : ∀ k : ℤ,
        Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|)) * Real.exp (-c0 * |(k : ℝ)|) ≤
          (Real.log (2 * (q : ℝ) * (2 + T0)) + 2) * Real.exp (-|(k : ℝ)| / (2 * T0)) := by
      intro k
      have hc_le : -c0 * |(k : ℝ)| ≤ -|(k : ℝ)| / T0 := by
        have h1 : 1 / T0 ≤ c0 := (div_le_iff₀ hT0_pos).mpr (by
          have := (div_le_iff₀ hc0).mp (le_max_right 1 (1 / c0)); linarith)
        rw [neg_div]; nlinarith [abs_nonneg (k : ℝ), show |(k : ℝ)| / T0 = (1 / T0) * |(k : ℝ)| by ring]
      have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|)) :=
        Real.log_nonneg (by nlinarith [abs_nonneg (k : ℝ)])
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc_le) hlog_nn).trans
        (GoldbachDensity.laplace_log_damp (by linarith) hT0 (abs_nonneg _))
    have hgn : Summable (fun n : ℕ => Real.exp (-(n : ℝ) / (2 * T0))) := by
      simpa only [mul_neg, div_eq_mul_inv, neg_mul] using
        Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr (by positivity : 0 < 2 * T0)))
    have hgi : Summable (fun k : ℤ => Real.exp (-|(k : ℝ)| / (2 * T0))) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hgn.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)],
        hgn.congr fun n => by simp [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]⟩
    have hs := (hgi.mul_left (Real.log (2 * (q : ℝ) * (2 + T0)) + 2)).of_nonneg_of_le
      (fun k => mul_nonneg (Real.log_nonneg (by nlinarith [abs_nonneg (k : ℝ)])) (Real.exp_pos _).le) hdom
    exact (hs.mul_left ((Real.sqrt (2 * Real.pi) * Real.sqrt N * Real.exp 1) * Kz)).congr fun k => by ring

lemma b3_ZChar_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N : ℝ} (hN : 0 < N) : Continuous (fun u : ℝ => ZChar χ (wLap N u)) := by
  obtain ⟨Kz, _, hSlice⟩ := zeroSlice_bound
  rw [continuous_iff_continuousAt]
  intro u0
  have hball : Set.Icc (u0 - 1) (u0 + 1) ∈ 𝓝 u0 := Icc_mem_nhds (by linarith) (by linarith)
  have hdom := b3_zeroSlice_local_dom χ hN (show (0 : ℝ) ≤ |u0| + 1 by positivity) (hSlice q χ)
  have hcont_k : ∀ k : ℤ, ContinuousOn (fun u : ℝ => zeroSliceSum χ (wLap N u) k) (Set.Icc (u0 - 1) (u0 + 1)) :=
    fun k => (b3_zeroSliceSum_continuous χ hN k (hSlice q χ k).1).continuousOn
  exact (continuousOn_tsum hcont_k hdom.2 fun k u hu =>
    hdom.1 k u (abs_le.mpr ⟨by linarith [hu.1, neg_abs_le u0], by linarith [hu.2, le_abs_self u0]⟩)).continuousAt hball


end KCDevAdd
