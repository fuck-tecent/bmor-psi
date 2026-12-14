import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SliceSmooth
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.PrimeTransform

open MeasureTheory
open scoped ENNReal

namespace BilateralAnchor.Cost

noncomputable def sliceEnd (N : ℝ) (d : ℕ) : ℝ := N ^ ((d:ℝ)/1000)

noncomputable def sliceExp (N x : ℝ) := Real.exp (Real.log N / 1000 * x)

noncomputable def sliceTilt (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / (y * Real.log y))

theorem sliceTilt_measurable : Measurable sliceTilt := by
  unfold sliceTilt
  fun_prop

theorem sliceExp_continuous (N : ℝ) : Continuous (sliceExp N) := by
  unfold sliceExp
  fun_prop

theorem sliceExp_add (N x y : ℝ) :
    sliceExp N (x+y) = sliceExp N x * sliceExp N y := by
  simp only [sliceExp, mul_add, Real.exp_add]

variable {N : ℝ}

theorem sliceExp_nat (h : 1 < N) (d : ℕ) : sliceExp N d = sliceEnd N d := by
  rw [sliceExp, sliceEnd, Real.rpow_def_of_pos (by linarith : 0 < N)]
  congr 1
  ring

theorem sliceEnd_gt_one (h : 1 < N) {d : ℕ} (hd : 1 ≤ d) : 1 < sliceEnd N d :=
  Real.one_lt_rpow h (by positivity)

theorem sliceExp_strictMono (h : 1 < N) : StrictMono (sliceExp N) := by
  intro x y hxy
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy
    (div_pos (Real.log_pos h) (by norm_num)))

theorem sliceExp_surj (h : 1 < N) {y : ℝ} (hy : 0 < y) :
    sliceExp N (1000 * Real.log y / Real.log N) = y := by
  have hp := Real.log_pos h
  unfold sliceExp
  rw [show Real.log N / 1000 * (1000 * Real.log y / Real.log N) = Real.log y by field_simp,
    Real.exp_log hy]

theorem sliceExp_image (h : 1 < N) (l u : ℕ) :
    sliceExp N '' Set.Ioc (l:ℝ) u = Set.Ioc (sliceEnd N l) (sliceEnd N u) := by
  rw [← sliceExp_nat h, ← sliceExp_nat h]
  have hm := sliceExp_strictMono h
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨hm hz.1, hm.monotone hz.2⟩
  · intro hy
    have he := sliceExp_surj h ((Real.exp_pos _).trans hy.1)
    refine ⟨_, ⟨hm.lt_iff_lt.mp ?_, hm.le_iff_le.mp ?_⟩, he⟩
    · exact he.symm ▸ hy.1
    · exact he.symm ▸ hy.2

theorem sliceExp_lintegral (h : 1 < N) (S : Set ℝ) (hs : MeasurableSet S)
    (F : ℝ → ℝ≥0∞) :
    (∫⁻ y in sliceExp N '' S, F y) = ∫⁻ z in S,
      ENNReal.ofReal (sliceExp N z * (Real.log N / 1000)) * F (sliceExp N z) := by
  refine lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hs ?_
    ((sliceExp_strictMono h).monotone.monotoneOn S) F
  intro z _
  have hd : HasDerivAt (fun x : ℝ => Real.log N / 1000 * x) (Real.log N / 1000) z := by
    simpa using (hasDerivAt_id' z).const_mul (Real.log N / 1000)
  exact hd.exp.hasDerivWithinAt

/-- For the tilted measure dy/(y log y), the logarithmic coordinate eliminates
the scale N from the entire density. -/
theorem sliceTilt_change (h : 1 < N) (l u : ℕ) (hl : 1 ≤ l) (F : ℝ → ℝ≥0∞) :
    (∫⁻ y in Set.Ioc (sliceEnd N l) (sliceEnd N u), sliceTilt y * F y) =
      ∫⁻ z in Set.Ioc (l:ℝ) u, ENNReal.ofReal (1/z) * F (sliceExp N z) := by
  rw [← sliceExp_image h, sliceExp_lintegral h _ measurableSet_Ioc]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  have hz' : 0 < z := (Nat.cast_pos.mpr hl).trans hz.1
  have hp := Real.log_pos h
  have he : 0 < sliceExp N z := Real.exp_pos _
  rw [← mul_assoc, sliceTilt, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [show Real.log (sliceExp N z) = Real.log N / 1000 * z from Real.log_exp _]
  field_simp

end BilateralAnchor.Cost

open MeasureTheory
open scoped ENNReal

namespace BilateralAnchor.Cost

variable {ι : Type*} {lo hi : ι → ℕ} {N : ℝ}

noncomputable def sliceMass (lo hi : ι → ℕ) (L : List ι) (z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (sliceConv lo hi L z)

theorem sliceMass_measurable (h : sliceBands lo hi) (L : List ι) :
    Measurable (sliceMass lo hi L) :=
  (sliceConv_measurable h L).ennreal_ofReal

theorem sliceMass_add (h : sliceBands lo hi) (i j : ι) (L : List ι) (z : ℝ) :
    sliceMass lo hi (i::j::L) z =
      ∫⁻ u in Set.Ioc (lo i:ℝ) (hi i), ENNReal.ofReal (1/u) * sliceMass lo hi (j::L) (z-u) := by
  have ha : 1 ≤ (lo i:ℝ) := by exact_mod_cast (h i).1
  have hb : (lo i:ℝ) ≤ hi i := Nat.cast_le.mpr (h i).2.1
  have hInt := (sliceConv_int h (j::L) z _ _ ha hb).1
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (lo i:ℝ) (hi i))]
      (fun u => sliceConv lo hi (j::L) (z-u) / u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact div_nonneg (sliceConv_nonneg h _ _) ((Nat.cast_nonneg _).trans hu.1.le)
  rw [sliceMass, sliceConv, intervalIntegral.integral_of_le hb,
    ofReal_integral_eq_lintegral_ofReal hInt hnn]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu' : 0 < u := lt_of_le_of_lt (Nat.cast_nonneg _) hu.1
  rw [sliceMass, ← ENNReal.ofReal_mul (by positivity), one_div, div_eq_inv_mul]

theorem sliceMass_single (hN : 1 < N) (h : sliceBands lo hi) (i : ι) (F : ℝ → ℝ≥0∞) :
    (∫⁻ y in Set.Ioc (sliceEnd N (lo i)) (sliceEnd N (hi i)), sliceTilt y * F y) =
      ∫⁻ z, sliceMass lo hi [i] z * F (sliceExp N z) := by
  rw [sliceTilt_change hN _ _ (h i).1, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun z => ?_
  simp only [sliceMass, sliceConv, Set.indicator_apply, Set.mem_Ioc]
  split <;> simp

/-- Passing to logarithmic coordinates makes the product of the two
arguments an ordinary sum. Translation and Tonelli give the next density. -/
theorem sliceMass_step (hN : 1 < N) (h : sliceBands lo hi) (i j : ι) (L : List ι)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y in Set.Ioc (sliceEnd N (lo i)) (sliceEnd N (hi i)), sliceTilt y *
      ∫⁻ z, sliceMass lo hi (j::L) z * F (y * sliceExp N z)) =
      ∫⁻ z, sliceMass lo hi (i::j::L) z * F (sliceExp N z) := by
  let G (u z : ℝ) := ENNReal.ofReal (1/u) * sliceMass lo hi (j::L) (z-u)
  let H (u z : ℝ) := G u z * F (sliceExp N z)
  have hm : Measurable (Function.uncurry H) := by
    have h1 := sliceMass_measurable h (j::L)
    have h2 := (sliceExp_continuous N).measurable
    unfold H G
    simp only [Function.uncurry_def]
    fun_prop
  rw [sliceTilt_change hN _ _ (h i).1]
  calc
    _ = ∫⁻ u in Set.Ioc (lo i:ℝ) (hi i), ∫⁻ z, H u z := by
      refine lintegral_congr fun u => ?_
      rw [← lintegral_add_left_eq_self (H u) u, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp only [H, G, add_sub_cancel_left, sliceExp_add, mul_assoc]
    _ = ∫⁻ z, ∫⁻ u in Set.Ioc (lo i:ℝ) (hi i), H u z :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      refine lintegral_congr fun z => ?_
      have hg : Measurable (fun u => G u z) := by
        have h1 := sliceMass_measurable h (j::L)
        unfold G
        fun_prop
      rw [sliceMass_add h]
      exact lintegral_mul_const _ hg

end BilateralAnchor.Cost

open MeasureTheory Finset
open scoped ENNReal

namespace BilateralAnchor.Cost

variable {ι : Type*} {N : ℝ}

noncomputable def sliceTuple [Fintype ι] (μ : ι → Measure ℝ) (F : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y : ι → ℝ, (∏ i, sliceTilt (y i)) * F (∏ i, y i) ∂Measure.pi μ

theorem sliceTuple_equiv {κ : Type*} [Fintype ι] [Fintype κ] (μ : ι → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (e : κ ≃ ι) (F : ℝ → ℝ≥0∞) :
    sliceTuple μ F = sliceTuple (fun j => μ (e j)) F := by
  unfold sliceTuple
  rw [← (measurePreserving_piCongrLeft (α:=fun _ => ℝ) μ e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun y => ?_
  simp only [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

theorem sliceTuple_one (μ : Fin 1 → Measure ℝ) (F : ℝ → ℝ≥0∞) :
    sliceTuple μ F = ∫⁻ y, sliceTilt y * F y ∂μ 0 := by
  unfold sliceTuple
  simp only [Fintype.prod_unique]
  exact (measurePreserving_piUnique (X:=fun _ => ℝ) μ).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) (fun y => sliceTilt y * F y)

set_option maxHeartbeats 600000 in
theorem sliceTuple_cons {n : ℕ} (μ : Fin (n+1) → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    sliceTuple μ F =
      ∫⁻ y, sliceTilt y * sliceTuple (fun i : Fin n => μ i.succ) (fun z => F (y*z)) ∂μ 0 := by
  unfold sliceTuple
  rw [← (measurePreserving_piFinSuccAbove (α:=fun _ => ℝ) μ 0).symm.lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.prod_univ_succ, Fin.insertNth_zero]
  simp only [Fin.zero_succAbove, mul_assoc]
  rw [lintegral_prod]
  · refine lintegral_congr fun y => ?_
    exact lintegral_const_mul' (μ:=Measure.pi fun i : Fin n => μ i.succ)
      (sliceTilt y) (fun z : Fin n → ℝ => (∏ i, sliceTilt (z i)) * F (y * ∏ i, z i))
      ENNReal.ofReal_ne_top
  · have hm := sliceTilt_measurable
    have hG : Measurable (fun p : ℝ × (Fin n → ℝ) =>
      sliceTilt p.1 * ((∏ i, sliceTilt (p.2 i)) * F (p.1 * ∏ i, p.2 i))) := by fun_prop
    exact hG.aemeasurable

noncomputable def sliceInterval (N : ℝ) (lo hi : ι → ℕ) (i : ι) : Measure ℝ :=
  volume.restrict (Set.Ioc (sliceEnd N (lo i)) (sliceEnd N (hi i)))

instance sliceInterval_finite (N : ℝ) (lo hi : ι → ℕ) (i : ι) :
    IsFiniteMeasure (sliceInterval N lo hi i) := by
  unfold sliceInterval
  infer_instance

theorem sliceTuple_list (hN : 1 < N) {lo hi : ι → ℕ} (h : sliceBands lo hi)
    (L : List ι) (hL : L ≠ []) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    sliceTuple (fun i : Fin L.length => sliceInterval N lo hi (L.get i)) F =
      ∫⁻ z, sliceMass lo hi L z * F (sliceExp N z) := by
  induction L generalizing F with
  | nil => exact (hL rfl).elim
  | cons i L ih =>
    cases L with
    | nil =>
      rw [sliceTuple_one]
      exact sliceMass_single hN h i F
    | cons j L =>
      rw [sliceTuple_cons _ F hF, ← sliceMass_step hN h i j L F hF]
      refine lintegral_congr fun y => congrArg (sliceTilt y * ·) ?_
      exact ih (by simp) (fun z => F (y*z)) (hF.comp (measurable_const.mul measurable_id))

theorem sliceTuple_push [Fintype ι] [Nonempty ι] (hN : 1 < N) {lo hi : ι → ℕ}
    (h : sliceBands lo hi) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    sliceTuple (sliceInterval N lo hi) F =
      ∫⁻ z, sliceMass lo hi (univ : Finset ι).toList z * F (sliceExp N z) := by
  let L := (univ : Finset ι).toList
  have hm : ∀ i : ι, i ∈ L := fun i => by simp [L]
  have hn : L ≠ [] := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact List.ne_nil_of_mem (hm i)
  classical
  let e := List.Nodup.getEquivOfForallMemList L (nodup_toList univ) hm
  rw [sliceTuple_equiv _ e]
  exact sliceTuple_list hN h L hn F hF

end BilateralAnchor.Cost

open MeasureTheory Finset Filter
open scoped ENNReal

namespace BilateralAnchor.Cost

variable {ι : Type*} {N : ℝ} {lo hi : ι → ℕ}

noncomputable def sliceRaw (N : ℝ) (lo hi : ι → ℕ) (L : List ι) (y : ℝ) : ℝ :=
  1000 * sliceConv lo hi L (1000 * Real.log y / Real.log N) / Real.log N

theorem sliceRaw_nonneg (hN : 1 < N) (h : sliceBands lo hi) (L : List ι) (y : ℝ) :
    0 ≤ sliceRaw N lo hi L y :=
  div_nonneg (mul_nonneg (by norm_num) (sliceConv_nonneg h _ _)) (Real.log_pos hN).le

theorem sliceRaw_measurable (N : ℝ) (h : sliceBands lo hi) (L : List ι) :
    Measurable (sliceRaw N lo hi L) := by
  have hm := sliceConv_measurable h L
  unfold sliceRaw
  fun_prop

theorem sliceRaw_change (hN : 1 < N) (h : sliceBands lo hi) (L : List ι)
    (F : ℝ → ℝ≥0∞) :
    (∫⁻ n in Set.Ioi (0:ℝ), ENNReal.ofReal (sliceRaw N lo hi L n) * F n) =
      ∫⁻ z, sliceMass lo hi L z * (ENNReal.ofReal (sliceExp N z) * F (sliceExp N z)) := by
  have he : sliceExp N '' Set.univ = Set.Ioi 0 := by
    ext y
    constructor
    · rintro ⟨z,_,rfl⟩
      exact Real.exp_pos _
    · exact fun hy => ⟨_,Set.mem_univ _,sliceExp_surj hN hy⟩
  rw [← he, sliceExp_lintegral hN _ MeasurableSet.univ, Measure.restrict_univ]
  refine lintegral_congr fun z => ?_
  have hz : 0 < sliceExp N z := Real.exp_pos _
  have hp := Real.log_pos hN
  rw [← mul_assoc, ← mul_assoc, sliceMass,
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (sliceConv_nonneg h _ _)]
  have hlog : 1000 * Real.log (sliceExp N z) / Real.log N = z := by
    rw [sliceExp, Real.log_exp]
    field_simp
  rw [sliceRaw, hlog]
  congr 2
  field_simp

variable [Fintype ι]

theorem sliceInterval_ae (hN : 1 < N) (h : sliceBands lo hi) :
    ∀ᵐ y : ι → ℝ ∂Measure.pi (sliceInterval N lo hi), ∀ i, 1 < y i := by
  refine eventually_all.mpr fun i => Measure.tendsto_eval_ae_ae.eventually ?_
  unfold sliceInterval
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact (sliceEnd_gt_one hN (h i).1).trans hx.1

noncomputable def sliceWeight (y : ι → ℝ) : ℝ := ∏ i, (Real.log (y i))⁻¹

theorem sliceWeight_measurable : Measurable (sliceWeight (ι:=ι)) := by
  unfold sliceWeight
  fun_prop

theorem sliceWeight_nonneg {y : ι → ℝ} (hy : ∀ i, 1 < y i) :
    0 ≤ sliceWeight y :=
  prod_nonneg fun i _ => (inv_pos.mpr (Real.log_pos (hy i))).le

theorem sliceWeight_tilt {y : ι → ℝ} (hy : ∀ i, 1 < y i) :
    ENNReal.ofReal (sliceWeight y) = (∏ i, sliceTilt (y i)) * ENNReal.ofReal (∏ i, y i) := by
  have hp (i : ι) : 0 < y i := zero_lt_one.trans (hy i)
  rw [sliceWeight, ENNReal.ofReal_prod_of_nonneg
    (fun i _ => (inv_pos.mpr (Real.log_pos (hy i))).le),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (hp i).le), ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hi := hp i
  have hl := Real.log_pos (hy i)
  rw [sliceTilt, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem sliceWeight_push [Nonempty ι] (hN : 1 < N) (h : sliceBands lo hi)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y : ι → ℝ, ENNReal.ofReal (sliceWeight y) * F (∏ i, y i)
      ∂Measure.pi (sliceInterval N lo hi)) =
      ∫⁻ n in Set.Ioi (0:ℝ), ENNReal.ofReal (sliceRaw N lo hi univ.toList n) * F n := by
  rw [sliceRaw_change hN h,
    ← sliceTuple_push hN h (fun y => ENNReal.ofReal y * F y) (by fun_prop)]
  unfold sliceTuple
  refine lintegral_congr_ae ?_
  filter_upwards [sliceInterval_ae hN h] with y hy
  rw [sliceWeight_tilt hy, mul_assoc]

end BilateralAnchor.Cost

open MeasureTheory Finset
open scoped ENNReal

namespace BilateralAnchor.Cost

variable {ι : Type*} [Fintype ι] [Nonempty ι] {N : ℝ} {lo hi : ι → ℕ}

/-- The product of the coordinates sends the continuous prime model
to a one-dimensional measure with explicit density. -/
theorem sliceWeight_map (hN : 1 < N) (h : sliceBands lo hi) :
    ((Measure.pi (sliceInterval N lo hi)).withDensity
      (fun y => ENNReal.ofReal (sliceWeight y))).map (fun y => ∏ i, y i) =
    (volume.restrict (Set.Ioi (0:ℝ))).withDensity
      (fun n => ENNReal.ofReal (sliceRaw N lo hi univ.toList n)) := by
  classical
  have hp : Measurable (fun y : ι → ℝ => ∏ i, y i) := by fun_prop
  ext1 S hS
  rw [Measure.map_apply hp hS, withDensity_apply _ (hS.preimage hp), withDensity_apply _ hS,
    ← lintegral_indicator (hS.preimage hp), ← lintegral_indicator hS]
  have ht := sliceWeight_push hN h (S.indicator (fun _ => 1)) (measurable_const.indicator hS)
  simpa only [Set.indicator_apply, Set.mem_preimage, mul_ite, mul_zero, mul_one] using ht

theorem sliceWeight_integral (hN : 1 < N) (h : sliceBands lo hi)
    (F : ℝ → ℂ) (hF : Measurable F) :
    (∫ y : ι → ℝ, F (∏ i, y i) * ∏ i, (Real.log (y i) : ℂ)⁻¹
      ∂Measure.pi (sliceInterval N lo hi)) =
      ∫ n in Set.Ioi (0:ℝ), F n * (sliceRaw N lo hi univ.toList n : ℂ) := by
  have hp : Measurable (fun y : ι → ℝ => ∏ i, y i) := by fun_prop
  have he := congrArg (fun μ : Measure ℝ => ∫ n, F n ∂μ) (sliceWeight_map hN h)
  rw [integral_map hp.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul sliceWeight_measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) _,
    integral_withDensity_eq_integral_toReal_smul (sliceRaw_measurable N h _).ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) _] at he
  refine Eq.trans ?_ (he.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [sliceInterval_ae hN h] with y hy
    rw [ENNReal.toReal_ofReal (sliceWeight_nonneg hy), Complex.real_smul, mul_comm, sliceWeight,
      Complex.ofReal_prod]
    simp only [Complex.ofReal_inv]
  · refine integral_congr_ae (ae_of_all _ fun n => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (sliceRaw_nonneg hN h _ n), Complex.real_smul, mul_comm]

end BilateralAnchor.Cost

open MeasureTheory Finset

namespace BilateralAnchor.Cost

open Mellin

variable {ι : Type*} [Fintype ι] {N : ℝ}

theorem slice_phase_prod (t : ℝ) {y : ι → ℝ} (h : ∀ i, 1 < y i) :
    phase t (∏ i, y i) = ∏ i, phase t (y i) := by
  simp only [phase, Real.log_prod (fun i _ => (zero_lt_one.trans (h i)).ne'),
    Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

theorem slice_phase_integral [Nonempty ι] (hN : 1 < N) {lo hi : ι → ℕ}
    (h : sliceBands lo hi) (t : ℝ) (F : ℝ → ℂ) (hF : Measurable F) :
    (∫ y : ι → ℝ, F (∏ i, y i) * (∏ i, phase t (y i) / (Real.log (y i) : ℂ))
      ∂Measure.pi (sliceInterval N lo hi)) =
      ∫ n in Set.Ioi (0:ℝ), F n * phase t n * (sliceRaw N lo hi univ.toList n : ℂ) := by
  have hm : Measurable (fun n => F n * phase t n) := by
    unfold phase
    fun_prop
  rw [← sliceWeight_integral hN h _ hm]
  refine integral_congr_ae ?_
  filter_upwards [sliceInterval_ae hN h] with y hy
  simp only [slice_phase_prod t hy, div_eq_mul_inv, prod_mul_distrib, mul_assoc]

/-- The exact continuous main term after multiplying by log N and dividing
by the factorials of the multiplicities of the three types of factors. -/
theorem slice_main (a b c : ℕ) (hj : 1 ≤ a+b+c) (hN : 1 < N) (t : ℝ)
    (F : ℝ → ℂ) (hF : Measurable F) :
    ((Real.log N : ℂ) / ((fac a : ℂ) * fac b * fac c)) *
      (∫ y : Slots a b c → ℝ, F (∏ i, y i) *
          (∏ i, phase t (y i) / (Real.log (y i) : ℂ))
        ∂Measure.pi (fun i => volume.restrict
          (Set.Ioc (sliceEnd N (sliceLo i)) (sliceEnd N (sliceWide i))))) =
      ∫ n in Set.Ioi (0:ℝ), F n * phase t n * (sliceNorm a b c N n : ℂ) := by
  haveI : Nonempty (Slots a b c) := Fintype.card_pos_iff.mp (by rwa [slice_slot_card])
  have hlog : (Real.log N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hN).ne'
  have he := slice_phase_integral hN (sliceBands_wide a b c) t F hF
  unfold sliceInterval at he
  rw [he, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  unfold sliceRaw sliceNorm sliceDensity
  push_cast
  field_simp
  <;> ring

theorem slice_window (a b c : ℕ) (hj : 1 ≤ a+b+c) (hN : 1 < N) (t l u : ℝ) (hl : 0 ≤ l) :
    ((Real.log N : ℂ) / ((fac a : ℂ) * fac b * fac c)) *
      (∫ y : Slots a b c → ℝ,
        (if (∏ i, y i) ∈ Set.Ioc l u then (1:ℂ) else 0) *
          (∏ i, phase t (y i) / (Real.log (y i) : ℂ))
        ∂Measure.pi (fun i => volume.restrict
          (Set.Ioc (sliceEnd N (sliceLo i)) (sliceEnd N (sliceWide i))))) =
      ∫ n in Set.Ioc l u, phase t n * (sliceNorm a b c N n : ℂ) := by
  let F (n : ℝ) : ℂ := if n ∈ Set.Ioc l u then 1 else 0
  have hm : Measurable F := Measurable.ite measurableSet_Ioc measurable_const measurable_const
  refine (slice_main a b c hj hN t F hm).trans ?_
  have hs : Set.Ioc l u ⊆ Set.Ioi 0 := fun _ hn => hl.trans_lt hn.1
  have he : volume.restrict (Set.Ioc l u) =
      (volume.restrict (Set.Ioi 0)).restrict (Set.Ioc l u) := by
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_self_of_subset_left hs]
  rw [he, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  simp only [F, Set.indicator_apply, ite_mul, one_mul, zero_mul]

end BilateralAnchor.Cost
