import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

open MeasureTheory Set

private noncomputable def slabJ (ν : ℝ) : ℝ → ℝ :=
  (Ioc 0 ν).indicator (fun x => (Real.sqrt x)⁻¹)

private theorem slabJ_mass {ν : ℝ} (hν : 0 < ν) :
    (∫ x : ℝ, slabJ ν x) = 2 * Real.sqrt ν := by
  have eq : EqOn (fun x : ℝ => (Real.sqrt x)⁻¹) (fun x => x ^ (-(1/2 : ℝ))) (Ioc 0 ν) := by
    intro x hx
    dsimp only
    rw [Real.rpow_neg hx.1.le, Real.sqrt_eq_rpow]
  rw [slabJ, integral_indicator measurableSet_Ioc, setIntegral_congr_fun measurableSet_Ioc eq,
    ← intervalIntegral.integral_of_le hν.le, integral_rpow (Or.inl (by norm_num)),
    show -(1/2:ℝ)+1 = 1/2 by norm_num, Real.zero_rpow (by norm_num), Real.sqrt_eq_rpow]
  ring

private theorem slabJ_int {ν : ℝ} (hν : 0 < ν) : Integrable (slabJ ν) := by
  by_contra h
  have hp : 0 < ∫ x : ℝ, slabJ ν x := by rw [slabJ_mass hν]; positivity
  exact hp.ne' (integral_undef h)

private theorem slabJ_pos (ν x : ℝ) : 0 ≤ slabJ ν x := by
  unfold slabJ
  by_cases h : x ∈ Ioc 0 ν
  · rw [indicator_of_mem h]; positivity
  · rw [indicator_of_notMem h]

private noncomputable def slabSlice {n : ℕ} (g h : ℝ → ℝ) (i : Fin (n+1))
    (t : Fin (n+1) → ℝ) : ℝ :=
  h (1 - ∑ j, t j) * ∏ j, g (t (i.succAbove j))

set_option maxHeartbeats 800000 in
private theorem slabSlice_mass {n : ℕ} {g h : ℝ → ℝ}
    (mg : Measurable g) (mh : Measurable h) (ig : Integrable g) (ih : Integrable h)
    (pg : ∀ x, 0 ≤ g x) (ph : ∀ x, 0 ≤ h x) (i : Fin (n+1)) :
    Integrable (slabSlice g h i) ∧
    (∫ t, slabSlice g h i t) = (∫ x, h x) * (∫ x, g x)^n := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm _
  let P := fun y : Fin n → ℝ => ∏ j, g (y j)
  let b := fun y : Fin n → ℝ => 1 - ∑ j, y j
  let F := fun p : ℝ × (Fin n → ℝ) => h (b p.2 - p.1) * P p.2
  have eq : slabSlice g h i ∘ e = F := by
    funext p
    simp only [Function.comp_apply, slabSlice, i.sum_univ_succAbove, e,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, F, P, b]
    rw [← sub_sub, sub_right_comm]
  have ip : Integrable P := Integrable.fintype_prod (f := fun (_ : Fin n) => g)
    (μ := fun _ => volume) (fun _ => ig)
  have pp (y : Fin n → ℝ) : 0 ≤ P y := Finset.prod_nonneg (fun _ _ => pg _)
  have fm : Measurable F := by unfold F b P; fun_prop
  have inner (y : Fin n → ℝ) :
      (∫ x : ℝ, F (x,y)) = (∫ x, h x) * P y := by
    dsimp only [F]
    rw [integral_mul_const, integral_sub_left_eq_self]
  have fi : Integrable F (volume.prod volume) := by
    apply (integrable_prod_iff' fm.aestronglyMeasurable).mpr
    constructor
    · exact Filter.Eventually.of_forall fun y =>
        ((integrable_comp_sub_left h (b y)).mpr ih).mul_const (P y)
    · have nf (x : ℝ) (y : Fin n → ℝ) : ‖F (x,y)‖ = F (x,y) :=
        Real.norm_of_nonneg (mul_nonneg (ph _) (pp y))
      simp_rw [nf, inner]
      exact ip.const_mul _
  constructor
  · apply (hem.integrable_comp_emb e.measurableEmbedding).mp
    rw [eq]
    exact fi
  · rw [← hem.integral_comp']
    change (∫ p, (slabSlice g h i ∘ e) p ∂(volume.prod volume)) = _
    rw [eq, integral_prod_symm F fi]
    simp_rw [inner]
    rw [integral_const_mul]
    unfold P
    rw [integral_fintype_prod_volume_eq_pow, Fintype.card_fin]

private noncomputable def slabG (D : ℝ → ℝ) : ℝ → ℝ :=
  (Ioc 0 1).indicator (fun t => D t / t)

private theorem slabG_pos {D : ℝ → ℝ} (hD : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ D t ∧ D t ≤ 4)
    (x : ℝ) : 0 ≤ slabG D x := by
  unfold slabG
  by_cases h : x ∈ Ioc 0 1
  · rw [indicator_of_mem h]; exact div_nonneg (hD x h).1 h.1.le
  · rw [indicator_of_notMem h]

private def slabB (k : ℕ) (ν : ℝ) : Set (Fin k → ℝ) :=
  {t | (∀ i, t i ∈ Ioc (0 : ℝ) 1) ∧ 0 < 1 - ∑ i, t i ∧ 1 - ∑ i, t i ≤ ν}

private theorem slabB_meas (k : ℕ) (ν : ℝ) : MeasurableSet (slabB k ν) := by
  have eq : slabB k ν =
      (⋂ i, {t : Fin k → ℝ | t i ∈ Ioc (0 : ℝ) 1}) ∩
        ((fun t : Fin k → ℝ => 1 - ∑ i, t i) ⁻¹' (Ioc 0 ν)) := by
    ext t; simp [slabB]
  rw [eq]
  exact (MeasurableSet.iInter fun i => measurableSet_Ioc.preimage (measurable_pi_apply i)).inter
    (measurableSet_Ioc.preimage (by fun_prop))

private noncomputable def slabF (D : ℝ → ℝ) {k : ℕ} (t : Fin k → ℝ) :=
  (∏ i, D (t i)/t i) / Real.sqrt (1 - ∑ i, t i)

private noncomputable def slabM (D : ℝ → ℝ) (ν : ℝ) {n : ℕ} (t : Fin (n+1) → ℝ) :=
  (4/(1-ν)) * ∑ i, slabSlice (slabG D) (slabJ ν) i t

set_option maxHeartbeats 700000 in
private theorem slabDom {n : ℕ} {ν : ℝ} {D : ℝ → ℝ} (hν : ν < 1)
    (hD : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ D t ∧ D t ≤ 4) (t : Fin (n+1) → ℝ) :
    ‖(slabB (n+1) ν).indicator (slabF D) t‖ ≤ slabM D ν t := by
  have hp := sub_pos.mpr hν
  by_cases ht : t ∈ slabB (n+1) ν
  · rw [indicator_of_mem ht]
    have hx : ∀ i, t i ∈ Ioc 0 1 := ht.1
    have hu : 1 - (∑ i, t i) ∈ Ioc 0 ν := ht.2
    have eg (j : Fin (n+1)) : slabG D (t j) = D (t j) / t j := indicator_of_mem (hx j) _
    have ej : slabJ ν (1 - ∑ i, t i) = (Real.sqrt (1 - ∑ i, t i))⁻¹ := indicator_of_mem hu _
    let P := ∏ j, slabG D (t j)
    have pp : 0 ≤ P := Finset.prod_nonneg (fun _ _ => slabG_pos hD _)
    have ef : slabF D t = slabJ ν (1 - ∑ i, t i) * P := by
      dsimp only [slabF, P]
      simp_rw [eg, ej, div_eq_mul_inv]
      ring
    have pf : 0 ≤ slabF D t := by rw [ef]; exact mul_nonneg (slabJ_pos _ _) pp
    rw [Real.norm_of_nonneg pf, slabM, div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm (slabF D t)]
    have sum : 1-ν ≤ ∑ i, t i := by linarith [hu.2]
    refine (mul_le_mul_of_nonneg_right sum pf).trans ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have eq : t i * slabF D t = D (t i) * slabSlice (slabG D) (slabJ ν) i t := by
      rw [ef]
      unfold P
      rw [i.prod_univ_succAbove, eg i, slabSlice]
      have hne := (hx i).1.ne'
      field_simp
    rw [eq]
    exact mul_le_mul_of_nonneg_right (hD _ (hx i)).2 (mul_nonneg (slabJ_pos _ _)
      (Finset.prod_nonneg (fun _ _ => slabG_pos hD _)))
  · rw [indicator_of_notMem ht, norm_zero, slabM]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (slabJ_pos _ _) (Finset.prod_nonneg (fun _ _ => slabG_pos hD _)))

set_option maxHeartbeats 700000 in
private theorem slabAll (n : ℕ) {ν : ℝ} {D : ℝ → ℝ}
    (hν : 0 < ν) (hν' : ν < 1) (hDm : Measurable D)
    (hD : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ D t ∧ D t ≤ 4)
    (hDi : IntegrableOn (fun t => D t/t) (Ioc (0 : ℝ) 1)) :
    IntegrableOn (slabF D) (slabB (n+1) ν) ∧
    (∫ t in slabB (n+1) ν, slabF D t) ≤
      8*((n+1 : ℕ) : ℝ)^2*Real.sqrt ν/(1-ν) * (∫ x in Ioc (0 : ℝ) 1, D x/x)^n := by
  have mg : Measurable (slabG D) := Measurable.indicator (by fun_prop) measurableSet_Ioc
  have mh : Measurable (slabJ ν) := Measurable.indicator (by fun_prop) measurableSet_Ioc
  have ig : Integrable (slabG D) := (integrable_indicator_iff measurableSet_Ioc).mpr hDi
  have im (i : Fin (n+1)) :=
    slabSlice_mass mg mh ig (slabJ_int hν) (slabG_pos hD) (slabJ_pos ν) i
  have ims : Integrable (fun t : Fin (n+1) → ℝ => slabM D ν t) :=
    (integrable_finsetSum Finset.univ (fun i _ => (im i).1)).const_mul _
  have mf : Measurable (fun t : Fin (n+1) → ℝ => slabF D t) := by
    unfold slabF
    fun_prop
  have mi := (mf.indicator (slabB_meas (n+1) ν)).aestronglyMeasurable (μ := volume)
  have ii := ims.mono' mi (Filter.Eventually.of_forall (slabDom hν' hD))
  refine ⟨(integrable_indicator_iff (slabB_meas _ _)).mp ii, ?_⟩
  rw [← integral_indicator (slabB_meas _ _)]
  refine (integral_mono ii ims (fun t => (le_abs_self _).trans (slabDom hν' hD t))).trans ?_
  unfold slabM
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (im i).1)]
  have eg : (∫ x, slabG D x) = (∫ x in Ioc (0 : ℝ) 1, D x/x) :=
    integral_indicator measurableSet_Ioc
  simp_rw [fun i => (im i).2, slabJ_mass hν, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← eg]
  have kn : (1 : ℝ) ≤ ↑(n+1 : ℕ) := by norm_cast; omega
  have kg : 0 ≤ ∫ x, slabG D x := integral_nonneg (slabG_pos hD)
  have hp := sub_pos.mpr hν'
  calc
    _ = (8*Real.sqrt ν/(1-ν)*(∫ x, slabG D x)^n) * ↑(n+1 : ℕ) := by ring
    _ ≤ (8*Real.sqrt ν/(1-ν)*(∫ x, slabG D x)^n) * (↑(n+1 : ℕ) : ℝ)^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = _ := by ring

theorem Conjectures.Goldbach.FixedEvenLargestCoordinateSingularSlabIntegral : (by
  classical
  exact ∀ (k : ℕ) (ν : ℝ) (D : ℝ → ℝ), 0 < k → 0 < ν → ν < 1 →
    Measurable D → (∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ D t ∧ D t ≤ 4) →
    MeasureTheory.IntegrableOn (fun t => D t/t) (Set.Ioc (0 : ℝ) 1) →
    let u := fun t : Fin k → ℝ => 1 - ∑ i, t i
    let B := {t : Fin k → ℝ | (∀ i, t i ∈ Set.Ioc (0 : ℝ) 1) ∧ 0 < u t ∧ u t ≤ ν}
    let f := fun t : Fin k → ℝ => (∏ i, D (t i)/t i) / Real.sqrt (u t)
    let U := ∫ t in Set.Ioc (0 : ℝ) 1, D t/t
    MeasureTheory.IntegrableOn f B ∧
    (∫ t in B, f t) ≤ 8*(k : ℝ)^2*Real.sqrt ν/(1-ν) * U^(k-1)) := by
  intro k ν D hk hν hν' hDm hD hDi
  cases k with
  | zero => exact False.elim ((lt_irrefl 0) hk)
  | succ n => exact slabAll n hν hν' hDm hD hDi
