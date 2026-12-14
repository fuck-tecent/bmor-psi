import Mathlib
import Conjectures.Goldbach.CubicTraceUniformCharacterPrefix.HeckeChar
import Conjectures.Goldbach.CubicTraceUniformCharacterPrefix.GammaBounds

/-!
# Uniform Polynomial Growth Bound for `FK_entire q χ` on `1 / 8 ≤ Re s ≤ 4`

Uses Tate's functional equation (`Test.Z_fe`) and Euler product (`Test.Z_hasProd`) in
`ArithThesis3`, together with the conductor invariance from `HeckeChar`, to obtain:
1. A uniform polynomial bound on `Re s = -1/2` (where the Gamma ratio simplifies by
   `Gamma_add_one` and `Gamma_conj` alone — no Stirling approximation needed!) and on `Re s = 2`.
2. A crude single-exponential bound inside `-1/2 ≤ Re s ≤ 2` via `Tate.centered` and a
   phase-aligned `Tate.exists_exp` shift (`‖Tate.denom ψ a s‖ ≥ 1` for `|s.im| ≥ 1`).
3. `PhragmenLindelof.vertical_strip` yields `‖FK_unexcised q χ s‖ ≤ C * q ^ 5 * (1 + ‖s‖) ^ 7`
   on `-1/2 ≤ Re s ≤ 2`, and multiplying by the excised Euler factors at `badPlaces q` gives
   `‖FK_entire q χ z‖ ≤ A * q ^ 8 * (1 + ‖z‖) ^ 7` for all `1 / 8 ≤ z.re ≤ 4`.
-/

namespace CubicTracePrefix

open NumberField Complex Filter MeasureTheory Metric Set
open AlpogeCubic229
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Thesis Idele
open scoped BigOperators Classical NumberField Topology FourierTransform ComplexConjugate

noncomputable section

/-! ### Part 1: Fixed trace-dual denominator `D_K229` and local Fourier bound -/

/-- Any element of `K229` has a positive integer multiple that is integral over `ℤ`. -/
private lemma exists_pos_nat_mul_isIntegral (x : K229) :
    ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ ((m : K229) * x) := by
  let B := NumberField.integralBasis K229
  let c := B.repr x
  let m : ℕ := ∏ i, (c i).den
  have hm_pos : 0 < m := Finset.prod_pos fun i _ => (c i).pos
  refine ⟨m, hm_pos, ?_⟩
  have hsum : x = ∑ i, (c i : ℚ) • B i := (B.sum_repr x).symm
  have hmul : (m : K229) * x = ∑ i, (((m / (c i).den : ℕ) : ℤ) * (c i).num : K229) * B i := by
    conv_lhs => rw [hsum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, ← mul_assoc]
    congr 1
    have hdvd : (c i).den ∣ m := Finset.dvd_prod_of_mem (fun j => (c j).den) (Finset.mem_univ i)
    have hq : (m : ℚ) * (c i) = (((m / (c i).den : ℕ) : ℤ) * (c i).num : ℚ) := by
      have hden_ne : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).pos.ne'
      have hmul_den : ((m / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ) = (m : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hrat := Rat.mul_den_eq_num (c i)
      push_cast
      calc
        (m : ℚ) * c i = ((m / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ) * c i := by rw [hmul_den]
        _ = ((m / (c i).den : ℕ) : ℚ) * (c i * ((c i).den : ℚ)) := by ring
        _ = ((m / (c i).den : ℕ) : ℚ) * (c i).num := by rw [hrat]
    have hmap := congrArg (algebraMap ℚ K229) hq
    simpa [map_mul, map_natCast, map_intCast] using hmap
  rw [hmul]
  change (∑ i, (((m / (c i).den : ℕ) : ℤ) * (c i).num : K229) * B i) ∈ integralClosure ℤ K229
  refine sum_mem fun i _ => ?_
  have hint_coeff : IsIntegral ℤ ((((m / (c i).den : ℕ) : ℤ) * (c i).num : ℤ) : K229) :=
    isIntegral_intCast _
  have hint_B : IsIntegral ℤ (B i) := by
    change IsIntegral ℤ (NumberField.integralBasis K229 i)
    rw [NumberField.integralBasis_apply]
    exact (NumberField.RingOfIntegers.basis K229 i).2
  change IsIntegral ℤ ((((m / (c i).den : ℕ) : ℤ) * (c i).num : K229) * B i)
  simpa using hint_coeff.mul hint_B

/-- There exists a fixed integer `D ≥ 2` clearing the trace-dual basis of `K229`. -/
lemma exists_clears_K229 :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ i, IsIntegral ℤ ((D : K229) * (NumberField.integralBasis K229).traceDual i) := by
  choose m hm_pos hm_int using fun i =>
    exists_pos_nat_mul_isIntegral ((NumberField.integralBasis K229).traceDual i)
  let D : ℕ := 2 * ∏ i, m i
  have hprod_pos : 0 < ∏ i, m i := Finset.prod_pos fun i _ => hm_pos i
  refine ⟨D, by dsimp [D]; omega, fun i => ?_⟩
  have hdvd : m i ∣ D := (Finset.dvd_prod_of_mem m (Finset.mem_univ i)).trans (dvd_mul_left _ _)
  have hEq : (D : K229) * (NumberField.integralBasis K229).traceDual i =
      ((D / m i : ℕ) : K229) * ((m i : K229) * (NumberField.integralBasis K229).traceDual i) := by
    rw [← mul_assoc]
    congr 1
    exact_mod_cast (Nat.div_mul_cancel hdvd).symm
  rw [hEq]
  exact (isIntegral_natCast _).mul (hm_int i)

/-- The chosen fixed trace-dual denominator for `K229`. -/
def D_K229 : ℕ := exists_clears_K229.choose

lemma D_K229_ge_two : 2 ≤ D_K229 := exists_clears_K229.choose_spec.1

lemma D_K229_clears :
    ∀ i, IsIntegral ℤ ((D_K229 : K229) * (NumberField.integralBasis K229).traceDual i) :=
  exists_clears_K229.choose_spec.2

lemma D_K229_scale_dualBall (w : FinPlace K229) (x : (Place.fin w).Completion)
    (hx : x ∈ (Place.fin w).dualBall) :
    ‖algebraMap K229 (Place.fin w).Completion (D_K229 : K229) * x‖ ≤ 1 := by
  have hD_ne : (D_K229 : K229) ≠ 0 := Nat.cast_ne_zero.mpr (by have := D_K229_ge_two; omega)
  have hp := w.abv.pos hD_ne
  rw [norm_mul, Place.norm_algebraMap, Place.abv_fin, ← le_div_iff₀' hp]
  refine (Place.norm_le_of_mem_dualBall w x hx).trans (max_le ?_ (ciSup_le fun i => ?_))
  · rw [le_div_iff₀' hp, mul_one]
    exact w.abv_nat_le_one' D_K229
  · rw [le_div_iff₀' hp, ← map_mul]
    exact w.abv_le_one ⟨_, D_K229_clears i⟩

lemma finite_vol_le_one (w : FinPlace K229) :
    (Place.fin w).dx.real (Metric.closedBall 0 1) ≤ 1 := by
  have h := measureReal_mono (μ := (Place.fin w).dx) (Place.closedBall_subset_dualBall w)
    (Place.isCompact_dualBall w).measure_lt_top.ne
  have ha : 0 ≤ (Place.fin w).dx.real (Metric.closedBall 0 1) := measureReal_nonneg
  have hs := mul_le_mul_of_nonneg_left h ha
  rw [Place.dx_dualBall] at hs
  nlinarith

/-- **Key Uniform Local Fourier Bound**:
For EVERY finite place `w` of `K229` (both unramified and ramified), the Fourier transform
of `(heckeOfDirichlet q χ).standard (.fin w)` is bounded pointwise by the `(D_K229 * q)`-dilated
standard test of the trivial character. -/
theorem norm_hat_standard_fin_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (w : FinPlace K229) (y : (Place.fin w).Completion) :
    ‖Thesis.hat (heckeOfDirichlet q χ).standard (.fin w) y‖ ≤
      ‖(1 : CFT.Hecke K229).standard (.fin w)
        (algebraMap K229 (Place.fin w).Completion ((D_K229 * q : ℕ) : K229) * y)‖ := by
  set ψ := heckeOfDirichlet q χ
  rw [Thesis.hat, CFT.Hecke.standard]
  by_cases hunram : ψ.Unramified w
  · -- Unramified place: standard test is basic, Fourier transform is supported on dualBall
    rw [if_pos hunram, Place.fourier_basic_fin]
    by_cases hy : y ∈ (Place.fin w).dualBall
    · rw [Set.indicator_of_mem hy, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
      have hDy : ‖algebraMap K229 (Place.fin w).Completion (D_K229 : K229) * y‖ ≤ 1 :=
        D_K229_scale_dualBall w y hy
      have hq1 : ‖algebraMap K229 (Place.fin w).Completion (q : K229)‖ ≤ 1 := by
        rw [Place.norm_algebraMap, Place.abv_fin]; exact w.abv_nat_le_one' q
      have hDq : ‖algebraMap K229 (Place.fin w).Completion ((D_K229 * q : ℕ) : K229) * y‖ ≤ 1 := by
        rw [Nat.cast_mul, map_mul, mul_comm (algebraMap _ _ (D_K229 : K229)), mul_assoc, norm_mul]
        exact mul_le_one₀ hq1 (norm_nonneg _) hDy
      rw [CFT.Hecke.standard, if_pos CFT.Hecke.unramified_one, Place.basic_eq_one _ hDq, norm_one]
      exact finite_vol_le_one w
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact norm_nonneg _
  · -- Ramified place: w ∈ badPlaces q (so w.resPrime.val ∣ q), use unitTest_translate_inv!
    rw [if_neg hunram]
    have hbad : w ∈ badPlaces q := by
      by_contra hgood
      exact hunram (heckeOfDirichlet_good χ hgood).1
    have hdvd : w.resPrime.val ∣ q := (mem_badPlaces_iff_resPrime_dvd w).mp hbad
    let f := CFT.Char.unitTest (Place.fin w) ((ψ.component (Place.fin w))⁻¹)
    let qC : (Place.fin w).Completion := algebraMap K229 (Place.fin w).Completion (q : K229)
    have hqC_eq : qC = (q : (Place.fin w).Completion) := by simp [qC]
    by_cases hqy : qC * y ∈ (Place.fin w).dualBall
    · -- Inside q⁻¹ * dualBall: norm is at most dx.real (closedBall 0 1) ≤ 1, while RHS = 1
      have hDq : ‖algebraMap K229 (Place.fin w).Completion ((D_K229 * q : ℕ) : K229) * y‖ ≤ 1 := by
        have h1 := D_K229_scale_dualBall w (qC * y) hqy
        simpa [qC, Nat.cast_mul, map_mul, mul_assoc] using h1
      rw [CFT.Hecke.standard, if_pos CFT.Hecke.unramified_one, Place.basic_eq_one _ hDq, norm_one]
      have hf_test : (Place.fin w).Test f := CFT.Char.test_unitTest w _
      have hint_ind : Integrable ((Metric.closedBall (0 : (Place.fin w).Completion) 1).indicator
          (fun _ => (1 : ℝ))) (Place.fin w).dx :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (integrableOn_const (hs := ((measure_mono (Place.closedBall_subset_dualBall w)).trans_lt
            (Place.isCompact_dualBall w).measure_lt_top).ne))
      have hle_pt : ∀ u : (Place.fin w).Completion,
          ‖f u * (Place.fin w).psi (-(y * u))‖ ≤
            (Metric.closedBall (0 : (Place.fin w).Completion) 1).indicator (fun _ => (1 : ℝ)) u := by
        intro u
        rw [norm_mul, Place.norm_psi, mul_one]
        by_cases hu : ‖u‖ = 1
        · have hmem : u ∈ Metric.closedBall (0 : (Place.fin w).Completion) 1 := by
            simp [Metric.mem_closedBall, dist_zero_right, hu]
          rw [Set.indicator_of_mem hmem]
          have hne : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; exact zero_lt_one)
          have hval := CFT.Char.unitTest_val (Place.fin w) ((ψ.component (Place.fin w))⁻¹) (Units.mk0 u hne)
          simp only [Units.val_mk0, hu, ↓reduceIte] at hval
          change ‖f u‖ ≤ 1
          rw [show f u = CFT.Char.unitTest (Place.fin w) ((ψ.component (Place.fin w))⁻¹) u from rfl, hval]
          have hnorm1 : ‖(((ψ.component (Place.fin w))⁻¹ (Units.mk0 u hne) : qbar) : ℂ)‖ = 1 := by
            change ‖(((ψ.component (Place.fin w) (Units.mk0 u hne) : qbar) : ℂ))⁻¹‖ = 1
            rw [norm_inv, CFT.Hecke.norm_coe_component, inv_one]
          exact hnorm1.le
        · have hf0 : f u = 0 := by simp [f, CFT.Char.unitTest, hu]
          rw [hf0, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) u
      have h1 : ‖(Place.fin w).fourier f y‖ ≤
          ∫ u, (Metric.closedBall (0 : (Place.fin w).Completion) 1).indicator (fun _ => (1 : ℝ)) u
            ∂(Place.fin w).dx := by
        unfold Place.fourier
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_ind
          (Eventually.of_forall hle_pt)
      have h2 : (∫ u, (Metric.closedBall (0 : (Place.fin w).Completion) 1).indicator (fun _ => (1 : ℝ)) u
          ∂(Place.fin w).dx) = (Place.fin w).dx.real (Metric.closedBall 0 1) := by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
      exact (h1.trans_eq h2).trans (finite_vol_le_one w)
    · -- Outside q⁻¹ * dualBall: Fourier transform vanishes identically by translation invariance!
      have hzero : (Place.fin w).fourier f y = 0 := by
        rw [Place.dualBall, Set.mem_ofPred_eq] at hqy
        push Not at hqy
        obtain ⟨z, hz1, hpsi_ne⟩ := hqy
        let b : (Place.fin w).Completion := qC * z
        have hb : ‖b‖ ≤ ‖(q : (Place.fin w).Completion)‖ := by
          rw [← hqC_eq]
          dsimp [b]
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) hz1
        have htr := congrFun ((Place.fin w).fourier_translate f b) y
        have hinv : (fun u => f (u - b)) = f := funext fun u => unitTest_translate_inv χ hdvd hb u
        rw [hinv, AddChar.map_neg_eq_inv] at htr
        by_contra hne
        have hone : ((Place.fin w).psi (y * b))⁻¹ = 1 := (mul_eq_left₀ hne).mp htr.symm
        rw [inv_eq_one] at hone
        have heq : y * b = qC * y * z := by dsimp [b]; ring
        rw [heq] at hone
        exact hpsi_ne hone
      rw [hzero, norm_zero]
      exact norm_nonneg _

/-! ### Part 2: Boundary bounds on `Re s = 2` and `Re s = -1/2` for `FK_unexcised q χ` -/

/-- Principal unit `D_K229 * q` in `K229ˣ`. -/
def dualScaleElem (q : ℕ) [NeZero q] : K229ˣ :=
  Units.mk0 (((D_K229 * q : ℕ) : K229))
    (Nat.cast_ne_zero.mpr (mul_ne_zero (by have := D_K229_ge_two; omega) (NeZero.ne q)))

/-- Finite-part scale idèle with `(D_K229 * q)` at every finite place and `1` at every infinite place. -/
def dualScale229 (q : ℕ) [NeZero q] : Idele K229 :=
  ⟨fun v => match v with
    | .inf _ => 1
    | .fin w => Idele.diag (dualScaleElem q) (.fin w),
    Place.eventually_iff_fin.mpr (Place.eventually_iff_fin.mp (Idele.eventually_mem (Idele.diag (dualScaleElem q))))⟩

lemma dualScale229_moduleCharacter (q : ℕ) [NeZero q] :
    Idele.moduleCharacter (dualScale229 q) = ((D_K229 * q : ℝ) ^ (3 : ℕ))⁻¹ := by
  let Dq : ℕ := D_K229 * q
  let d : K229ˣ := dualScaleElem q
  have hinf : ∀ w : InfinitePlace K229,
      (Place.inf w).moduleCharacter (Idele.diag d (.inf w)) = (Dq : ℝ) ^ w.mult := fun w => by
    rw [Place.moduleCharacter_def, Idele.diag_apply_val, Place.norm_algebraMap, Place.deg_inf]
    change w (Dq : K229) ^ w.mult = _
    rw [w.map_natCast Dq]
  have hsplit : (∏ w : InfinitePlace K229, (Place.inf w).moduleCharacter (Idele.diag d (.inf w))) *
      Idele.moduleCharacter (dualScale229 q) = Idele.moduleCharacter (Idele.diag d) := by
    rw [Idele.moduleCharacter_def, Idele.moduleCharacter_def,
      Place.finprod_split (Idele.finite_moduleCharacter (dualScale229 q)),
      Place.finprod_split (Idele.finite_moduleCharacter (Idele.diag d))]
    simp [dualScale229, d]
  simp only [hinf, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    AlpogeCubic229.finrank_K229, Idele.moduleCharacter_diag] at hsplit
  have hDq3_ne : ((D_K229 * q : ℝ) ^ (3 : ℕ)) ≠ 0 := by
    have : 0 < (D_K229 * q : ℝ) := by
      have h1 : 0 < D_K229 := by have := D_K229_ge_two; omega
      have h2 : 0 < q := NeZero.pos q
      positivity
    positivity
  have hcast : (Dq : ℝ) = (D_K229 : ℝ) * (q : ℝ) := by dsimp [Dq]; push_cast; rfl
  rw [hcast] at hsplit
  exact eq_inv_of_mul_eq_one_right hsplit

/-- Local finite zeta bound at `Re s = 3/2` for `hat ψ.standard (.fin w)`. -/
lemma norm_localZeta_hat_fin_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (w : FinPlace K229) {s : ℂ} (hs : s.re = 3 / 2) :
    ‖(heckeOfDirichlet q χ)⁻¹.localZeta (.fin w)
        (Thesis.hat (heckeOfDirichlet q χ).standard (.fin w)) s‖ ≤
      ((Place.fin w).moduleCharacter (dualScale229 q (.fin w))) ^ (-(3 / 2 : ℝ)) *
        (1 - (Ideal.absNorm w.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ := by
  let ψ := heckeOfDirichlet q χ
  let a : (Place.fin w).Completionˣ := dualScale229 q (.fin w)
  have ha_val : a.val = algebraMap K229 (Place.fin w).Completion ((D_K229 * q : ℕ) : K229) := rfl
  have hpos : (0 : ℝ) < (3 / 2 : ℝ) := by norm_num
  have h1 : ‖ψ⁻¹.localZeta (.fin w) (Thesis.hat ψ.standard (.fin w)) s‖ ≤
      ∫ x, ‖(1 : CFT.Hecke K229).standard (.fin w) (a.val * x)‖ *
        ((Place.fin w).moduleCharacter x) ^ (3 / 2 : ℝ) ∂(Place.fin w).dmul := by
    unfold CFT.Hecke.localZeta
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_rhs : Integrable (fun x : (Place.fin w).Completionˣ =>
        ‖(1 : CFT.Hecke K229).standard (.fin w) (a.val * x.val)‖ *
        ((Place.fin w).moduleCharacter x) ^ (3 / 2 : ℝ)) (Place.fin w).dmul := by
      have hbasic := (1 : CFT.Hecke K229).localZeta_integrable
        ((1 : CFT.Hecke K229).test_standard.each (.fin w)) (s := ((3 / 2 : ℝ) : ℂ)) (by simpa)
      have hshift := ((MeasureTheory.measurePreserving_mul_left (Place.fin w).dmul a).integrable_comp_emb
        (MeasurableEquiv.mulLeft a).measurableEmbedding (g := fun x : (Place.fin w).Completionˣ =>
          ‖(1 : CFT.Hecke K229).standard (.fin w) x‖ * ((Place.fin w).moduleCharacter x) ^ (3 / 2 : ℝ))).mpr ?_
      · refine (hshift.const_mul (((Place.fin w).moduleCharacter a) ^ (-(3 / 2 : ℝ)))).congr
          (Eventually.of_forall fun x => ?_)
        dsimp only [Function.comp_apply]
        have hcancel : ((Place.fin w).moduleCharacter a) ^ (-(3 / 2 : ℝ)) *
            ((Place.fin w).moduleCharacter a) ^ (3 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add (Place.moduleCharacter_pos (.fin w) _), neg_add_cancel, Real.rpow_zero]
        rw [Units.val_mul, map_mul,
          Real.mul_rpow (Place.moduleCharacter_pos (.fin w) _).le (Place.moduleCharacter_pos (.fin w) _).le]
        linear_combination (‖(1 : CFT.Hecke K229).standard (.fin w) (a.val * x.val)‖ *
          ((Place.fin w).moduleCharacter x) ^ (3 / 2 : ℝ)) * hcancel
      · refine hbasic.norm.congr (Eventually.of_forall fun x => ?_)
        simp [CFT.Hecke.norm_localTwist]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_rhs
      (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [norm_mul, CFT.Hecke.norm_localTwist, hs]
    exact mul_le_mul_of_nonneg_right (ha_val ▸ norm_hat_standard_fin_le q χ w x)
      (Real.rpow_nonneg (Place.moduleCharacter_pos (.fin w) x).le _)
  have h2 : (∫ x, ‖(1 : CFT.Hecke K229).standard (.fin w) (a.val * x)‖ *
      ((Place.fin w).moduleCharacter x) ^ (3 / 2 : ℝ) ∂(Place.fin w).dmul) =
      ((Place.fin w).moduleCharacter a) ^ (-(3 / 2 : ℝ)) *
        (1 - (Ideal.absNorm w.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ := by
    have hchange : (∫ x, ‖(1 : CFT.Hecke K229).standard (.fin w) (a.val * x)‖ *
        ((Place.fin w).moduleCharacter x) ^ (3 / 2 : ℝ) ∂(Place.fin w).dmul) =
        ((Place.fin w).moduleCharacter a) ^ (-(3 / 2 : ℝ)) *
          ∫ x, ‖(1 : CFT.Hecke K229).standard (.fin w) x‖ *
            ((Place.fin w).moduleCharacter x) ^ (3 / 2 : ℝ) ∂(Place.fin w).dmul := by
      rw [← integral_const_mul, ← integral_mul_left_eq_self (fun x : (Place.fin w).Completionˣ =>
        ((Place.fin w).moduleCharacter a) ^ (-(3 / 2 : ℝ)) *
          (‖(1 : CFT.Hecke K229).standard (.fin w) x‖ * ((Place.fin w).moduleCharacter x) ^ (3 / 2 : ℝ))) a]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      have hcancel : ((Place.fin w).moduleCharacter a) ^ (-(3 / 2 : ℝ)) *
          ((Place.fin w).moduleCharacter a) ^ (3 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add (Place.moduleCharacter_pos (.fin w) _), neg_add_cancel, Real.rpow_zero]
      rw [Units.val_mul, map_mul,
        Real.mul_rpow (Place.moduleCharacter_pos (.fin w) _).le (Place.moduleCharacter_pos (.fin w) _).le]
      linear_combination -(‖(1 : CFT.Hecke K229).standard (.fin w) (a.val * x.val)‖ *
        ((Place.fin w).moduleCharacter x) ^ (3 / 2 : ℝ)) * hcancel
    rw [hchange]
    congr 1
    have hstd : ∀ x : (Place.fin w).Completionˣ,
        ‖(1 : CFT.Hecke K229).standard (.fin w) x‖ * ((Place.fin w).moduleCharacter x) ^ (3 / 2 : ℝ) =
        ‖(Place.fin w).basic x * (1 : CFT.Hecke K229).localTwist (.fin w) ((3 / 2 : ℝ) : ℂ) x‖ := fun x => by
      rw [CFT.Hecke.standard, if_pos CFT.Hecke.unramified_one, norm_mul, CFT.Hecke.norm_localTwist,
        Complex.ofReal_re]
    simp_rw [hstd]
    exact (1 : CFT.Hecke K229).integral_norm_basic w (by norm_num : (0 : ℝ) < ((3 / 2 : ℝ) : ℂ).re)
  exact h1.trans_eq h2

/-- Uniform boundary bound on `Re s = 2` for `FK_unexcised q χ`. -/
theorem norm_FK_unexcised_re_two_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖FK_unexcised q χ ((2 : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have hzeta2 : 0 ≤ ‖NumberField.dedekindZeta K229 (2 : ℂ)‖ := norm_nonneg _
  refine ⟨2 * (1 + ‖NumberField.dedekindZeta K229 (2 : ℂ)‖), by positivity, fun q _ χ t => ?_⟩
  let s : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hs1 : 1 < s.re := by simp [s]
  have hs_ne1 : s ≠ 1 := by rintro h; have := congrArg Complex.re h; simp [s] at this
  rw [FK_unexcised_eq_mul_L_empty q χ (fun _ => hs_ne1), norm_mul]
  -- Bound ‖(heckeOfDirichlet q χ).L ∅ s‖ ≤ ‖dedekindZeta K229 2‖ via Euler product comparison
  have hL_bd : ‖(heckeOfDirichlet q χ).L ∅ s‖ ≤ ‖NumberField.dedekindZeta K229 (2 : ℂ)‖ := by
    have hp1 := ((heckeOfDirichlet q χ).isL_proof ∅).euler s hs1
    have hp2 := ((1 : CFT.Hecke K229).isL_proof ∅).euler (2 : ℂ) (by norm_num)
    rw [OAI.NumberTheory.ExtendedRiemannHypothesis.trivialL_eq_dedekindZeta K229 (by norm_num)] at hp2
    apply le_of_tendsto_of_tendsto hp1.norm hp2.norm
    refine Eventually.of_forall fun S => ?_
    simp only [Finset.notMem_empty, ↓reduceIte, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_
    rw [norm_inv, norm_inv]
    have h2 : (2 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
      exact_mod_cast AlpogeCubic229.two_le_absNorm_heightOne K229 w
    have hpow : (Ideal.absNorm w.asIdeal : ℝ) ^ (-(2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
    have hden_real : (1 : CFT.Hecke K229).eulerDen w (2 : ℂ) =
        ((1 - (Ideal.absNorm w.asIdeal : ℝ) ^ (-(2 : ℝ)) : ℝ) : ℂ) := by
      unfold CFT.Hecke.eulerDen
      rw [CFT.Hecke.euler_one, Subalgebra.coe_one, one_mul, ← Complex.ofReal_natCast,
        ← Complex.ofReal_ofNat, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by linarith)]
      push_cast; rfl
    rw [hden_real, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    refine inv_anti₀ (by linarith) ?_
    have hterm := (heckeOfDirichlet q χ).norm_euler_term_le w s
    rw [show s.re = 2 by simp [s]] at hterm
    have hsub := norm_sub_norm_le (1 : ℂ)
      (((heckeOfDirichlet q χ).euler w : ℂ) * (Ideal.absNorm w.asIdeal : ℂ) ^ (-s))
    rw [norm_one] at hsub
    exact le_trans (by linarith) hsub
  have hfac_bd : ‖if χ = 1 then s - 1 else (1 : ℂ)‖ ≤ 2 * (1 + |t|) := by
    split_ifs
    · have : s - 1 = (1 : ℂ) + (t : ℂ) * I := by dsimp [s]; ring
      rw [this]
      calc
        ‖(1 : ℂ) + (t : ℂ) * I‖ ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
        _ = 1 + |t| := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 2 * (1 + |t|) := by linarith [abs_nonneg t]
    · rw [norm_one]; linarith [abs_nonneg t]
  calc
    ‖if χ = 1 then s - 1 else (1 : ℂ)‖ * ‖(heckeOfDirichlet q χ).L ∅ s‖
        ≤ (2 * (1 + |t|)) * (1 + ‖NumberField.dedekindZeta K229 (2 : ℂ)‖) :=
          mul_le_mul hfac_bd (by linarith) (norm_nonneg _) (by positivity)
    _ = 2 * (1 + ‖NumberField.dedekindZeta K229 (2 : ℂ)‖) * (1 + |t|) := by ring

/-- Uniform boundary bound on `Re s = -1/2` for `FK_unexcised q χ`:
`‖FK_unexcised q χ (-1/2 + t * I)‖ ≤ C * q ^ 5 * (1 + |t|) ^ 7`. -/
theorem norm_FK_unexcised_re_neg_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖FK_unexcised q χ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        C * (q : ℝ) ^ 5 * (1 + |t|) ^ 7 := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  let Z32 : ℝ := ‖NumberField.dedekindZeta K229 ((3 / 2 : ℝ) : ℂ)‖
  have hZ32 : 0 ≤ Z32 := norm_nonneg _
  let C0 : ℝ := 2 * (D_K229 : ℝ) ^ 5 * (1 + Z32)
  have hC0 : 0 < C0 := by
    have : 0 < (D_K229 : ℝ) := by have := D_K229_ge_two; positivity
    dsimp [C0]; positivity
  refine ⟨C0, hC0, fun q _ χ t => ?_⟩
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I
  let ψ := heckeOfDirichlet q χ
  have hs_ne1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [s] at this; norm_num at this
  have h1s_re : (1 - s).re = 3 / 2 := by simp [s]; norm_num
  have h1s_gt1 : 1 < (1 - s).re := by linarith
  have h1s_pos : 0 < (1 - s).re := by linarith
  -- Functional equation + Euler product at Re (1 - s) = 3/2!
  have hL_eq : ψ.L ∅ s = ψ.invArch s * Thesis.Z (Thesis.hat ψ.standard) ψ⁻¹ (1 - s) := by
    rw [ψ.L_eq_arch_mul_Z (invArch_ne_neg_half ψ t), ψ.test_standard.Z_fe ψ s]
  have hZ_prod := ψ.test_standard.hat.Z_hasProd ψ⁻¹ h1s_gt1
  -- Build majorizing product over all places directly via Thesis.hasProd_places (zero splitting timeout!)
  have hp_zeta := ((1 : CFT.Hecke K229).isL_proof ∅).euler ((3 / 2 : ℝ) : ℂ) (by norm_num)
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.trivialL_eq_dedekindZeta K229 (by norm_num)] at hp_zeta
  have hmc_fin : HasProd (fun w : FinPlace K229 =>
      ((Place.fin w).moduleCharacter (dualScale229 q (.fin w))) ^ (-(3 / 2 : ℝ)))
      (((D_K229 * q : ℝ) ^ (3 : ℕ)) ^ (3 / 2 : ℝ)) := by
    have hfin_supp : Function.HasFiniteMulSupport (fun w : FinPlace K229 =>
        (Place.fin w).moduleCharacter (dualScale229 q (.fin w))) := by
      have h1 := Idele.finite_moduleCharacter (dualScale229 q)
      exact Set.Finite.preimage (fun _ _ _ _ h => Place.fin.inj h) h1
    have hprod_eq : (∏ᶠ w : FinPlace K229, (Place.fin w).moduleCharacter (dualScale229 q (.fin w))) =
        Idele.moduleCharacter (dualScale229 q) := by
      rw [Idele.moduleCharacter_def, Place.finprod_split (Idele.finite_moduleCharacter (dualScale229 q))]
      simp [dualScale229]
    have hpow_hp : HasProd (fun w : FinPlace K229 =>
        ((Place.fin w).moduleCharacter (dualScale229 q (.fin w))) ^ (-(3 / 2 : ℝ)))
        ((((D_K229 * q : ℝ) ^ (3 : ℕ))⁻¹) ^ (-(3 / 2 : ℝ))) := by
      let S0 : Finset (FinPlace K229) := hfin_supp.toFinset
      have hS0 : ∀ w ∉ S0, (Place.fin w).moduleCharacter (dualScale229 q (.fin w)) = 1 := by
        intro w hw
        by_contra hne
        exact hw (hfin_supp.mem_toFinset.mpr hne)
      have hprod_S0 : (∏ w ∈ S0, (Place.fin w).moduleCharacter (dualScale229 q (.fin w))) =
          ((D_K229 * q : ℝ) ^ (3 : ℕ))⁻¹ := by
        rw [← dualScale229_moduleCharacter q, ← hprod_eq]
        exact (finprod_eq_prod_of_mulSupport_subset _ (fun w hw => hfin_supp.mem_toFinset.mpr hw)).symm
      have hprod_rpow : ∀ (T : Finset (FinPlace K229)),
          (∏ w ∈ T, ((Place.fin w).moduleCharacter (dualScale229 q (.fin w))) ^ (-(3 / 2 : ℝ))) =
          (∏ w ∈ T, (Place.fin w).moduleCharacter (dualScale229 q (.fin w))) ^ (-(3 / 2 : ℝ)) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert w T hw ih =>
          rw [Finset.prod_insert hw, Finset.prod_insert hw, ih,
            Real.mul_rpow (Place.moduleCharacter_pos (.fin w) _).le
              (Finset.prod_nonneg fun v _ => (Place.moduleCharacter_pos (.fin v) _).le)]
      have hprod_pow : (∏ w ∈ S0, ((Place.fin w).moduleCharacter (dualScale229 q (.fin w))) ^ (-(3 / 2 : ℝ))) =
          (((D_K229 * q : ℝ) ^ (3 : ℕ))⁻¹) ^ (-(3 / 2 : ℝ)) := by
        rw [hprod_rpow S0, hprod_S0]
      rw [← hprod_pow]
      exact hasProd_prod_of_ne_finset_one fun w hw => by rw [hS0 w hw, Real.one_rpow]
    simpa [Real.inv_rpow (by positivity : 0 ≤ (D_K229 * q : ℝ) ^ (3 : ℕ)),
      Real.rpow_neg (by positivity : 0 ≤ (D_K229 * q : ℝ) ^ (3 : ℕ))] using hpow_hp
  let g_dom : Place K229 → ℝ := fun v => match v with
    | .inf w => ‖ψ⁻¹.gammaFactor w (1 - s)‖
    | .fin w => ((Place.fin w).moduleCharacter (dualScale229 q (.fin w))) ^ (-(3 / 2 : ℝ)) *
        ‖if w ∈ (∅ : Finset (FinPlace K229)) then (1 : ℂ) else ((1 : CFT.Hecke K229).eulerDen w ((3 / 2 : ℝ) : ℂ))⁻¹‖
  have hZ_norm_le : ‖Thesis.Z (Thesis.hat ψ.standard) ψ⁻¹ (1 - s)‖ ≤
      (∏ w : InfinitePlace K229, ‖ψ⁻¹.gammaFactor w (1 - s)‖) *
        (((D_K229 * q : ℝ) ^ (3 : ℕ)) ^ (3 / 2 : ℝ) * Z32) := by
    have hp_all := Thesis.hasProd_places g_dom (hmc_fin.mul hp_zeta.norm)
    apply le_of_tendsto_of_tendsto hZ_prod.norm hp_all
    refine Eventually.of_forall fun S => ?_
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
    cases v with
    | inf w =>
      dsimp [g_dom]
      exact (norm_localZeta_hat_inf ψ w h1s_pos).le
    | fin w =>
      dsimp [g_dom]
      simp only [Finset.notMem_empty, ↓reduceIte, norm_inv]
      have hden_real : ‖(1 : CFT.Hecke K229).eulerDen w ((3 / 2 : ℝ) : ℂ)‖ =
          1 - (Ideal.absNorm w.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) := by
        unfold CFT.Hecke.eulerDen
        rw [CFT.Hecke.euler_one, Subalgebra.coe_one, one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow (by positivity)]
        have h2 : (2 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
          exact_mod_cast AlpogeCubic229.two_le_absNorm_heightOne K229 w
        have hlt : (Ideal.absNorm w.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      rw [hden_real]
      exact norm_localZeta_hat_fin_le q χ w h1s_re
  -- Combine ψ.invArch s with the infinite places!
  have hinf_prod : ‖ψ.invArch s‖ *
      ∏ w : InfinitePlace K229, ‖ψ⁻¹.gammaFactor w (1 - s)‖ ≤ (1 + |t|) ^ 6 := by
    unfold CFT.Hecke.invArch
    rw [norm_prod, ← Finset.prod_mul_distrib]
    have hcard : Fintype.card (InfinitePlace K229) ≤ 3 := by
      rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
      have hsum := InfinitePlace.card_add_two_mul_card_eq_rank K229
      rw [AlpogeCubic229.finrank_K229] at hsum
      omega
    calc
      ∏ w : InfinitePlace K229,
          ‖(ψ.gammaFactor w s)⁻¹‖ * ‖ψ⁻¹.gammaFactor w (1 - s)‖
          ≤ ∏ _w : InfinitePlace K229, (1 + |t|) ^ 2 := by
            refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => ?_
            rw [← norm_mul]
            exact norm_gammaFactor_ratio_neg_half ψ w t
      _ = ((1 + |t|) ^ 2) ^ Fintype.card (InfinitePlace K229) := by
            rw [Finset.prod_const, Finset.card_univ]
      _ ≤ ((1 + |t|) ^ 2) ^ 3 :=
            pow_le_pow_right₀ (by nlinarith [abs_nonneg t]) hcard
      _ = (1 + |t|) ^ 6 := by ring
  -- Note ((D_K229 * q)^3)^(3/2) = (D_K229 * q)^(9/2) ≤ D_K229^5 * q^5!
  have hDq_pow : ((D_K229 * q : ℝ) ^ (3 : ℕ)) ^ (3 / 2 : ℝ) ≤ (D_K229 : ℝ) ^ 5 * (q : ℝ) ^ 5 := by
    have hDq1 : (1 : ℝ) ≤ (D_K229 : ℝ) * (q : ℝ) := by
      have h1 : (1 : ℝ) ≤ D_K229 := by have := D_K229_ge_two; exact_mod_cast (by omega : 1 ≤ D_K229)
      have h2 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
      nlinarith
    rw [← Real.rpow_natCast ((D_K229 : ℝ) * q) 3, ← Real.rpow_mul (by positivity)]
    have hle : ((D_K229 : ℝ) * q) ^ ((3 : ℝ) * (3 / 2 : ℝ)) ≤ ((D_K229 : ℝ) * q) ^ (5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hDq1 (by norm_num)
    simpa [Real.rpow_natCast, mul_pow] using hle
  -- Factor (if χ = 1 then s - 1 else 1) has norm ≤ 2 * (1 + |t|)
  have hfac_bd : ‖if χ = 1 then s - 1 else (1 : ℂ)‖ ≤ 2 * (1 + |t|) := by
    split_ifs
    · have : s - 1 = ((-3 / 2 : ℝ) : ℂ) + (t : ℂ) * I := by
        apply Complex.ext <;> simp [s] <;> norm_num
      rw [this]
      calc
        ‖((-3 / 2 : ℝ) : ℂ) + (t : ℂ) * I‖ ≤ ‖((-3 / 2 : ℝ) : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
        _ = 3 / 2 + |t| := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 2 * (1 + |t|) := by linarith [abs_nonneg t]
    · rw [norm_one]; linarith [abs_nonneg t]
  rw [FK_unexcised_eq_mul_L_empty q χ (fun _ => hs_ne1), hL_eq, norm_mul, norm_mul]
  have hL_bd : ‖ψ.invArch s‖ * ‖Thesis.Z (Thesis.hat ψ.standard) ψ⁻¹ (1 - s)‖ ≤
      (1 + |t|) ^ 6 * (((D_K229 : ℝ) ^ 5 * (q : ℝ) ^ 5) * (1 + Z32)) := by
    calc
      ‖ψ.invArch s‖ * ‖Thesis.Z (Thesis.hat ψ.standard) ψ⁻¹ (1 - s)‖
          ≤ ‖ψ.invArch s‖ * ((∏ w : InfinitePlace K229, ‖ψ⁻¹.gammaFactor w (1 - s)‖) *
              (((D_K229 * q : ℝ) ^ (3 : ℕ)) ^ (3 / 2 : ℝ) * Z32)) :=
            mul_le_mul_of_nonneg_left hZ_norm_le (norm_nonneg _)
      _ = (‖ψ.invArch s‖ * ∏ w : InfinitePlace K229, ‖ψ⁻¹.gammaFactor w (1 - s)‖) *
            (((D_K229 * q : ℝ) ^ (3 : ℕ)) ^ (3 / 2 : ℝ) * Z32) := by ring
      _ ≤ (1 + |t|) ^ 6 * (((D_K229 : ℝ) ^ 5 * (q : ℝ) ^ 5) * (1 + Z32)) :=
            mul_le_mul hinf_prod
              (mul_le_mul hDq_pow (by linarith) hZ32 (by positivity))
              (by positivity) (by positivity)
  calc
    ‖if χ = 1 then s - 1 else (1 : ℂ)‖ *
        (‖ψ.invArch s‖ * ‖Thesis.Z (Thesis.hat ψ.standard) ψ⁻¹ (1 - s)‖)
        ≤ (2 * (1 + |t|)) * ((1 + |t|) ^ 6 * (((D_K229 : ℝ) ^ 5 * (q : ℝ) ^ 5) * (1 + Z32))) :=
          mul_le_mul hfac_bd hL_bd (by positivity) (by positivity)
    _ = C0 * (q : ℝ) ^ 5 * (1 + |t|) ^ 7 := by dsimp [C0]; ring

/-! ### Part 4: Crude single-exponential bound inside `-1/2 ≤ Re s ≤ 2` via `Tate.centered` -/

/-- For any fixed `q, χ`, `FK_unexcised q χ` satisfies a single-exponential bound
`‖FK_unexcised q χ s‖ ≤ M * exp (7 * π * |s.im|)` on `-1/2 ≤ s.re ≤ 2`, `|s.im| ≥ 1`. -/
lemma FK_unexcised_strip_exp_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖FK_unexcised q χ s‖ ≤ M * Real.exp (7 * Real.pi * |s.im|) := by
  let ψ := heckeOfDirichlet q χ
  let f := thetaStar ψ.standard
  let g := thetaStar (Thesis.hat ψ.standard)
  have hzp : Tate.ZetaPair f g := ψ.test_standard.zetaPair
  obtain ⟨_, _, hp⟩ := hzp.pair
  obtain ⟨C_arch, hC_arch_pos, hArch⟩ := exists_norm_invArch_strip_exp_bound
  let mf : ℝ := ∫ x, ‖Tate.twist f ψ (2 : ℂ) x‖ ∂Idele.classSlice K229
  let mg : ℝ := ∫ x, ‖Tate.twist g ψ⁻¹ (3 : ℂ) x‖ ∂Idele.classSlice K229
  have hmf : 0 ≤ mf := integral_nonneg fun _ => norm_nonneg _
  have hmg : 0 ≤ mg := integral_nonneg fun _ => norm_nonneg _
  -- Universal centering cost over u ∈ [1, 1 + 3*π] (so t = exp u ∈ [exp 1, exp (1 + 3*π)])
  let tMax : ℝ := Real.exp (1 + 3 * Real.pi)
  let C_cent : ℝ := (1 + tMax * tMax ^ 3) * (1 + tMax ^ 3)
  have htMax_ge1 : 1 ≤ tMax := Real.one_le_exp (by positivity)
  have hC_cent_pos : 0 < C_cent := by dsimp [C_cent]; positivity
  -- Helper: centered identity holds on all of ℂ for any idèle a!
  have hcent_id : ∀ (a : Idele K229) (s : ℂ),
      Tate.denom ψ a s * FK_unexcised q χ s =
        (if χ = 1 then s - 1 else 1) * ψ.invArch s * Tate.zeta (Tate.centered f a) ψ s := by
    intro a
    have hL_an : AnalyticOnNhd ℂ (fun s => Tate.denom ψ a s * FK_unexcised q χ s) Set.univ :=
      fun s _ => (Tate.denom_analytic ψ a s).mul ((differentiable_FK_unexcised q χ).analyticAt s)
    have hR_an : AnalyticOnNhd ℂ (fun s => (if χ = 1 then s - 1 else 1) * ψ.invArch s *
        Tate.zeta (Tate.centered f a) ψ s) Set.univ := fun s _ => by
      have hfac : AnalyticAt ℂ (fun w => if χ = 1 then w - 1 else (1 : ℂ)) s := by
        split_ifs <;> fun_prop
      exact (hfac.mul (ψ.analyticAt_invArch s)).mul (hzp.center_analytic ψ a s)
    have hEv : (fun s => Tate.denom ψ a s * FK_unexcised q χ s) =ᶠ[𝓝 (2 : ℂ)]
        (fun s => (if χ = 1 then s - 1 else 1) * ψ.invArch s *
          Tate.zeta (Tate.centered f a) ψ s) := by
      filter_upwards [Complex.continuous_re.continuousAt.eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with s hs
      have hs1 : s ≠ 1 := by rintro rfl; simp at hs
      have hid : ψ.invArch s * Tate.zeta f ψ s = ψ.L ∅ s :=
        ψ.standard_product (zero_lt_one.trans hs) (((ψ.isL_proof ∅).euler s hs).congr_fun fun _ => by simp)
          (ψ.test_standard.unfolded ψ hs).2
      rw [FK_unexcised_eq_mul_L_empty q χ (fun _ => hs1), ← hid, hzp.left.zeta_centered ψ a hs]
      ring
    exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq hL_an hR_an hEv)
  -- Helper: norm bound on Tate.zeta (Tate.centered f a) ψ s for |s.re| ≤ 2 and exp 1 ≤ moduleCharacter a ≤ tMax
  have hzeta_bd : ∀ (a : Idele K229), Real.exp 1 ≤ Idele.moduleCharacter a →
      Idele.moduleCharacter a ≤ tMax → ∀ s : ℂ, |s.re| ≤ 2 →
      ‖Tate.zeta (Tate.centered f a) ψ s‖ ≤ C_cent * (mf + mg) := by
    intro a ha_lo ha_hi s hs_re
    -- Step 1: center_strip_le for general ψ on |s.re| ≤ 2
    have hdiff_mass : ∀ {r : ℝ} (hr : 1 < r) {h : Idele K229 → ℂ} (hh : Tate.Regular h)
        (η : CFT.Hecke K229) (b : Idele K229) (k : ℂ),
        (∫ x, ‖Tate.twist (Tate.diff h b k) η (r : ℂ) x‖ ∂Idele.classSlice K229) ≤
          (1 + ‖k‖ * ((Idele.moduleCharacter b)⁻¹) ^ r) *
            (∫ x, ‖Tate.twist h η (r : ℂ) x‖ ∂Idele.classSlice K229) := by
      intro r hr h hh η b k
      let F := Tate.twist h η (r : ℂ)
      let c := k * η.zetaTwist (r : ℂ) b⁻¹
      have hr' : 1 < (r : ℂ).re := by simpa
      have hi : Integrable F (Idele.classSlice K229) := hh.int η hr'
      have hper : Idele.Periodic F := hh.periodic_twist η (r : ℂ)
      have hsh := (hper.shift b).1.mpr hi
      have he : (∫ x, ‖F (b * x)‖ ∂Idele.classSlice K229) = ∫ x, ‖F x‖ ∂Idele.classSlice K229 :=
        (Thesis.shift (Idele.domain K229) (fun x => ‖F x‖)
          (fun d x => congrArg Norm.norm (hper.smul d x)) b).2
      have hc : ‖c‖ = ‖k‖ * ((Idele.moduleCharacter b)⁻¹) ^ r := by
        rw [show c = k * η.zetaTwist (r : ℂ) b⁻¹ from rfl, norm_mul,
          CFT.Hecke.norm_zetaTwist, map_inv, Complex.ofReal_re]
      have hd := (hh.diff b k).int η hr'
      rw [Tate.twist_diff] at hd ⊢
      refine (integral_mono hd.norm (hi.norm.add (hsh.norm.const_mul ‖c‖)) fun x => ?_).trans_eq ?_
      · change ‖F x - c * F (b * x)‖ ≤ ‖F x‖ + ‖c‖ * ‖F (b * x)‖
        exact (norm_sub_le _ _).trans_eq (by rw [norm_mul])
      · refine (integral_add hi.norm (hsh.norm.const_mul ‖c‖)).trans ?_
        rw [integral_const_mul, he, hc, add_mul, one_mul]
    have hstrip : ‖Tate.zeta (Tate.centered f a) ψ s‖ ≤
        (∫ x, ‖Tate.twist (Tate.centered f a) ψ (2 : ℂ) x‖ ∂Idele.classSlice K229) +
        (∫ x, ‖Tate.twist (Tate.centered g a⁻¹) ψ⁻¹ (3 : ℂ) x‖ ∂Idele.classSlice K229) := by
      have hsides := abs_le.mp hs_re
      have hf' := hzp.left.centered a
      have hg' := hzp.right.centered a⁻¹
      have hp' := hp.centered a
      have hi : Integrable (Tate.twist (Tate.centered f a) ψ (2 : ℂ)) (Idele.classSlice K229) :=
        hf'.int ψ (by norm_num)
      let G := Tate.twist (Tate.centered g a⁻¹) ψ⁻¹ (3 : ℂ)
      have hgper : Idele.Periodic G := hg'.periodic_twist ψ⁻¹ (3 : ℂ)
      have hgin : Integrable G (Idele.classSlice K229) := hg'.int ψ⁻¹ (by norm_num)
      have he : Tate.twist (Tate.centered f a) ψ (-(2 : ℂ)) = fun x => G x⁻¹ := by
        simpa only [G, sub_neg_eq_add, show (1 : ℂ) + 2 = 3 by norm_num] using
          hp'.center_twist ψ (-(2 : ℂ))
      have hj : Integrable (Tate.twist (Tate.centered f a) ψ (-(2 : ℂ))) (Idele.classSlice K229) := by
        rw [he]; exact hgper.invert.1.mpr hgin
      have hinv : (∫ x, ‖Tate.twist (Tate.centered f a) ψ (-(2 : ℂ)) x‖ ∂Idele.classSlice K229) =
          ∫ x, ‖G x‖ ∂Idele.classSlice K229 := by
        rw [he]
        exact (Thesis.invert (Idele.domain K229) (fun x => ‖G x‖)
          (fun d x => congrArg Norm.norm (hgper.smul d x))).2
      unfold Tate.zeta
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono (hp'.center_integrable ψ hf' hg' s).norm (hi.norm.add hj.norm) fun x => ?_).trans_eq ?_
      · simp only [Tate.twist, Pi.add_apply, norm_mul, CFT.Hecke.norm_zetaTwist, Complex.neg_re,
          Complex.re_ofNat, ← mul_add]
        have hx := Idele.moduleCharacter_pos x
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rcases le_total 1 (Idele.moduleCharacter x) with h1 | h1
        · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h1 hsides.2) (by positivity)
        · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_ge hx h1 hsides.1)
      · exact (integral_add hi.norm hj.norm).trans (congrArg _ hinv)
    have ht_pos : 0 < Idele.moduleCharacter a := Idele.moduleCharacter_pos a
    have ht_ge1 : 1 ≤ Idele.moduleCharacter a := (Real.one_le_exp zero_le_one).trans ha_lo
    have hL1 := hdiff_mass (by norm_num : (1 : ℝ) < 2) hzp.left ψ a 1
    have hL2 := hdiff_mass (by norm_num : (1 : ℝ) < 2) (hzp.left.diff a 1) ψ a (Idele.moduleCharacter a)
    have hR1 := hdiff_mass (by norm_num : (1 : ℝ) < 3) hzp.right ψ⁻¹ a⁻¹ 1
    have hR2 := hdiff_mass (by norm_num : (1 : ℝ) < 3) (hzp.right.diff a⁻¹ 1) ψ⁻¹ a⁻¹ (Idele.moduleCharacter a⁻¹)
    have hcostL : (1 + ‖(Idele.moduleCharacter a : ℂ)‖ * ((Idele.moduleCharacter a)⁻¹) ^ (2 : ℝ)) *
        (1 + ‖(1 : ℂ)‖ * ((Idele.moduleCharacter a)⁻¹) ^ (2 : ℝ)) ≤ C_cent := by
      rw [Complex.norm_of_nonneg ht_pos.le, norm_one, one_mul]
      have hinv_le : ((Idele.moduleCharacter a)⁻¹) ^ (2 : ℝ) ≤ tMax ^ 3 := by
        have h1 : (Idele.moduleCharacter a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht_ge1
        have h2 : ((Idele.moduleCharacter a)⁻¹) ^ (2 : ℝ) ≤ 1 :=
          Real.rpow_le_one (by positivity) h1 (by norm_num)
        exact h2.trans (one_le_pow₀ htMax_ge1)
      dsimp [C_cent]
      refine mul_le_mul (add_le_add le_rfl (mul_le_mul ha_hi hinv_le (by positivity) (by positivity)))
        (add_le_add le_rfl hinv_le) (by positivity) (by positivity)
    have hcostR : (1 + ‖(Idele.moduleCharacter a⁻¹ : ℂ)‖ * ((Idele.moduleCharacter a⁻¹)⁻¹) ^ (3 : ℝ)) *
        (1 + ‖(1 : ℂ)‖ * ((Idele.moduleCharacter a⁻¹)⁻¹) ^ (3 : ℝ)) ≤ C_cent := by
      rw [map_inv, inv_inv, Complex.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), norm_one, one_mul]
      have hinv1 : (Idele.moduleCharacter a)⁻¹ ≤ tMax := (inv_le_one_of_one_le₀ ht_ge1).trans htMax_ge1
      have hpow3 : (Idele.moduleCharacter a) ^ (3 : ℝ) ≤ tMax ^ 3 := by
        simpa [Real.rpow_natCast] using pow_le_pow_left₀ ht_pos.le ha_hi 3
      dsimp [C_cent]
      refine mul_le_mul (add_le_add le_rfl (mul_le_mul hinv1 hpow3 (by positivity) (by positivity)))
        (add_le_add le_rfl hpow3) (by positivity) (by positivity)
    have hL_tot : (∫ x, ‖Tate.twist (Tate.centered f a) ψ (2 : ℂ) x‖ ∂Idele.classSlice K229) ≤
        C_cent * mf := by
      have h2 := hL2.trans (mul_le_mul_of_nonneg_left hL1 (by positivity))
      rw [← mul_assoc] at h2
      have h2' : (∫ x, ‖Tate.twist (Tate.centered f a) ψ (2 : ℂ) x‖ ∂Idele.classSlice K229) ≤
          (1 + ‖(Idele.moduleCharacter a : ℂ)‖ * ((Idele.moduleCharacter a)⁻¹) ^ (2 : ℝ)) *
            (1 + ‖(1 : ℂ)‖ * ((Idele.moduleCharacter a)⁻¹) ^ (2 : ℝ)) * mf := by
        simpa [Tate.centered] using h2
      exact h2'.trans (mul_le_mul_of_nonneg_right hcostL hmf)
    have hR_tot : (∫ x, ‖Tate.twist (Tate.centered g a⁻¹) ψ⁻¹ (3 : ℂ) x‖ ∂Idele.classSlice K229) ≤
        C_cent * mg := by
      have hta_inv : 0 < Idele.moduleCharacter a⁻¹ := Idele.moduleCharacter_pos a⁻¹
      have h2 := hR2.trans (mul_le_mul_of_nonneg_left hR1 (by positivity))
      rw [← mul_assoc] at h2
      have h2' : (∫ x, ‖Tate.twist (Tate.centered g a⁻¹) ψ⁻¹ (3 : ℂ) x‖ ∂Idele.classSlice K229) ≤
          (1 + ‖(Idele.moduleCharacter a⁻¹ : ℂ)‖ * ((Idele.moduleCharacter a⁻¹)⁻¹) ^ (3 : ℝ)) *
            (1 + ‖(1 : ℂ)‖ * ((Idele.moduleCharacter a⁻¹)⁻¹) ^ (3 : ℝ)) * mg := by
        simpa [Tate.centered] using h2
      exact h2'.trans (mul_le_mul_of_nonneg_right hcostR hmg)
    exact hstrip.trans ((add_le_add hL_tot hR_tot).trans_eq (mul_add C_cent mf mg).symm)
  -- Now for any s in the strip with |s.im| ≥ 1, pick phase-aligned u ∈ [1, 1 + 3*π]!
  refine ⟨3 * C_arch * C_cent * (1 + mf + mg), by positivity, fun s hs1 hs2 him => ?_⟩
  let k : ℕ := Nat.floor (|s.im| / (2 * Real.pi))
  let u : ℝ := ((2 * (k : ℝ) + 3) * Real.pi) / |s.im|
  have him_pos : 0 < |s.im| := by linarith
  have hk_lo : (k : ℝ) ≤ |s.im| / (2 * Real.pi) := Nat.floor_le (by positivity)
  have hk_hi : |s.im| / (2 * Real.pi) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hu_lo : 1 ≤ u := by
    dsimp [u]
    rw [one_le_div him_pos]
    have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
    have : |s.im| < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hpi2).mp hk_hi
    linarith [Real.pi_pos]
  have hu_hi : u ≤ 1 + 3 * Real.pi := by
    dsimp [u]
    rw [div_le_iff₀ him_pos]
    have h2k : 2 * (k : ℝ) * Real.pi ≤ |s.im| := by
      have := (le_div_iff₀ (by positivity)).mp hk_lo
      linarith
    nlinarith [Real.pi_pos]
  obtain ⟨a, ha_mc, ha_ψ⟩ := Tate.exists_exp ψ u
  -- Compute delta ψ a w = 1 + exp (-u * w.re) ≥ 1 whenever w.im = s.im!
  have hdelta_ge1 : ∀ w : ℂ, w.im = s.im → 1 ≤ ‖Tate.delta ψ a w‖ := by
    intro w hwim
    have hzw : ψ.zetaTwist w a⁻¹ = Complex.exp (-(u : ℂ) * w) := by
      rw [CFT.Hecke.zetaTwist_apply, map_inv, ha_ψ, inv_one, Subalgebra.coe_one, one_mul,
        map_inv, ha_mc, ← Real.exp_neg, Complex.ofReal_exp,
        Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        Complex.log_exp (by simp; exact Real.pi_pos) (by simp; exact Real.pi_pos.le)]
      congr 1
    have hu_im : u * w.im = (2 * (k : ℝ) + 3) * Real.pi ∨
        u * w.im = -((2 * (k : ℝ) + 3) * Real.pi) := by
      rw [hwim]
      rcases le_or_gt 0 s.im with h | h
      · left; dsimp [u]; rw [abs_of_nonneg h] at him_pos ⊢; field_simp [him_pos.ne']
      · right
        have habs : |s.im| = -s.im := abs_of_neg h
        have hne : s.im ≠ 0 := by linarith
        dsimp [u]
        rw [habs]
        field_simp [hne]
    have hexp_im : Complex.exp ((-((u * w.im : ℝ) : ℂ)) * I) = -1 := by
      rcases hu_im with h | h
      · rw [h]
        let n : ℤ := -((k : ℤ) + 1)
        have h1 : (-(((2 * (k : ℝ) + 3) * Real.pi : ℝ) : ℂ)) * I =
            -((Real.pi : ℂ) * I) + (n : ℂ) * (2 * (Real.pi : ℂ) * I) := by
          dsimp [n]; push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
          Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      · rw [h]
        let n : ℤ := (k : ℤ) + 1
        have h1 : (-((-((2 * (k : ℝ) + 3) * Real.pi) : ℝ) : ℂ)) * I =
            (Real.pi : ℂ) * I + (n : ℂ) * (2 * (Real.pi : ℂ) * I) := by
          dsimp [n]; push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_pi_mul_I]
    have hsplit : Complex.exp (-(u : ℂ) * w) =
        ((Real.exp (-(u * w.re)) : ℝ) : ℂ) * Complex.exp ((-((u * w.im : ℝ) : ℂ)) * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      apply Complex.ext <;> simp <;> ring
    rw [Tate.delta, hzw, hsplit, hexp_im, mul_neg_one, sub_neg_eq_add]
    have hre : (1 + ((Real.exp (-(u * w.re)) : ℝ) : ℂ)).re = 1 + Real.exp (-(u * w.re)) := by
      rw [Complex.add_re, Complex.one_re, Complex.ofReal_re]
    exact le_trans (by linarith [Real.exp_pos (-(u * w.re))])
      (hre ▸ Complex.re_le_norm (1 + ((Real.exp (-(u * w.re)) : ℝ) : ℂ)))
  have hden_ge1 : 1 ≤ ‖Tate.denom ψ a s‖ := by
    rw [Tate.denom, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (hdelta_ge1 s rfl) (hdelta_ge1 (s - 1) (by simp))
  have hfac_bd : ‖if χ = 1 then s - 1 else (1 : ℂ)‖ ≤ 3 * Real.exp (Real.pi * |s.im|) := by
    split_ifs
    · have h1 : ‖s - 1‖ ≤ 3 / 2 + |s.im| := by
        have hre : |s.re - 1| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hEq : s - 1 = ((s.re - 1 : ℝ) : ℂ) + (s.im : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [hEq]
        calc
          ‖((s.re - 1 : ℝ) : ℂ) + (s.im : ℂ) * I‖ ≤ ‖((s.re - 1 : ℝ) : ℂ)‖ + ‖(s.im : ℂ) * I‖ :=
            norm_add_le _ _
          _ = |s.re - 1| + |s.im| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_I, mul_one]
          _ ≤ 3 / 2 + |s.im| := by linarith
      have hexp : 1 + Real.pi * |s.im| ≤ Real.exp (Real.pi * |s.im|) := by
        linarith [Real.add_one_le_exp (Real.pi * |s.im|)]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith [abs_nonneg s.im]
    · rw [norm_one]
      have := Real.one_le_exp (show 0 ≤ Real.pi * |s.im| by positivity)
      linarith
  have hEq := congrArg norm (hcent_id a s)
  rw [norm_mul, norm_mul, norm_mul] at hEq
  have hF_le : ‖FK_unexcised q χ s‖ ≤
      ‖if χ = 1 then s - 1 else (1 : ℂ)‖ * ‖ψ.invArch s‖ * ‖Tate.zeta (Tate.centered f a) ψ s‖ := by
    calc
      ‖FK_unexcised q χ s‖ = 1 * ‖FK_unexcised q χ s‖ := (one_mul _).symm
      _ ≤ ‖Tate.denom ψ a s‖ * ‖FK_unexcised q χ s‖ :=
        mul_le_mul_of_nonneg_right hden_ge1 (norm_nonneg _)
      _ = _ := hEq
  have hZ_bd := hzeta_bd a (ha_mc ▸ Real.exp_le_exp.mpr hu_lo)
    (ha_mc ▸ Real.exp_le_exp.mpr hu_hi) s (abs_le.mpr ⟨by linarith, by linarith⟩)
  calc
    ‖FK_unexcised q χ s‖
        ≤ (3 * Real.exp (Real.pi * |s.im|)) *
          (C_arch * Real.exp (6 * Real.pi * |s.im|)) *
          (C_cent * (1 + mf + mg)) := by
            refine hF_le.trans (mul_le_mul (mul_le_mul hfac_bd (hArch ψ s hs1 hs2) (norm_nonneg _) (by positivity))
              (hZ_bd.trans (mul_le_mul_of_nonneg_left (by linarith : mf + mg ≤ 1 + mf + mg) hC_cent_pos.le))
              (norm_nonneg _) (by positivity))
    _ = (3 * C_arch * C_cent * (1 + mf + mg)) * Real.exp (7 * Real.pi * |s.im|) := by
          rw [show 3 * Real.exp (Real.pi * |s.im|) * (C_arch * Real.exp (6 * Real.pi * |s.im|)) *
              (C_cent * (1 + mf + mg)) =
            (3 * C_arch * C_cent * (1 + mf + mg)) *
              (Real.exp (Real.pi * |s.im|) * Real.exp (6 * Real.pi * |s.im|)) by ring,
            ← Real.exp_add]
          congr 2; ring

/-! ### Part 5: Phragmén-Lindelöf on `-1/2 ≤ Re s ≤ 2` and final growth bound for `FK_entire q χ` -/

/-- Uniform polynomial growth for `FK_unexcised q χ` on `-1/2 ≤ Re s ≤ 2` via Phragmén-Lindelöf. -/
theorem norm_FK_unexcised_poly_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 2 →
      ‖FK_unexcised q χ s‖ ≤ C * (q : ℝ) ^ 5 * (1 + ‖s‖) ^ 7 := by
  obtain ⟨C_right, hC_right_pos, hRight⟩ := norm_FK_unexcised_re_two_le
  obtain ⟨C_left, hC_left_pos, hLeft⟩ := norm_FK_unexcised_re_neg_half_le
  let C_bd : ℝ := max C_left C_right * (2 : ℝ) ^ 7
  have hC_bd_pos : 0 < C_bd := by dsimp [C_bd]; positivity
  refine ⟨C_bd * (2 : ℝ) ^ 7, by positivity, fun q _ χ s hs1 hs2 => ?_⟩
  let h : ℂ → ℂ := fun z => FK_unexcised q χ z / (z + 2) ^ 7
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
  have hq5 : (1 : ℝ) ≤ (q : ℝ) ^ 5 := one_le_pow₀ hq1
  -- Norm lower bound on (z + 2) for z.re ≥ -1/2: 1 + |z.im| ≤ 2 * ‖z + 2‖
  have hden_ge : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → 1 + |z.im| ≤ 2 * ‖z + 2‖ := fun z hz => by
    have hre : (3 / 2 : ℝ) ≤ ‖z + 2‖ := by
      have h1 : (3 / 2 : ℝ) ≤ (z + 2).re := by simp; linarith
      exact h1.trans (Complex.re_le_norm _)
    have him : |z.im| ≤ ‖z + 2‖ := by simpa using Complex.abs_im_le_norm (z + 2)
    linarith
  have hden_ne : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → (z + 2) ^ 7 ≠ 0 := fun z hz =>
    pow_ne_zero 7 (norm_pos_iff.mp (by linarith [hden_ge z hz, abs_nonneg z.im]))
  have hdiff_cl : DiffContOnCl ℂ h (Complex.re ⁻¹' Set.Ioo (-(1 / 2 : ℝ)) 2) := by
    have hopen : IsOpen {z : ℂ | -(1 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hdiff_on : DifferentiableOn ℂ h {z : ℂ | -(1 : ℝ) < z.re} := by
      refine (differentiable_FK_unexcised q χ).differentiableOn.div
        (((differentiable_id.add (differentiable_const 2)).pow 7).differentiableOn) fun z hz => ?_
      refine pow_ne_zero 7 (fun h0 => ?_)
      have := congrArg Complex.re h0; simp at this; linarith [show -(1 : ℝ) < z.re from hz]
    have hsub : closure (Complex.re ⁻¹' Set.Ioo (-(1 / 2 : ℝ)) 2) ⊆ {z : ℂ | -(1 : ℝ) < z.re} := by
      intro z hz
      have hcl : Complex.re ⁻¹' Set.Ioo (-(1 / 2 : ℝ)) 2 ⊆ Complex.re ⁻¹' Set.Icc (-(1 / 2 : ℝ)) 2 :=
        Set.preimage_mono Set.Ioo_subset_Icc_self
      have hclosed : IsClosed (Complex.re ⁻¹' Set.Icc (-(1 / 2 : ℝ)) 2) :=
        isClosed_Icc.preimage Complex.continuous_re
      have hmem := closure_minimal hcl hclosed hz
      show -(1 : ℝ) < z.re
      exact lt_of_lt_of_le (by norm_num) hmem.1
    exact ⟨hdiff_on.mono (subset_closure.trans hsub), hdiff_on.continuousOn.mono hsub⟩
  -- Growth condition for PhragmenLindelof.vertical_strip: c = 1/2 < π / (5/2)
  have hPL_growth : ∃ c < Real.pi / (2 - -(1 / 2 : ℝ)), ∃ B : ℝ,
      h =O[Filter.comap (abs ∘ Complex.im) Filter.atTop ⊓
        Filter.principal (Complex.re ⁻¹' Set.Ioo (-(1 / 2 : ℝ)) 2)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    obtain ⟨M, hM_pos, hExp⟩ := FK_unexcised_strip_exp_bound q χ
    refine ⟨1 / 2, ?_, 14 * Real.pi, ?_⟩
    · have hpi := Real.pi_gt_three
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2 - -(1 / 2 : ℝ))]
      linarith
    · rw [Asymptotics.isBigO_iff]
      refine ⟨M, Filter.eventually_inf.mpr ⟨{z : ℂ | 1 ≤ |z.im|}, ?_,
        Complex.re ⁻¹' Set.Ioo (-(1 / 2 : ℝ)) 2, Filter.mem_principal_self _, fun z hz => ?_⟩⟩
      · exact Filter.mem_comap.mpr ⟨Set.Ici 1, Filter.mem_atTop 1, fun _ hx => hx⟩
      · obtain ⟨him1, hz_re⟩ := hz
        have h1 : ‖FK_unexcised q χ z‖ ≤ M * Real.exp (7 * Real.pi * |z.im|) :=
          hExp z hz_re.1.le hz_re.2.le him1
        have hden1 : 1 ≤ ‖(z + 2) ^ 7‖ := by
          rw [norm_pow]
          have him1' : 1 ≤ |z.im| := him1
          exact one_le_pow₀ (by linarith [hden_ge z hz_re.1.le, him1'])
        have hle_exp : 7 * Real.pi * |z.im| ≤ 14 * Real.pi * Real.exp ((1 / 2 : ℝ) * |z.im|) := by
          have := Real.add_one_le_exp ((1 / 2 : ℝ) * |z.im|)
          nlinarith [Real.pi_pos]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        dsimp [h]
        rw [norm_div]
        calc
          ‖FK_unexcised q χ z‖ / ‖(z + 2) ^ 7‖ ≤ ‖FK_unexcised q χ z‖ := div_le_self (norm_nonneg _) hden1
          _ ≤ M * Real.exp (7 * Real.pi * |z.im|) := h1
          _ ≤ M * Real.exp (14 * Real.pi * Real.exp ((1 / 2 : ℝ) * |z.im|)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle_exp) hM_pos.le
  -- Boundary bounds for h on Re z = -1/2 and Re z = 2
  have hle_left : ∀ z : ℂ, z.re = -(1 / 2 : ℝ) → ‖h z‖ ≤ C_bd * (q : ℝ) ^ 5 := by
    intro z hz
    have hz_eq : z = ((-1 / 2 : ℝ) : ℂ) + (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [hz]; norm_num
    have h1 := hLeft q χ z.im
    rw [← hz_eq] at h1
    have hden := hden_ge z (by linarith)
    have hden7 : (1 + |z.im|) ^ 7 ≤ (2 : ℝ) ^ 7 * ‖z + 2‖ ^ 7 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hden 7
    dsimp [h]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith [abs_nonneg z.im]) 7)]
    calc
      ‖FK_unexcised q χ z‖ ≤ C_left * (q : ℝ) ^ 5 * (1 + |z.im|) ^ 7 := h1
      _ ≤ (max C_left C_right) * (q : ℝ) ^ 5 * ((2 : ℝ) ^ 7 * ‖z + 2‖ ^ 7) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          hden7 (by positivity) (by positivity)
      _ = C_bd * (q : ℝ) ^ 5 * ‖z + 2‖ ^ 7 := by dsimp [C_bd]; ring
  have hle_right : ∀ z : ℂ, z.re = 2 → ‖h z‖ ≤ C_bd * (q : ℝ) ^ 5 := by
    intro z hz
    have hz_eq : z = (2 : ℂ) + (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [hz]
    have h1 := hRight q χ z.im
    rw [← hz_eq] at h1
    have hden := hden_ge z (by linarith)
    have h1_le7 : 1 + |z.im| ≤ (1 + |z.im|) ^ 7 := by
      have : (1 : ℝ) ≤ 1 + |z.im| := by linarith [abs_nonneg z.im]
      exact le_self_pow₀ this (by norm_num)
    have hden7 : (1 + |z.im|) ^ 7 ≤ (2 : ℝ) ^ 7 * ‖z + 2‖ ^ 7 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hden 7
    dsimp [h]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith [abs_nonneg z.im]) 7)]
    calc
      ‖FK_unexcised q χ z‖ ≤ C_right * (1 + |z.im|) := h1
      _ ≤ (max C_left C_right * (q : ℝ) ^ 5) * ((2 : ℝ) ^ 7 * ‖z + 2‖ ^ 7) := by
        have hCR : C_right ≤ max C_left C_right * (q : ℝ) ^ 5 := by
          calc
            C_right = C_right * 1 := (mul_one _).symm
            _ ≤ max C_left C_right * (q : ℝ) ^ 5 :=
              mul_le_mul (le_max_right _ _) hq5 zero_le_one (by positivity)
        exact mul_le_mul hCR (h1_le7.trans hden7) (by positivity) (by positivity)
      _ = C_bd * (q : ℝ) ^ 5 * ‖z + 2‖ ^ 7 := by dsimp [C_bd]; ring
  -- Apply PhragmenLindelof.vertical_strip!
  have hPL := PhragmenLindelof.vertical_strip hdiff_cl hPL_growth hle_left hle_right hs1 hs2
  dsimp [h] at hPL
  rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith [hden_ge s hs1, abs_nonneg s.im]) 7)] at hPL
  have hs2_le : ‖s + 2‖ ≤ 2 * (1 + ‖s‖) := by
    calc
      ‖s + 2‖ ≤ ‖s‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ = ‖s‖ + 2 := by rw [Complex.norm_ofNat]
      _ ≤ 2 * (1 + ‖s‖) := by linarith [norm_nonneg s]
  calc
    ‖FK_unexcised q χ s‖ ≤ C_bd * (q : ℝ) ^ 5 * ‖s + 2‖ ^ 7 := hPL
    _ ≤ C_bd * (q : ℝ) ^ 5 * (2 * (1 + ‖s‖)) ^ 7 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs2_le 7) (by positivity)
    _ = (C_bd * (2 : ℝ) ^ 7) * (q : ℝ) ^ 5 * (1 + ‖s‖) ^ 7 := by rw [mul_pow]; ring

/-- **Final Polynomial Growth Bound for `FK_entire q χ` on `1/8 ≤ Re z ≤ 4`**:
`‖FK_entire q χ z‖ ≤ A * q ^ 8 * (1 + ‖z‖) ^ 7` uniformly in `q`, `χ`, `z`. -/
theorem FK_entire_growth :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      1 / 8 ≤ z.re → z.re ≤ 4 →
      ‖FK_entire q χ z‖ ≤ A * (q : ℝ) ^ 8 * (1 + ‖z‖) ^ 7 := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  obtain ⟨C_pl, hC_pl_pos, hPL⟩ := norm_FK_unexcised_poly_strip
  have hZ2_nn : 0 ≤ ‖NumberField.dedekindZeta K229 (2 : ℂ)‖ := norm_nonneg _
  refine ⟨max C_pl (1 + ‖NumberField.dedekindZeta K229 (2 : ℂ)‖), by positivity,
    fun q _ χ z hz1 hz2 => ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
  have hz_ge1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  by_cases hre2 : z.re ≤ 2
  · -- Strip 1/8 ≤ Re z ≤ 2: multiply FK_unexcised bound by excised Euler factors (≤ q ^ 3)
    unfold FK_entire
    rw [norm_mul, norm_prod]
    have h1 := hPL q χ z (by linarith) hre2
    have h2 : (∏ v ∈ badPlaces q, ‖(heckeOfDirichlet q χ).eulerDen v z‖) ≤ (q : ℝ) ^ 3 := by
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_).trans
        (prod_two_badPlaces_le q)
      unfold CFT.Hecke.eulerDen
      have hterm := (heckeOfDirichlet q χ).norm_euler_term_le v z
      have hv2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
        exact_mod_cast AlpogeCubic229.two_le_absNorm_heightOne K229 v
      have hle1 : (Ideal.absNorm v.asIdeal : ℝ) ^ (-z.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      calc
        ‖1 - ((heckeOfDirichlet q χ).euler v : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)‖
            ≤ ‖(1 : ℂ)‖ + ‖((heckeOfDirichlet q χ).euler v : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)‖ :=
              norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    calc
      ‖FK_unexcised q χ z‖ * ∏ v ∈ badPlaces q, ‖(heckeOfDirichlet q χ).eulerDen v z‖
          ≤ (C_pl * (q : ℝ) ^ 5 * (1 + ‖z‖) ^ 7) * (q : ℝ) ^ 3 :=
            mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = C_pl * (q : ℝ) ^ 8 * (1 + ‖z‖) ^ 7 := by ring
      _ ≤ max C_pl (1 + ‖NumberField.dedekindZeta K229 (2 : ℂ)‖) * (q : ℝ) ^ 8 * (1 + ‖z‖) ^ 7 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  · -- Right region 2 < Re z ≤ 4: direct Dirichlet series bound!
    push Not at hre2
    rw [FK_entire_eq_LSeries q χ (by linarith), norm_mul]
    have hfac : ‖if χ = 1 then z - 1 else (1 : ℂ)‖ ≤ 1 + ‖z‖ := by
      split_ifs
      · calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + ‖z‖ := by rw [norm_one]; ring
      · rw [norm_one]; exact hz_ge1
    have hL_bd : ‖LSeries (AlpogeCubic229.aK_chi q χ) z‖ ≤ ‖NumberField.dedekindZeta K229 (2 : ℂ)‖ := by
      have hp1 := AlpogeCubic229.hasProd_LSeries_aK_chi χ (by linarith : 1 < z.re)
      have hp2 := ((1 : CFT.Hecke K229).isL_proof ∅).euler (2 : ℂ) (by norm_num)
      rw [OAI.NumberTheory.ExtendedRiemannHypothesis.trivialL_eq_dedekindZeta K229 (by norm_num)] at hp2
      apply le_of_tendsto_of_tendsto hp1.norm hp2.norm
      refine Eventually.of_forall fun S => ?_
      simp only [Finset.notMem_empty, ↓reduceIte]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_
      rw [norm_inv, norm_inv]
      have h2 : (2 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
        exact_mod_cast AlpogeCubic229.two_le_absNorm_heightOne K229 w
      have hpow : (Ideal.absNorm w.asIdeal : ℝ) ^ (-(2 : ℝ)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
      have hden_real : (1 : CFT.Hecke K229).eulerDen w (2 : ℂ) =
          ((1 - (Ideal.absNorm w.asIdeal : ℝ) ^ (-(2 : ℝ)) : ℝ) : ℂ) := by
        unfold CFT.Hecke.eulerDen
        rw [CFT.Hecke.euler_one, Subalgebra.coe_one, one_mul, ← Complex.ofReal_natCast,
          ← Complex.ofReal_ofNat, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by linarith)]
        push_cast; rfl
      rw [hden_real, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      refine inv_anti₀ (by linarith) ?_
      have hterm : ‖χ (Ideal.absNorm w.asIdeal : ZMod q) * (Ideal.absNorm w.asIdeal : ℂ) ^ (-z)‖ ≤
          (Ideal.absNorm w.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
        rw [norm_mul, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re]
        calc
          ‖χ (Ideal.absNorm w.asIdeal : ZMod q)‖ * (Ideal.absNorm w.asIdeal : ℝ) ^ (-z.re)
              ≤ 1 * (Ideal.absNorm w.asIdeal : ℝ) ^ (-(2 : ℝ)) :=
                mul_le_mul (χ.norm_le_one _)
                  (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity) zero_le_one
          _ = _ := one_mul _
      have hsub := norm_sub_norm_le (1 : ℂ)
        (χ (Ideal.absNorm w.asIdeal : ZMod q) * (Ideal.absNorm w.asIdeal : ℂ) ^ (-z))
      rw [norm_one] at hsub
      exact le_trans (by linarith) hsub
    have hq8 : (1 : ℝ) ≤ (q : ℝ) ^ 8 := one_le_pow₀ hq1
    have hpow7 : 1 + ‖z‖ ≤ (1 + ‖z‖) ^ 7 := le_self_pow₀ hz_ge1 (by norm_num)
    calc
      ‖if χ = 1 then z - 1 else (1 : ℂ)‖ * ‖LSeries (AlpogeCubic229.aK_chi q χ) z‖
          ≤ (1 + ‖z‖) * (1 + ‖NumberField.dedekindZeta K229 (2 : ℂ)‖) :=
            mul_le_mul hfac (by linarith) (norm_nonneg _) (by positivity)
      _ ≤ (max C_pl (1 + ‖NumberField.dedekindZeta K229 (2 : ℂ)‖) * (q : ℝ) ^ 8) * (1 + ‖z‖) ^ 7 := by
        have hA_ge : 1 + ‖NumberField.dedekindZeta K229 (2 : ℂ)‖ ≤
            max C_pl (1 + ‖NumberField.dedekindZeta K229 (2 : ℂ)‖) * (q : ℝ) ^ 8 := by
          calc
            _ = (1 + ‖NumberField.dedekindZeta K229 (2 : ℂ)‖) * 1 := (mul_one _).symm
            _ ≤ max C_pl (1 + ‖NumberField.dedekindZeta K229 (2 : ℂ)‖) * (q : ℝ) ^ 8 :=
              mul_le_mul (le_max_right _ _) hq8 zero_le_one (by positivity)
        rw [mul_comm]
        exact mul_le_mul hA_ge hpow7 (by positivity) (by positivity)
      _ = _ := by ring

end

end CubicTracePrefix
