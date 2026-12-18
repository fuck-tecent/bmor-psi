import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.TriangleLogSaving.D02dV2

noncomputable section

namespace Q08Proof

open MeasureTheory Set Finset Complex Real
open scoped ComplexConjugate

private def rho (y : ℝ) : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I

private def mult (y : ℝ) : ℕ := analyticOrderNatAt riemannZeta (rho y)

private def full (I : Set ℝ) (Γ : Finset ℝ) : Prop :=
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y

private lemma rho_re (y : ℝ) : (rho y).re = 1 / 2 := by simp [rho]
private lemma rho_im (y : ℝ) : (rho y).im = y := by simp [rho]

private lemma zeta_analytic_rho (y : ℝ) : AnalyticAt ℂ riemannZeta (rho y) := by
  apply analyticOn_riemannZeta
  intro he
  have h := congrArg Complex.re he
  rw [rho_re, Complex.one_re] at h
  norm_num at h

private lemma zeta_eq_zero_of_mult_pos {y : ℝ} (h : 0 < mult y) : riemannZeta (rho y) = 0 := by
  by_contra hne
  have h0 : analyticOrderAt riemannZeta (rho y) = 0 :=
    (zeta_analytic_rho y).analyticOrderAt_eq_zero.mpr hne
  have hm : mult y = 0 := by simp [mult, analyticOrderNatAt, h0]
  omega

-- Step 1: Positivity of the pair-correlation quadratic form
private lemma cpow_conj_pos {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    conj ((u : ℂ) ^ s) = (u : ℂ) ^ (conj s) := by
  have harg : (u : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hu]
    exact ne_of_lt Real.pi_pos
  rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal]

private lemma int_cpow_one_add_I (d : ℝ) :
    (∫ u in (0 : ℝ)..(1 : ℝ), (u : ℂ) ^ ((1 : ℂ) + Complex.I * (d : ℂ))) =
      1 / ((2 : ℂ) + Complex.I * (d : ℂ)) := by
  have hre : (-1 : ℝ) < ((1 : ℂ) + Complex.I * (d : ℂ)).re := by simp
  rw [integral_cpow (Or.inl hre)]
  have hne : (1 : ℂ) + Complex.I * (d : ℂ) + 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
  have h1 : (1 : ℂ) + Complex.I * (d : ℂ) + 1 = (2 : ℂ) + Complex.I * (d : ℂ) := by ring
  rw [Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero, Complex.zero_cpow hne, sub_zero, h1]

private lemma re_inv_two_add_I_mul_two_cos (d L : ℝ) :
    ((1 / ((2 : ℂ) + Complex.I * (d : ℂ))) *
      (Complex.exp (Complex.I * (d : ℂ) * (L : ℂ)) +
       Complex.exp (Complex.I * (d : ℂ) * ((-L : ℝ) : ℂ)))).re =
      (4 / (4 + d ^ 2)) * Real.cos (d * L) := by
  have hexp :
      Complex.exp (Complex.I * (d : ℂ) * (L : ℂ)) +
      Complex.exp (Complex.I * (d : ℂ) * ((-L : ℝ) : ℂ)) = ((2 * Real.cos (d * L) : ℝ) : ℂ) := by
    have h1 : Complex.I * (d : ℂ) * (L : ℂ) = ((d * L : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : Complex.I * (d : ℂ) * ((-L : ℝ) : ℂ) = ((-(d * L) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hinv : (1 / ((2 : ℂ) + Complex.I * (d : ℂ))).re = 2 / (4 + d ^ 2) := by
    rw [one_div, Complex.inv_re]
    simp [Complex.normSq_apply]
    ring
  rw [hinv]
  ring

private lemma intervalIntegrable_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun u => ∑ i ∈ insert x s, f i u) = fun u => f x u + ∑ i ∈ s, f i u := by
      funext u; exact Finset.sum_insert hx
    rw [hfun]
    exact h1.add h2

private lemma intervalIntegral_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume a b :=
      intervalIntegrable_finset_sum_aux s f h2
    have hfun : (fun u => ∑ i ∈ insert x s, f i u) = fun u => f x u + ∑ i ∈ s, f i u := by
      funext u; exact Finset.sum_insert hx
    rw [hfun, intervalIntegral.integral_add h1 hsum, ih h2, Finset.sum_insert hx]

private def modeAtom (a : ℝ → ℝ) (s y u : ℝ) : ℂ :=
  (a y : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (s : ℂ)) *
    (u : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (y : ℂ))

private lemma modeAtom_cont (a : ℝ → ℝ) (s y : ℝ) : Continuous (modeAtom a s y) :=
  continuous_const.mul (Complex.continuous_ofReal_cpow_const (by simp))

private lemma pair_atom_int (a : ℝ → ℝ) (s y z : ℝ) :
    (∫ u in (0 : ℝ)..(1 : ℝ), modeAtom a s y u * conj (modeAtom a s z u)) =
      (a y : ℂ) * (a z : ℂ) * Complex.exp (Complex.I * ((y - z : ℝ) : ℂ) * (s : ℂ)) *
        (1 / ((2 : ℂ) + Complex.I * ((y - z : ℝ) : ℂ))) := by
  let c : ℂ := (a y : ℂ) * (a z : ℂ) * Complex.exp (Complex.I * ((y - z : ℝ) : ℂ) * (s : ℂ))
  have hcongr : EqOn
      (fun u : ℝ => modeAtom a s y u * conj (modeAtom a s z u))
      (fun u : ℝ => c * (u : ℂ) ^ ((1 : ℂ) + Complex.I * ((y - z : ℝ) : ℂ)))
      (Set.Ioc 0 1) := by
    intro u hu
    dsimp only [modeAtom]
    have hupos : 0 < u := hu.1
    have hune : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hupos.ne'
    rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, cpow_conj_pos hupos.le]
    have hcexp : conj (Complex.I * (z : ℂ) * (s : ℂ)) = -(Complex.I * (z : ℂ) * (s : ℂ)) := by
      simp [map_mul]
    have hcp : conj ((1 / 2 : ℂ) + Complex.I * (z : ℂ)) = (1 / 2 : ℂ) - Complex.I * (z : ℂ) := by
      simp [map_add, map_mul, map_ofNat, sub_eq_add_neg]
    rw [hcexp, hcp]
    calc
      ((a y : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (s : ℂ)) *
          (u : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (y : ℂ))) *
        ((a z : ℂ) * Complex.exp (-(Complex.I * (z : ℂ) * (s : ℂ))) *
          (u : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (z : ℂ)))
        = (a y : ℂ) * (a z : ℂ) *
            (Complex.exp (Complex.I * (y : ℂ) * (s : ℂ)) *
              Complex.exp (-(Complex.I * (z : ℂ) * (s : ℂ)))) *
            ((u : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (y : ℂ)) *
              (u : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (z : ℂ))) := by ring
      _ = c * (u : ℂ) ^ ((1 : ℂ) + Complex.I * ((y - z : ℝ) : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.cpow_add _ _ hune]
            dsimp only [c]
            congr 2
            · push_cast; ring
            · push_cast; ring
  rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, int_cpow_one_add_I]

private lemma pair_form_nonneg (S : Finset ℝ) (a : ℝ → ℝ) (L : ℝ) :
    0 ≤ ∑ y ∈ S, ∑ z ∈ S, a y * a z * 4 / (4 + (y - z) ^ 2) * Real.cos ((y - z) * L) := by
  let g : ℝ → ℝ → ℂ := fun s u => ∑ y ∈ S, modeAtom a s y u
  have hg_cont : ∀ s : ℝ, Continuous (g s) := fun s =>
    continuous_finsetSum S fun y _ => modeAtom_cont a s y
  have hnorm_int : ∀ s : ℝ, IntervalIntegrable (fun u : ℝ => ‖g s u‖ ^ 2) volume 0 1 := fun s =>
    ((hg_cont s).norm.pow 2).intervalIntegrable 0 1
  have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..(1 : ℝ), (‖g L u‖ ^ 2 + ‖g (-L) u‖ ^ 2) :=
    intervalIntegral.integral_nonneg zero_le_one (fun u _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsingle : ∀ s : ℝ,
      ((∫ u in (0 : ℝ)..(1 : ℝ), ‖g s u‖ ^ 2 : ℝ) : ℂ) =
        ∑ y ∈ S, ∑ z ∈ S,
          (a y : ℂ) * (a z : ℂ) * Complex.exp (Complex.I * ((y - z : ℝ) : ℂ) * (s : ℂ)) *
            (1 / ((2 : ℂ) + Complex.I * ((y - z : ℝ) : ℂ))) := by
    intro s
    have hpt : ∀ u : ℝ, ((‖g s u‖ ^ 2 : ℝ) : ℂ) =
        ∑ y ∈ S, ∑ z ∈ S, modeAtom a s y u * conj (modeAtom a s z u) := by
      intro u
      push_cast
      rw [← Complex.mul_conj']
      dsimp only [g]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
    have hcast : ((∫ u in (0 : ℝ)..(1 : ℝ), ‖g s u‖ ^ 2 : ℝ) : ℂ) =
        ∫ u in (0 : ℝ)..(1 : ℝ), ((‖g s u‖ ^ 2 : ℝ) : ℂ) :=
      (intervalIntegral.integral_ofReal).symm
    rw [hcast]
    simp_rw [hpt]
    have hint_term : ∀ y ∈ S, ∀ z ∈ S,
        IntervalIntegrable (fun u : ℝ => modeAtom a s y u * conj (modeAtom a s z u)) volume 0 1 :=
      fun y _ z _ =>
        ((modeAtom_cont a s y).mul (Complex.continuous_conj.comp (modeAtom_cont a s z))).intervalIntegrable 0 1
    rw [intervalIntegral_finset_sum_aux S
      (fun y u => ∑ z ∈ S, modeAtom a s y u * conj (modeAtom a s z u))
      (fun y hy => intervalIntegrable_finset_sum_aux S (fun z u => modeAtom a s y u * conj (modeAtom a s z u))
        (fun z hz => hint_term y hy z hz))]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [intervalIntegral_finset_sum_aux S (fun z u => modeAtom a s y u * conj (modeAtom a s z u))
      (fun z hz => hint_term y hy z hz)]
    refine Finset.sum_congr rfl fun z _ => pair_atom_int a s y z
  have hsum_eq : (∫ u in (0 : ℝ)..(1 : ℝ), (‖g L u‖ ^ 2 + ‖g (-L) u‖ ^ 2)) =
      ∑ y ∈ S, ∑ z ∈ S, a y * a z * 4 / (4 + (y - z) ^ 2) * Real.cos ((y - z) * L) := by
    rw [intervalIntegral.integral_add (hnorm_int L) (hnorm_int (-L))]
    have hre_eq : (∫ u in (0 : ℝ)..(1 : ℝ), ‖g L u‖ ^ 2) +
        (∫ u in (0 : ℝ)..(1 : ℝ), ‖g (-L) u‖ ^ 2) =
        (((∫ u in (0 : ℝ)..(1 : ℝ), ‖g L u‖ ^ 2 : ℝ) : ℂ) +
         ((∫ u in (0 : ℝ)..(1 : ℝ), ‖g (-L) u‖ ^ 2 : ℝ) : ℂ)).re := by
      simp
    rw [hre_eq, hsingle L, hsingle (-L), ← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hfac :
        (a y : ℂ) * (a z : ℂ) * Complex.exp (Complex.I * ((y - z : ℝ) : ℂ) * (L : ℂ)) *
          (1 / ((2 : ℂ) + Complex.I * ((y - z : ℝ) : ℂ))) +
        (a y : ℂ) * (a z : ℂ) * Complex.exp (Complex.I * ((y - z : ℝ) : ℂ) * ((-L : ℝ) : ℂ)) *
          (1 / ((2 : ℂ) + Complex.I * ((y - z : ℝ) : ℂ))) =
        ((a y * a z : ℝ) : ℂ) *
          ((1 / ((2 : ℂ) + Complex.I * ((y - z : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((y - z : ℝ) : ℂ) * (L : ℂ)) +
             Complex.exp (Complex.I * ((y - z : ℝ) : ℂ) * ((-L : ℝ) : ℂ)))) := by
      push_cast; ring
    rw [hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        re_inv_two_add_I_mul_two_cos]
    ring
  linarith

-- Step 2: Zero counts from ZetaZeroCountExplicit under RH
private lemma full_and_count_of_RH (hRH : RiemannHypothesis) {T : ℝ} (hT : 3 ≤ T) :
    ∃ Γ : Finset ℝ, full (Set.Ioc 0 T) Γ ∧
      |((∑ y ∈ Γ, mult y : ℕ) : ℝ) -
        ((T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8)| ≤
        0.2 * Real.log T + 5 := by
  obtain ⟨Z, hZmem, hZcnt⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T hT
  have hre_half : ∀ s ∈ Z, s.re = 1 / 2 := by
    intro s hs
    have ⟨hre0, hre1, _, _, hzeta⟩ := (hZmem s).mp hs
    apply hRH s hzeta
    · rintro ⟨n, rfl⟩
      have : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      linarith
    · intro h1
      rw [h1, Complex.one_re] at hre1
      linarith
  let Zpos := Z.filter (fun s => 0 < analyticOrderNatAt riemannZeta s)
  let Γ := Zpos.image Complex.im
  have hfull : full (Set.Ioc 0 T) Γ := by
    intro y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      have ⟨hsZ, hspos⟩ := Finset.mem_filter.mp hs
      have ⟨_, _, him0, himT, _⟩ := (hZmem s).mp hsZ
      have hseq : rho s.im = s := Complex.ext (by rw [rho_re, hre_half s hsZ]) (rho_im s.im)
      refine ⟨⟨him0, himT⟩, ?_⟩
      simpa [mult, hseq] using hspos
    · rintro ⟨⟨hy0, hyT⟩, hpos⟩
      have hz0 : riemannZeta (rho y) = 0 := zeta_eq_zero_of_mult_pos hpos
      have hmemZ : rho y ∈ Z := (hZmem (rho y)).mpr ⟨by rw [rho_re]; norm_num,
        by rw [rho_re]; norm_num, by rw [rho_im]; exact hy0, by rw [rho_im]; exact hyT, hz0⟩
      have hmemZpos : rho y ∈ Zpos := Finset.mem_filter.mpr ⟨hmemZ, hpos⟩
      exact Finset.mem_image.mpr ⟨rho y, hmemZpos, rho_im y⟩
  have hsum_eq : ∑ y ∈ Γ, mult y = ∑ s ∈ Z, analyticOrderNatAt riemannZeta s := by
    have hinj : Set.InjOn Complex.im (Zpos : Set ℂ) := by
      intro s1 hs1 s2 hs2 him
      have h1 := hre_half s1 (Finset.mem_filter.mp hs1).1
      have h2 := hre_half s2 (Finset.mem_filter.mp hs2).1
      exact Complex.ext (h1.trans h2.symm) him
    rw [Finset.sum_image hinj]
    have hcongr : ∑ s ∈ Zpos, mult s.im = ∑ s ∈ Zpos, analyticOrderNatAt riemannZeta s := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hseq : rho s.im = s := Complex.ext (by rw [rho_re]; exact (hre_half s (Finset.mem_filter.mp hs).1).symm) (rho_im s.im)
      simp [mult, hseq]
    rw [hcongr]
    exact Finset.sum_filter_of_ne (fun s _ hne => Nat.pos_of_ne_zero hne)
  refine ⟨Γ, hfull, ?_⟩
  rw [hsum_eq]
  exact hZcnt

private lemma full_eq_of_full {I : Set ℝ} {Γ1 Γ2 : Finset ℝ}
    (h1 : full I Γ1) (h2 : full I Γ2) : Γ1 = Γ2 := by
  ext y; rw [h1 y, h2 y]

private lemma log_ge_one_of_ge_three {u : ℝ} (hu : 3 ≤ u) : 1 ≤ Real.log u := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

private lemma total_mult_bound (hRH : RiemannHypothesis) {T : ℝ} (hT : 3 ≤ T)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 T) Γ) :
    ((∑ y ∈ Γ, mult y : ℕ) : ℝ) ≤ 6 * T * Real.log (T + 3) := by
  obtain ⟨Γ', hΓ', hcnt⟩ := full_and_count_of_RH hRH hT
  rw [full_eq_of_full hΓ hΓ']
  have h1 : ((∑ y ∈ Γ', mult y : ℕ) : ℝ) ≤
      (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8 +
      (0.2 * Real.log T + 5) := by
    linarith [(abs_le.mp hcnt).2]
  have h2pie : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
    have hpi := Real.pi_gt_three
    have he := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
    nlinarith
  have hlog1 : Real.log (T / (2 * Real.pi * Real.exp 1)) ≤ Real.log (T + 3) := by
    apply Real.log_le_log (by positivity)
    calc
      T / (2 * Real.pi * Real.exp 1) ≤ T / 1 :=
        div_le_div_of_nonneg_left (by linarith) zero_lt_one h2pie
      _ = T := div_one T
      _ ≤ T + 3 := by linarith
  have hlogT : Real.log T ≤ Real.log (T + 3) := Real.log_le_log (by linarith) (by linarith)
  have hlog_ge1 : 1 ≤ Real.log (T + 3) := log_ge_one_of_ge_three (by linarith)
  have hTdiv : T / (2 * Real.pi) ≤ T := by
    have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    calc
      T / (2 * Real.pi) ≤ T / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one this
      _ = T := div_one T
  have hterm1 : (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤
      T * Real.log (T + 3) := by
    calc
      (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))
        ≤ (T / (2 * Real.pi)) * Real.log (T + 3) :=
          mul_le_mul_of_nonneg_left hlog1 (by positivity)
      _ ≤ T * Real.log (T + 3) :=
          mul_le_mul_of_nonneg_right hTdiv (by linarith)
  nlinarith

private lemma bin_mult_bound (hRH : RiemannHypothesis) {U : ℝ} (hU : 3 ≤ U)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 U) Γ) (k : ℕ) (hk : (k : ℝ) ≤ U) :
    ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤ 24 * Real.log (U + 4) := by
  have hlogU_ge1 : 1 ≤ Real.log (U + 4) := log_ge_one_of_ge_three (by linarith)
  by_cases hk4 : k ≤ 3
  · obtain ⟨Γ4, hΓ4, hcnt4⟩ := full_and_count_of_RH hRH (T := 4) (by norm_num)
    have hsub : Γ.filter (fun y => ⌊y⌋₊ = k) ⊆ Γ4 := by
      intro y hy
      have ⟨hyΓ, hfl⟩ := Finset.mem_filter.mp hy
      have ⟨⟨hy0, _⟩, hmpos⟩ := (hΓ y).mp hyΓ
      have hlt : y < (k : ℝ) + 1 := by rw [← hfl]; exact Nat.lt_floor_add_one y
      have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk4
      exact (hΓ4 y).mpr ⟨⟨hy0, by linarith⟩, hmpos⟩
    have hle_sum : ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤
        ((∑ y ∈ Γ4, mult y : ℕ) : ℝ) := by
      exact_mod_cast Finset.sum_le_sum_of_subset hsub
    have h4upper : ((∑ y ∈ Γ4, mult y : ℕ) : ℝ) ≤ 24 := by
      have h1 : ((∑ y ∈ Γ4, mult y : ℕ) : ℝ) ≤
          (4 / (2 * Real.pi)) * Real.log (4 / (2 * Real.pi * Real.exp 1)) + 7 / 8 +
          (0.2 * Real.log 4 + 5) := by linarith [(abs_le.mp hcnt4).2]
      have hneg : Real.log (4 / (2 * Real.pi * Real.exp 1)) ≤ 0 := by
        apply Real.log_nonpos (by positivity)
        rw [div_le_one (by positivity)]
        have hpi := Real.pi_gt_three
        have he := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
        nlinarith
      have hlog4 : Real.log 4 ≤ 4 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
      have hterm0 : (4 / (2 * Real.pi)) * Real.log (4 / (2 * Real.pi * Real.exp 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      linarith
    nlinarith
  · have hk4' : 4 ≤ k := by omega
    have ha3 : (3 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4'
      linarith
    have hb3 : (3 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    obtain ⟨Γa, hΓa, hcnta⟩ := full_and_count_of_RH hRH ha3
    obtain ⟨Γb, hΓb, hcntb⟩ := full_and_count_of_RH hRH hb3
    have hsub_ab : Γa ⊆ Γb := by
      intro y hy
      have ⟨⟨hy0, hya⟩, hmp⟩ := (hΓa y).mp hy
      exact (hΓb y).mpr ⟨⟨hy0, by linarith⟩, hmp⟩
    have hsub_sdiff : Γ.filter (fun y => ⌊y⌋₊ = k) ⊆ Γb \ Γa := by
      intro y hy
      have ⟨hyΓ, hfl⟩ := Finset.mem_filter.mp hy
      have ⟨⟨hy0, _⟩, hmp⟩ := (hΓ y).mp hyΓ
      have hge : (k : ℝ) ≤ y := by rw [← hfl]; exact Nat.floor_le hy0.le
      have hlt : y < (k : ℝ) + 1 := by rw [← hfl]; exact Nat.lt_floor_add_one y
      refine Finset.mem_sdiff.mpr ⟨(hΓb y).mpr ⟨⟨hy0, hlt.le⟩, hmp⟩, ?_⟩
      intro hmem
      have hya := ((hΓa y).mp hmem).1.2
      linarith
    have hsum_sdiff : (∑ y ∈ Γb \ Γa, mult y) + (∑ y ∈ Γa, mult y) = ∑ y ∈ Γb, mult y :=
      Finset.sum_sdiff hsub_ab
    have hle_diff : ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤
        ((∑ y ∈ Γb, mult y : ℕ) : ℝ) - ((∑ y ∈ Γa, mult y : ℕ) : ℝ) := by
      have h1r : ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤
          ((∑ y ∈ Γb \ Γa, mult y : ℕ) : ℝ) := by
        exact_mod_cast Finset.sum_le_sum_of_subset hsub_sdiff
      have h2r : ((∑ y ∈ Γb \ Γa, mult y : ℕ) : ℝ) + ((∑ y ∈ Γa, mult y : ℕ) : ℝ) =
          ((∑ y ∈ Γb, mult y : ℕ) : ℝ) := by exact_mod_cast hsum_sdiff
      linarith
    let a : ℝ := (k : ℝ) - 1
    let b : ℝ := (k : ℝ) + 1
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have hb_eq : b = a + 2 := by dsimp only [a, b]; ring
    have hcntb_u := (abs_le.mp hcntb).2
    have hcnta_l := (abs_le.mp hcnta).1
    have hmain_diff :
        (b / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1)) -
        (a / (2 * Real.pi)) * Real.log (a / (2 * Real.pi * Real.exp 1)) ≤
        Real.log b + 1 := by
      have hratio : Real.log (b / (2 * Real.pi * Real.exp 1)) -
          Real.log (a / (2 * Real.pi * Real.exp 1)) = Real.log (b / a) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1
        have hden : 2 * Real.pi * Real.exp 1 ≠ 0 := by positivity
        field_simp [hden]
      have hlog_ba : Real.log (b / a) ≤ 2 / a := by
        have hle := Real.log_le_sub_one_of_pos (show 0 < b / a by positivity)
        have hsub : b / a - 1 = 2 / a := by rw [hb_eq]; field_simp; ring
        linarith
      have hlog_b_le : Real.log (b / (2 * Real.pi * Real.exp 1)) ≤ Real.log b := by
        apply Real.log_le_log (by positivity)
        have h2pie : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
          have hpi := Real.pi_gt_three
          have he := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
          nlinarith
        calc
          b / (2 * Real.pi * Real.exp 1) ≤ b / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one h2pie
          _ = b := div_one b
      have hrew :
          (b / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1)) -
          (a / (2 * Real.pi)) * Real.log (a / (2 * Real.pi * Real.exp 1)) =
          (2 / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1)) +
          (a / (2 * Real.pi)) *
            (Real.log (b / (2 * Real.pi * Real.exp 1)) -
             Real.log (a / (2 * Real.pi * Real.exp 1))) := by
        rw [hb_eq]; ring
      rw [hrew, hratio]
      have hpi3 := Real.pi_gt_three
      have hterm1 : (2 / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1)) ≤
          Real.log b := by
        have hlb_pos : 0 ≤ Real.log b := Real.log_nonneg (by dsimp only [b]; linarith)
        have hc : 2 / (2 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        calc
          (2 / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1))
            ≤ (2 / (2 * Real.pi)) * Real.log b :=
              mul_le_mul_of_nonneg_left hlog_b_le (by positivity)
          _ ≤ 1 * Real.log b := mul_le_mul_of_nonneg_right hc hlb_pos
          _ = Real.log b := one_mul _
      have hterm2 : (a / (2 * Real.pi)) * Real.log (b / a) ≤ 1 := by
        calc
          (a / (2 * Real.pi)) * Real.log (b / a)
            ≤ (a / (2 * Real.pi)) * (2 / a) :=
              mul_le_mul_of_nonneg_left hlog_ba (by positivity)
          _ = 1 / Real.pi := by field_simp [ha_pos.ne']
          _ ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith
      linarith
    have hlog_ab : Real.log a ≤ Real.log b := Real.log_le_log ha_pos (by dsimp only [a, b]; linarith)
    have hlog_bU : Real.log b ≤ Real.log (U + 4) :=
      Real.log_le_log (by dsimp only [b]; linarith) (by dsimp only [b]; linarith)
    have hlog_aU : Real.log a ≤ Real.log (U + 4) := hlog_ab.trans hlog_bU
    have hdiff_final : ((∑ y ∈ Γb, mult y : ℕ) : ℝ) - ((∑ y ∈ Γa, mult y : ℕ) : ℝ) ≤
        24 * Real.log (U + 4) := by
      have hraw : ((∑ y ∈ Γb, mult y : ℕ) : ℝ) - ((∑ y ∈ Γa, mult y : ℕ) : ℝ) ≤
          (Real.log b + 1) + 0.2 * Real.log b + 0.2 * Real.log a + 10 := by
        dsimp only [a, b] at hmain_diff ⊢
        linarith
      nlinarith
    exact hle_diff.trans hdiff_final

-- Step 3: Elementary bounds and cross-term bound
private lemma kernel_bin_le {y z : ℝ} {m : ℕ} (hdist : (m : ℝ) - 1 ≤ |y - z|) :
    4 / (4 + (y - z) ^ 2) ≤ 16 / (1 + (m : ℝ) ^ 2) := by
  have hden1 : (0 : ℝ) < 4 + (y - z) ^ 2 := by positivity
  have hden2 : (0 : ℝ) < 1 + (m : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  by_cases hm : m ≤ 1
  · have hm1 : (m : ℝ) ≤ 1 := by exact_mod_cast hm
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith [sq_nonneg (y - z)]
  · have hm2 : 2 ≤ m := by omega
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hsq : ((m : ℝ) - 1) ^ 2 ≤ (y - z) ^ 2 := by
      rw [← sq_abs (y - z)]
      exact pow_le_pow_left₀ hm1 hdist 2
    nlinarith [sq_nonneg ((m : ℝ) - 4 / 3)]

private lemma harmonic_le_log (n : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
      rw [Real.log_div hk_pos.ne' (by positivity)] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

private lemma cube_le_pow_three_halves (j : ℕ) :
    ((j : ℝ) + 2) ^ 3 ≤ 100 * (3 / 2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 10
    · interval_cases k <;> norm_num
    · have hk10n : 10 ≤ k := by omega
      have hk10 : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10n
      have hratio : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
      rw [hratio, pow_succ]
      have hstep : ((k : ℝ) + 3) ^ 3 ≤ (3 / 2 : ℝ) * ((k : ℝ) + 2) ^ 3 := by
        nlinarith [sq_nonneg (k : ℝ)]
      calc
        ((k : ℝ) + 3) ^ 3 ≤ (3 / 2 : ℝ) * ((k : ℝ) + 2) ^ 3 := hstep
        _ ≤ (3 / 2 : ℝ) * (100 * (3 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 100 * ((3 / 2 : ℝ) ^ k * (3 / 2 : ℝ)) := by ring

private lemma geom_three_fourths_sum_le (K : ℕ) :
    (∑ j ∈ Finset.range K, (3 / 4 : ℝ) ^ j) ≤ 4 := by
  have h : (∑ j ∈ Finset.range K, (3 / 4 : ℝ) ^ j) = 4 * (1 - (3 / 4 : ℝ) ^ K) := by
    induction K with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have hp : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ K := by positivity
  linarith

private lemma geom_half_sum_le (K : ℕ) :
    (∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) ≤ 2 := by
  have h : (∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) = 2 * (1 - (1 / 2 : ℝ) ^ K) := by
    induction K with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
  linarith

private lemma log_cube_div_two_pow_sum_le (M : Finset ℕ) :
    (∑ j ∈ M, (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 / (2 : ℝ) ^ j) ≤ 400 := by
  have hterm : ∀ j : ℕ, (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 / (2 : ℝ) ^ j ≤
      100 * (3 / 4 : ℝ) ^ j := by
    intro j
    have hlog_le : Real.log (2 * (2 : ℝ) ^ j + 4) ≤ (j : ℝ) + 2 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ j ≤ (Real.exp 1) ^ j := pow_le_pow_left₀ zero_le_two he2 j
      have hexp2 : (6 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      calc
        2 * (2 : ℝ) ^ j + 4 ≤ 6 * (2 : ℝ) ^ j := by linarith
        _ ≤ Real.exp 2 * (Real.exp 1) ^ j := mul_le_mul hexp2 hpow (by positivity) (by positivity)
        _ = Real.exp ((j : ℝ) + 2) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, mul_one, add_comm]
    have hlog_nn : 0 ≤ Real.log (2 * (2 : ℝ) ^ j + 4) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      linarith
    have hcb := (pow_le_pow_left₀ hlog_nn hlog_le 3).trans (cube_le_pow_three_halves j)
    have hdiv : (100 * (3 / 2 : ℝ) ^ j) / (2 : ℝ) ^ j = 100 * (3 / 4 : ℝ) ^ j := by
      rw [mul_div_assoc, ← div_pow]; norm_num
    rw [← hdiv]
    exact div_le_div_of_nonneg_right hcb (by positivity)
  let K := M.sup id + 1
  have hsub : M ⊆ Finset.range K := fun j hj =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  calc
    ∑ j ∈ M, (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 / (2 : ℝ) ^ j
      ≤ ∑ j ∈ M, 100 * (3 / 4 : ℝ) ^ j := Finset.sum_le_sum fun j _ => hterm j
    _ ≤ ∑ j ∈ Finset.range K, 100 * (3 / 4 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = 100 * ∑ j ∈ Finset.range K, (3 / 4 : ℝ) ^ j := (Finset.mul_sum ..).symm
    _ ≤ 100 * 4 := mul_le_mul_of_nonneg_left (geom_three_fourths_sum_le K) (by norm_num)
    _ = 400 := by norm_num

private lemma cross_sum_bound (hRH : RiemannHypothesis) {U t1 : ℝ}
    (hU : 3 ≤ U) (ht1_le : t1 ≤ U)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 U) Γ)
    {S1 S2 : Finset ℝ}
    (hS1 : ∀ y ∈ S1, y ∈ Γ ∧ y ≤ t1) (hS2 : ∀ z ∈ S2, z ∈ Γ ∧ t1 < z) :
    (∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
      65000 * (Real.log (U + 4)) ^ 3 := by
  let K : ℕ := ⌊U⌋₊ + 1
  let b0 : ℕ := ⌊t1⌋₊
  have hb0_lt : b0 < K := Nat.lt_succ_of_le (Nat.floor_mono ht1_le)
  let W : ℕ → ℝ := fun b => ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b), mult y : ℕ) : ℝ)
  have hW_bound : ∀ b < K, W b ≤ 24 * Real.log (U + 4) := by
    intro b hb
    have hble : b ≤ ⌊U⌋₊ := Nat.lt_succ_iff.mp hb
    exact bin_mult_bound hRH hU hΓ b ((Nat.cast_le.mpr hble).trans (Nat.floor_le (by linarith)))
  have hS1_sub : S1 ⊆ (Finset.range (b0 + 1)).biUnion (fun b => Γ.filter (fun y => ⌊y⌋₊ = b)) := by
    intro y hy
    have ⟨hyΓ, hyle⟩ := hS1 y hy
    exact Finset.mem_biUnion.mpr ⟨⌊y⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hyle)),
      Finset.mem_filter.mpr ⟨hyΓ, rfl⟩⟩
  have hS2_sub : S2 ⊆ (Finset.Ico b0 K).biUnion (fun b => Γ.filter (fun z => ⌊z⌋₊ = b)) := by
    intro z hz
    have ⟨hzΓ, hzgt⟩ := hS2 z hz
    have hzle : z ≤ U := ((hΓ z).mp hzΓ).1.2
    exact Finset.mem_biUnion.mpr ⟨⌊z⌋₊,
      Finset.mem_Ico.mpr ⟨Nat.floor_mono hzgt.le, Nat.lt_succ_of_le (Nat.floor_mono hzle)⟩,
      Finset.mem_filter.mpr ⟨hzΓ, rfl⟩⟩
  have hdisj : ∀ (A : Finset ℕ),
      (A : Set ℕ).PairwiseDisjoint (fun b => Γ.filter (fun y => ⌊y⌋₊ = b)) := by
    intro A b1 _ b2 _ hne
    refine Finset.disjoint_left.mpr fun y hy1 hy2 => hne ?_
    exact (Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2
  have hstep1 :
      (∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
      ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
        W b1 * W b2 * (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
    calc
      ∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))
        ≤ ∑ y ∈ (Finset.range (b0 + 1)).biUnion (fun b => Γ.filter (fun y => ⌊y⌋₊ = b)),
            ∑ z ∈ (Finset.Ico b0 K).biUnion (fun b => Γ.filter (fun z => ⌊z⌋₊ = b)),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hS1_sub (fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => by positivity)).trans ?_
          exact Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hS2_sub (fun _ _ _ => by positivity)
      _ = ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
            ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          rw [Finset.sum_biUnion (hdisj _)]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          simp_rw [Finset.sum_biUnion (hdisj _)]
          exact Finset.sum_comm
      _ ≤ ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
            W b1 * W b2 * (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun b1 hb1 => Finset.sum_le_sum fun b2 hb2 => ?_
          have hb1_le : b1 ≤ b0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb1)
          have hb2_ge : b0 ≤ b2 := (Finset.mem_Ico.mp hb2).1
          let c : ℝ := 16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)
          have hp : ∀ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1),
              ∀ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) ≤
                ((mult y * mult z : ℕ) : ℝ) * c := by
            intro y hy z hz
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply kernel_bin_le
            have hy_lt : y < (b1 : ℝ) + 1 := by rw [← (Finset.mem_filter.mp hy).2]; exact Nat.lt_floor_add_one y
            have hz_pos : 0 < z := ((hΓ z).mp (Finset.mem_filter.mp hz).1).1.1
            have hz_ge : (b2 : ℝ) ≤ z := by rw [← (Finset.mem_filter.mp hz).2]; exact Nat.floor_le hz_pos.le
            have hdiff_nat : (b0 - b1) + (b2 - b0) = b2 - b1 := by omega
            have hdiff_cast : (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) = (b2 : ℝ) - (b1 : ℝ) := by
              rw [hdiff_nat, Nat.cast_sub (hb1_le.trans hb2_ge)]
            rw [hdiff_cast, abs_sub_comm]
            exact (show (b2 : ℝ) - (b1 : ℝ) - 1 ≤ z - y by linarith).trans (le_abs_self _)
          calc
            ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))
              ≤ ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                  ((mult y * mult z : ℕ) : ℝ) * c :=
                Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => hp y hy z hz
            _ = W b1 * W b2 * c := by
                have h1 : ∀ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1),
                    (∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2), ((mult y * mult z : ℕ) : ℝ) * c) =
                    (mult y : ℝ) * W b2 * c := by
                  intro y _
                  dsimp only [W]; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.sum_mul]
                dsimp only [W]; push_cast; rfl
  have hlogU_ge1 : 1 ≤ Real.log (U + 4) := log_ge_one_of_ge_three (by linarith)
  have hW2 : ∀ b1 ∈ Finset.range (b0 + 1), ∀ b2 ∈ Finset.Ico b0 K,
      W b1 * W b2 ≤ (24 * Real.log (U + 4)) ^ 2 := by
    intro b1 hb1 b2 hb2
    have h1 := hW_bound b1 ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hb1)).trans_lt hb0_lt)
    have h2 := hW_bound b2 (Finset.mem_Ico.mp hb2).2
    have hW2_nn : 0 ≤ W b2 := by dsimp only [W]; positivity
    rw [sq]
    exact mul_le_mul h1 h2 hW2_nn (by positivity)
  have hgrid :
      (∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
        (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) ≤
      112 * Real.log (U + 4) := by
    have hsub_pq :
        (∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
          (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) ≤
        ∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K,
          (16 : ℝ) / (1 + ((p + q : ℕ) : ℝ) ^ 2) := by
      have h1 : ∀ b1 ∈ Finset.range (b0 + 1),
          (∑ b2 ∈ Finset.Ico b0 K,
            (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) ≤
          ∑ q ∈ Finset.range K, (16 : ℝ) / (1 + (((b0 - b1) + q : ℕ) : ℝ) ^ 2) := by
        intro b1 _
        let f : ℕ → ℝ := fun q => (16 : ℝ) / (1 + (((b0 - b1) + q : ℕ) : ℝ) ^ 2)
        have hbij : ∑ b2 ∈ Finset.Ico b0 K, f (b2 - b0) = ∑ q ∈ Finset.range (K - b0), f q := by
          refine Finset.sum_nbij (fun b2 => b2 - b0) ?_ ?_ ?_ ?_
          · intro b2 hb2; have ⟨h1, h2⟩ := Finset.mem_Ico.mp hb2; exact Finset.mem_range.mpr (by omega)
          · intro x hx y hy hxy; dsimp only at hxy
            have hx1 := (Finset.mem_Ico.mp hx).1; have hy1 := (Finset.mem_Ico.mp hy).1; omega
          · intro q hq
            refine ⟨b0 + q, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hq; omega⟩,
              by dsimp only; omega⟩
          · intro _ _; rfl
        change ∑ b2 ∈ Finset.Ico b0 K, f (b2 - b0) ≤ ∑ q ∈ Finset.range K, f q
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.sub_le K b0)) (fun _ _ _ => by dsimp only [f]; positivity)
      refine (Finset.sum_le_sum h1).trans ?_
      let g : ℕ → ℝ := fun p => ∑ q ∈ Finset.range K, (16 : ℝ) / (1 + ((p + q : ℕ) : ℝ) ^ 2)
      have hbij2 : ∑ b1 ∈ Finset.range (b0 + 1), g (b0 - b1) =
          ∑ p ∈ Finset.range (b0 + 1), g p := by
        refine Finset.sum_nbij (fun b1 => b0 - b1) ?_ ?_ ?_ ?_
        · intro b1 hb1; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hb1; omega)
        · intro x hx y hy hxy; dsimp only at hxy
          have hx1 := Finset.mem_range.mp hx; have hy1 := Finset.mem_range.mp hy; omega
        · intro p hp
          refine ⟨b0 - p, Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega),
            by dsimp only; have := Finset.mem_range.mp hp; omega⟩
        · intro _ _; rfl
      change ∑ b1 ∈ Finset.range (b0 + 1), g (b0 - b1) ≤ ∑ p ∈ Finset.range K, g p
      rw [hbij2]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hb0_lt) (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    have hdiag : (∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K,
        (16 : ℝ) / (1 + ((p + q : ℕ) : ℝ) ^ 2)) ≤
        ∑ m ∈ Finset.range (2 * K), ((m + 1 : ℕ) : ℝ) * ((16 : ℝ) / (1 + (m : ℝ) ^ 2)) := by
      have hfib : (∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K,
          (16 : ℝ) / (1 + ((p + q : ℕ) : ℝ) ^ 2)) =
          ∑ m ∈ Finset.range (2 * K),
            ∑ pq ∈ (Finset.range K ×ˢ Finset.range K).filter (fun pq => pq.1 + pq.2 = m),
              (16 : ℝ) / (1 + (m : ℝ) ^ 2) := by
        rw [← Finset.sum_product']
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun pq : ℕ × ℕ => pq.1 + pq.2)
          (t := Finset.range (2 * K))]
        · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun pq hpq => ?_
          rw [(Finset.mem_filter.mp hpq).2]
        · intro pq hpq
          have ⟨h1, h2⟩ := Finset.mem_product.mp hpq
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega)
      rw [hfib]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hcard : ((Finset.range K ×ˢ Finset.range K).filter
          (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).card ≤ m + 1 := by
        have hinj : Set.InjOn Prod.fst
            (((Finset.range K ×ˢ Finset.range K).filter (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)) : Set (ℕ × ℕ)) := by
          intro a ha b hb hfst
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          exact Prod.ext hfst (by omega)
        have hsub : ((Finset.range K ×ˢ Finset.range K).filter
            (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).image Prod.fst ⊆ Finset.range (m + 1) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨pq, hpq, rfl⟩
          have heq := (Finset.mem_filter.mp hpq).2; exact Finset.mem_range.mpr (by omega)
        calc
          ((Finset.range K ×ˢ Finset.range K).filter (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).card
            = (((Finset.range K ×ˢ Finset.range K).filter
                (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).image Prod.fst).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (m + 1)).card := Finset.card_le_card hsub
          _ = m + 1 := Finset.card_range (m + 1)
      exact_mod_cast hcard
    have h2K_pos : 1 ≤ 2 * K := by dsimp only [K]; omega
    have hsplit : (∑ m ∈ Finset.range (2 * K),
        ((m + 1 : ℕ) : ℝ) * ((16 : ℝ) / (1 + (m : ℝ) ^ 2))) ≤
        16 + 32 * ∑ m ∈ Finset.Icc 1 (2 * K), (1 : ℝ) / (m : ℝ) := by
      have hrange : Finset.range (2 * K) = insert 0 (Finset.Ico 1 (2 * K)) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      have h0 : ((0 + 1 : ℕ) : ℝ) * ((16 : ℝ) / (1 + ((0 : ℕ) : ℝ) ^ 2)) = 16 := by norm_num
      rw [h0]
      have hrest : (∑ m ∈ Finset.Ico 1 (2 * K),
          ((m + 1 : ℕ) : ℝ) * ((16 : ℝ) / (1 + (m : ℝ) ^ 2))) ≤
          32 * ∑ m ∈ Finset.Icc 1 (2 * K), (1 : ℝ) / (m : ℝ) := by
        rw [Finset.mul_sum]
        have hsubI : Finset.Ico 1 (2 * K) ⊆ Finset.Icc 1 (2 * K) := by
          intro m hm; simp only [Finset.mem_Ico, Finset.mem_Icc] at hm ⊢; omega
        refine (Finset.sum_le_sum fun m hm => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsubI fun _ _ _ => by positivity)
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        rw [← mul_div_assoc, mul_one_div, div_le_div_iff₀ (by positivity) hm_pos]
        push_cast; nlinarith
      linarith
    have hlog2K : Real.log ((2 * K : ℕ) : ℝ) ≤ 2 * Real.log (U + 4) := by
      have hle : ((2 * K : ℕ) : ℝ) ≤ (U + 4) ^ 2 := by
        have hfl : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le (by linarith)
        dsimp only [K]; push_cast; nlinarith
      calc
        Real.log ((2 * K : ℕ) : ℝ) ≤ Real.log ((U + 4) ^ 2) :=
          Real.log_le_log (by exact_mod_cast h2K_pos) hle
        _ = 2 * Real.log (U + 4) := by rw [Real.log_pow]; norm_num
    have hharm := harmonic_le_log (2 * K) h2K_pos
    calc
      ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
          (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)
        ≤ 16 + 32 * (1 + Real.log ((2 * K : ℕ) : ℝ)) := by linarith [hsub_pq, hdiag, hsplit, hharm]
      _ ≤ 112 * Real.log (U + 4) := by linarith
  calc
    ∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))
      ≤ ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
          W b1 * W b2 * (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := hstep1
    _ ≤ ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
          (24 * Real.log (U + 4)) ^ 2 *
            (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun b1 hb1 => Finset.sum_le_sum fun b2 hb2 =>
          mul_le_mul_of_nonneg_right (hW2 b1 hb1 b2 hb2) (by positivity)
    _ = (24 * Real.log (U + 4)) ^ 2 *
          (∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
            (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ (24 * Real.log (U + 4)) ^ 2 * (112 * Real.log (U + 4)) :=
        mul_le_mul_of_nonneg_left hgrid (by positivity)
    _ ≤ 65000 * (Real.log (U + 4)) ^ 3 := by nlinarith

private lemma F_step_bound (hRH : RiemannHypothesis) {x U t1 t2 : ℝ}
    (hU : 3 ≤ U) (ht12 : t1 ≤ t2) (ht2_le : t2 ≤ U)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 U) Γ) :
    let F : ℝ → ℝ := fun t =>
      let S := Γ.filter (fun y => y ≤ t)
      ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) * 4 /
        (4 + (y - z) ^ 2) * Real.cos ((y - z) * Real.log x)
    F t1 ≤ F t2 + 130000 * (Real.log (U + 4)) ^ 3 := by
  intro F
  let S1 := Γ.filter (fun y => y ≤ t1)
  let S2 := Γ.filter (fun y => t1 < y ∧ y ≤ t2)
  let St := Γ.filter (fun y => y ≤ t2)
  have hdisj : Disjoint S1 S2 := by
    refine Finset.disjoint_left.mpr fun y h1 h2 => ?_
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.1]
  have hunion : St = S1 ∪ S2 := by
    ext y
    simp only [St, S1, S2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hy, hle⟩
      by_cases h1 : y ≤ t1
      · exact Or.inl ⟨hy, h1⟩
      · exact Or.inr ⟨hy, lt_of_not_ge h1, hle⟩
    · rintro (⟨hy, h1⟩ | ⟨hy, _, h2⟩)
      · exact ⟨hy, h1.trans ht12⟩
      · exact ⟨hy, h2⟩
  let K : ℝ → ℝ → ℝ := fun y z =>
    ((mult y * mult z : ℕ) : ℝ) * 4 / (4 + (y - z) ^ 2) * Real.cos ((y - z) * Real.log x)
  have hK_symm : ∀ y z, K z y = K y z := by
    intro y z
    dsimp only [K]
    have h1 : (z - y) ^ 2 = (y - z) ^ 2 := by ring
    have h2 : Real.cos ((z - y) * Real.log x) = Real.cos ((y - z) * Real.log x) := by
      rw [show (z - y) * Real.log x = -((y - z) * Real.log x) by ring, Real.cos_neg]
    rw [h1, h2]; push_cast; ring
  have hdecomp : F t2 = F t1 + (∑ y ∈ S2, ∑ z ∈ S2, K y z) +
      2 * (∑ y ∈ S1, ∑ z ∈ S2, K y z) := by
    change ∑ y ∈ St, ∑ z ∈ St, K y z =
      (∑ y ∈ S1, ∑ z ∈ S1, K y z) + (∑ y ∈ S2, ∑ z ∈ S2, K y z) +
      2 * (∑ y ∈ S1, ∑ z ∈ S2, K y z)
    rw [hunion, Finset.sum_union hdisj]
    simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
    have hcross_eq : (∑ y ∈ S2, ∑ z ∈ S1, K y z) = ∑ y ∈ S1, ∑ z ∈ S2, K y z := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => hK_symm y z
    rw [hcross_eq]; ring
  have hS2_nn : 0 ≤ ∑ y ∈ S2, ∑ z ∈ S2, K y z := by
    have h := pair_form_nonneg S2 (fun y => (mult y : ℝ)) (Real.log x)
    convert h using 1
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    dsimp only [K]; push_cast; ring
  have hcross_abs : |∑ y ∈ S1, ∑ z ∈ S2, K y z| ≤ 65000 * (Real.log (U + 4)) ^ 3 := by
    calc
      |∑ y ∈ S1, ∑ z ∈ S2, K y z|
        ≤ ∑ y ∈ S1, |∑ z ∈ S2, K y z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ S1, ∑ z ∈ S2, |K y z| :=
          Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
          dsimp only [K]
          rw [mul_div_assoc, abs_mul, abs_of_nonneg (by positivity)]
          calc
            ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * |Real.cos ((y - z) * Real.log x)|
              ≤ ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
            _ = ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := mul_one _
      _ ≤ 65000 * (Real.log (U + 4)) ^ 3 :=
          cross_sum_bound hRH hU (ht12.trans ht2_le) hΓ
            (fun y hy => Finset.mem_filter.mp hy)
            (fun z hz => ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.1⟩)
  linarith [(abs_le.mp hcross_abs).1]

private lemma integral_inv_sq_interval {a : ℝ} (ha : 0 < a) :
    (∫ t in a..(2 * a), (1 : ℝ) / t ^ 2) = 1 / (2 * a) := by
  have hderiv : ∀ t ∈ Set.uIcc a (2 * a),
      HasDerivAt (fun s : ℝ => -(1 / s)) ((1 : ℝ) / t ^ 2) t := by
    intro t ht
    have htp : 0 < t := by rw [Set.uIcc_of_le (by linarith)] at ht; linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv htp.ne'
    have h2 : HasDerivAt (fun s : ℝ => -(s⁻¹)) (-(-(t ^ 2)⁻¹)) t := h1.neg
    simpa [one_div] using h2
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t ^ 2) volume a (2 * a) := by
    have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.uIcc a (2 * a)) :=
      continuousOn_const.div (continuousOn_pow 2) (fun t ht => by
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact pow_ne_zero 2 (by linarith [ht.1]))
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp [ha.ne']
  ring

-- Step 4: Equate finsum-based F in D02dV2 with Finset-based F in Q08
private def F_finsum (x T : ℝ) : ℝ :=
  ∑ᶠ y : ℝ, if 0 < y ∧ y ≤ T then
    (∑ᶠ z : ℝ, if 0 < z ∧ z ≤ T then
      ((mult y * mult z : ℕ) : ℝ) * 4 / (4 + (y - z) ^ 2) * Real.cos ((y - z) * Real.log x)
    else 0)
  else 0

private lemma F_finsum_eq_finset {x U t : ℝ} {Γ : Finset ℝ}
    (hΓ : full (Set.Ioc 0 U) Γ) (ht : t ≤ U) :
    F_finsum x t =
      ∑ y ∈ Γ.filter (fun y => y ≤ t), ∑ z ∈ Γ.filter (fun z => z ≤ t),
        ((mult y * mult z : ℕ) : ℝ) * 4 / (4 + (y - z) ^ 2) * Real.cos ((y - z) * Real.log x) := by
  let S := Γ.filter (fun y => y ≤ t)
  have hS : full (Set.Ioc 0 t) S := by
    intro y
    rw [Finset.mem_filter, hΓ y]
    simp only [Set.mem_Ioc]
    exact ⟨fun ⟨⟨⟨h0, _⟩, hm⟩, hle⟩ => ⟨⟨h0, hle⟩, hm⟩,
      fun ⟨⟨h0, hle⟩, hm⟩ => ⟨⟨⟨h0, hle.trans ht⟩, hm⟩, hle⟩⟩
  unfold F_finsum
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [ite_eq_left (show 0 < y ∧ y ≤ t from ((hS y).mp hy).1)]
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · exact Finset.sum_congr rfl fun z hz => ite_eq_left (show 0 < z ∧ z ≤ t from ((hS z).mp hz).1)
    · intro z hz
      change (if 0 < z ∧ z ≤ t then _ else 0) ≠ 0 at hz
      by_cases hm : mult z = 0
      · simp [hm] at hz
      by_cases hc : 0 < z ∧ z ≤ t
      · exact (hS z).mpr ⟨hc, Nat.pos_of_ne_zero hm⟩
      · simp [hc] at hz
  · intro y hy
    rw [Function.mem_support] at hy
    by_cases hm : mult y = 0
    · simp [hm] at hy
    by_cases hc : 0 < y ∧ y ≤ t
    · exact (hS y).mpr ⟨hc, Nat.pos_of_ne_zero hm⟩
    · simp [hc] at hy

private lemma F_finsum_nonneg (hRH : RiemannHypothesis) (x t : ℝ) :
    0 ≤ F_finsum x t := by
  by_cases ht : t ≤ 0
  · have h0 : F_finsum x t = 0 := by
      unfold F_finsum
      have : (fun y : ℝ => if 0 < y ∧ y ≤ t then
        (∑ᶠ z : ℝ, if 0 < z ∧ z ≤ t then
          ((mult y * mult z : ℕ) : ℝ) * 4 / (4 + (y - z) ^ 2) * Real.cos ((y - z) * Real.log x)
        else 0) else 0) = fun _ => (0 : ℝ) := by
        funext y
        have hnot : ¬ (0 < y ∧ y ≤ t) := fun ⟨h1, h2⟩ => by linarith
        simp [hnot]
      rw [this, finsum_zero]
    linarith
  · have hU : 3 ≤ max 3 t := le_max_left 3 t
    obtain ⟨Γ, hΓ, _⟩ := full_and_count_of_RH hRH hU
    rw [F_finsum_eq_finset hΓ (le_max_right 3 t)]
    have h := pair_form_nonneg (Γ.filter (fun y => y ≤ t)) (fun y => (mult y : ℝ)) (Real.log x)
    convert h using 1
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    push_cast; ring

private lemma F_finsum_le_sq_total (hRH : RiemannHypothesis) {x U t : ℝ}
    (hU : 3 ≤ U) (ht : t ≤ U) :
    F_finsum x t ≤ (6 * U * Real.log (U + 3)) ^ 2 := by
  obtain ⟨Γ, hΓ, _⟩ := full_and_count_of_RH hRH hU
  rw [F_finsum_eq_finset hΓ ht]
  let S := Γ.filter (fun y => y ≤ t)
  have hle1 : (∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) * 4 /
      (4 + (y - z) ^ 2) * Real.cos ((y - z) * Real.log x)) ≤
      ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) := by
    refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
    have hker : 4 / (4 + (y - z) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (y - z)]
    have hcos : Real.cos ((y - z) * Real.log x) ≤ 1 := Real.cos_le_one _
    rw [mul_div_assoc]
    calc
      ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
        ≤ ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hcos (by positivity)
      _ = ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := mul_one _
      _ ≤ ((mult y * mult z : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hker (by positivity)
      _ = ((mult y * mult z : ℕ) : ℝ) := mul_one _
  have hsq : (∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ)) =
      ((∑ y ∈ S, mult y : ℕ) : ℝ) ^ 2 := by
    rw [sq]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
  have hsub : ((∑ y ∈ S, mult y : ℕ) : ℝ) ≤ ((∑ y ∈ Γ, mult y : ℕ) : ℝ) := by
    exact_mod_cast Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have htot := total_mult_bound hRH hU hΓ
  have hnn : 0 ≤ ((∑ y ∈ S, mult y : ℕ) : ℝ) := by positivity
  exact hle1.trans (by rw [hsq]; exact pow_le_pow_left₀ hnn (hsub.trans htot) 2)

private lemma F_at_one_bound (hRH : RiemannHypothesis) (x : ℝ) :
    F_finsum x 1 ≤ 24 ^ 2 := by
  obtain ⟨Γ4, hΓ4, hcnt4⟩ := full_and_count_of_RH hRH (T := 4) (by norm_num)
  rw [F_finsum_eq_finset hΓ4 (by norm_num)]
  let S := Γ4.filter (fun y => y ≤ 1)
  have hle1 : (∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) * 4 /
      (4 + (y - z) ^ 2) * Real.cos ((y - z) * Real.log x)) ≤
      ((∑ y ∈ S, mult y : ℕ) : ℝ) ^ 2 := by
    calc
      ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) * 4 /
          (4 + (y - z) ^ 2) * Real.cos ((y - z) * Real.log x)
        ≤ ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
          have hker : 4 / (4 + (y - z) ^ 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (y - z)]
          rw [mul_div_assoc]
          calc
            ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
              ≤ ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * 1 :=
                mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity)
            _ = ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := mul_one _
            _ ≤ ((mult y * mult z : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hker (by positivity)
            _ = ((mult y * mult z : ℕ) : ℝ) := mul_one _
      _ = ((∑ y ∈ S, mult y : ℕ) : ℝ) ^ 2 := by
          rw [sq]; push_cast; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
  have h4upper : ((∑ y ∈ Γ4, mult y : ℕ) : ℝ) ≤ 24 := by
    have h1 : ((∑ y ∈ Γ4, mult y : ℕ) : ℝ) ≤
        (4 / (2 * Real.pi)) * Real.log (4 / (2 * Real.pi * Real.exp 1)) + 7 / 8 +
        (0.2 * Real.log 4 + 5) := by linarith [(abs_le.mp hcnt4).2]
    have hneg : Real.log (4 / (2 * Real.pi * Real.exp 1)) ≤ 0 := by
      apply Real.log_nonpos (by positivity)
      rw [div_le_one (by positivity)]
      have hpi := Real.pi_gt_three
      have he := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
      nlinarith
    have hlog4 : Real.log 4 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have hterm0 : (4 / (2 * Real.pi)) * Real.log (4 / (2 * Real.pi * Real.exp 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    linarith
  have hsub : ((∑ y ∈ S, mult y : ℕ) : ℝ) ≤ ((∑ y ∈ Γ4, mult y : ℕ) : ℝ) := by
    exact_mod_cast Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact hle1.trans (pow_le_pow_left₀ (by positivity) (hsub.trans h4upper) 2)

private lemma dyadic_small_sum_le (N : ℕ) (X : ℝ) (hX : 0 ≤ X) :
    (∑ r ∈ (Finset.range N).filter (fun r => 2 ≤ (N : ℝ) / (2 : ℝ) ^ r ∧ (N : ℝ) / (2 : ℝ) ^ r < X),
      (N : ℝ) / (2 : ℝ) ^ r) ≤ 2 * X := by
  let S := (Finset.range N).filter (fun r => 2 ≤ (N : ℝ) / (2 : ℝ) ^ r ∧ (N : ℝ) / (2 : ℝ) ^ r < X)
  by_cases hne : S.Nonempty
  · let r0 := S.min' hne
    have hr0_mem : r0 ∈ S := Finset.min'_mem S hne
    have hr0_lt : (N : ℝ) / (2 : ℝ) ^ r0 < X := (Finset.mem_filter.mp hr0_mem).2.2
    have hterm : ∀ r ∈ S, (N : ℝ) / (2 : ℝ) ^ r ≤ X * (1 / 2 : ℝ) ^ (r - r0) := by
      intro r hr
      have hr0_le : r0 ≤ r := Finset.min'_le S r hr
      have hpow : (2 : ℝ) ^ r = (2 : ℝ) ^ r0 * (2 : ℝ) ^ (r - r0) := by
        rw [← pow_add, Nat.add_sub_of_le hr0_le]
      rw [hpow, ← div_div, div_eq_mul_one_div, one_div_pow]
      exact mul_le_mul_of_nonneg_right hr0_lt.le (by positivity)
    have hinj : Set.InjOn (fun r => r - r0) (S : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' := Finset.min'_le S a ha
      have hb' := Finset.min'_le S b hb
      omega
    let K := (S.image (fun r => r - r0)).sup id + 1
    have hsub : S.image (fun r => r - r0) ⊆ Finset.range K := fun k hk =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    calc
      ∑ r ∈ S, (N : ℝ) / (2 : ℝ) ^ r
        ≤ ∑ r ∈ S, X * (1 / 2 : ℝ) ^ (r - r0) := Finset.sum_le_sum hterm
      _ = X * ∑ r ∈ S, (1 / 2 : ℝ) ^ (r - r0) := (Finset.mul_sum ..).symm
      _ = X * ∑ k ∈ S.image (fun r => r - r0), (1 / 2 : ℝ) ^ k := by
          rw [Finset.sum_image (f := fun k => (1 / 2 : ℝ) ^ k) hinj]
      _ ≤ X * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) hX
      _ ≤ X * 2 := mul_le_mul_of_nonneg_left (geom_half_sum_le K) hX
      _ = 2 * X := by ring
  · change ∑ r ∈ S, (N : ℝ) / (2 : ℝ) ^ r ≤ 2 * X
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    linarith

private def levelsFn (x : ℝ) : Finset ℕ :=
  Finset.range (⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1)

private def AFn (x : ℝ) : ℝ := ∑ m ∈ levelsFn x,
  (F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m +
    ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), F_finsum x t / t ^ 2)

private lemma d02d_clean (hRH : RiemannHypothesis) :
    (∀ x : ℝ, 2 ≤ x → ∀ m ∈ levelsFn x,
      IntervalIntegrable (fun t => F_finsum x t / t ^ 2)
        MeasureTheory.volume ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) ∧
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n - 1) *
        ∑ m ∈ Finset.Icc 1 (N - n), (ArithmeticFunction.vonMangoldt m - 1)| ≤
      Cd * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
        ∑ r ∈ (Finset.range N).filter (fun r => 2 ≤ (N : ℝ) / (2 : ℝ) ^ r),
          ((N : ℝ) / (2 : ℝ) ^ r) *
            (AFn ((N : ℝ) / (2 : ℝ) ^ r) + AFn (2 * ((N : ℝ) / (2 : ℝ) ^ r)))) := by
  obtain ⟨_, hInt, Cd, hCd, hD⟩ := Conjectures.TriangleLogSaving.D02dV2 hRH
  exact ⟨hInt, Cd, hCd, hD⟩

end Q08Proof

theorem Conjectures.TriangleLogSaving.Q08 : (RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
((∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 16 ≤ X ∧ ∀ x : ℝ, X ≤ x →
 ∃ Γ : Finset ℝ, full (Set.Ioc 0 (4*x^2)) Γ ∧
 let F := fun t : ℝ =>
   let Y := Γ.filter (fun y => y ≤ t)
   ∑ y ∈ Y, ∑ z ∈ Y, ((mult y*mult z:ℕ):ℝ)*4/(4+(y-z)^2)*Real.cos ((y-z)*Real.log x)
 let I := Set.Icc (1:ℝ) (4*x^2)
 let g := fun t => |F t| / t^2
 MeasureTheory.IntegrableOn g I ∧ (∫ t in I, g t) ≤ ε*(Real.log x)^3) →
(
  let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
    let S : ℕ → ℝ := fun N =>
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z a * z b
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      |S N| ≤ ε * (N : ℝ) * (Real.log (N : ℝ)) ^ 3
))) := by
  intro hRH
  dsimp only
  intro hHyp
  obtain ⟨hIntD02, Cd, hCd_pos, hD02⟩ := Q08Proof.d02d_clean hRH
  -- Bound on A x for large x >= X(delta)
  have hA_large : ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, 16 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      Q08Proof.AFn x ≤ 3 * δ * (Real.log x) ^ 3 + 60000000 := by
    intro δ hδ
    obtain ⟨X, hX16, hX⟩ := hHyp δ hδ
    refine ⟨X, hX16, fun x hx => ?_⟩
    obtain ⟨Γ, hΓ, hg_int, hg_bound⟩ := hX x hx
    have hx2 : 2 ≤ x := by linarith
    let K : ℕ := ⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1
    have h2K_le : (2 : ℝ) ^ K ≤ 4 * x ^ 2 := by
      have hpos : (0 : ℝ) < 2 * x ^ 2 := by positivity
      have hfl : (⌊Real.logb 2 (2 * x ^ 2)⌋₊ : ℝ) ≤ Real.logb 2 (2 * x ^ 2) :=
        Nat.floor_le (Real.logb_nonneg (by norm_num) (by nlinarith))
      have hpow : (2 : ℝ) ^ (⌊Real.logb 2 (2 * x ^ 2)⌋₊) ≤ 2 * x ^ 2 := by
        have h1 : (2 : ℝ) ^ ((⌊Real.logb 2 (2 * x ^ 2)⌋₊ : ℕ) : ℝ) ≤
            (2 : ℝ) ^ (Real.logb 2 (2 * x ^ 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
        rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hpos] at h1
        exact h1
      dsimp only [K]
      rw [pow_succ]
      linarith
    have hI_sum : (∑ m ∈ Q08Proof.levelsFn x,
        ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), Q08Proof.F_finsum x t / t ^ 2) ≤
        δ * (Real.log x) ^ 3 := by
      have hadj : (∑ m ∈ Finset.range K,
          ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), Q08Proof.F_finsum x t / t ^ 2) =
          ∫ t in ((2 : ℝ) ^ (0 : ℕ))..((2 : ℝ) ^ K), Q08Proof.F_finsum x t / t ^ 2 := by
        exact intervalIntegral.sum_integral_adjacent_intervals
          (f := fun t => Q08Proof.F_finsum x t / t ^ 2) (a := fun m => (2 : ℝ) ^ m)
          (fun m hm => hIntD02 x hx2 m (Finset.mem_range.mpr hm))
      change (∑ m ∈ Finset.range K,
          ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), Q08Proof.F_finsum x t / t ^ 2) ≤ _
      rw [hadj, pow_zero]
      have h1_le_2K : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      rw [intervalIntegral.integral_of_le h1_le_2K]
      let g : ℝ → ℝ := fun t =>
        |∑ y ∈ Γ.filter (fun y => y ≤ t), ∑ z ∈ Γ.filter (fun z => z ≤ t),
          ((Q08Proof.mult y * Q08Proof.mult z : ℕ) : ℝ) * 4 / (4 + (y - z) ^ 2) *
            Real.cos ((y - z) * Real.log x)| / t ^ 2
      have hcongr : Set.EqOn (fun t => Q08Proof.F_finsum x t / t ^ 2) g (Set.Ioc 1 ((2 : ℝ) ^ K)) := by
        intro t ht
        have ht_le : t ≤ 4 * x ^ 2 := ht.2.trans h2K_le
        have hF_nn : 0 ≤ Q08Proof.F_finsum x t := Q08Proof.F_finsum_nonneg hRH x t
        have hF_eq : Q08Proof.F_finsum x t =
            ∑ y ∈ Γ.filter (fun y => y ≤ t), ∑ z ∈ Γ.filter (fun z => z ≤ t),
              ((Q08Proof.mult y * Q08Proof.mult z : ℕ) : ℝ) * 4 / (4 + (y - z) ^ 2) *
                Real.cos ((y - z) * Real.log x) :=
          Q08Proof.F_finsum_eq_finset hΓ ht_le
        dsimp only [g]
        rw [← hF_eq, abs_of_nonneg hF_nn]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr]
      have hsub_set : Set.Ioc (1 : ℝ) ((2 : ℝ) ^ K) ⊆ Set.Icc 1 (4 * x ^ 2) :=
        fun t ht => ⟨ht.1.le, ht.2.trans h2K_le⟩
      have hmono : (∫ t in Set.Ioc (1 : ℝ) ((2 : ℝ) ^ K), g t) ≤
          ∫ t in Set.Icc (1 : ℝ) (4 * x ^ 2), g t :=
        MeasureTheory.setIntegral_mono_set hg_int
          (Filter.Eventually.of_forall fun _ => by dsimp only [g]; positivity)
          (Filter.Eventually.of_forall fun _ ht => hsub_set ht)
      exact hmono.trans hg_bound
    have hE_block : ∀ m ∈ Q08Proof.levelsFn x, 1 ≤ m →
        Q08Proof.F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m ≤
          2 * (∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), Q08Proof.F_finsum x t / t ^ 2) +
          130000 * (Real.log (2 * (2 : ℝ) ^ m + 4)) ^ 3 / (2 : ℝ) ^ m := by
      intro m hm hm1
      let U : ℝ := (2 : ℝ) ^ (m + 1)
      have hUeq : U = 2 * (2 : ℝ) ^ m := by dsimp only [U]; rw [pow_succ]; ring
      have hU3 : 3 ≤ U := by
        have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
          calc
            (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm1
        linarith
      have hU4x : U ≤ 4 * x ^ 2 := by
        have hm_lt : m + 1 ≤ K := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
        exact (pow_le_pow_right₀ (by norm_num) hm_lt).trans h2K_le
      obtain ⟨ΓU, hΓU, _⟩ := Q08Proof.full_and_count_of_RH hRH hU3
      have hle_pt : ∀ t ∈ Set.Icc ((2 : ℝ) ^ m) U,
          (Q08Proof.F_finsum x ((2 : ℝ) ^ m) - 130000 * (Real.log (U + 4)) ^ 3) / t ^ 2 ≤
            Q08Proof.F_finsum x t / t ^ 2 := by
        intro t ht
        apply div_le_div_of_nonneg_right _ (sq_nonneg t)
        have hst := Q08Proof.F_step_bound hRH (x := x) hU3 ht.1 ht.2 hΓU
        dsimp only at hst
        rw [← Q08Proof.F_finsum_eq_finset hΓU (ht.1.trans ht.2),
            ← Q08Proof.F_finsum_eq_finset hΓU ht.2] at hst
        linarith
      have hint_lhs : IntervalIntegrable
          (fun t : ℝ => (Q08Proof.F_finsum x ((2 : ℝ) ^ m) - 130000 * (Real.log (U + 4)) ^ 3) / t ^ 2)
          MeasureTheory.volume ((2 : ℝ) ^ m) U := by
        have hc : ContinuousOn
            (fun t : ℝ => (Q08Proof.F_finsum x ((2 : ℝ) ^ m) - 130000 * (Real.log (U + 4)) ^ 3) / t ^ 2)
            (Set.uIcc ((2 : ℝ) ^ m) U) :=
          continuousOn_const.div (continuousOn_pow 2) (fun t ht => by
            rw [Set.uIcc_of_le (by linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity])] at ht
            exact pow_ne_zero 2 (by linarith [ht.1, show (0 : ℝ) < (2 : ℝ) ^ m by positivity]))
        exact hc.intervalIntegrable
      have hmono := intervalIntegral.integral_mono_on
        (by linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity])
        hint_lhs (hIntD02 x hx2 m hm) hle_pt
      have hcalc : (∫ t in ((2 : ℝ) ^ m)..U,
          (Q08Proof.F_finsum x ((2 : ℝ) ^ m) - 130000 * (Real.log (U + 4)) ^ 3) / t ^ 2) =
          (Q08Proof.F_finsum x ((2 : ℝ) ^ m) - 130000 * (Real.log (U + 4)) ^ 3) *
            (1 / (2 * (2 : ℝ) ^ m)) := by
        have hrew : (fun t : ℝ => (Q08Proof.F_finsum x ((2 : ℝ) ^ m) - 130000 * (Real.log (U + 4)) ^ 3) / t ^ 2) =
            fun t => (Q08Proof.F_finsum x ((2 : ℝ) ^ m) - 130000 * (Real.log (U + 4)) ^ 3) * (1 / t ^ 2) := by
          funext t; ring
        rw [hrew, intervalIntegral.integral_const_mul, hUeq, Q08Proof.integral_inv_sq_interval (by positivity)]
      rw [hcalc] at hmono
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hmul := mul_le_mul_of_nonneg_left hmono (show (0 : ℝ) ≤ 2 by norm_num)
      have hsimp : 2 * ((Q08Proof.F_finsum x ((2 : ℝ) ^ m) - 130000 * (Real.log (U + 4)) ^ 3) *
          (1 / (2 * (2 : ℝ) ^ m))) =
          Q08Proof.F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m -
          130000 * (Real.log (2 * (2 : ℝ) ^ m + 4)) ^ 3 / (2 : ℝ) ^ m := by
        rw [hUeq]; field_simp [h2pos.ne']
      change Q08Proof.F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m ≤
        2 * (∫ t in ((2 : ℝ) ^ m)..U, Q08Proof.F_finsum x t / t ^ 2) +
        130000 * (Real.log (2 * (2 : ℝ) ^ m + 4)) ^ 3 / (2 : ℝ) ^ m
      linarith
    have hE_sum : (∑ m ∈ Q08Proof.levelsFn x, Q08Proof.F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m) ≤
        2 * (∑ m ∈ Q08Proof.levelsFn x, ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), Q08Proof.F_finsum x t / t ^ 2) +
        60000000 := by
      have h0_mem : 0 ∈ Q08Proof.levelsFn x := Finset.mem_range.mpr (Nat.succ_pos _)
      have hsplit : Q08Proof.levelsFn x = insert 0 ((Q08Proof.levelsFn x).erase 0) := (Finset.insert_erase h0_mem).symm
      have hnotmem : 0 ∉ (Q08Proof.levelsFn x).erase 0 := Finset.notMem_erase 0 _
      have hF0 : Q08Proof.F_finsum x ((2 : ℝ) ^ (0 : ℕ)) / (2 : ℝ) ^ (0 : ℕ) ≤ 576 := by
        rw [pow_zero, div_one]
        have := Q08Proof.F_at_one_bound hRH x
        linarith
      have hInt0_nn : 0 ≤ ∫ t in ((2 : ℝ) ^ (0 : ℕ))..((2 : ℝ) ^ (0 + 1)), Q08Proof.F_finsum x t / t ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num)
          (fun t _ => div_nonneg (Q08Proof.F_finsum_nonneg hRH x t) (sq_nonneg t))
      have hrest : (∑ m ∈ (Q08Proof.levelsFn x).erase 0, Q08Proof.F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m) ≤
          2 * (∑ m ∈ (Q08Proof.levelsFn x).erase 0,
            ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), Q08Proof.F_finsum x t / t ^ 2) +
          130000 * 400 := by
        calc
          ∑ m ∈ (Q08Proof.levelsFn x).erase 0, Q08Proof.F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m
            ≤ ∑ m ∈ (Q08Proof.levelsFn x).erase 0,
                (2 * (∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), Q08Proof.F_finsum x t / t ^ 2) +
                 130000 * (Real.log (2 * (2 : ℝ) ^ m + 4)) ^ 3 / (2 : ℝ) ^ m) := by
              refine Finset.sum_le_sum fun m hm =>
                hE_block m (Finset.mem_of_mem_erase hm) (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hm))
          _ = 2 * (∑ m ∈ (Q08Proof.levelsFn x).erase 0,
                ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), Q08Proof.F_finsum x t / t ^ 2) +
              130000 * (∑ m ∈ (Q08Proof.levelsFn x).erase 0,
                (Real.log (2 * (2 : ℝ) ^ m + 4)) ^ 3 / (2 : ℝ) ^ m) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 2 * (∑ m ∈ (Q08Proof.levelsFn x).erase 0,
                ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), Q08Proof.F_finsum x t / t ^ 2) +
              130000 * 400 := by
              linarith [Q08Proof.log_cube_div_two_pow_sum_le ((Q08Proof.levelsFn x).erase 0)]
      calc
        ∑ m ∈ Q08Proof.levelsFn x, Q08Proof.F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m
          = Q08Proof.F_finsum x ((2 : ℝ) ^ (0 : ℕ)) / (2 : ℝ) ^ (0 : ℕ) +
            ∑ m ∈ (Q08Proof.levelsFn x).erase 0, Q08Proof.F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m := by
            conv_lhs => rw [hsplit]; rw [Finset.sum_insert hnotmem]
        _ ≤ 576 + (2 * (∑ m ∈ (Q08Proof.levelsFn x).erase 0,
              ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), Q08Proof.F_finsum x t / t ^ 2) +
              130000 * 400) := by linarith
        _ ≤ 2 * (∫ t in ((2 : ℝ) ^ (0 : ℕ))..((2 : ℝ) ^ (0 + 1)), Q08Proof.F_finsum x t / t ^ 2) +
            2 * (∑ m ∈ (Q08Proof.levelsFn x).erase 0,
              ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), Q08Proof.F_finsum x t / t ^ 2) +
            60000000 := by linarith
        _ = 2 * (∑ m ∈ Q08Proof.levelsFn x,
              ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), Q08Proof.F_finsum x t / t ^ 2) +
            60000000 := by
            conv_rhs => rw [hsplit]; rw [Finset.sum_insert hnotmem]
            ring
    have hAsplit : Q08Proof.AFn x = (∑ m ∈ Q08Proof.levelsFn x, Q08Proof.F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m) +
        (∑ m ∈ Q08Proof.levelsFn x, ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), Q08Proof.F_finsum x t / t ^ 2) :=
      Finset.sum_add_distrib
    linarith
  -- Uniform crude bound on A x for bounded 2 <= x <= 2 * X
  have hA_small : ∀ X : ℝ, 16 ≤ X → ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 2 ≤ x → x ≤ 2 * X → Q08Proof.AFn x ≤ B := by
    intro X hX16
    let U0 : ℝ := 16 * X ^ 2
    have hU0 : 3 ≤ U0 := by dsimp only [U0]; nlinarith
    let M0 : ℝ := (6 * U0 * Real.log (U0 + 3)) ^ 2
    let K0 : ℕ := ⌊Real.logb 2 (8 * X ^ 2)⌋₊ + 1
    refine ⟨2 * (K0 : ℝ) * M0, by positivity, fun x hx2 hxX => ?_⟩
    have h2x2_le : 2 * x ^ 2 ≤ 8 * X ^ 2 := by nlinarith
    have h4x2_le : 4 * x ^ 2 ≤ U0 := by dsimp only [U0]; nlinarith
    have hsub_lev : Q08Proof.levelsFn x ⊆ Finset.range K0 := by
      apply Finset.range_mono
      apply Nat.succ_le_succ
      apply Nat.floor_mono
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h2x2_le
    have h2m_le : ∀ m ∈ Q08Proof.levelsFn x, (2 : ℝ) ^ (m + 1) ≤ U0 := by
      intro m hm
      have hpos : (0 : ℝ) < 2 * x ^ 2 := by positivity
      have hfl : (m : ℝ) ≤ Real.logb 2 (2 * x ^ 2) := by
        have hm' : m ≤ ⌊Real.logb 2 (2 * x ^ 2)⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        exact (Nat.cast_le.mpr hm').trans (Nat.floor_le (Real.logb_nonneg (by norm_num) (by nlinarith)))
      have hpow : (2 : ℝ) ^ m ≤ 2 * x ^ 2 := by
        have h1 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hfl
        rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hpos] at h1
        exact h1
      rw [pow_succ]; linarith
    have hterm_le : ∀ m ∈ Q08Proof.levelsFn x,
        Q08Proof.F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m +
          (∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), Q08Proof.F_finsum x t / t ^ 2) ≤ 2 * M0 := by
      intro m hm
      have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ U0 := h2m_le m hm
      have h2m_leU : (2 : ℝ) ^ m ≤ U0 := by
        have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; linarith
        exact this.trans h2m1_le
      have hF1 : Q08Proof.F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m ≤ M0 := by
        calc
          Q08Proof.F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m
            ≤ Q08Proof.F_finsum x ((2 : ℝ) ^ m) / 1 :=
              div_le_div_of_nonneg_left (Q08Proof.F_finsum_nonneg hRH x _) zero_lt_one h2m_ge1
          _ = Q08Proof.F_finsum x ((2 : ℝ) ^ m) := div_one _
          _ ≤ M0 := Q08Proof.F_finsum_le_sq_total hRH hU0 h2m_leU
      have hF2 : (∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), Q08Proof.F_finsum x t / t ^ 2) ≤ M0 := by
        have hpt : ∀ t ∈ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)),
            Q08Proof.F_finsum x t / t ^ 2 ≤ M0 * (1 / t ^ 2) := by
          intro t ht
          have hFt := Q08Proof.F_finsum_le_sq_total hRH (x := x) hU0 (ht.2.trans h2m1_le)
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hFt (sq_nonneg t)
        have hint_rhs : IntervalIntegrable (fun t : ℝ => M0 * (1 / t ^ 2)) MeasureTheory.volume
            ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)) := by
          have hc : ContinuousOn (fun t : ℝ => M0 * (1 / t ^ 2))
              (Set.uIcc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) :=
            continuousOn_const.mul (continuousOn_const.div (continuousOn_pow 2) (fun t ht => by
              rw [Set.uIcc_of_le (by rw [pow_succ]; linarith)] at ht
              exact pow_ne_zero 2 (by linarith [ht.1])))
          exact hc.intervalIntegrable
        have hmono := intervalIntegral.integral_mono_on (by rw [pow_succ]; linarith)
          (hIntD02 x hx2 m hm) hint_rhs hpt
        have hUeq : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
        rw [intervalIntegral.integral_const_mul, hUeq, Q08Proof.integral_inv_sq_interval (by positivity)] at hmono
        have hhalf : 1 / (2 * (2 : ℝ) ^ m) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have hM0_nn : 0 ≤ M0 := by positivity
        rw [hUeq]
        exact hmono.trans (by nlinarith)
      linarith
    calc
      Q08Proof.AFn x ≤ ∑ _m ∈ Q08Proof.levelsFn x, (2 * M0) := Finset.sum_le_sum hterm_le
      _ = ((Q08Proof.levelsFn x).card : ℝ) * (2 * M0) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K0 : ℝ) * (2 * M0) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : (Q08Proof.levelsFn x).card ≤ K0 := by
            calc
              (Q08Proof.levelsFn x).card ≤ (Finset.range K0).card := Finset.card_le_card hsub_lev
              _ = K0 := Finset.card_range K0
          exact_mod_cast hcard
      _ = 2 * (K0 : ℝ) * M0 := by ring
  -- Main epsilon-N0 assembly
  intro ε hε
  let δ : ℝ := ε / (200 * Cd)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨X, hX16, hAl⟩ := hA_large δ hδ
  obtain ⟨B, hB_nn, hAs⟩ := hA_small X hX16
  let L0 : ℝ := 6 * Cd / ε + 1440000000 * Cd / ε + 2
  let N0 : ℕ := max 16 (⌈Real.exp L0⌉₊ + ⌈24 * Cd * X * B / ε⌉₊ + 1)
  refine ⟨N0, le_trans (by norm_num) (le_max_left _ _), fun N hN => ?_⟩
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge_exp : Real.exp L0 ≤ (N : ℝ) := by
    have h1 : ⌈Real.exp L0⌉₊ ≤ N := by
      have := le_trans (le_max_right _ _) hN
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hlogN_ge : L0 ≤ Real.log (N : ℝ) := (Real.le_log_iff_exp_le hNr_pos).mpr hN_ge_exp
  have hlogN_gt1 : 1 ≤ Real.log (N : ℝ) := by dsimp only [L0] at hlogN_ge; linarith [show 0 < 6 * Cd / ε by positivity, show 0 < 1440000000 * Cd / ε by positivity]
  have hN_ge_small : 24 * Cd * X * B / ε ≤ (N : ℝ) := by
    have h1 : ⌈24 * Cd * X * B / ε⌉₊ ≤ N := by
      have := le_trans (le_max_right _ _) hN
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  let Xr : ℕ → ℝ := fun r => (N : ℝ) / (2 : ℝ) ^ r
  have hS_eq : (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a),
      (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)) =
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n - 1) *
        ∑ m ∈ Finset.Icc 1 (N - n), (ArithmeticFunction.vonMangoldt m - 1) := by
    refine Finset.sum_congr rfl fun n _ => (Finset.mul_sum ..).symm
  rw [hS_eq]
  have hmain := hD02 N hN2
  let Rall := (Finset.range N).filter (fun r => 2 ≤ Xr r)
  let Rbig := Rall.filter (fun r => X ≤ Xr r)
  let Rsm := Rall.filter (fun r => ¬ (X ≤ Xr r))
  have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    have h2le : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    rw [Real.log_mul (by norm_num) hNr_pos.ne']
    have hlog2 : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h2le
    linarith
  have hsum_big : (∑ r ∈ Rbig, Xr r * (Q08Proof.AFn (Xr r) + Q08Proof.AFn (2 * Xr r))) ≤
      96 * δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 + 240000000 * (N : ℝ) := by
    have hterm : ∀ r ∈ Rbig, Xr r * (Q08Proof.AFn (Xr r) + Q08Proof.AFn (2 * Xr r)) ≤
        Xr r * (48 * δ * (Real.log (N : ℝ)) ^ 3 + 120000000) := by
      intro r hr
      have hXr_ge : X ≤ Xr r := (Finset.mem_filter.mp hr).2
      have hXr_pos : 0 < Xr r := by linarith
      have h2Xr_ge : X ≤ 2 * Xr r := by linarith
      have hXr_leN : Xr r ≤ (N : ℝ) := by
        dsimp only [Xr]
        exact div_le_self hNr_pos.le (one_le_pow₀ (by norm_num))
      have hlog1 : Real.log (Xr r) ≤ 2 * Real.log (N : ℝ) :=
        (Real.log_le_log hXr_pos (by linarith)).trans hlog2N
      have hlog2 : Real.log (2 * Xr r) ≤ 2 * Real.log (N : ℝ) :=
        (Real.log_le_log (by linarith) (by linarith)).trans hlog2N
      have hlog1_nn : 0 ≤ Real.log (Xr r) := Real.log_nonneg (by linarith)
      have hlog2_nn : 0 ≤ Real.log (2 * Xr r) := Real.log_nonneg (by linarith)
      have hcube1 : (Real.log (Xr r)) ^ 3 ≤ 8 * (Real.log (N : ℝ)) ^ 3 := by
        have := pow_le_pow_left₀ hlog1_nn hlog1 3
        linarith
      have hcube2 : (Real.log (2 * Xr r)) ^ 3 ≤ 8 * (Real.log (N : ℝ)) ^ 3 := by
        have := pow_le_pow_left₀ hlog2_nn hlog2 3
        linarith
      have h1 := hAl (Xr r) hXr_ge
      have h2 := hAl (2 * Xr r) h2Xr_ge
      apply mul_le_mul_of_nonneg_left _ hXr_pos.le
      nlinarith
    have hsum_Xr : (∑ r ∈ Rbig, Xr r) ≤ 2 * (N : ℝ) := by
      have hsub : Rbig ⊆ Finset.range N :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      calc
        ∑ r ∈ Rbig, Xr r ≤ ∑ r ∈ Finset.range N, Xr r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp only [Xr]; positivity
        _ = (N : ℝ) * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by
              dsimp only [Xr]; rw [one_div_pow, one_div, div_eq_mul_inv]
        _ ≤ (N : ℝ) * 2 := mul_le_mul_of_nonneg_left (Q08Proof.geom_half_sum_le N) hNr_pos.le
        _ = 2 * (N : ℝ) := by ring
    calc
      ∑ r ∈ Rbig, Xr r * (Q08Proof.AFn (Xr r) + Q08Proof.AFn (2 * Xr r))
        ≤ ∑ r ∈ Rbig, Xr r * (48 * δ * (Real.log (N : ℝ)) ^ 3 + 120000000) := Finset.sum_le_sum hterm
      _ = (∑ r ∈ Rbig, Xr r) * (48 * δ * (Real.log (N : ℝ)) ^ 3 + 120000000) := (Finset.sum_mul ..).symm
      _ ≤ (2 * (N : ℝ)) * (48 * δ * (Real.log (N : ℝ)) ^ 3 + 120000000) :=
          mul_le_mul_of_nonneg_right hsum_Xr (by positivity)
      _ = 96 * δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 + 240000000 * (N : ℝ) := by ring
  have hsum_sm : (∑ r ∈ Rsm, Xr r * (Q08Proof.AFn (Xr r) + Q08Proof.AFn (2 * Xr r))) ≤ 4 * X * B := by
    have hterm : ∀ r ∈ Rsm, Xr r * (Q08Proof.AFn (Xr r) + Q08Proof.AFn (2 * Xr r)) ≤ Xr r * (2 * B) := by
      intro r hr
      have ⟨hrAll, hnot⟩ := Finset.mem_filter.mp hr
      have hge2 : 2 ≤ Xr r := (Finset.mem_filter.mp hrAll).2
      have hltX : Xr r < X := lt_of_not_ge hnot
      have h1 := hAs (Xr r) hge2 (by linarith)
      have h2 := hAs (2 * Xr r) (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hRsm_eq : Rsm = (Finset.range N).filter (fun r => 2 ≤ Xr r ∧ Xr r < X) := by
      ext r; simp only [Rsm, Rall, Finset.mem_filter]; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, lt_of_not_ge h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, not_le_of_gt h3⟩
    calc
      ∑ r ∈ Rsm, Xr r * (Q08Proof.AFn (Xr r) + Q08Proof.AFn (2 * Xr r))
        ≤ ∑ r ∈ Rsm, Xr r * (2 * B) := Finset.sum_le_sum hterm
      _ = (∑ r ∈ Rsm, Xr r) * (2 * B) := (Finset.sum_mul ..).symm
      _ ≤ (2 * X) * (2 * B) := by
          rw [hRsm_eq]
          exact mul_le_mul_of_nonneg_right (Q08Proof.dyadic_small_sum_le N X (by linarith)) (by positivity)
      _ = 4 * X * B := by ring
  have hsum_all : (∑ r ∈ Rall, Xr r * (Q08Proof.AFn (Xr r) + Q08Proof.AFn (2 * Xr r))) ≤
      96 * δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 + 240000000 * (N : ℝ) + 4 * X * B := by
    rw [← Finset.sum_filter_add_sum_filter_not Rall (fun r => X ≤ Xr r)]
    linarith
  have htot1 : |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n - 1) *
      ∑ m ∈ Finset.Icc 1 (N - n), (ArithmeticFunction.vonMangoldt m - 1)| ≤
      Cd * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
        96 * δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 + 240000000 * (N : ℝ) + 4 * X * B) := by
    have hmain' : |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n - 1) *
        ∑ m ∈ Finset.Icc 1 (N - n), (ArithmeticFunction.vonMangoldt m - 1)| ≤
        Cd * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
          ∑ r ∈ Rall, Xr r * (Q08Proof.AFn (Xr r) + Q08Proof.AFn (2 * Xr r))) := hmain
    have hsub := mul_le_mul_of_nonneg_left
      (add_le_add_left hsum_all ((N : ℝ) * (Real.log (N : ℝ)) ^ 2)) hCd_pos.le
    exact hmain'.trans (by linarith)
  refine htot1.trans ?_
  have ht1 : Cd * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤ (ε / 6) * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    have hpos : (0 : ℝ) < 1440000000 * Cd / ε := by positivity
    have h1 : 6 * Cd / ε ≤ Real.log (N : ℝ) := by
      dsimp only [L0] at hlogN_ge
      linarith only [hlogN_ge, hpos]
    have h2 : Cd ≤ (ε / 6) * Real.log (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hε.le
      have heq : ε * (6 * Cd / ε) = 6 * Cd := by field_simp [hε.ne']
      linarith only [hmul, heq]
    have hsq_nn : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
    have h3 := mul_le_mul_of_nonneg_right h2 hsq_nn
    have heq2 : (ε / 6) * Real.log (N : ℝ) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) =
        (ε / 6) * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
    linarith only [h3, heq2]
  have ht2 : Cd * (96 * δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 3) ≤
      (ε / 2) * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    have h96 : Cd * (96 * δ) = (96 / 200) * ε := by
      dsimp only [δ]; field_simp [hCd_pos.ne']
    have hnn : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by positivity
    have heq : Cd * (96 * δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 3) =
        ((96 / 200) * ε) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
      rw [← h96]; ring
    have heq2 : (ε / 2) * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 =
        (ε / 2) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 3) := by ring
    rw [heq, heq2]
    exact mul_le_mul_of_nonneg_right (by linarith only [hε]) hnn
  have ht3 : Cd * (240000000 * (N : ℝ)) ≤ (ε / 6) * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    have hpos : (0 : ℝ) < 6 * Cd / ε := by positivity
    have h1 : 1440000000 * Cd / ε ≤ Real.log (N : ℝ) := by
      dsimp only [L0] at hlogN_ge
      linarith only [hlogN_ge, hpos]
    have h2 : Cd * 240000000 ≤ (ε / 6) * Real.log (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hε.le
      have heq : ε * (1440000000 * Cd / ε) = 1440000000 * Cd := by field_simp [hε.ne']
      linarith only [hmul, heq]
    have hlog_le_cube : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 := by
      have hsq : 1 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hlogN_gt1]
      have hmul := mul_le_mul_of_nonneg_left hsq (by linarith only [hlogN_gt1])
      have h3eq : Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 2 = (Real.log (N : ℝ)) ^ 3 := by ring
      linarith only [hmul, h3eq]
    have h3 : Cd * 240000000 ≤ (ε / 6) * (Real.log (N : ℝ)) ^ 3 :=
      h2.trans (mul_le_mul_of_nonneg_left hlog_le_cube (by linarith only [hε]))
    have h4 := mul_le_mul_of_nonneg_right h3 hNr_pos.le
    have heq1 : Cd * 240000000 * (N : ℝ) = Cd * (240000000 * (N : ℝ)) := by ring
    have heq2 : (ε / 6) * (Real.log (N : ℝ)) ^ 3 * (N : ℝ) = (ε / 6) * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
    linarith only [h4, heq1, heq2]
  have ht4 : Cd * (4 * X * B) ≤ (ε / 6) * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    have h1 : Cd * (4 * X * B) ≤ (ε / 6) * (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hN_ge_small hε.le
      have heq : ε * (24 * Cd * X * B / ε) = 24 * Cd * X * B := by field_simp [hε.ne']
      linarith only [hmul, heq]
    have hcube_ge1 : 1 ≤ (Real.log (N : ℝ)) ^ 3 := by
      have hsq : 1 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hlogN_gt1]
      have hmul := mul_le_mul_of_nonneg_left hsq (by linarith only [hlogN_gt1])
      have h3eq : Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 2 = (Real.log (N : ℝ)) ^ 3 := by ring
      linarith only [hmul, h3eq, hlogN_gt1]
    have h2 : (ε / 6) * (N : ℝ) ≤ (ε / 6) * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
      have hnn : 0 ≤ (ε / 6) * (N : ℝ) := by positivity
      simpa [mul_one] using mul_le_mul_of_nonneg_left hcube_ge1 hnn
    exact h1.trans h2
  have hexp : Cd * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
      96 * δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 + 240000000 * (N : ℝ) + 4 * X * B) =
      Cd * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) +
      Cd * (96 * δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 3) +
      Cd * (240000000 * (N : ℝ)) + Cd * (4 * X * B) := by ring
  linarith only [hexp, ht1, ht2, ht3, ht4]
