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
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.ZetaZeroCountExplicit

noncomputable section

namespace Pc01Proof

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

-- Step 1: Positivity of the pair-correlation quadratic form via integral on [0, 1]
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
  have hden : (2 : ℂ) + Complex.I * (d : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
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

private lemma integrableOn_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {t : Set ℝ} (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) t) :
    MeasureTheory.IntegrableOn (fun u => ∑ i ∈ s, f i u) t := by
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
    0 ≤ ∑ y ∈ S, ∑ z ∈ S, a y * a z * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * L) := by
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
      ∑ y ∈ S, ∑ z ∈ S, a y * a z * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * L) := by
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
      have hseq : rho s.im = s := by
        apply Complex.ext
        · rw [rho_re, hre_half s hsZ]
        · rw [rho_im]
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
  ext y
  rw [h1 y, h2 y]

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
      have hlt : y < (k : ℝ) + 1 := by
        rw [← hfl]
        exact Nat.lt_floor_add_one y
      have hle4 : y ≤ 4 := by
        have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk4
        linarith
      exact (hΓ4 y).mpr ⟨⟨hy0, hle4⟩, hmpos⟩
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
      have hge : (k : ℝ) ≤ y := by
        rw [← hfl]
        exact Nat.floor_le hy0.le
      have hlt : y < (k : ℝ) + 1 := by
        rw [← hfl]
        exact Nat.lt_floor_add_one y
      refine Finset.mem_sdiff.mpr ⟨(hΓb y).mpr ⟨⟨hy0, hlt.le⟩, hmp⟩, ?_⟩
      intro hmem
      have hya := ((hΓa y).mp hmem).1.2
      linarith
    have hsum_sdiff : (∑ y ∈ Γb \ Γa, mult y) + (∑ y ∈ Γa, mult y) = ∑ y ∈ Γb, mult y :=
      Finset.sum_sdiff hsub_ab
    have hle_diff : ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤
        ((∑ y ∈ Γb, mult y : ℕ) : ℝ) - ((∑ y ∈ Γa, mult y : ℕ) : ℝ) := by
      have hle1 : ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y ≤ ∑ y ∈ Γb \ Γa, mult y :=
        Finset.sum_le_sum_of_subset hsub_sdiff
      have h1r : ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤
          ((∑ y ∈ Γb \ Γa, mult y : ℕ) : ℝ) := by exact_mod_cast hle1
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

-- Step 3: Elementary harmonic / inverse-square / geometric sum bounds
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

private lemma inv_one_add_sq_sum_le (K : ℕ) :
    (∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (1 + (m : ℝ) ^ 2)) ≤ 3 / 2 := by
  cases K with
  | zero => simp; norm_num
  | succ n =>
    induction n with
    | zero =>
      simp
      norm_num
    | succ k ih =>
      have hstep : ∑ m ∈ Finset.Icc 1 (k + 2), (1 : ℝ) / (1 + (m : ℝ) ^ 2) ≤
          3 / 2 - 1 / ((k + 2 : ℕ) : ℝ) := by
        clear ih
        induction k with
        | zero =>
          have hset : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
          rw [hset]
          norm_num
        | succ r ihr =>
          rw [Finset.sum_Icc_succ_top (by omega)]
          have hterm : (1 : ℝ) / (1 + ((r + 3 : ℕ) : ℝ) ^ 2) ≤
              1 / ((r + 2 : ℕ) : ℝ) - 1 / ((r + 3 : ℕ) : ℝ) := by
            have h1 : (1 : ℝ) / ((r + 2 : ℕ) : ℝ) - 1 / ((r + 3 : ℕ) : ℝ) =
                1 / (((r + 2 : ℕ) : ℝ) * ((r + 3 : ℕ) : ℝ)) := by
              push_cast; field_simp; ring
            rw [h1]
            apply div_le_div_of_nonneg_left zero_le_one (by positivity)
            push_cast
            nlinarith
          linarith
      have hpos : (0 : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) := by positivity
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
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have hp : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ K := by positivity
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
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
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
    have hcube : (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 ≤ ((j : ℝ) + 2) ^ 3 :=
      pow_le_pow_left₀ hlog_nn hlog_le 3
    have hcb := hcube.trans (cube_le_pow_three_halves j)
    have hdiv : (100 * (3 / 2 : ℝ) ^ j) / (2 : ℝ) ^ j = 100 * (3 / 4 : ℝ) ^ j := by
      rw [mul_div_assoc, ← div_pow]
      norm_num
    rw [← hdiv]
    exact div_le_div_of_nonneg_right hcb (by positivity)
  let K := M.sup id + 1
  have hsub : M ⊆ Finset.range K := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  calc
    ∑ j ∈ M, (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 / (2 : ℝ) ^ j
      ≤ ∑ j ∈ M, 100 * (3 / 4 : ℝ) ^ j := Finset.sum_le_sum fun j _ => hterm j
    _ ≤ ∑ j ∈ Finset.range K, 100 * (3 / 4 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity
    _ = 100 * ∑ j ∈ Finset.range K, (3 / 4 : ℝ) ^ j := (Finset.mul_sum ..).symm
    _ ≤ 100 * 4 := mul_le_mul_of_nonneg_left (geom_three_fourths_sum_le K) (by norm_num)
    _ = 400 := by norm_num

-- Step 4: Cross-term bound and single-endpoint upper bound
private lemma cross_sum_bound (hRH : RiemannHypothesis) {U t1 : ℝ}
    (hU : 3 ≤ U) (ht1_pos : 0 < t1) (ht1_le : t1 ≤ U)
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
    have hbr : (b : ℝ) ≤ U := (Nat.cast_le.mpr hble).trans (Nat.floor_le (by linarith))
    exact bin_mult_bound hRH hU hΓ b hbr
  have hS1_sub : S1 ⊆ (Finset.range (b0 + 1)).biUnion (fun b => Γ.filter (fun y => ⌊y⌋₊ = b)) := by
    intro y hy
    have ⟨hyΓ, hyle⟩ := hS1 y hy
    refine Finset.mem_biUnion.mpr ⟨⌊y⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hyle)),
      Finset.mem_filter.mpr ⟨hyΓ, rfl⟩⟩
  have hS2_sub : S2 ⊆ (Finset.Ico b0 K).biUnion (fun b => Γ.filter (fun z => ⌊z⌋₊ = b)) := by
    intro z hz
    have ⟨hzΓ, hzgt⟩ := hS2 z hz
    have hzle : z ≤ U := ((hΓ z).mp hzΓ).1.2
    refine Finset.mem_biUnion.mpr ⟨⌊z⌋₊,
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
          refine Finset.sum_le_sum fun y _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hS2_sub (fun _ _ _ => by positivity)
      _ = ∑ b1 ∈ Finset.range (b0 + 1), ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1),
            ∑ b2 ∈ Finset.Ico b0 K, ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          rw [Finset.sum_biUnion (hdisj _)]
          refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_biUnion (hdisj _)]
      _ = ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
            ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          refine Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
      _ ≤ ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
            W b1 * W b2 * (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun b1 hb1 => Finset.sum_le_sum fun b2 hb2 => ?_
          have hb1_le : b1 ≤ b0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb1)
          have hb2_ge : b0 ≤ b2 := (Finset.mem_Ico.mp hb2).1
          have hpair_le : ∀ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1),
              ∀ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) ≤
                ((mult y * mult z : ℕ) : ℝ) *
                  (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
            intro y hy z hz
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply kernel_bin_le
            have hy_lt : y < (b1 : ℝ) + 1 := by
              rw [← (Finset.mem_filter.mp hy).2]; exact Nat.lt_floor_add_one y
            have hz_pos : 0 < z := ((hΓ z).mp (Finset.mem_filter.mp hz).1).1.1
            have hz_ge : (b2 : ℝ) ≤ z := by
              rw [← (Finset.mem_filter.mp hz).2]; exact Nat.floor_le hz_pos.le
            have hdiff_nat : (b0 - b1) + (b2 - b0) = b2 - b1 := by omega
            have hdiff_cast : (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) = (b2 : ℝ) - (b1 : ℝ) := by
              rw [hdiff_nat, Nat.cast_sub (hb1_le.trans hb2_ge)]
            rw [hdiff_cast, abs_sub_comm]
            have h1 : (b2 : ℝ) - (b1 : ℝ) - 1 ≤ z - y := by linarith
            exact h1.trans (le_abs_self _)
          calc
            ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))
              ≤ ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                  ((mult y * mult z : ℕ) : ℝ) *
                    (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) :=
                Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => hpair_le y hy z hz
            _ = W b1 * W b2 * (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
                let c : ℝ := 16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)
                change ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                    ((mult y * mult z : ℕ) : ℝ) * c = W b1 * W b2 * c
                have h1 : ∀ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1),
                    (∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2), ((mult y * mult z : ℕ) : ℝ) * c) =
                    (mult y : ℝ) * W b2 * c := by
                  intro y _
                  dsimp only [W]
                  push_cast
                  rw [Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.sum_mul]
                dsimp only [W]
                push_cast
                rfl
  have hlogU_ge1 : 1 ≤ Real.log (U + 4) := log_ge_one_of_ge_three (by linarith)
  have hW2 : ∀ b1 ∈ Finset.range (b0 + 1), ∀ b2 ∈ Finset.Ico b0 K,
      W b1 * W b2 ≤ (24 * Real.log (U + 4)) ^ 2 := by
    intro b1 hb1 b2 hb2
    have h1 := hW_bound b1 ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hb1)).trans_lt hb0_lt)
    have h2 := hW_bound b2 (Finset.mem_Ico.mp hb2).2
    have hW1_nn : 0 ≤ W b1 := by dsimp only [W]; positivity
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
          · intro b2 hb2
            have ⟨h1, h2⟩ := Finset.mem_Ico.mp hb2
            exact Finset.mem_range.mpr (by omega)
          · intro x hx y hy hxy
            dsimp only at hxy
            have hx1 := (Finset.mem_Ico.mp hx).1
            have hy1 := (Finset.mem_Ico.mp hy).1
            omega
          · intro q hq
            refine ⟨b0 + q, Finset.mem_Ico.mpr ⟨by omega, by
              have := Finset.mem_range.mp hq; omega⟩, by dsimp only; omega⟩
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
        · intro x hx y hy hxy
          dsimp only at hxy
          have hx1 := Finset.mem_range.mp hx
          have hy1 := Finset.mem_range.mp hy
          omega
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
          exact Finset.mem_range.mpr (by
            have := Finset.mem_range.mp h1
            have := Finset.mem_range.mp h2
            omega)
      rw [hfib]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hcard : ((Finset.range K ×ˢ Finset.range K).filter
          (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).card ≤ m + 1 := by
        have hinj : Set.InjOn Prod.fst
            (((Finset.range K ×ˢ Finset.range K).filter (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)) : Set (ℕ × ℕ)) := by
          intro a ha b hb hfst
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          exact Prod.ext hfst (by omega)
        have hsub : ((Finset.range K ×ˢ Finset.range K).filter
            (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).image Prod.fst ⊆ Finset.range (m + 1) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨pq, hpq, rfl⟩
          have heq := (Finset.mem_filter.mp hpq).2
          exact Finset.mem_range.mpr (by omega)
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
        push_cast
        nlinarith
      linarith
    have hlog2K : Real.log ((2 * K : ℕ) : ℝ) ≤ 2 * Real.log (U + 4) := by
      have hle : ((2 * K : ℕ) : ℝ) ≤ (U + 4) ^ 2 := by
        have hfl : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le (by linarith)
        dsimp only [K]
        push_cast
        nlinarith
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
    (hU : 3 ≤ U) (ht1_pos : 0 < t1) (ht12 : t1 ≤ t2) (ht2_le : t2 ≤ U)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 U) Γ) :
    let F : ℝ → ℝ := fun t =>
      let S := Γ.filter (fun y => y ≤ t)
      ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) *
        (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
    F t1 ≤ F t2 + 130000 * (Real.log (U + 4)) ^ 3 := by
  intro F
  let S1 := Γ.filter (fun y => y ≤ t1)
  let S2 := Γ.filter (fun y => t1 < y ∧ y ≤ t2)
  let St := Γ.filter (fun y => y ≤ t2)
  have hdisj : Disjoint S1 S2 := by
    refine Finset.disjoint_left.mpr fun y h1 h2 => ?_
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2.1
    linarith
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
    ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
  have hK_symm : ∀ y z, K z y = K y z := by
    intro y z
    dsimp only [K]
    have h1 : (z - y) ^ 2 = (y - z) ^ 2 := by ring
    have h2 : Real.cos ((z - y) * Real.log x) = Real.cos ((y - z) * Real.log x) := by
      rw [show (z - y) * Real.log x = -((y - z) * Real.log x) by ring, Real.cos_neg]
    rw [h1, h2]
    push_cast
    ring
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
    rw [hcross_eq]
    ring
  have hS2_nn : 0 ≤ ∑ y ∈ S2, ∑ z ∈ S2, K y z := by
    have h := pair_form_nonneg S2 (fun y => (mult y : ℝ)) (Real.log x)
    convert h using 1
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    dsimp only [K]
    push_cast
    ring
  have hcross_abs : |∑ y ∈ S1, ∑ z ∈ S2, K y z| ≤ 65000 * (Real.log (U + 4)) ^ 3 := by
    calc
      |∑ y ∈ S1, ∑ z ∈ S2, K y z|
        ≤ ∑ y ∈ S1, |∑ z ∈ S2, K y z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ S1, ∑ z ∈ S2, |K y z| :=
          Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
          dsimp only [K]
          rw [abs_mul, abs_of_nonneg (by positivity)]
          calc
            ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * |Real.cos ((y - z) * Real.log x)|
              ≤ ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
            _ = ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := mul_one _
      _ ≤ 65000 * (Real.log (U + 4)) ^ 3 :=
          cross_sum_bound hRH hU ht1_pos (ht12.trans ht2_le) hΓ
            (fun y hy => Finset.mem_filter.mp hy)
            (fun z hz => ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.1⟩)
  have hlow := (abs_le.mp hcross_abs).1
  linarith

private lemma F_top_bound (hRH : RiemannHypothesis) {x T : ℝ} (hT : 3 ≤ T)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 T) Γ) :
    (∑ y ∈ Γ, ∑ z ∈ Γ, ((mult y * mult z : ℕ) : ℝ) *
      (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) / T ≤
      10000 * (Real.log (T + 4)) ^ 2 := by
  let K : ℕ := ⌊T⌋₊ + 1
  let W : ℕ → ℝ := fun b => ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b), mult y : ℕ) : ℝ)
  have hW_bound : ∀ b < K, W b ≤ 24 * Real.log (T + 4) := by
    intro b hb
    have hble : b ≤ ⌊T⌋₊ := Nat.lt_succ_iff.mp hb
    exact bin_mult_bound hRH hT hΓ b ((Nat.cast_le.mpr hble).trans (Nat.floor_le (by linarith)))
  have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint
      (fun b => Γ.filter (fun y => ⌊y⌋₊ = b)) := by
    intro b1 _ b2 _ hne
    refine Finset.disjoint_left.mpr fun y h1 h2 => hne ?_
    exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
  have hpart : Γ = (Finset.range K).biUnion (fun b => Γ.filter (fun y => ⌊y⌋₊ = b)) := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hy
      have hyle := ((hΓ y).mp hy).1.2
      exact ⟨⌊y⌋₊, Nat.lt_succ_of_le (Nat.floor_mono hyle), hy, rfl⟩
    · rintro ⟨_, _, hy, _⟩; exact hy
  have hrow_sum : ∀ b1 ∈ Finset.range K,
      (∑ b2 ∈ Finset.range K, (16 : ℝ) / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2)) ≤
      64 := by
    intro b1 _
    let f : ℕ → ℝ := fun m => (16 : ℝ) / (1 + (m : ℝ) ^ 2)
    have hsplit : Finset.range K =
        (Finset.range K).filter (fun b2 => b2 = b1) ∪
        ((Finset.range K).filter (fun b2 => b1 < b2) ∪
         (Finset.range K).filter (fun b2 => b2 < b1)) := by
      ext b2; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
    have hd1 : Disjoint ((Finset.range K).filter (fun b2 => b2 = b1))
        ((Finset.range K).filter (fun b2 => b1 < b2) ∪
         (Finset.range K).filter (fun b2 => b2 < b1)) := by
      refine Finset.disjoint_left.mpr fun b2 h1 h2 => ?_
      simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint ((Finset.range K).filter (fun b2 => b1 < b2))
        ((Finset.range K).filter (fun b2 => b2 < b1)) := by
      refine Finset.disjoint_left.mpr fun b2 h1 h2 => ?_
      simp only [Finset.mem_filter] at h1 h2; omega
    have heq0 : (∑ b2 ∈ (Finset.range K).filter (fun b2 => b2 = b1),
        f (if b1 ≤ b2 then b2 - b1 else b1 - b2)) ≤ 16 := by
      have hsub : (Finset.range K).filter (fun b2 => b2 = b1) ⊆ {b1} := by
        intro b2 hb2; simp [(Finset.mem_filter.mp hb2).2]
      calc
        ∑ b2 ∈ (Finset.range K).filter (fun b2 => b2 = b1), f (if b1 ≤ b2 then b2 - b1 else b1 - b2)
          ≤ ∑ b2 ∈ ({b1} : Finset ℕ), f (if b1 ≤ b2 then b2 - b1 else b1 - b2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp only [f]; positivity
        _ = 16 := by simp [f]
    have hgt : (∑ b2 ∈ (Finset.range K).filter (fun b2 => b1 < b2),
        f (if b1 ≤ b2 then b2 - b1 else b1 - b2)) ≤ 24 := by
      have h1 : (∑ b2 ∈ (Finset.range K).filter (fun b2 => b1 < b2),
          f (if b1 ≤ b2 then b2 - b1 else b1 - b2)) =
          ∑ b2 ∈ (Finset.range K).filter (fun b2 => b1 < b2), f (b2 - b1) :=
        Finset.sum_congr rfl fun b2 hb2 => by
          have := (Finset.mem_filter.mp hb2).2
          rw [ite_eq_left (le_of_lt this)]
      rw [h1]
      have hinj : Set.InjOn (fun b2 => b2 - b1)
          (((Finset.range K).filter (fun b2 => b1 < b2)) : Set ℕ) := by
        intro x hx y hy hxy
        dsimp only at hxy
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        omega
      rw [← Finset.sum_image hinj]
      have hsub : ((Finset.range K).filter (fun b2 => b1 < b2)).image (fun b2 => b2 - b1) ⊆
          Finset.Icc 1 K := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨b2, hb2, rfl⟩
        have ⟨h2, h3⟩ := Finset.mem_filter.mp hb2
        have := Finset.mem_range.mp h2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc
        ∑ m ∈ ((Finset.range K).filter (fun b2 => b1 < b2)).image (fun b2 => b2 - b1), f m
          ≤ ∑ m ∈ Finset.Icc 1 K, f m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp only [f]; positivity
        _ = 16 * ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (1 + (m : ℝ) ^ 2) := by
            dsimp only [f]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ 16 * (3 / 2) := mul_le_mul_of_nonneg_left (inv_one_add_sq_sum_le K) (by norm_num)
        _ = 24 := by norm_num
    have hlt : (∑ b2 ∈ (Finset.range K).filter (fun b2 => b2 < b1),
        f (if b1 ≤ b2 then b2 - b1 else b1 - b2)) ≤ 24 := by
      have h1 : (∑ b2 ∈ (Finset.range K).filter (fun b2 => b2 < b1),
          f (if b1 ≤ b2 then b2 - b1 else b1 - b2)) =
          ∑ b2 ∈ (Finset.range K).filter (fun b2 => b2 < b1), f (b1 - b2) :=
        Finset.sum_congr rfl fun b2 hb2 => by
          have := (Finset.mem_filter.mp hb2).2
          rw [ite_eq_right (not_le_of_gt this)]
      rw [h1]
      have hinj : Set.InjOn (fun b2 => b1 - b2)
          (((Finset.range K).filter (fun b2 => b2 < b1)) : Set ℕ) := by
        intro x hx y hy hxy
        dsimp only at hxy
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        omega
      rw [← Finset.sum_image hinj]
      have hsub : ((Finset.range K).filter (fun b2 => b2 < b1)).image (fun b2 => b1 - b2) ⊆
          Finset.Icc 1 b1 := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨b2, hb2, rfl⟩
        have h3 := (Finset.mem_filter.mp hb2).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc
        ∑ m ∈ ((Finset.range K).filter (fun b2 => b2 < b1)).image (fun b2 => b1 - b2), f m
          ≤ ∑ m ∈ Finset.Icc 1 b1, f m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp only [f]; positivity
        _ = 16 * ∑ m ∈ Finset.Icc 1 b1, (1 : ℝ) / (1 + (m : ℝ) ^ 2) := by
            dsimp only [f]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ 16 * (3 / 2) := mul_le_mul_of_nonneg_left (inv_one_add_sq_sum_le b1) (by norm_num)
        _ = 24 := by norm_num
    change ∑ b2 ∈ Finset.range K, f (if b1 ≤ b2 then b2 - b1 else b1 - b2) ≤ 64
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
    linarith
  have hsum_W : ∑ b1 ∈ Finset.range K, W b1 = ((∑ y ∈ Γ, mult y : ℕ) : ℝ) := by
    dsimp only [W]
    rw [← Nat.cast_sum, ← Finset.sum_biUnion hdisj, ← hpart]
  have hF_le : (∑ y ∈ Γ, ∑ z ∈ Γ, ((mult y * mult z : ℕ) : ℝ) *
      (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) ≤
      ((∑ y ∈ Γ, mult y : ℕ) : ℝ) * (64 * (24 * Real.log (T + 4))) := by
    calc
      ∑ y ∈ Γ, ∑ z ∈ Γ, ((mult y * mult z : ℕ) : ℝ) *
          (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
        ≤ ∑ y ∈ Γ, ∑ z ∈ Γ, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
          calc
            ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
              ≤ ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * 1 :=
                mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity)
            _ = ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := mul_one _
      _ = ∑ b1 ∈ Finset.range K, ∑ b2 ∈ Finset.range K,
            ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          conv_lhs => rw [hpart]
          rw [Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          simp_rw [Finset.sum_biUnion hdisj]
          exact Finset.sum_comm
      _ ≤ ∑ b1 ∈ Finset.range K, ∑ b2 ∈ Finset.range K,
            W b1 * W b2 * (16 / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ => ?_
          have hp : ∀ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1),
              ∀ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) ≤
                ((mult y * mult z : ℕ) : ℝ) *
                  (16 / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2)) := by
            intro y hy z hz
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply kernel_bin_le
            have hy_pos : 0 < y := ((hΓ y).mp (Finset.mem_filter.mp hy).1).1.1
            have hz_pos : 0 < z := ((hΓ z).mp (Finset.mem_filter.mp hz).1).1.1
            have hy_ge : (b1 : ℝ) ≤ y := by rw [← (Finset.mem_filter.mp hy).2]; exact Nat.floor_le hy_pos.le
            have hy_lt : y < (b1 : ℝ) + 1 := by rw [← (Finset.mem_filter.mp hy).2]; exact Nat.lt_floor_add_one y
            have hz_ge : (b2 : ℝ) ≤ z := by rw [← (Finset.mem_filter.mp hz).2]; exact Nat.floor_le hz_pos.le
            have hz_lt : z < (b2 : ℝ) + 1 := by rw [← (Finset.mem_filter.mp hz).2]; exact Nat.lt_floor_add_one z
            by_cases h12 : b1 ≤ b2
            · rw [ite_eq_left h12, Nat.cast_sub h12, abs_sub_comm]
              exact (show (b2 : ℝ) - (b1 : ℝ) - 1 ≤ z - y by linarith).trans (le_abs_self _)
            · rw [ite_eq_right h12, Nat.cast_sub (le_of_not_ge h12)]
              exact (show (b1 : ℝ) - (b2 : ℝ) - 1 ≤ y - z by linarith).trans (le_abs_self _)
          calc
            ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))
              ≤ ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                  ((mult y * mult z : ℕ) : ℝ) *
                    (16 / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2)) :=
                Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => hp y hy z hz
            _ = W b1 * W b2 * (16 / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2)) := by
                let c : ℝ := 16 / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2)
                change ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                    ((mult y * mult z : ℕ) : ℝ) * c = W b1 * W b2 * c
                have h1 : ∀ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1),
                    (∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2), ((mult y * mult z : ℕ) : ℝ) * c) =
                    (mult y : ℝ) * W b2 * c := by
                  intro y _
                  dsimp only [W]
                  push_cast
                  rw [Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.sum_mul]
                dsimp only [W]
                push_cast
                rfl
      _ ≤ ∑ b1 ∈ Finset.range K, W b1 * (64 * (24 * Real.log (T + 4))) := by
          refine Finset.sum_le_sum fun b1 hb1 => ?_
          have h1 : (∑ b2 ∈ Finset.range K,
              W b1 * W b2 * (16 / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2))) ≤
              ∑ b2 ∈ Finset.range K,
              W b1 * (24 * Real.log (T + 4)) *
                (16 / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun b2 hb2 => ?_
            have hW1_nn : 0 ≤ W b1 := by dsimp only [W]; positivity
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hW_bound b2 (Finset.mem_range.mp hb2)) hW1_nn)
              (by positivity)
          refine h1.trans ?_
          rw [← Finset.mul_sum]
          have hW1_nn : 0 ≤ W b1 := by dsimp only [W]; positivity
          have hlog_nn : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
          calc
            W b1 * (24 * Real.log (T + 4)) *
                (∑ b2 ∈ Finset.range K,
                  (16 : ℝ) / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2))
              ≤ W b1 * (24 * Real.log (T + 4)) * 64 :=
                mul_le_mul_of_nonneg_left (hrow_sum b1 hb1) (by positivity)
            _ = W b1 * (64 * (24 * Real.log (T + 4))) := by ring
      _ = ((∑ y ∈ Γ, mult y : ℕ) : ℝ) * (64 * (24 * Real.log (T + 4))) := by
          rw [← Finset.sum_mul, hsum_W]
  have htot := total_mult_bound hRH hT hΓ
  have hlog34 : Real.log (T + 3) ≤ Real.log (T + 4) := Real.log_le_log (by linarith) (by linarith)
  have hlog_nn : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  have htot2 : ((∑ y ∈ Γ, mult y : ℕ) : ℝ) ≤ 6 * T * Real.log (T + 4) := by nlinarith
  have hF_le2 : (∑ y ∈ Γ, ∑ z ∈ Γ, ((mult y * mult z : ℕ) : ℝ) *
      (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) ≤
      (6 * T * Real.log (T + 4)) * (64 * (24 * Real.log (T + 4))) :=
    hF_le.trans (mul_le_mul_of_nonneg_right htot2 (by positivity))
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (Real.log (T + 4))]

-- Step 5: Integrability of step function F t / t^2 and integral of 1/t^2
private lemma F_div_sq_integrable (Γ : Finset ℝ) (x a b : ℝ) (ha : 0 < a) :
    let F : ℝ → ℝ := fun t =>
      let S := Γ.filter (fun y => y ≤ t)
      ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) *
        (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
    MeasureTheory.IntegrableOn (fun t => F t / t ^ 2) (Set.Icc a b) := by
  intro F
  let c : ℝ → ℝ → ℝ := fun y z =>
    ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
  have heq : (fun t => F t / t ^ 2) = fun t =>
      ∑ y ∈ Γ, ∑ z ∈ Γ, (Set.Ici (max y z)).indicator (fun s => c y z / s ^ 2) t := by
    funext t
    dsimp only [F, c]
    rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ≤ t
    · rw [ite_eq_left hy, Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z ≤ t
      · rw [ite_eq_left hz, Set.indicator_of_mem (Set.mem_Ici.mpr (max_le hy hz))]
      · rw [ite_eq_right hz, zero_div, Set.indicator_of_notMem (by simp [hy, hz])]
    · rw [ite_eq_right hy, zero_div]
      symm
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [Set.indicator_of_notMem (by simp [hy])]
  rw [heq]
  refine integrableOn_finset_sum_aux Γ _ fun y _ =>
    integrableOn_finset_sum_aux Γ _ fun z _ => ?_
  have hcont : ContinuousOn (fun s : ℝ => c y z / s ^ 2) (Set.Icc a b) :=
    continuousOn_const.div (continuousOn_pow 2) (fun s hs => pow_ne_zero 2 (by linarith [hs.1]))
  exact hcont.integrableOn_Icc.indicator measurableSet_Ici

private lemma integral_inv_sq_Icc {a : ℝ} (ha : 0 < a) :
    (∫ t in Set.Icc a (2 * a), (1 : ℝ) / t ^ 2) = 1 / (2 * a) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hderiv : ∀ t ∈ Set.uIcc a (2 * a),
      HasDerivAt (fun s : ℝ => -(1 / s)) ((1 : ℝ) / t ^ 2) t := by
    intro t ht
    have htp : 0 < t := by
      rw [Set.uIcc_of_le (by linarith)] at ht
      linarith [ht.1]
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

end Pc01Proof

theorem Conjectures.TriangleLogSaving.Pc01 : (RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
∃ Γ : Finset ℝ, full (Set.Ioc 0 (2*x)) Γ ∧
let F : ℝ → ℝ := fun t =>
  let S := Γ.filter (fun y => y ≤ t)
  ∑ y ∈ S, ∑ z ∈ S, ((mult y*mult z:ℕ):ℝ) *
    (4/(4+(y-z)^2))*Real.cos ((y-z)*Real.log x)
let M := (Finset.range (⌊Real.logb 2 x⌋₊+1)).filter (fun j : ℕ =>
  Real.exp ((Real.log x)^(2/3:ℝ)) ≤ (2:ℝ)^j ∧ (2:ℝ)^j < x)
let E := ∑ j ∈ M, F ((2:ℝ)^j)/(2:ℝ)^j
let I := ∑ j ∈ M, ∫ t in Set.Icc ((2:ℝ)^j) ((2:ℝ)^(j+1)), F t/t^2
(∀ j ∈ M, MeasureTheory.IntegrableOn (fun t => F t/t^2)
 (Set.Icc ((2:ℝ)^j) ((2:ℝ)^(j+1)))) ∧
E ≤ 2*I+C ∧ I ≤ E+C*(Real.log x)^2) := by
  intro hRH
  dsimp only
  refine ⟨(60000000 : ℝ), by norm_num, ?_⟩
  intro x hx
  obtain ⟨Γ, hΓ, _⟩ := Pc01Proof.full_and_count_of_RH hRH (T := 2 * x) (by linarith)
  refine ⟨Γ, hΓ, ?_⟩
  let F : ℝ → ℝ := fun t =>
    let S := Γ.filter (fun y => y ≤ t)
    ∑ y ∈ S, ∑ z ∈ S, ((Pc01Proof.mult y * Pc01Proof.mult z : ℕ) : ℝ) *
      (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
  let M := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
    Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
  let E := ∑ j ∈ M, F ((2 : ℝ) ^ j) / (2 : ℝ) ^ j
  let I := ∑ j ∈ M, ∫ t in Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)), F t / t ^ 2
  have hlogx_gt2 : 2 ≤ Real.log x := by
    have h1 : Real.exp 2 ≤ x := by
      have he := Real.exp_one_lt_d9
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr h1
  have hM_ge3 : ∀ j ∈ M, 3 ≤ (2 : ℝ) ^ (j + 1) := by
    intro j hj
    have hlow := (Finset.mem_filter.mp hj).2.1
    have hpow_ge1 : (1 : ℝ) ≤ (Real.log x) ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hexp_ge : Real.exp 1 ≤ (2 : ℝ) ^ j := (Real.exp_le_exp.mpr hpow_ge1).trans hlow
    have h2j : 2.7 ≤ (2 : ℝ) ^ j := by linarith [Real.exp_one_gt_d9]
    rw [pow_succ]
    linarith
  have hM_lt2x : ∀ j ∈ M, (2 : ℝ) ^ (j + 1) ≤ 2 * x := by
    intro j hj
    have hlt := (Finset.mem_filter.mp hj).2.2
    rw [pow_succ]
    linarith
  have hF_full_sub : ∀ {U : ℝ}, 0 ≤ U → U ≤ 2 * x →
      Pc01Proof.full (Set.Ioc 0 U) (Γ.filter (fun y => y ≤ U)) := by
    intro U _ hU y
    rw [Finset.mem_filter, hΓ y]
    simp only [Set.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h0, _⟩, hm⟩, hle⟩; exact ⟨⟨h0, hle⟩, hm⟩
    · rintro ⟨⟨h0, hle⟩, hm⟩; exact ⟨⟨⟨h0, hle.trans hU⟩, hm⟩, hle⟩
  have hint_all : ∀ j ∈ M,
      MeasureTheory.IntegrableOn (fun t => F t / t ^ 2)
        (Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))) := by
    intro j _
    exact Pc01Proof.F_div_sq_integrable Γ x ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)) (by positivity)
  have hE_block : ∀ j ∈ M,
      F ((2 : ℝ) ^ j) / (2 : ℝ) ^ j ≤
        2 * (∫ t in Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)), F t / t ^ 2) +
        130000 * (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 / (2 : ℝ) ^ j := by
    intro j hj
    let U : ℝ := (2 : ℝ) ^ (j + 1)
    have hU3 : 3 ≤ U := hM_ge3 j hj
    have hU2x : U ≤ 2 * x := hM_lt2x j hj
    have hUeq : U = 2 * (2 : ℝ) ^ j := by dsimp only [U]; rw [pow_succ]; ring
    have hΓU := hF_full_sub (by linarith) hU2x
    have hpt : ∀ t ∈ Set.Icc ((2 : ℝ) ^ j) U,
        (F ((2 : ℝ) ^ j) - 130000 * (Real.log (U + 4)) ^ 3) / t ^ 2 ≤ F t / t ^ 2 := by
      intro t ht
      have hpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      apply div_le_div_of_nonneg_right _ (sq_nonneg t)
      have hst := Pc01Proof.F_step_bound hRH (x := x) hU3 (by positivity) ht.1 ht.2 hΓU
      have hF_eq : ∀ s ≤ U,
          ((Γ.filter (fun y => y ≤ U)).filter (fun y => y ≤ s)) = Γ.filter (fun y => y ≤ s) := by
        intro s hs
        ext y
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hy, _⟩, hys⟩ => ⟨hy, hys⟩, fun ⟨hy, hys⟩ => ⟨⟨hy, hys.trans hs⟩, hys⟩⟩
      have h1 : F ((2 : ℝ) ^ j) =
          ∑ y ∈ (Γ.filter (fun y => y ≤ U)).filter (fun y => y ≤ (2 : ℝ) ^ j),
            ∑ z ∈ (Γ.filter (fun y => y ≤ U)).filter (fun y => y ≤ (2 : ℝ) ^ j),
              ((Pc01Proof.mult y * Pc01Proof.mult z : ℕ) : ℝ) *
                (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x) := by
        rw [hF_eq _ (by rw [hUeq]; linarith [show (0 : ℝ) < (2 : ℝ) ^ j by positivity])]
      have h2 : F t =
          ∑ y ∈ (Γ.filter (fun y => y ≤ U)).filter (fun y => y ≤ t),
            ∑ z ∈ (Γ.filter (fun y => y ≤ U)).filter (fun y => y ≤ t),
              ((Pc01Proof.mult y * Pc01Proof.mult z : ℕ) : ℝ) *
                (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x) := by
        rw [hF_eq t ht.2]
      dsimp only at hst
      rw [← h1, ← h2] at hst
      linarith
    have hint_lhs : MeasureTheory.IntegrableOn
        (fun t : ℝ => (F ((2 : ℝ) ^ j) - 130000 * (Real.log (U + 4)) ^ 3) / t ^ 2)
        (Set.Icc ((2 : ℝ) ^ j) U) := by
      have hc : ContinuousOn
          (fun t : ℝ => (F ((2 : ℝ) ^ j) - 130000 * (Real.log (U + 4)) ^ 3) / t ^ 2)
          (Set.Icc ((2 : ℝ) ^ j) U) :=
        continuousOn_const.div (continuousOn_pow 2)
          (fun t ht => pow_ne_zero 2 (by linarith [ht.1, show (0 : ℝ) < (2 : ℝ) ^ j by positivity]))
      exact hc.integrableOn_Icc
    have hint_le := MeasureTheory.setIntegral_mono_on hint_lhs (hint_all j hj) measurableSet_Icc hpt
    have hcalc : (∫ t in Set.Icc ((2 : ℝ) ^ j) U,
        (F ((2 : ℝ) ^ j) - 130000 * (Real.log (U + 4)) ^ 3) / t ^ 2) =
        (F ((2 : ℝ) ^ j) - 130000 * (Real.log (U + 4)) ^ 3) * (1 / (2 * (2 : ℝ) ^ j)) := by
      have hrew : (fun t : ℝ => (F ((2 : ℝ) ^ j) - 130000 * (Real.log (U + 4)) ^ 3) / t ^ 2) =
          fun t => (F ((2 : ℝ) ^ j) - 130000 * (Real.log (U + 4)) ^ 3) * (1 / t ^ 2) := by
        funext t; ring
      rw [hrew, MeasureTheory.integral_const_mul, hUeq, Pc01Proof.integral_inv_sq_Icc (by positivity)]
    rw [hcalc] at hint_le
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hmul := mul_le_mul_of_nonneg_left hint_le (show (0 : ℝ) ≤ 2 by norm_num)
    have hsimp : 2 * ((F ((2 : ℝ) ^ j) - 130000 * (Real.log (U + 4)) ^ 3) *
        (1 / (2 * (2 : ℝ) ^ j))) =
        F ((2 : ℝ) ^ j) / (2 : ℝ) ^ j -
        130000 * (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 / (2 : ℝ) ^ j := by
      rw [hUeq]
      field_simp [h2pos.ne']
    change F ((2 : ℝ) ^ j) / (2 : ℝ) ^ j ≤
      2 * (∫ t in Set.Icc ((2 : ℝ) ^ j) U, F t / t ^ 2) +
      130000 * (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 / (2 : ℝ) ^ j
    linarith
  have hE_le : E ≤ 2 * I + 60000000 := by
    calc
      E = ∑ j ∈ M, F ((2 : ℝ) ^ j) / (2 : ℝ) ^ j := rfl
      _ ≤ ∑ j ∈ M, (2 * (∫ t in Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)), F t / t ^ 2) +
            130000 * (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 / (2 : ℝ) ^ j) :=
          Finset.sum_le_sum hE_block
      _ = 2 * I + 130000 * ∑ j ∈ M, (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 / (2 : ℝ) ^ j := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 * I + 130000 * 400 := by
          linarith [Pc01Proof.log_cube_div_two_pow_sum_le M]
      _ ≤ 2 * I + 60000000 := by norm_num
  have hI_block : ∀ j ∈ M,
      (∫ t in Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)), F t / t ^ 2) ≤
        F ((2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1) +
        130000 * (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 / (2 : ℝ) ^ j := by
    intro j hj
    let U : ℝ := (2 : ℝ) ^ (j + 1)
    have hU3 : 3 ≤ U := hM_ge3 j hj
    have hU2x : U ≤ 2 * x := hM_lt2x j hj
    have hUeq : U = 2 * (2 : ℝ) ^ j := by dsimp only [U]; rw [pow_succ]; ring
    have hΓU := hF_full_sub (by linarith) hU2x
    have hpt : ∀ t ∈ Set.Icc ((2 : ℝ) ^ j) U,
        F t / t ^ 2 ≤ (F U + 130000 * (Real.log (U + 4)) ^ 3) / t ^ 2 := by
      intro t ht
      have hpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      apply div_le_div_of_nonneg_right _ (sq_nonneg t)
      have hst := Pc01Proof.F_step_bound hRH (x := x) hU3 hpos ht.2 le_rfl hΓU
      have hF_eq : ∀ s ≤ U,
          ((Γ.filter (fun y => y ≤ U)).filter (fun y => y ≤ s)) = Γ.filter (fun y => y ≤ s) := by
        intro s hs
        ext y
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hy, _⟩, hys⟩ => ⟨hy, hys⟩, fun ⟨hy, hys⟩ => ⟨⟨hy, hys.trans hs⟩, hys⟩⟩
      have h1 : F t =
          ∑ y ∈ (Γ.filter (fun y => y ≤ U)).filter (fun y => y ≤ t),
            ∑ z ∈ (Γ.filter (fun y => y ≤ U)).filter (fun y => y ≤ t),
              ((Pc01Proof.mult y * Pc01Proof.mult z : ℕ) : ℝ) *
                (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x) := by
        rw [hF_eq t ht.2]
      have h2 : F U =
          ∑ y ∈ (Γ.filter (fun y => y ≤ U)).filter (fun y => y ≤ U),
            ∑ z ∈ (Γ.filter (fun y => y ≤ U)).filter (fun y => y ≤ U),
              ((Pc01Proof.mult y * Pc01Proof.mult z : ℕ) : ℝ) *
                (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x) := by
        rw [hF_eq U le_rfl]
      dsimp only at hst
      rw [← h1, ← h2] at hst
      exact hst
    have hint_rhs : MeasureTheory.IntegrableOn
        (fun t : ℝ => (F U + 130000 * (Real.log (U + 4)) ^ 3) / t ^ 2)
        (Set.Icc ((2 : ℝ) ^ j) U) := by
      have hc : ContinuousOn
          (fun t : ℝ => (F U + 130000 * (Real.log (U + 4)) ^ 3) / t ^ 2)
          (Set.Icc ((2 : ℝ) ^ j) U) :=
        continuousOn_const.div (continuousOn_pow 2)
          (fun t ht => pow_ne_zero 2 (by linarith [ht.1, show (0 : ℝ) < (2 : ℝ) ^ j by positivity]))
      exact hc.integrableOn_Icc
    have hint_le := MeasureTheory.setIntegral_mono_on (hint_all j hj) hint_rhs measurableSet_Icc hpt
    have hcalc : (∫ t in Set.Icc ((2 : ℝ) ^ j) U,
        (F U + 130000 * (Real.log (U + 4)) ^ 3) / t ^ 2) =
        (F U + 130000 * (Real.log (U + 4)) ^ 3) * (1 / (2 * (2 : ℝ) ^ j)) := by
      have hrew : (fun t : ℝ => (F U + 130000 * (Real.log (U + 4)) ^ 3) / t ^ 2) =
          fun t => (F U + 130000 * (Real.log (U + 4)) ^ 3) * (1 / t ^ 2) := by
        funext t; ring
      rw [hrew, MeasureTheory.integral_const_mul, hUeq, Pc01Proof.integral_inv_sq_Icc (by positivity)]
    rw [hcalc] at hint_le
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have herr_nn : 0 ≤ 130000 * (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 / (2 : ℝ) ^ j := by
      have hlog_nn : 0 ≤ Real.log (2 * (2 : ℝ) ^ j + 4) := Real.log_nonneg (by linarith)
      positivity
    have hrew2 : (F U + 130000 * (Real.log (U + 4)) ^ 3) * (1 / (2 * (2 : ℝ) ^ j)) =
        F ((2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1) +
        (1 / 2) * (130000 * (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 / (2 : ℝ) ^ j) := by
      dsimp only [U]
      rw [pow_succ]
      field_simp [h2pos.ne']
    rw [hrew2] at hint_le
    linarith
  let M1 := M.filter (fun j => (2 : ℝ) ^ (j + 1) < x)
  let M2 := M.filter (fun j => ¬ ((2 : ℝ) ^ (j + 1) < x))
  have hM1_maps : ∀ j ∈ M1, j + 1 ∈ M := by
    intro j hj
    have ⟨hjM, hjlt⟩ := Finset.mem_filter.mp hj
    have ⟨_, hlow, _⟩ := Finset.mem_filter.mp hjM
    have hlogb : ((j + 1 : ℕ) : ℝ) < Real.logb 2 x := by
      have h1 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hjlt
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    have hfl : j + 1 ≤ ⌊Real.logb 2 x⌋₊ := by
      exact Nat.le_floor hlogb.le
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hfl), ?_, hjlt⟩
    calc
      Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j := hlow
      _ ≤ (2 : ℝ) ^ (j + 1) := by rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ j by positivity]
  have hF_nn : ∀ t : ℝ, 0 ≤ F t := by
    intro t
    have h := Pc01Proof.pair_form_nonneg (Γ.filter (fun y => y ≤ t))
      (fun y => (Pc01Proof.mult y : ℝ)) (Real.log x)
    convert h using 1
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    push_cast; ring
  have hsum_M1 : (∑ j ∈ M1, F ((2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1)) ≤ E := by
    have hinj : Set.InjOn (fun j : ℕ => j + 1) (M1 : Set ℕ) := fun _ _ _ _ h => Nat.succ.inj h
    have hrew : (∑ j ∈ M1, F ((2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1)) =
        ∑ k ∈ M1.image (fun j => j + 1), F ((2 : ℝ) ^ k) / (2 : ℝ) ^ k :=
      (Finset.sum_image (f := fun k => F ((2 : ℝ) ^ k) / (2 : ℝ) ^ k) hinj).symm
    rw [hrew]
    have hsub : M1.image (fun j => j + 1) ⊆ M := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      exact hM1_maps j hj
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
      div_nonneg (hF_nn _) (by positivity)
  have hM2_card : M2.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j1 hj1 j2 hj2 => ?_
    have ⟨hj1M, hge1⟩ := Finset.mem_filter.mp hj1
    have ⟨hj2M, hge2⟩ := Finset.mem_filter.mp hj2
    have hlt1 := (Finset.mem_filter.mp hj1M).2.2
    have hlt2 := (Finset.mem_filter.mp hj2M).2.2
    have hge1' : x ≤ (2 : ℝ) ^ (j1 + 1) := le_of_not_gt hge1
    have hge2' : x ≤ (2 : ℝ) ^ (j2 + 1) := le_of_not_gt hge2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hpow : (2 : ℝ) ^ (j1 + 1) ≤ (2 : ℝ) ^ j2 :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt h12)
      linarith
    · have hpow : (2 : ℝ) ^ (j2 + 1) ≤ (2 : ℝ) ^ j1 :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt h21)
      linarith
  have hM2_term : ∀ j ∈ M2, F ((2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1) ≤
      40000 * (Real.log x) ^ 2 := by
    intro j hj
    have hjM := (Finset.mem_filter.mp hj).1
    let T : ℝ := (2 : ℝ) ^ (j + 1)
    have hT3 : 3 ≤ T := hM_ge3 j hjM
    have hT2x : T ≤ 2 * x := hM_lt2x j hjM
    have htop := Pc01Proof.F_top_bound hRH (x := x) hT3 (hF_full_sub (by linarith) hT2x)
    have hlog_le : Real.log (T + 4) ≤ 2 * Real.log x := by
      calc
        Real.log (T + 4) ≤ Real.log (x ^ 2) := by
          apply Real.log_le_log (by linarith)
          nlinarith
        _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
    have hlog_nn : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
    have hsq : (Real.log (T + 4)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
      have := pow_le_pow_left₀ hlog_nn hlog_le 2
      linarith
    change F T / T ≤ 40000 * (Real.log x) ^ 2
    have htop' : F T / T ≤ 10000 * (Real.log (T + 4)) ^ 2 := htop
    linarith
  have hsum_M2 : (∑ j ∈ M2, F ((2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1)) ≤
      40000 * (Real.log x) ^ 2 := by
    calc
      ∑ j ∈ M2, F ((2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1)
        ≤ ∑ _j ∈ M2, 40000 * (Real.log x) ^ 2 := Finset.sum_le_sum hM2_term
      _ = (M2.card : ℝ) * (40000 * (Real.log x) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (40000 * (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hM2_card) (by positivity)
      _ = 40000 * (Real.log x) ^ 2 := one_mul _
  have hI_le : I ≤ E + 60000000 * (Real.log x) ^ 2 := by
    have hsplitM : (∑ j ∈ M, F ((2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1)) =
        (∑ j ∈ M1, F ((2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1)) +
        (∑ j ∈ M2, F ((2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1)) :=
      (Finset.sum_filter_add_sum_filter_not M (fun j => (2 : ℝ) ^ (j + 1) < x) _).symm
    have hlogx_sq : 1 ≤ (Real.log x) ^ 2 := by nlinarith
    calc
      I = ∑ j ∈ M, ∫ t in Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)), F t / t ^ 2 := rfl
      _ ≤ ∑ j ∈ M, (F ((2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1) +
            130000 * (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 / (2 : ℝ) ^ j) :=
          Finset.sum_le_sum hI_block
      _ = (∑ j ∈ M, F ((2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1)) +
          130000 * ∑ j ∈ M, (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 / (2 : ℝ) ^ j := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (E + 40000 * (Real.log x) ^ 2) + 130000 * 400 := by
          rw [hsplitM]
          linarith [hsum_M1, hsum_M2, Pc01Proof.log_cube_div_two_pow_sum_le M]
      _ ≤ E + 60000000 * (Real.log x) ^ 2 := by nlinarith
  exact ⟨hint_all, hE_le, hI_le⟩
