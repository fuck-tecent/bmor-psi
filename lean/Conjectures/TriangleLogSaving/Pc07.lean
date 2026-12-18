import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.Q08
import Conjectures.TriangleLogSaving.Pc01
import Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
import Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper

namespace Conjectures.TriangleLogSaving.Pc07Proof

open MeasureTheory Set Finset Filter AnalyticNumberTheory.RiemannZeta
open scoped Topology
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper

noncomputable section

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun t => ∑ i ∈ s, f i t) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd : Integrable (fun t => f a t + ∑ i ∈ s, f i t) := ha_int.add hs_int
    simpa only [Finset.sum_insert ha] using hadd

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ t, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun t => ∑ i ∈ s, f i t) :=
      integrable_finset_sum_real s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add ha_int hs_int, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

def mult (y : ℝ) : ℕ :=
  analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)

def full (I : Set ℝ) (Γ : Finset ℝ) : Prop :=
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y

def Fset (x : ℝ) (S : Finset ℝ) : ℝ :=
  ∑ y ∈ S, ∑ z ∈ S,
    ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)

lemma mult_eq_ord (y : ℝ) : mult y = AM110Seed.ord y := rfl

lemma full_eq {I : Set ℝ} {Γ1 Γ2 : Finset ℝ} (h1 : full I Γ1) (h2 : full I Γ2) : Γ1 = Γ2 := by
  ext y
  rw [h1 y, h2 y]

lemma full_filter_le {U t : ℝ} {Γ : Finset ℝ}
    (hΓ : full (Set.Ioc 0 U) Γ) (ht : t ≤ U) :
    full (Set.Ioc 0 t) (Γ.filter (fun y => y ≤ t)) := by
  intro y
  simp only [Finset.mem_filter, hΓ y, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨h0, _⟩, hm⟩, hle⟩
    exact ⟨⟨h0, hle⟩, hm⟩
  · rintro ⟨⟨h0, hle⟩, hm⟩
    exact ⟨⟨⟨h0, hle.trans ht⟩, hm⟩, hle⟩

lemma full_filter_dyad {U t : ℝ} {Γ : Finset ℝ}
    (hΓ : full (Set.Ioc 0 U) Γ) (_ht0 : 0 ≤ t) (htU : t ≤ U) :
    full (Set.Ioc (t / 2) t) (Γ.filter (fun y => t / 2 < y ∧ y ≤ t)) := by
  intro y
  simp only [Finset.mem_filter, hΓ y, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨_, hm⟩, hlo, hhi⟩
    exact ⟨⟨hlo, hhi⟩, hm⟩
  · rintro ⟨⟨hlo, hhi⟩, hm⟩
    exact ⟨⟨⟨by linarith, hhi.trans htU⟩, hm⟩, hlo, hhi⟩

private lemma integrable_exp_neg_two_abs :
    Integrable (fun t : ℝ => Real.exp (-2 * |t|)) := by
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (-2 * |t|)) (Ioi (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).congr_fun ?_ measurableSet_Ioi
    intro t ht
    simp only [abs_of_pos (Set.mem_Ioi.mp ht)]
  have hneg : IntegrableOn (fun t : ℝ => Real.exp (-2 * |t|)) (Iio (0 : ℝ)) := by
    have h : IntegrableOn (fun t : ℝ => Real.exp (-2 * |-t|)) (Iio (0 : ℝ)) := by
      simpa only [Set.neg_Ioi, neg_zero] using hpos.comp_neg
    exact h.congr_fun (fun t _ => by simp only [abs_neg]) measurableSet_Iio
  have hiic : IntegrableOn (fun t : ℝ => Real.exp (-2 * |t|)) (Ioi (0 : ℝ))ᶜ := by
    rw [Set.compl_Ioi, integrableOn_Iic_iff_integrableOn_Iio]
    exact hneg
  rw [← integrableOn_univ, ← Set.union_compl_self (Ioi (0 : ℝ))]
  exact integrableOn_union.mpr ⟨hpos, hiic⟩

private lemma integrable_exp_cos (L d : ℝ) :
    Integrable (fun t : ℝ => Real.exp (-2 * |t - L|) * Real.cos (d * t)) := by
  have hshift : Integrable (fun t : ℝ => Real.exp (-2 * |t - L|)) :=
    integrable_exp_neg_two_abs.comp_sub_right L
  have hcont : Continuous (fun t : ℝ => Real.exp (-2 * |t - L|) * Real.cos (d * t)) := by
    fun_prop
  refine hshift.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

private lemma integral_exp_abs_sin_zero (d : ℝ) :
    (∫ t : ℝ, Real.exp (-2 * |t|) * Real.sin (d * t)) = 0 := by
  let g : ℝ → ℝ := fun t => Real.exp (-2 * |t|) * Real.sin (d * t)
  have hg_odd : ∀ t, g (-t) = -g t := fun t => by
    dsimp only [g]; rw [abs_neg, mul_neg, Real.sin_neg, mul_neg]
  have hg_int : Integrable g := by
    have hcont : Continuous g := by unfold g; fun_prop
    refine integrable_exp_neg_two_abs.mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  rw [← integral_add_compl measurableSet_Ioi hg_int, Set.compl_Ioi]
  have hneg_eq : (∫ t in Iic (0 : ℝ), g t) = -(∫ t in Ioi (0 : ℝ), g t) := by
    have h := integral_comp_neg_Ioi (f := g) (c := (0 : ℝ))
    simp only [neg_zero, hg_odd, MeasureTheory.integral_neg] at h
    linarith
  linarith

private lemma kernel_cos_eq_integral (L d : ℝ) :
    (4 / (4 + d ^ 2)) * Real.cos (d * L) =
      ∫ t : ℝ, Real.exp (-2 * |t - L|) * Real.cos (d * t) := by
  have hshift : (∫ t : ℝ, Real.exp (-2 * |t - L|) * Real.cos (d * t)) =
      ∫ u : ℝ, Real.exp (-2 * |u|) * Real.cos (d * (u + L)) := by
    have h := integral_add_right_eq_self (μ := volume)
      (fun t : ℝ => Real.exp (-2 * |t - L|) * Real.cos (d * t)) L
    simpa only [add_sub_cancel_right] using h.symm
  rw [hshift]
  have hsplit : (fun u : ℝ => Real.exp (-2 * |u|) * Real.cos (d * (u + L))) =
      fun u : ℝ =>
        Real.cos (d * L) * (Real.exp (-2 * |u|) * Real.cos (d * u)) -
        Real.sin (d * L) * (Real.exp (-2 * |u|) * Real.sin (d * u)) := by
    funext u
    rw [mul_add, Real.cos_add]
    ring
  rw [hsplit]
  have hint_c : Integrable (fun u : ℝ => Real.exp (-2 * |u|) * Real.cos (d * u)) := by
    simpa only [sub_zero] using integrable_exp_cos 0 d
  have hint_s : Integrable (fun u : ℝ => Real.exp (-2 * |u|) * Real.sin (d * u)) := by
    have hcont : Continuous (fun u : ℝ => Real.exp (-2 * |u|) * Real.sin (d * u)) := by fun_prop
    refine integrable_exp_neg_two_abs.mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  rw [MeasureTheory.integral_sub (hint_c.const_mul _) (hint_s.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_exp_abs_sin_zero, mul_zero, sub_zero]
  have hcos := integral_exp_abs_cos (by norm_num : (0 : ℝ) < 2) d
  have hnum : (2 * (2 : ℝ)) / ((2 : ℝ) ^ 2 + d ^ 2) = 4 / (4 + d ^ 2) := by norm_num
  rw [hcos, hnum]
  ring

lemma Fset_nonneg (x : ℝ) (S : Finset ℝ) : 0 ≤ Fset x S := by
  set L : ℝ := Real.log x
  have hrew : Fset x S =
      ∫ t : ℝ, ∑ y ∈ S, ∑ z ∈ S,
        ((mult y * mult z : ℕ) : ℝ) * (Real.exp (-2 * |t - L|) * Real.cos ((y - z) * t)) := by
    unfold Fset
    rw [integral_finset_sum_real]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_finset_sum_real]
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [MeasureTheory.integral_const_mul, ← kernel_cos_eq_integral L (y - z)]
        ring
      · intro z _
        exact (integrable_exp_cos L (y - z)).const_mul _
    · intro y _
      exact integrable_finset_sum_real S _ fun z _ => (integrable_exp_cos L (y - z)).const_mul _
  rw [hrew]
  refine MeasureTheory.integral_nonneg fun t => ?_
  have hsq : (∑ y ∈ S, ∑ z ∈ S,
      ((mult y * mult z : ℕ) : ℝ) * (Real.exp (-2 * |t - L|) * Real.cos ((y - z) * t))) =
      Real.exp (-2 * |t - L|) *
        ((∑ y ∈ S, (mult y : ℝ) * Real.cos (y * t)) ^ 2 +
         (∑ y ∈ S, (mult y : ℝ) * Real.sin (y * t)) ^ 2) := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [sub_mul, Real.cos_sub]
    push_cast
    ring
  rw [hsq]
  positivity

lemma Fset_union_disjoint (x : ℝ) {A B : Finset ℝ} (hAB : Disjoint A B) :
    Fset x (A ∪ B) = Fset x A + Fset x B +
      2 * ∑ y ∈ A, ∑ z ∈ B, ((mult y * mult z : ℕ) : ℝ) *
        (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x) := by
  unfold Fset
  rw [Finset.sum_union hAB]
  have hA : (∑ y ∈ A, ∑ z ∈ A ∪ B,
      ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) =
      (∑ y ∈ A, ∑ z ∈ A,
        ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) +
      (∑ y ∈ A, ∑ z ∈ B,
        ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_union hAB
  have hB : (∑ y ∈ B, ∑ z ∈ A ∪ B,
      ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) =
      (∑ y ∈ B, ∑ z ∈ A,
        ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) +
      (∑ y ∈ B, ∑ z ∈ B,
        ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_union hAB
  have hsym : (∑ y ∈ B, ∑ z ∈ A,
      ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) =
      ∑ y ∈ A, ∑ z ∈ B,
        ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    have h1 : (z - y) ^ 2 = (y - z) ^ 2 := by ring
    have h2 : Real.cos ((z - y) * Real.log x) = Real.cos ((y - z) * Real.log x) := by
      rw [show (z - y) * Real.log x = -((y - z) * Real.log x) by ring, Real.cos_neg]
    rw [h1, h2, mul_comm (mult z) (mult y)]
  rw [hA, hB, hsym]
  ring

lemma harmonic_sum_le (K : ℕ) :
    (∑ m ∈ Finset.range (K + 1), (1 : ℝ) / (1 + (m : ℝ))) ≤ 1 + Real.log ((K : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hpos1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
    rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
    have hstep : (1 : ℝ) / (1 + ((K + 1 : ℕ) : ℝ)) ≤
        Real.log (((K + 1 : ℕ) : ℝ) + 1) - Real.log ((K : ℝ) + 1) := by
      have hcast1 : ((K + 1 : ℕ) : ℝ) + 1 = (K : ℝ) + 2 := by push_cast; ring
      have hcast2 : (1 : ℝ) + ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 2 := by push_cast; ring
      rw [hcast1, hcast2]
      have hdiv : ((K : ℝ) + 1) / ((K : ℝ) + 2) - 1 = -(1 / ((K : ℝ) + 2)) := by
        field_simp [hpos2.ne']
        ring
      linarith
    linarith

lemma cross_sum_bound (hRH : RiemannHypothesis) :
    ∃ Cc : ℝ, 0 < Cc ∧ ∀ (T U : ℝ) (Γ : Finset ℝ),
      2 ≤ T → T ≤ U → full (Set.Ioc 0 U) Γ →
      let A := Γ.filter (fun y => y ≤ T)
      let B := Γ.filter (fun y => T < y ∧ y ≤ U)
      (∑ y ∈ A, ∑ z ∈ B, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
        Cc * (Real.log (U + 3)) ^ 3 := by
  obtain ⟨Z, _⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨Cin, hCin, hin_gt⟩ := in_cauchy_outside_pointwise Z hRH
  obtain ⟨Cu, hCu, hunit⟩ := unitBlock_card_le Z hRH
  refine ⟨4 * Cin * Cu, by positivity, fun T U Γ hT hTU hΓ => ?_⟩
  intro A B
  have hA_full : ∀ y, y ∈ A ↔ y ∈ Set.Ioc 0 T ∧ 0 < AM110Seed.ord y :=
    full_filter_le hΓ hTU
  have hΓ_ord : ∀ y, y ∈ Γ ↔ y ∈ Set.Ioc 0 U ∧ 0 < AM110Seed.ord y := hΓ
  have hlogU_ge1 : (1 : ℝ) ≤ Real.log (U + 3) := by
    have h3 : (3 : ℝ) ≤ U + 3 := by linarith
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3]
  have hlogTU : Real.log (T + 3) ≤ Real.log (U + 3) :=
    Real.log_le_log (by linarith) (by linarith)
  have hinner : ∀ z ∈ B,
      (∑ y ∈ A, (mult y : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
        Cin * Real.log (U + 3) / (1 + (z - T)) := by
    intro z hz
    have hzT : T < z := (Finset.mem_filter.mp hz).2.1
    have hpos_eq := posNum_sum_eq_full Z hRH hA_full (fun y => (4 : ℝ) / (4 + (y - z) ^ 2))
    have hsmul : (∑ y ∈ A, AM110Seed.ord y • ((4 : ℝ) / (4 + (y - z) ^ 2))) =
        ∑ y ∈ A, (mult y : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [nsmul_eq_mul, mult_eq_ord]
    rw [← hsmul, ← hpos_eq]
    have hle := (hin_gt T hT).2 z hzT
    refine hle.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogTU hCin.le) (by linarith)
  have hswap : (∑ y ∈ A, ∑ z ∈ B, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
      Cin * Real.log (U + 3) * ∑ z ∈ B, (mult z : ℝ) / (1 + (z - T)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    have hfac : (∑ y ∈ A, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) =
        (mult z : ℝ) * ∑ y ∈ A, (mult y : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      push_cast; ring
    rw [hfac]
    have h1 := mul_le_mul_of_nonneg_left (hinner z hz) (Nat.cast_nonneg (mult z))
    linarith [show Cin * Real.log (U + 3) * ((mult z : ℝ) / (1 + (z - T))) =
      (mult z : ℝ) * (Cin * Real.log (U + 3) / (1 + (z - T))) by ring]
  let fB : ℝ → ℝ := fun z => if T < z then (1 : ℝ) / (1 + (z - T)) else 0
  have hB_eq : (∑ z ∈ B, (mult z : ℝ) / (1 + (z - T))) =
      ∑ n ∈ (posNum Z U).filter (fun n => T < (Z.zero n).im),
        (1 : ℝ) / (1 + ((Z.zero n).im - T)) := by
    have h1 : (∑ z ∈ B, (mult z : ℝ) / (1 + (z - T))) = ∑ z ∈ Γ, (mult z : ℝ) * fB z := by
      have hBsub : B = Γ.filter (fun z => T < z) := by
        ext z
        simp only [B, Finset.mem_filter]
        constructor
        · rintro ⟨hz, h1, _⟩; exact ⟨hz, h1⟩
        · rintro ⟨hz, h1⟩; exact ⟨hz, h1, ((hΓ z).mp hz).1.2⟩
      rw [hBsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [fB]
      split_ifs <;> ring
    rw [h1]
    have hpos_eq := posNum_sum_eq_full Z hRH hΓ_ord fB
    have hsmul : (∑ z ∈ Γ, AM110Seed.ord z • fB z) = ∑ z ∈ Γ, (mult z : ℝ) * fB z := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [nsmul_eq_mul, mult_eq_ord]
    rw [← hsmul, ← hpos_eq, Finset.sum_filter]
  set P : Finset ℕ := (posNum Z U).filter (fun n => T < (Z.zero n).im)
  set K : ℕ := ⌊U - T⌋₊
  have hmaps : ∀ n ∈ P, ⌊(Z.zero n).im - T⌋₊ ∈ Finset.range (K + 1) := by
    intro n hn
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hmem := Finset.mem_filter.mp hn
    have hleU : (Z.zero n).im ≤ U := ((mem_posNum_iff Z U n).mp hmem.1).2
    exact Nat.floor_mono (by linarith)
  have hP_le : (∑ n ∈ P, (1 : ℝ) / (1 + ((Z.zero n).im - T))) ≤
      (2 * Cu * Real.log (U + 3)) * (∑ m ∈ Finset.range (K + 1), (1 : ℝ) / (1 + (m : ℝ))) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hm_le_UT : (m : ℝ) ≤ U - T :=
      (Nat.cast_le.mpr hmK).trans (Nat.floor_le (by linarith))
    set Pm : Finset ℕ := P.filter (fun n => ⌊(Z.zero n).im - T⌋₊ = m)
    have hterm : ∀ n ∈ Pm,
        (1 : ℝ) / (1 + ((Z.zero n).im - T)) ≤ (1 : ℝ) / (1 + (m : ℝ)) := by
      intro n hn
      have hmn := (Finset.mem_filter.mp hn).2
      have hTlt : T < (Z.zero n).im := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
      have hmle : (m : ℝ) ≤ (Z.zero n).im - T := by
        rw [← hmn]
        exact Nat.floor_le (by linarith)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hsum_le : (∑ n ∈ Pm, (1 : ℝ) / (1 + ((Z.zero n).im - T))) ≤
        (Pm.card : ℝ) * ((1 : ℝ) / (1 + (m : ℝ))) := by
      calc
        ∑ n ∈ Pm, (1 : ℝ) / (1 + ((Z.zero n).im - T))
          ≤ ∑ _n ∈ Pm, (1 : ℝ) / (1 + (m : ℝ)) := Finset.sum_le_sum hterm
        _ = (Pm.card : ℝ) * ((1 : ℝ) / (1 + (m : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    set q : ℤ := ⌊T + (m : ℝ)⌋
    have hq_nn : (0 : ℤ) ≤ q := Int.floor_nonneg.mpr (by positivity)
    have hq_le : (q : ℝ) ≤ T + (m : ℝ) := Int.floor_le (T + (m : ℝ))
    have hlt_q1 : T + (m : ℝ) < (q : ℝ) + 1 := Int.lt_floor_add_one (T + (m : ℝ))
    have hsub : Pm ⊆ unitBlock Z q ∪ unitBlock Z (q + 1) := by
      intro n hn
      have hmn := (Finset.mem_filter.mp hn).2
      have hTlt : T < (Z.zero n).im := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
      have hlo : T + (m : ℝ) ≤ (Z.zero n).im := by
        have := Nat.floor_le (show 0 ≤ (Z.zero n).im - T by linarith)
        rw [hmn] at this
        linarith
      have hhi : (Z.zero n).im < T + (m : ℝ) + 1 := by
        have := Nat.lt_floor_add_one ((Z.zero n).im - T)
        rw [hmn] at this
        linarith
      rw [Finset.mem_union, mem_unitBlock_iff, mem_unitBlock_iff]
      by_cases hlt : (Z.zero n).im < (q : ℝ) + 1
      · left; exact ⟨by linarith, hlt⟩
      · right
        push Not at hlt
        refine ⟨by push_cast; linarith, ?_⟩
        push_cast
        linarith
    have hcard_le : (Pm.card : ℝ) ≤ 2 * Cu * Real.log (U + 3) := by
      have hc1 : Pm.card ≤ (unitBlock Z q).card + (unitBlock Z (q + 1)).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hc2 : (Pm.card : ℝ) ≤ ((unitBlock Z q).card : ℝ) + ((unitBlock Z (q + 1)).card : ℝ) := by
        exact_mod_cast hc1
      have hu1 := hunit q
      have hu2 := hunit (q + 1)
      have hq_abs : |(q : ℝ)| + 2 ≤ U + 3 := by
        rw [abs_of_nonneg (Int.cast_nonneg hq_nn)]
        linarith
      have hq1_abs : |((q + 1 : ℤ) : ℝ)| + 2 ≤ U + 3 := by
        have hq1_nn : (0 : ℝ) ≤ ((q + 1 : ℤ) : ℝ) := by
          push_cast; linarith [Int.cast_nonneg (R := ℝ) hq_nn]
        rw [abs_of_nonneg hq1_nn]
        push_cast
        linarith
      have hl1 : Real.log (|(q : ℝ)| + 2) ≤ Real.log (U + 3) :=
        Real.log_le_log (by positivity) hq_abs
      have hl2 : Real.log (|((q + 1 : ℤ) : ℝ)| + 2) ≤ Real.log (U + 3) :=
        Real.log_le_log (by positivity) hq1_abs
      nlinarith
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
  have hharm : (∑ m ∈ Finset.range (K + 1), (1 : ℝ) / (1 + (m : ℝ))) ≤ 2 * Real.log (U + 3) := by
    have h1 := harmonic_sum_le K
    have hK_le : (K : ℝ) + 1 ≤ U + 3 := by
      have := Nat.floor_le (show 0 ≤ U - T by linarith)
      change (K : ℝ) ≤ U - T at this
      linarith
    have h2 : Real.log ((K : ℝ) + 1) ≤ Real.log (U + 3) :=
      Real.log_le_log (by positivity) hK_le
    linarith
  have hB_bound : (∑ z ∈ B, (mult z : ℝ) / (1 + (z - T))) ≤ 4 * Cu * (Real.log (U + 3)) ^ 2 := by
    rw [hB_eq]
    have h1 := hP_le.trans (mul_le_mul_of_nonneg_left hharm (by positivity))
    linarith [show 2 * Cu * Real.log (U + 3) * (2 * Real.log (U + 3)) =
      4 * Cu * (Real.log (U + 3)) ^ 2 by ring]
  have hfin := hswap.trans (mul_le_mul_of_nonneg_left hB_bound (by positivity))
  linarith [show Cin * Real.log (U + 3) * (4 * Cu * (Real.log (U + 3)) ^ 2) =
    4 * Cin * Cu * (Real.log (U + 3)) ^ 3 by ring]

lemma cross_cos_abs_le (x : ℝ) (A B : Finset ℝ) :
    |∑ y ∈ A, ∑ z ∈ B, ((mult y * mult z : ℕ) : ℝ) *
      (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)| ≤
      ∑ y ∈ A, ∑ z ∈ B, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

lemma log_ge_two_of_ge_sixteen {x : ℝ} (hx : 16 ≤ x) : 2 ≤ Real.log x := by
  have he2 : Real.exp 2 ≤ 16 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have he1 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  have h2 : (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
  rw [h2]
  exact Real.log_le_log (Real.exp_pos 2) (he2.trans hx)

lemma log_add_three_le_two_log {x : ℝ} (hx : 16 ≤ x) :
    Real.log (x + 3) ≤ 2 * Real.log x := by
  calc
    Real.log (x + 3) ≤ Real.log (x ^ 2) :=
      Real.log_le_log (by linarith) (by nlinarith)
    _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num

lemma log_two_mul_le_two_log {x : ℝ} (hx : 16 ≤ x) :
    Real.log (2 * x) ≤ 2 * Real.log x := by
  calc
    Real.log (2 * x) ≤ Real.log (x ^ 2) :=
      Real.log_le_log (by linarith) (by nlinarith)
    _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num

lemma F_dyad_le_cum_add {Cc : ℝ} (hCc_nn : 0 ≤ Cc)
    (hCc : ∀ (T U : ℝ) (Γ : Finset ℝ), 2 ≤ T → T ≤ U → full (Set.Ioc 0 U) Γ →
      let A := Γ.filter (fun y => y ≤ T)
      let B := Γ.filter (fun y => T < y ∧ y ≤ U)
      (∑ y ∈ A, ∑ z ∈ B, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
        Cc * (Real.log (U + 3)) ^ 3)
    {x U t : ℝ} {Γ : Finset ℝ} (ht4 : 4 ≤ t) (htU : t ≤ U) (hΓ : full (Set.Ioc 0 U) Γ) :
    Fset x (Γ.filter (fun y => t / 2 < y ∧ y ≤ t)) ≤
      Fset x (Γ.filter (fun y => y ≤ t)) + 2 * Cc * (Real.log (t + 3)) ^ 3 := by
  set Γt : Finset ℝ := Γ.filter (fun y => y ≤ t)
  set A : Finset ℝ := Γt.filter (fun y => y ≤ t / 2)
  set B : Finset ℝ := Γt.filter (fun y => t / 2 < y ∧ y ≤ t)
  have hΓt_full : full (Set.Ioc 0 t) Γt := full_filter_le hΓ htU
  have hB_eq : B = Γ.filter (fun y => t / 2 < y ∧ y ≤ t) := by
    ext y
    simp only [B, Γt, Finset.mem_filter]
    tauto
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    have h1 := (Finset.mem_filter.mp hyA).2
    have h2 := (Finset.mem_filter.mp hyB).2.1
    linarith
  have hAB_union : A ∪ B = Γt := by
    ext y
    simp only [Finset.mem_union, A, B, Finset.mem_filter]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · intro hy
      by_cases hle : y ≤ t / 2
      · left; exact ⟨hy, hle⟩
      · right
        push Not at hle
        exact ⟨hy, hle, (Finset.mem_filter.mp hy).2⟩
  have hunion := Fset_union_disjoint x hAB_disj
  rw [hAB_union, hB_eq] at hunion
  have hAnn : 0 ≤ Fset x A := Fset_nonneg x A
  have hcross1 := cross_cos_abs_le x A B
  rw [hB_eq] at hcross1
  have hcross2 := hCc (t / 2) t Γt (by linarith) (by linarith) hΓt_full
  change (∑ y ∈ A, ∑ z ∈ B, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
    Cc * (Real.log (t + 3)) ^ 3 at hcross2
  rw [hB_eq] at hcross2
  have habs := abs_le.mp (hcross1.trans hcross2)
  have _ := hCc_nn
  linarith

lemma F_cum_le_half_add_dyad {Cc : ℝ} (hCc_nn : 0 ≤ Cc)
    (hCc : ∀ (T U : ℝ) (Γ : Finset ℝ), 2 ≤ T → T ≤ U → full (Set.Ioc 0 U) Γ →
      let A := Γ.filter (fun y => y ≤ T)
      let B := Γ.filter (fun y => T < y ∧ y ≤ U)
      (∑ y ∈ A, ∑ z ∈ B, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
        Cc * (Real.log (U + 3)) ^ 3)
    {x U t : ℝ} {Γ : Finset ℝ} (ht4 : 4 ≤ t) (htU : t ≤ U) (hΓ : full (Set.Ioc 0 U) Γ) :
    Fset x (Γ.filter (fun y => y ≤ t)) ≤
      Fset x (Γ.filter (fun y => y ≤ t / 2)) +
      Fset x (Γ.filter (fun y => t / 2 < y ∧ y ≤ t)) +
      2 * Cc * (Real.log (U + 3)) ^ 3 := by
  set Γt : Finset ℝ := Γ.filter (fun y => y ≤ t)
  set A : Finset ℝ := Γt.filter (fun y => y ≤ t / 2)
  set B : Finset ℝ := Γt.filter (fun y => t / 2 < y ∧ y ≤ t)
  have hΓt_full : full (Set.Ioc 0 t) Γt := full_filter_le hΓ htU
  have hA_eq : A = Γ.filter (fun y => y ≤ t / 2) := by
    ext y
    simp only [A, Γt, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hy, _⟩, h2⟩; exact ⟨hy, h2⟩
    · rintro ⟨hy, h2⟩; exact ⟨⟨hy, by linarith⟩, h2⟩
  have hB_eq : B = Γ.filter (fun y => t / 2 < y ∧ y ≤ t) := by
    ext y
    simp only [B, Γt, Finset.mem_filter]
    tauto
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    have h1 := (Finset.mem_filter.mp hyA).2
    have h2 := (Finset.mem_filter.mp hyB).2.1
    linarith
  have hAB_union : A ∪ B = Γt := by
    ext y
    simp only [Finset.mem_union, A, B, Finset.mem_filter]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · intro hy
      by_cases hle : y ≤ t / 2
      · left; exact ⟨hy, hle⟩
      · right
        push Not at hle
        exact ⟨hy, hle, (Finset.mem_filter.mp hy).2⟩
  have hunion := Fset_union_disjoint x hAB_disj
  rw [hAB_union] at hunion
  have hcross1 := cross_cos_abs_le x A B
  have hcross2 := hCc (t / 2) t Γt (by linarith) (by linarith) hΓt_full
  change (∑ y ∈ A, ∑ z ∈ B, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
    Cc * (Real.log (t + 3)) ^ 3 at hcross2
  have hlog : Real.log (t + 3) ≤ Real.log (U + 3) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_nn : 0 ≤ Real.log (t + 3) := Real.log_nonneg (by linarith)
  have hcube : (Real.log (t + 3)) ^ 3 ≤ (Real.log (U + 3)) ^ 3 :=
    pow_le_pow_left₀ hlog_nn hlog 3
  have habs := (abs_le.mp (hcross1.trans hcross2)).2
  have hstep : Fset x Γt ≤ Fset x A + Fset x B + 2 * Cc * (Real.log (U + 3)) ^ 3 := by
    nlinarith
  rwa [hA_eq, hB_eq] at hstep

private lemma integrableOn_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (A : Set ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    IntegrableOn (fun t => ∑ i ∈ s, f i t) A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hf_a : IntegrableOn (f a) A := hf a (Finset.mem_insert_self a s)
    have hf_s : IntegrableOn (fun t => ∑ i ∈ s, f i t) A :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd : IntegrableOn (fun t => f a t + ∑ i ∈ s, f i t) A := hf_a.add hf_s
    simpa only [Finset.sum_insert ha] using hadd

private lemma setIntegral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (A : Set ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    (∫ t in A, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in A, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : IntegrableOn (f a) A := hf a (Finset.mem_insert_self a s)
    have hf_s : IntegrableOn (fun t => ∑ i ∈ s, f i t) A :=
      integrableOn_finset_sum_aux s f A fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add hf_a hf_s, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma F_div_sq_integrable (Γ : Finset ℝ) (x a b : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t => Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2) (Set.Icc a b) := by
  let c : ℝ → ℝ → ℝ := fun y z =>
    ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
  have heq : (fun t => Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2) = fun t =>
      ∑ y ∈ Γ, ∑ z ∈ Γ, (Set.Ici (max y z)).indicator (fun s => c y z / s ^ 2) t := by
    funext t
    dsimp only [Fset, c]
    rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ≤ t
    · simp only [hy, ↓reduceIte]
      rw [Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z ≤ t
      · simp only [hz, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ici.mpr (max_le hy hz))]
      · simp only [hz, ↓reduceIte, zero_div]
        rw [Set.indicator_of_notMem (by simp [hy, hz])]
    · simp only [hy, ↓reduceIte, zero_div]
      symm
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [Set.indicator_of_notMem (by simp [hy])]
  rw [heq]
  refine integrableOn_finset_sum_aux Γ _ _ fun y _ =>
    integrableOn_finset_sum_aux Γ _ _ fun z _ => ?_
  have hcont : ContinuousOn (fun s : ℝ => c y z / s ^ 2) (Set.Icc a b) :=
    continuousOn_const.div (continuousOn_pow 2) (fun s hs => pow_ne_zero 2 (by linarith [hs.1]))
  exact hcont.integrableOn_Icc.indicator measurableSet_Ici

lemma F_dyad_div_sq_integrable (Γ : Finset ℝ) (x a b : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t => Fset x (Γ.filter (fun y => t / 2 < y ∧ y ≤ t)) / t ^ 2)
      (Set.Icc a b) := by
  let c : ℝ → ℝ → ℝ := fun y z =>
    ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
  have heq : (fun t => Fset x (Γ.filter (fun y => t / 2 < y ∧ y ≤ t)) / t ^ 2) = fun t =>
      ∑ y ∈ Γ, ∑ z ∈ Γ, (Set.Ico (max y z) (2 * min y z)).indicator (fun s => c y z / s ^ 2) t := by
    funext t
    dsimp only [Fset, c]
    rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : t / 2 < y ∧ y ≤ t
    · split_ifs
      rw [Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : t / 2 < z ∧ z ≤ t
      · split_ifs
        have hmem : t ∈ Set.Ico (max y z) (2 * min y z) := by
          refine ⟨max_le hy.2 hz.2, ?_⟩
          have hmin : t / 2 < min y z := lt_min hy.1 hz.1
          linarith
        rw [Set.indicator_of_mem hmem]
      · split_ifs
        rw [zero_div]
        have hnot : t ∉ Set.Ico (max y z) (2 * min y z) := by
          rintro ⟨h1, h2⟩
          apply hz
          exact ⟨by linarith [min_le_right y z], (le_max_right y z).trans h1⟩
        rw [Set.indicator_of_notMem hnot]
    · split_ifs
      rw [zero_div]
      symm
      refine Finset.sum_eq_zero fun z _ => ?_
      have hnot : t ∉ Set.Ico (max y z) (2 * min y z) := by
        rintro ⟨h1, h2⟩
        apply hy
        exact ⟨by linarith [min_le_left y z], (le_max_left y z).trans h1⟩
      rw [Set.indicator_of_notMem hnot]
  rw [heq]
  refine integrableOn_finset_sum_aux Γ _ _ fun y _ =>
    integrableOn_finset_sum_aux Γ _ _ fun z _ => ?_
  have hcont : ContinuousOn (fun s : ℝ => c y z / s ^ 2) (Set.Icc a b) :=
    continuousOn_const.div (continuousOn_pow 2) (fun s hs => pow_ne_zero 2 (by linarith [hs.1]))
  exact hcont.integrableOn_Icc.indicator measurableSet_Ico

lemma integral_inv_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Set.Icc a b, (1 : ℝ) / t) = Real.log (b / a) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    rintro ⟨h1, _⟩
    linarith
  simpa only [one_div] using integral_inv h0

lemma integral_inv_sq_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Set.Icc a b, (1 : ℝ) / t ^ 2) = 1 / a - 1 / b := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => -(1 / s)) ((1 : ℝ) / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htp : 0 < t := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv htp.ne'
    have h2 : HasDerivAt (fun s : ℝ => -(s⁻¹)) (-(-(t ^ 2)⁻¹)) t := h1.neg
    simpa only [one_div, neg_neg] using h2
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t ^ 2) volume a b := by
    have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.uIcc a b) :=
      continuousOn_const.div (continuousOn_pow 2) (fun t ht => by
        rw [Set.uIcc_of_le hab] at ht
        exact pow_ne_zero 2 (by linarith [ht.1]))
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

lemma integral_exp_neg_div_Icc {L p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∫ α in Set.Icc p q, Real.exp (-(L / α)) * (L / α ^ 2)) =
      Real.exp (-(L / q)) - Real.exp (-(L / p)) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpq]
  have hderiv : ∀ α ∈ Set.uIcc p q,
      HasDerivAt (fun s : ℝ => Real.exp (-(L / s))) (Real.exp (-(L / α)) * (L / α ^ 2)) α := by
    intro α hα
    rw [Set.uIcc_of_le hpq] at hα
    have hαp : 0 < α := by linarith [hα.1]
    have h1 : HasDerivAt (fun s : ℝ => s⁻¹) (-(α ^ 2)⁻¹) α := hasDerivAt_inv hαp.ne'
    have h2 : HasDerivAt (fun s : ℝ => -(L * s⁻¹)) (-(L * (-(α ^ 2)⁻¹))) α :=
      (h1.const_mul L).neg
    have h3 : HasDerivAt (fun s : ℝ => -(L / s)) (L / α ^ 2) α := by
      have hfn : (fun s : ℝ => -(L * s⁻¹)) = (fun s : ℝ => -(L / s)) := by
        funext s; rw [div_eq_mul_inv]
      have hdv : -(L * (-(α ^ 2)⁻¹)) = L / α ^ 2 := by rw [div_eq_mul_inv]; ring
      rwa [hfn, hdv] at h2
    exact h3.exp
  have hint : IntervalIntegrable (fun α : ℝ => Real.exp (-(L / α)) * (L / α ^ 2)) volume p q := by
    have hc : ContinuousOn (fun α : ℝ => Real.exp (-(L / α)) * (L / α ^ 2)) (Set.uIcc p q) := by
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.rexp (ContinuousOn.neg ?_)
        exact continuousOn_const.div continuousOn_id (fun α hα => by
          rw [Set.uIcc_of_le hpq] at hα; linarith [hα.1])
      · exact continuousOn_const.div (continuousOn_pow 2) (fun α hα => by
          rw [Set.uIcc_of_le hpq] at hα; exact pow_ne_zero 2 (by linarith [hα.1]))
    exact hc.intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

lemma integral_Icc_split {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf1 : IntegrableOn f (Set.Icc a b)) (hf2 : IntegrableOn f (Set.Icc b c)) :
    (∫ t in Set.Icc a c, f t) = (∫ t in Set.Icc a b, f t) + (∫ t in Set.Icc b c, f t) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← Set.Ioc_union_Ioc_eq_Ioc hab hbc]
  exact MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc
    (hf1.mono_set Set.Ioc_subset_Icc_self)
    (hf2.mono_set Set.Ioc_subset_Icc_self)

lemma integrableOn_Ici_subst {L a b : ℝ} (ha : 0 < a) (c : ℝ) :
    IntegrableOn (fun α : ℝ =>
      (Set.Ici c).indicator (fun t => (1 : ℝ) / t ^ 2) (Real.exp (L / α)) *
        (Real.exp (L / α) * L / α ^ 2)) (Set.Icc a b) := by
  have hmeas : MeasurableSet ((fun α : ℝ => Real.exp (L / α)) ⁻¹' Set.Ici c) :=
    measurableSet_Ici.preimage ((measurable_const.div measurable_id).exp)
  have heq : (fun α : ℝ =>
      (Set.Ici c).indicator (fun t => (1 : ℝ) / t ^ 2) (Real.exp (L / α)) *
        (Real.exp (L / α) * L / α ^ 2)) =
      ((fun α : ℝ => Real.exp (L / α)) ⁻¹' Set.Ici c).indicator
        (fun α : ℝ => Real.exp (-(L / α)) * (L / α ^ 2)) := by
    funext α
    by_cases hc : c ≤ Real.exp (L / α)
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hc),
          Set.indicator_of_mem (show α ∈ (fun α : ℝ => Real.exp (L / α)) ⁻¹' Set.Ici c from hc),
          Real.exp_neg]
      have hne : Real.exp (L / α) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hne]
    · rw [Set.indicator_of_notMem (show Real.exp (L / α) ∉ Set.Ici c from hc),
          zero_mul,
          Set.indicator_of_notMem (show α ∉ (fun α : ℝ => Real.exp (L / α)) ⁻¹' Set.Ici c from hc)]
  rw [heq]
  have hc : ContinuousOn (fun α : ℝ => Real.exp (-(L / α)) * (L / α ^ 2)) (Set.Icc a b) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.rexp (ContinuousOn.neg (continuousOn_const.div continuousOn_id
        (fun α hα => by linarith [hα.1])))
    · exact continuousOn_const.div (continuousOn_pow 2)
        (fun α hα => pow_ne_zero 2 (by linarith [hα.1]))
  exact hc.integrableOn_Icc.indicator hmeas

lemma integral_Ici_inv_sq_subst {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b) (c : ℝ) :
    (∫ t in Set.Icc (Real.exp (L / b)) (Real.exp (L / a)),
      (Set.Ici c).indicator (fun t => (1 : ℝ) / t ^ 2) t) =
    ∫ α in Set.Icc a b,
      (Set.Ici c).indicator (fun t => (1 : ℝ) / t ^ 2) (Real.exp (L / α)) *
        (Real.exp (L / α) * L / α ^ 2) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hba : Real.exp (L / b) ≤ Real.exp (L / a) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le ha hab)
  have hrhs_simp : ∀ α : ℝ, Real.exp (L / α) ≠ 0 →
      (1 : ℝ) / (Real.exp (L / α)) ^ 2 * (Real.exp (L / α) * L / α ^ 2) =
        Real.exp (-(L / α)) * (L / α ^ 2) := by
    intro α hne
    rw [Real.exp_neg]
    field_simp [hne]
  by_cases hc1 : c ≤ Real.exp (L / b)
  · have hlhs : (∫ t in Set.Icc (Real.exp (L / b)) (Real.exp (L / a)),
        (Set.Ici c).indicator (fun t => (1 : ℝ) / t ^ 2) t) =
        ∫ t in Set.Icc (Real.exp (L / b)) (Real.exp (L / a)), (1 : ℝ) / t ^ 2 := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      exact Set.indicator_of_mem (Set.mem_Ici.mpr (hc1.trans ht.1)) _
    have hrhs : (∫ α in Set.Icc a b,
        (Set.Ici c).indicator (fun t => (1 : ℝ) / t ^ 2) (Real.exp (L / α)) *
          (Real.exp (L / α) * L / α ^ 2)) =
        ∫ α in Set.Icc a b, Real.exp (-(L / α)) * (L / α ^ 2) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun α hα => ?_
      have hle : Real.exp (L / b) ≤ Real.exp (L / α) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le (lt_of_lt_of_le ha hα.1) hα.2)
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr (hc1.trans hle))]
      exact hrhs_simp α (Real.exp_pos _).ne'
    rw [hlhs, hrhs, integral_inv_sq_Icc (Real.exp_pos _) hba,
        integral_exp_neg_div_Icc ha hab, Real.exp_neg, Real.exp_neg, one_div, one_div]
  · push Not at hc1
    by_cases hc2 : Real.exp (L / a) < c
    · have hlhs : (∫ t in Set.Icc (Real.exp (L / b)) (Real.exp (L / a)),
          (Set.Ici c).indicator (fun t => (1 : ℝ) / t ^ 2) t) = 0 := by
        rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero]
        intro t ht
        exact Set.indicator_of_notMem (by intro h; linarith [Set.mem_Ici.mp h, ht.2]) _
      have hrhs : (∫ α in Set.Icc a b,
          (Set.Ici c).indicator (fun t => (1 : ℝ) / t ^ 2) (Real.exp (L / α)) *
            (Real.exp (L / α) * L / α ^ 2)) = 0 := by
        rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero]
        intro α hα
        have hle : Real.exp (L / α) ≤ Real.exp (L / a) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le ha hα.1)
        rw [Set.indicator_of_notMem (by intro h; linarith [Set.mem_Ici.mp h]), zero_mul]
      rw [hlhs, hrhs]
    · push Not at hc2
      have hc_pos : 0 < c := lt_trans (Real.exp_pos _) hc1
      have hlogc_gt : L / b < Real.log c := by
        rw [← Real.log_exp (L / b)]
        exact Real.log_lt_log (Real.exp_pos _) hc1
      have hlogc_le : Real.log c ≤ L / a := by
        rw [← Real.log_exp (L / a)]
        exact Real.log_le_log hc_pos hc2
      have hlogc_pos : 0 < Real.log c := lt_trans (div_pos hL hb) hlogc_gt
      set q : ℝ := L / Real.log c
      have haq : a ≤ q := by
        dsimp only [q]
        rw [le_div_iff₀ hlogc_pos]
        have := (le_div_iff₀ ha).mp hlogc_le
        linarith
      have hqb : q < b := by
        dsimp only [q]
        rw [div_lt_iff₀ hlogc_pos]
        have := (div_lt_iff₀ hb).mp hlogc_gt
        linarith
      have hφq : Real.exp (L / q) = c := by
        have hdiv : L / q = Real.log c := by
          dsimp only [q]
          field_simp [hL.ne', hlogc_pos.ne']
        rw [hdiv, Real.exp_log hc_pos]
      -- LHS split at c
      have hint_l : IntegrableOn
          (fun t => (Set.Ici c).indicator (fun s => (1 : ℝ) / s ^ 2) t)
          (Set.Icc (Real.exp (L / b)) (Real.exp (L / a))) := by
        have hc_cont : ContinuousOn (fun s : ℝ => (1 : ℝ) / s ^ 2)
            (Set.Icc (Real.exp (L / b)) (Real.exp (L / a))) :=
          continuousOn_const.div (continuousOn_pow 2)
            (fun s hs => pow_ne_zero 2 (lt_of_lt_of_le (Real.exp_pos _) hs.1).ne')
        exact hc_cont.integrableOn_Icc.indicator measurableSet_Ici
      have hlhs_split := integral_Icc_split hc1.le hc2
        (hint_l.mono_set (Set.Icc_subset_Icc_right hc2))
        (hint_l.mono_set (Set.Icc_subset_Icc_left hc1.le))
      have hlhs1 : (∫ t in Set.Icc (Real.exp (L / b)) c,
          (Set.Ici c).indicator (fun s => (1 : ℝ) / s ^ 2) t) = 0 := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioo]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        exact Set.indicator_of_notMem (by intro h; linarith [Set.mem_Ici.mp h, ht.2]) _
      have hlhs2 : (∫ t in Set.Icc c (Real.exp (L / a)),
          (Set.Ici c).indicator (fun s => (1 : ℝ) / s ^ 2) t) =
          1 / c - 1 / Real.exp (L / a) := by
        have hcongr : (∫ t in Set.Icc c (Real.exp (L / a)),
            (Set.Ici c).indicator (fun s => (1 : ℝ) / s ^ 2) t) =
            ∫ t in Set.Icc c (Real.exp (L / a)), (1 : ℝ) / t ^ 2 :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht =>
            Set.indicator_of_mem (Set.mem_Ici.mpr ht.1) _
        rw [hcongr, integral_inv_sq_Icc hc_pos hc2]
      -- RHS split at q
      have hint_r := integrableOn_Ici_subst (L := L) (b := b) ha c
      have hrhs_split := integral_Icc_split haq hqb.le
        (hint_r.mono_set (Set.Icc_subset_Icc_right hqb.le))
        (hint_r.mono_set (Set.Icc_subset_Icc_left haq))
      have hrhs1 : (∫ α in Set.Icc a q,
          (Set.Ici c).indicator (fun t => (1 : ℝ) / t ^ 2) (Real.exp (L / α)) *
            (Real.exp (L / α) * L / α ^ 2)) = 1 / c - 1 / Real.exp (L / a) := by
        have hcongr : (∫ α in Set.Icc a q,
            (Set.Ici c).indicator (fun t => (1 : ℝ) / t ^ 2) (Real.exp (L / α)) *
              (Real.exp (L / α) * L / α ^ 2)) =
            ∫ α in Set.Icc a q, Real.exp (-(L / α)) * (L / α ^ 2) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun α hα => ?_
          have hαp : 0 < α := lt_of_lt_of_le ha hα.1
          have hge : c ≤ Real.exp (L / α) := by
            rw [← hφq]
            exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le hαp hα.2)
          rw [Set.indicator_of_mem (Set.mem_Ici.mpr hge)]
          exact hrhs_simp α (Real.exp_pos _).ne'
        rw [hcongr, integral_exp_neg_div_Icc ha haq, Real.exp_neg, Real.exp_neg, hφq,
            one_div, one_div]
      have hrhs2 : (∫ α in Set.Icc q b,
          (Set.Ici c).indicator (fun t => (1 : ℝ) / t ^ 2) (Real.exp (L / α)) *
            (Real.exp (L / α) * L / α ^ 2)) = 0 := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioo]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun α hα => ?_
        have hqp : 0 < q := lt_of_lt_of_le ha haq
        have hlt : Real.exp (L / α) < c := by
          rw [← hφq]
          exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_left hL hqp hα.1)
        rw [Set.indicator_of_notMem (by intro h; linarith [Set.mem_Ici.mp h]), zero_mul]
      rw [hlhs_split, hlhs1, hlhs2, hrhs_split, hrhs1, hrhs2]
      ring

lemma integrableOn_Ico_subst {L a b : ℝ} (ha : 0 < a) (u v : ℝ) :
    IntegrableOn (fun α : ℝ =>
      (Set.Ico u v).indicator (fun t => (1 : ℝ) / t ^ 2) (Real.exp (L / α)) *
        (Real.exp (L / α) * L / α ^ 2)) (Set.Icc a b) := by
  have hmeas : MeasurableSet ((fun α : ℝ => Real.exp (L / α)) ⁻¹' Set.Ico u v) :=
    measurableSet_Ico.preimage ((measurable_const.div measurable_id).exp)
  have heq : (fun α : ℝ =>
      (Set.Ico u v).indicator (fun t => (1 : ℝ) / t ^ 2) (Real.exp (L / α)) *
        (Real.exp (L / α) * L / α ^ 2)) =
      ((fun α : ℝ => Real.exp (L / α)) ⁻¹' Set.Ico u v).indicator
        (fun α : ℝ => Real.exp (-(L / α)) * (L / α ^ 2)) := by
    funext α
    by_cases hmem : Real.exp (L / α) ∈ Set.Ico u v
    · rw [Set.indicator_of_mem hmem,
          Set.indicator_of_mem (show α ∈ (fun α : ℝ => Real.exp (L / α)) ⁻¹' Set.Ico u v from hmem),
          Real.exp_neg]
      have hne : Real.exp (L / α) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hne]
    · rw [Set.indicator_of_notMem hmem, zero_mul,
          Set.indicator_of_notMem (show α ∉ (fun α : ℝ => Real.exp (L / α)) ⁻¹' Set.Ico u v from hmem)]
  rw [heq]
  have hc : ContinuousOn (fun α : ℝ => Real.exp (-(L / α)) * (L / α ^ 2)) (Set.Icc a b) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.rexp (ContinuousOn.neg (continuousOn_const.div continuousOn_id
        (fun α hα => by linarith [hα.1])))
    · exact continuousOn_const.div (continuousOn_pow 2)
        (fun α hα => pow_ne_zero 2 (by linarith [hα.1]))
  exact hc.integrableOn_Icc.indicator hmeas

lemma integral_Ico_inv_sq_subst {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b) (u v : ℝ) :
    (∫ t in Set.Icc (Real.exp (L / b)) (Real.exp (L / a)),
      (Set.Ico u v).indicator (fun t => (1 : ℝ) / t ^ 2) t) =
    ∫ α in Set.Icc a b,
      (Set.Ico u v).indicator (fun t => (1 : ℝ) / t ^ 2) (Real.exp (L / α)) *
        (Real.exp (L / α) * L / α ^ 2) := by
  by_cases huv : u < v
  · have hdiff : ∀ (f : ℝ → ℝ) (t : ℝ),
        (Set.Ico u v).indicator f t =
          (Set.Ici u).indicator f t - (Set.Ici v).indicator f t := by
      intro f t
      by_cases hu : u ≤ t
      · by_cases hv : t < v
        · rw [Set.indicator_of_mem (Set.mem_Ico.mpr ⟨hu, hv⟩),
              Set.indicator_of_mem (Set.mem_Ici.mpr hu),
              Set.indicator_of_notMem (by intro h; linarith [Set.mem_Ici.mp h]), sub_zero]
        · push Not at hv
          rw [Set.indicator_of_notMem (by rintro ⟨_, h2⟩; linarith),
              Set.indicator_of_mem (Set.mem_Ici.mpr hu),
              Set.indicator_of_mem (Set.mem_Ici.mpr hv), sub_self]
      · rw [Set.indicator_of_notMem (by rintro ⟨h1, _⟩; exact hu h1),
            Set.indicator_of_notMem (by intro h; exact hu (Set.mem_Ici.mp h)),
            Set.indicator_of_notMem (by intro h; linarith [Set.mem_Ici.mp h]), sub_zero]
    have hlhs_eq : (fun t => (Set.Ico u v).indicator (fun s => (1 : ℝ) / s ^ 2) t) =
        fun t => (Set.Ici u).indicator (fun s => (1 : ℝ) / s ^ 2) t -
                 (Set.Ici v).indicator (fun s => (1 : ℝ) / s ^ 2) t :=
      funext fun t => hdiff _ t
    have hrhs_eq : (fun α => (Set.Ico u v).indicator (fun s => (1 : ℝ) / s ^ 2) (Real.exp (L / α)) *
          (Real.exp (L / α) * L / α ^ 2)) =
        fun α =>
          (Set.Ici u).indicator (fun s => (1 : ℝ) / s ^ 2) (Real.exp (L / α)) *
            (Real.exp (L / α) * L / α ^ 2) -
          (Set.Ici v).indicator (fun s => (1 : ℝ) / s ^ 2) (Real.exp (L / α)) *
            (Real.exp (L / α) * L / α ^ 2) := by
      funext α
      rw [hdiff]
      ring
    have hcont_t : ContinuousOn (fun s : ℝ => (1 : ℝ) / s ^ 2)
        (Set.Icc (Real.exp (L / b)) (Real.exp (L / a))) :=
      continuousOn_const.div (continuousOn_pow 2)
        (fun s hs => pow_ne_zero 2 (lt_of_lt_of_le (Real.exp_pos _) hs.1).ne')
    rw [hlhs_eq, hrhs_eq,
        MeasureTheory.integral_sub (hcont_t.integrableOn_Icc.indicator measurableSet_Ici)
          (hcont_t.integrableOn_Icc.indicator measurableSet_Ici),
        MeasureTheory.integral_sub (integrableOn_Ici_subst ha u) (integrableOn_Ici_subst ha v),
        integral_Ici_inv_sq_subst hL ha hab u, integral_Ici_inv_sq_subst hL ha hab v]
  · push Not at huv
    have hemp : Set.Ico u v = ∅ := Set.Ico_eq_empty_of_le huv
    simp [hemp]

lemma exists_full_Ioc (hRH : RiemannHypothesis) (t : ℝ) :
    ∃ Γ : Finset ℝ, full (Set.Ioc 0 t) Γ := by
  obtain ⟨_, _, hPc01⟩ := Conjectures.TriangleLogSaving.Pc01 hRH
  let U : ℝ := max 16 (t + 1)
  obtain ⟨ΓU, hΓU, _⟩ := hPc01 U (le_max_left _ _)
  have ht2U : t ≤ 2 * U := by
    have : t + 1 ≤ U := le_max_right _ _
    have : 16 ≤ U := le_max_left _ _
    linarith
  exact ⟨ΓU.filter (fun y => y ≤ t), full_filter_le hΓU ht2U⟩

def F_cum_canon (hRH : RiemannHypothesis) (x t : ℝ) : ℝ :=
  Fset x (exists_full_Ioc hRH t).choose

def F_dyad_canon (hRH : RiemannHypothesis) (x t : ℝ) : ℝ :=
  Fset x ((exists_full_Ioc hRH t).choose.filter (fun y => t / 2 < y))

lemma F_cum_canon_nonneg (hRH : RiemannHypothesis) (x t : ℝ) :
    0 ≤ F_cum_canon hRH x t := Fset_nonneg x _

lemma F_dyad_canon_nonneg (hRH : RiemannHypothesis) (x t : ℝ) :
    0 ≤ F_dyad_canon hRH x t := Fset_nonneg x _

lemma F_cum_canon_eq (hRH : RiemannHypothesis) {U t : ℝ} {Γ : Finset ℝ}
    (hΓ : full (Set.Ioc 0 U) Γ) (htU : t ≤ U) (x : ℝ) :
    F_cum_canon hRH x t = Fset x (Γ.filter (fun y => y ≤ t)) := by
  unfold F_cum_canon
  congr 1
  exact full_eq (exists_full_Ioc hRH t).choose_spec (full_filter_le hΓ htU)

lemma F_dyad_canon_eq (hRH : RiemannHypothesis) {U t : ℝ} {Γ : Finset ℝ}
    (hΓ : full (Set.Ioc 0 U) Γ) (ht0 : 0 ≤ t) (htU : t ≤ U) (x : ℝ) :
    F_dyad_canon hRH x t = Fset x (Γ.filter (fun y => t / 2 < y ∧ y ≤ t)) := by
  unfold F_dyad_canon
  congr 1
  have h1 : full (Set.Ioc (t / 2) t) ((exists_full_Ioc hRH t).choose.filter (fun y => t / 2 < y)) := by
    intro y
    simp only [Finset.mem_filter, (exists_full_Ioc hRH t).choose_spec y, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hhi⟩, hm⟩, hlo⟩; exact ⟨⟨hlo, hhi⟩, hm⟩
    · rintro ⟨⟨hlo, hhi⟩, hm⟩; exact ⟨⟨⟨by linarith, hhi⟩, hm⟩, hlo⟩
  exact full_eq h1 (full_filter_dyad hΓ ht0 htU)

lemma F_dyad_canon_eq_full (hRH : RiemannHypothesis) {t : ℝ} {Γ' : Finset ℝ}
    (_ht0 : 0 ≤ t) (hΓ' : full (Set.Ioc (t / 2) t) Γ') (x : ℝ) :
    F_dyad_canon hRH x t = Fset x Γ' := by
  unfold F_dyad_canon
  congr 1
  have h1 : full (Set.Ioc (t / 2) t) ((exists_full_Ioc hRH t).choose.filter (fun y => t / 2 < y)) := by
    intro y
    simp only [Finset.mem_filter, (exists_full_Ioc hRH t).choose_spec y, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hhi⟩, hm⟩, hlo⟩; exact ⟨⟨hlo, hhi⟩, hm⟩
    · rintro ⟨⟨hlo, hhi⟩, hm⟩; exact ⟨⟨⟨by linarith, hhi⟩, hm⟩, hlo⟩
  exact full_eq h1 hΓ'

lemma integral_F_cum_subst (hRH : RiemannHypothesis) {x a b : ℝ}
    (hx : 16 ≤ x) (ha : 1 ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun α : ℝ =>
      F_cum_canon hRH x (Real.exp (Real.log x / α)) /
        (Real.exp (Real.log x / α) * (Real.log x) ^ 2) / α ^ 2) (Set.Icc a b) ∧
    (1 / (Real.log x) ^ 3) *
      (∫ t in Set.Icc (Real.exp (Real.log x / b)) (Real.exp (Real.log x / a)),
        F_cum_canon hRH x t / t ^ 2) =
      ∫ α in a..b,
        F_cum_canon hRH x (Real.exp (Real.log x / α)) /
          (Real.exp (Real.log x / α) * (Real.log x) ^ 2) / α ^ 2 := by
  set L : ℝ := Real.log x
  have hL : 2 ≤ L := log_ge_two_of_ge_sixteen hx
  have hL_pos : 0 < L := by linarith
  have ha_pos : 0 < a := by linarith
  obtain ⟨Γ, hΓ⟩ := exists_full_Ioc hRH x
  have hφ_le_x : ∀ α ∈ Set.Icc a b, Real.exp (L / α) ≤ x := by
    intro α hα
    have h1 : L / α ≤ L := div_le_self hL_pos.le (ha.trans hα.1)
    calc
      Real.exp (L / α) ≤ Real.exp L := Real.exp_le_exp.mpr h1
      _ = x := Real.exp_log (by linarith)
  have hφa_le_x : Real.exp (L / a) ≤ x := hφ_le_x a ⟨le_rfl, hab⟩
  let c : ℝ → ℝ → ℝ := fun y z =>
    ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * L)
  have hF_repr : ∀ t : ℝ, t ≤ x →
      F_cum_canon hRH x t / t ^ 2 =
        ∑ y ∈ Γ, ∑ z ∈ Γ, c y z * (Set.Ici (max y z)).indicator (fun s => (1 : ℝ) / s ^ 2) t := by
    intro t htx
    rw [F_cum_canon_eq hRH hΓ htx x]
    dsimp only [Fset, c]
    rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ≤ t
    · simp only [hy, ↓reduceIte]
      rw [Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z ≤ t
      · simp only [hz, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ici.mpr (max_le hy hz))]
        ring
      · simp only [hz, ↓reduceIte, zero_div]
        rw [Set.indicator_of_notMem (by simp [hy, hz]), mul_zero]
    · simp only [hy, ↓reduceIte, zero_div]
      symm
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [Set.indicator_of_notMem (by simp [hy]), mul_zero]
  have hrhs_repr : ∀ α ∈ Set.Icc a b,
      F_cum_canon hRH x (Real.exp (L / α)) / (Real.exp (L / α) * L ^ 2) / α ^ 2 =
        (1 / L ^ 3) * ∑ y ∈ Γ, ∑ z ∈ Γ,
          c y z * ((Set.Ici (max y z)).indicator (fun s => (1 : ℝ) / s ^ 2) (Real.exp (L / α)) *
            (Real.exp (L / α) * L / α ^ 2)) := by
    intro α hα
    have h1 := hF_repr (Real.exp (L / α)) (hφ_le_x α hα)
    have hmul : (F_cum_canon hRH x (Real.exp (L / α)) / (Real.exp (L / α)) ^ 2) *
        (Real.exp (L / α) * L / α ^ 2) / L ^ 3 =
        F_cum_canon hRH x (Real.exp (L / α)) / (Real.exp (L / α) * L ^ 2) / α ^ 2 := by
      have hne1 : Real.exp (L / α) ≠ 0 := (Real.exp_pos _).ne'
      have hne2 : α ≠ 0 := by linarith [hα.1]
      field_simp [hne1, hne2, hL_pos.ne']
    rw [← hmul, h1, div_eq_mul_inv, mul_comm _ (L ^ 3)⁻¹, ← one_div]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => by ring
  have hint_sum_α : IntegrableOn (fun α : ℝ =>
      (1 / L ^ 3) * ∑ y ∈ Γ, ∑ z ∈ Γ,
        c y z * ((Set.Ici (max y z)).indicator (fun s => (1 : ℝ) / s ^ 2) (Real.exp (L / α)) *
          (Real.exp (L / α) * L / α ^ 2))) (Set.Icc a b) := by
    refine (integrableOn_finset_sum_aux Γ _ _ fun y _ =>
      integrableOn_finset_sum_aux Γ _ _ fun z _ => ?_).const_mul _
    exact (integrableOn_Ici_subst (L := L) (b := b) ha_pos (max y z)).const_mul _
  have hint_α : IntegrableOn (fun α : ℝ =>
      F_cum_canon hRH x (Real.exp (L / α)) / (Real.exp (L / α) * L ^ 2) / α ^ 2) (Set.Icc a b) :=
    hint_sum_α.congr_fun (fun α hα => (hrhs_repr α hα).symm) measurableSet_Icc
  refine ⟨hint_α, ?_⟩
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hrhs_repr]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  have hlhs_congr : (∫ t in Set.Icc (Real.exp (L / b)) (Real.exp (L / a)),
      F_cum_canon hRH x t / t ^ 2) =
      ∫ t in Set.Icc (Real.exp (L / b)) (Real.exp (L / a)),
        ∑ y ∈ Γ, ∑ z ∈ Γ, c y z * (Set.Ici (max y z)).indicator (fun s => (1 : ℝ) / s ^ 2) t :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht =>
      hF_repr t (ht.2.trans hφa_le_x)
  rw [hlhs_congr]
  have hcont_t : ContinuousOn (fun s : ℝ => (1 : ℝ) / s ^ 2)
      (Set.Icc (Real.exp (L / b)) (Real.exp (L / a))) :=
    continuousOn_const.div (continuousOn_pow 2)
      (fun s hs => pow_ne_zero 2 (lt_of_lt_of_le (Real.exp_pos _) hs.1).ne')
  rw [setIntegral_finset_sum_real Γ _ _ fun y _ =>
      integrableOn_finset_sum_aux Γ _ _ fun z _ =>
        (hcont_t.integrableOn_Icc.indicator measurableSet_Ici).const_mul _]
  rw [setIntegral_finset_sum_real Γ _ _ fun y _ =>
      integrableOn_finset_sum_aux Γ _ _ fun z _ =>
        (integrableOn_Ici_subst (L := L) (b := b) ha_pos (max y z)).const_mul _]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [setIntegral_finset_sum_real Γ _ _ fun z _ =>
      (hcont_t.integrableOn_Icc.indicator measurableSet_Ici).const_mul _]
  rw [setIntegral_finset_sum_real Γ _ _ fun z _ =>
      (integrableOn_Ici_subst (L := L) (b := b) ha_pos (max y z)).const_mul _]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_Ici_inv_sq_subst hL_pos ha_pos hab (max y z)]

lemma integral_F_dyad_subst (hRH : RiemannHypothesis) {x a b : ℝ}
    (hx : 16 ≤ x) (ha : 1 ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun α : ℝ =>
      F_dyad_canon hRH x (Real.exp (Real.log x / α)) /
        (Real.exp (Real.log x / α) * (Real.log x) ^ 2) / α ^ 2) (Set.Icc a b) ∧
    (1 / (Real.log x) ^ 3) *
      (∫ t in Set.Icc (Real.exp (Real.log x / b)) (Real.exp (Real.log x / a)),
        F_dyad_canon hRH x t / t ^ 2) =
      ∫ α in a..b,
        F_dyad_canon hRH x (Real.exp (Real.log x / α)) /
          (Real.exp (Real.log x / α) * (Real.log x) ^ 2) / α ^ 2 := by
  set L : ℝ := Real.log x
  have hL : 2 ≤ L := log_ge_two_of_ge_sixteen hx
  have hL_pos : 0 < L := by linarith
  have ha_pos : 0 < a := by linarith
  obtain ⟨Γ, hΓ⟩ := exists_full_Ioc hRH x
  have hφ_le_x : ∀ α ∈ Set.Icc a b, Real.exp (L / α) ≤ x := by
    intro α hα
    have h1 : L / α ≤ L := div_le_self hL_pos.le (ha.trans hα.1)
    calc
      Real.exp (L / α) ≤ Real.exp L := Real.exp_le_exp.mpr h1
      _ = x := Real.exp_log (by linarith)
  have hφa_le_x : Real.exp (L / a) ≤ x := hφ_le_x a ⟨le_rfl, hab⟩
  let c : ℝ → ℝ → ℝ := fun y z =>
    ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * L)
  have hF_repr : ∀ t : ℝ, 0 ≤ t → t ≤ x →
      F_dyad_canon hRH x t / t ^ 2 =
        ∑ y ∈ Γ, ∑ z ∈ Γ,
          c y z * (Set.Ico (max y z) (2 * min y z)).indicator (fun s => (1 : ℝ) / s ^ 2) t := by
    intro t ht0 htx
    rw [F_dyad_canon_eq hRH hΓ ht0 htx x]
    dsimp only [Fset, c]
    rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : t / 2 < y ∧ y ≤ t
    · split_ifs
      rw [Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : t / 2 < z ∧ z ≤ t
      · split_ifs
        have hmem : t ∈ Set.Ico (max y z) (2 * min y z) := by
          refine ⟨max_le hy.2 hz.2, ?_⟩
          have hmin : t / 2 < min y z := lt_min hy.1 hz.1
          linarith
        rw [Set.indicator_of_mem hmem]
        ring
      · split_ifs
        rw [zero_div]
        have hnot : t ∉ Set.Ico (max y z) (2 * min y z) := by
          rintro ⟨h1, h2⟩
          apply hz
          exact ⟨by linarith [min_le_right y z], (le_max_right y z).trans h1⟩
        rw [Set.indicator_of_notMem hnot, mul_zero]
    · split_ifs
      rw [zero_div]
      symm
      refine Finset.sum_eq_zero fun z _ => ?_
      have hnot : t ∉ Set.Ico (max y z) (2 * min y z) := by
        rintro ⟨h1, h2⟩
        apply hy
        exact ⟨by linarith [min_le_left y z], (le_max_left y z).trans h1⟩
      rw [Set.indicator_of_notMem hnot, mul_zero]
  have hrhs_repr : ∀ α ∈ Set.Icc a b,
      F_dyad_canon hRH x (Real.exp (L / α)) / (Real.exp (L / α) * L ^ 2) / α ^ 2 =
        (1 / L ^ 3) * ∑ y ∈ Γ, ∑ z ∈ Γ,
          c y z * ((Set.Ico (max y z) (2 * min y z)).indicator
            (fun s => (1 : ℝ) / s ^ 2) (Real.exp (L / α)) *
            (Real.exp (L / α) * L / α ^ 2)) := by
    intro α hα
    have h1 := hF_repr (Real.exp (L / α)) (Real.exp_pos _).le (hφ_le_x α hα)
    have hmul : (F_dyad_canon hRH x (Real.exp (L / α)) / (Real.exp (L / α)) ^ 2) *
        (Real.exp (L / α) * L / α ^ 2) / L ^ 3 =
        F_dyad_canon hRH x (Real.exp (L / α)) / (Real.exp (L / α) * L ^ 2) / α ^ 2 := by
      have hne1 : Real.exp (L / α) ≠ 0 := (Real.exp_pos _).ne'
      have hne2 : α ≠ 0 := by linarith [hα.1]
      field_simp [hne1, hne2, hL_pos.ne']
    rw [← hmul, h1, div_eq_mul_inv, mul_comm _ (L ^ 3)⁻¹, ← one_div]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => by ring
  have hint_sum_α : IntegrableOn (fun α : ℝ =>
      (1 / L ^ 3) * ∑ y ∈ Γ, ∑ z ∈ Γ,
        c y z * ((Set.Ico (max y z) (2 * min y z)).indicator
          (fun s => (1 : ℝ) / s ^ 2) (Real.exp (L / α)) *
          (Real.exp (L / α) * L / α ^ 2))) (Set.Icc a b) := by
    refine (integrableOn_finset_sum_aux Γ _ _ fun y _ =>
      integrableOn_finset_sum_aux Γ _ _ fun z _ => ?_).const_mul _
    exact (integrableOn_Ico_subst (L := L) (b := b) ha_pos (max y z) (2 * min y z)).const_mul _
  have hint_α : IntegrableOn (fun α : ℝ =>
      F_dyad_canon hRH x (Real.exp (L / α)) / (Real.exp (L / α) * L ^ 2) / α ^ 2) (Set.Icc a b) :=
    hint_sum_α.congr_fun (fun α hα => (hrhs_repr α hα).symm) measurableSet_Icc
  refine ⟨hint_α, ?_⟩
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hrhs_repr]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  have hlhs_congr : (∫ t in Set.Icc (Real.exp (L / b)) (Real.exp (L / a)),
      F_dyad_canon hRH x t / t ^ 2) =
      ∫ t in Set.Icc (Real.exp (L / b)) (Real.exp (L / a)),
        ∑ y ∈ Γ, ∑ z ∈ Γ,
          c y z * (Set.Ico (max y z) (2 * min y z)).indicator (fun s => (1 : ℝ) / s ^ 2) t :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht =>
      hF_repr t (le_trans (Real.exp_pos _).le ht.1) (ht.2.trans hφa_le_x)
  rw [hlhs_congr]
  have hcont_t : ContinuousOn (fun s : ℝ => (1 : ℝ) / s ^ 2)
      (Set.Icc (Real.exp (L / b)) (Real.exp (L / a))) :=
    continuousOn_const.div (continuousOn_pow 2)
      (fun s hs => pow_ne_zero 2 (lt_of_lt_of_le (Real.exp_pos _) hs.1).ne')
  rw [setIntegral_finset_sum_real Γ _ _ fun y _ =>
      integrableOn_finset_sum_aux Γ _ _ fun z _ =>
        (hcont_t.integrableOn_Icc.indicator measurableSet_Ico).const_mul _]
  rw [setIntegral_finset_sum_real Γ _ _ fun y _ =>
      integrableOn_finset_sum_aux Γ _ _ fun z _ =>
        (integrableOn_Ico_subst (L := L) (b := b) ha_pos (max y z) (2 * min y z)).const_mul _]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [setIntegral_finset_sum_real Γ _ _ fun z _ =>
      (hcont_t.integrableOn_Icc.indicator measurableSet_Ico).const_mul _]
  rw [setIntegral_finset_sum_real Γ _ _ fun z _ =>
      (integrableOn_Ico_subst (L := L) (b := b) ha_pos (max y z) (2 * min y z)).const_mul _]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_Ico_inv_sq_subst hL_pos ha_pos hab (max y z) (2 * min y z)]

private lemma pc07_tendsto_cum (hRH : RiemannHypothesis) {Ct : ℝ} (hCt : 0 < Ct)
    (htriv : ∀ x T : ℝ, ∀ Γ : Finset ℝ, 1 ≤ T → full (Set.Ioc 0 T) Γ →
      Fset x Γ ≤ Ct * T * (Real.log (2 * T)) ^ 2)
    (h1' : let ρ : ℝ → ℂ := fun y => (1 / 2 : ℂ) + (y : ℂ) * Complex.I
      let mult' : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
      let full' : Set ℝ → Finset ℝ → Prop := fun I Γ =>
        ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult' y
      ∀ α : ℝ, 1 < α → α ≤ 2 →
        ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 16 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          ∀ Γ : Finset ℝ, full' (Set.Ioc 0 T) Γ →
            let x : ℝ := Real.rpow T α
            let F : ℝ := ∑ y ∈ Γ, ∑ z ∈ Γ, ((mult' y * mult' z : ℕ) : ℝ) *
              (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
            F ≤ ε * T * (Real.log T) ^ 2) :
    Tendsto (fun x => ∫ α in (1 : ℝ)..2,
      F_cum_canon hRH x (Real.exp (Real.log x / α)) /
        (Real.exp (Real.log x / α) * (Real.log x) ^ 2) / α ^ 2) Filter.atTop (𝓝 0) := by
  let g_cum : ℝ → ℝ → ℝ := fun x α =>
    F_cum_canon hRH x (Real.exp (Real.log x / α)) /
      (Real.exp (Real.log x / α) * (Real.log x) ^ 2) / α ^ 2
  change Tendsto (fun x => ∫ α in (1 : ℝ)..2, g_cum x α) Filter.atTop (𝓝 0)
  have hzero : (0 : ℝ) = ∫ _α in (1 : ℝ)..2, (0 : ℝ) := by simp
  rw [hzero]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 4 * Ct) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [Filter.eventually_ge_atTop (16 : ℝ)] with x hx
    have hint := (integral_F_cum_subst hRH hx le_rfl (by norm_num : (1 : ℝ) ≤ 2)).1
    have hsub : Set.uIoc (1 : ℝ) 2 ⊆ Set.Icc (1 : ℝ) 2 := by
      rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      exact Set.Ioc_subset_Icc_self
    exact (hint.mono_set hsub).aestronglyMeasurable
  · filter_upwards [Filter.eventually_ge_atTop (16 : ℝ)] with x hx
    refine Filter.Eventually.of_forall fun α hα => ?_
    rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hα
    have hL : 2 ≤ Real.log x := log_ge_two_of_ge_sixteen hx
    set t : ℝ := Real.exp (Real.log x / α)
    have ht1 : 1 ≤ t := Real.one_le_exp (div_nonneg (by linarith) (by linarith [hα.1]))
    have htx : t ≤ x := by
      calc
        t = Real.exp (Real.log x / α) := rfl
        _ ≤ Real.exp (Real.log x) :=
            Real.exp_le_exp.mpr (div_le_self (by linarith) hα.1.le)
        _ = x := Real.exp_log (by linarith)
    have hnn : 0 ≤ g_cum x α := by
      dsimp only [g_cum]
      exact div_nonneg (div_nonneg (F_cum_canon_nonneg hRH x t) (by positivity)) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have htr := htriv x t (exists_full_Ioc hRH t).choose ht1 (exists_full_Ioc hRH t).choose_spec
    have hlog2t : Real.log (2 * t) ≤ 2 * Real.log x :=
      (Real.log_le_log (by linarith) (by linarith)).trans (log_two_mul_le_two_log hx)
    have hsq : (Real.log (2 * t)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2t 2
      linarith [show (2 * Real.log x) ^ 2 = 4 * (Real.log x) ^ 2 by ring]
    have hF_le : F_cum_canon hRH x t ≤ 4 * Ct * t * (Real.log x) ^ 2 := by
      have htr' : F_cum_canon hRH x t ≤ Ct * t * (Real.log (2 * t)) ^ 2 := htr
      have hCt_t_nn : 0 ≤ Ct * t := by positivity
      nlinarith
    have hdiv1 : F_cum_canon hRH x t / (t * (Real.log x) ^ 2) ≤ 4 * Ct := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hα2 : 1 ≤ α ^ 2 := by nlinarith [hα.1]
    dsimp only [g_cum]
    exact (div_le_self (div_nonneg (F_cum_canon_nonneg hRH x t) (by positivity)) hα2).trans hdiv1
  · refine Filter.Eventually.of_forall fun α hα => ?_
    rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hα
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨T0, hT016, hT0⟩ := h1' α hα.1 hα.2 (η / 2) (by positivity)
    refine ⟨max 16 (Real.exp (α * Real.log T0)), fun x hx => ?_⟩
    have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
    have hL : 2 ≤ Real.log x := log_ge_two_of_ge_sixteen hx16
    set t : ℝ := Real.exp (Real.log x / α)
    have ht_ge : T0 ≤ t := by
      have h1 : Real.exp (α * Real.log T0) ≤ x := (le_max_right _ _).trans hx
      have h2 : α * Real.log T0 ≤ Real.log x := by
        rw [← Real.log_exp (α * Real.log T0)]
        exact Real.log_le_log (Real.exp_pos _) h1
      have h3 : Real.log T0 ≤ Real.log x / α := by
        rw [le_div_iff₀ (by linarith [hα.1])]
        linarith
      calc
        T0 = Real.exp (Real.log T0) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (Real.log x / α) := Real.exp_le_exp.mpr h3
    have ht_rpow : Real.rpow t α = x := by
      change Real.exp (Real.log x / α) ^ α = x
      rw [← Real.exp_mul, div_mul_cancel₀ _ (by linarith [hα.1]), Real.exp_log (by linarith)]
    have hbound := hT0 t ht_ge (exists_full_Ioc hRH t).choose (exists_full_Ioc hRH t).choose_spec
    dsimp only at hbound
    rw [ht_rpow] at hbound
    have hlogt : Real.log t ≤ Real.log x := by
      dsimp only [t]
      rw [Real.log_exp]
      exact div_le_self (by linarith) hα.1.le
    have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    have hsqt : (Real.log t) ^ 2 ≤ (Real.log x) ^ 2 :=
      pow_le_pow_left₀ hlogt_nn hlogt 2
    have hF_le : F_cum_canon hRH x t ≤ (η / 2) * t * (Real.log x) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsqt (show 0 ≤ (η / 2) * t by positivity)
      have hbound' : F_cum_canon hRH x t ≤ (η / 2) * t * (Real.log t) ^ 2 := hbound
      linarith
    have hnn : 0 ≤ g_cum x α := by
      dsimp only [g_cum]
      exact div_nonneg (div_nonneg (F_cum_canon_nonneg hRH x t) (by positivity)) (by positivity)
    have hdiv1 : F_cum_canon hRH x t / (t * (Real.log x) ^ 2) ≤ η / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hα2 : 1 ≤ α ^ 2 := by nlinarith [hα.1]
    have hgle : g_cum x α ≤ η / 2 :=
      (div_le_self (div_nonneg (F_cum_canon_nonneg hRH x t) (by positivity)) hα2).trans hdiv1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith

private lemma pc07_tendsto_dyad (hRH : RiemannHypothesis) {Ct Cc M : ℝ}
    (hCt : 0 < Ct) (hCc : 0 < Cc) (hM2 : 2 ≤ M)
    (htriv : ∀ x T : ℝ, ∀ Γ : Finset ℝ, 1 ≤ T → full (Set.Ioc 0 T) Γ →
      Fset x Γ ≤ Ct * T * (Real.log (2 * T)) ^ 2)
    (hcross : ∀ (T U : ℝ) (Γ : Finset ℝ), 2 ≤ T → T ≤ U → full (Set.Ioc 0 U) Γ →
      let A := Γ.filter (fun y => y ≤ T)
      let B := Γ.filter (fun y => T < y ∧ y ≤ U)
      (∑ y ∈ A, ∑ z ∈ B, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
        Cc * (Real.log (U + 3)) ^ 3)
    (h2' : let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
      let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
      let full' := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y
      ∀ α : ℝ, 2 < α → ∀ ε : ℝ, 0 < ε →
       ∃ U : ℝ, 16 ≤ U ∧ ∀ T : ℝ, U ≤ T →
       ∃ Γ : Finset ℝ, full' Γ (Set.Ioc (T/2) T) ∧
       |∑ y ∈ Γ, ∑ z ∈ Γ, (m y:ℝ)*m z*(4/(4+(y-z)^2))*
          Real.cos ((y-z)*α*Real.log T)| ≤ ε*T*(Real.log T)^2) :
    Tendsto (fun x => ∫ α in (2 : ℝ)..M,
      F_dyad_canon hRH x (Real.exp (Real.log x / α)) /
        (Real.exp (Real.log x / α) * (Real.log x) ^ 2) / α ^ 2) Filter.atTop (𝓝 0) := by
  let g_dyad : ℝ → ℝ → ℝ := fun x α =>
    F_dyad_canon hRH x (Real.exp (Real.log x / α)) /
      (Real.exp (Real.log x / α) * (Real.log x) ^ 2) / α ^ 2
  change Tendsto (fun x => ∫ α in (2 : ℝ)..M, g_dyad x α) Filter.atTop (𝓝 0)
  have hzero : (0 : ℝ) = ∫ _α in (2 : ℝ)..M, (0 : ℝ) := by simp
  rw [hzero]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 4 * Ct + 16 * Cc) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [Filter.eventually_ge_atTop (16 : ℝ)] with x hx
    have hint := (integral_F_dyad_subst hRH hx (by norm_num : (1 : ℝ) ≤ 2) hM2).1
    have hsub : Set.uIoc (2 : ℝ) M ⊆ Set.Icc (2 : ℝ) M := by
      rw [Set.uIoc_of_le hM2]
      exact Set.Ioc_subset_Icc_self
    exact (hint.mono_set hsub).aestronglyMeasurable
  · filter_upwards [Filter.eventually_ge_atTop (max 16 (Real.exp (4 * M)))] with x hx
    refine Filter.Eventually.of_forall fun α hα => ?_
    rw [Set.uIoc_of_le hM2] at hα
    have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
    have hL : 2 ≤ Real.log x := log_ge_two_of_ge_sixteen hx16
    have hL4M : 4 * M ≤ Real.log x := by
      rw [← Real.log_exp (4 * M)]
      exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
    set t : ℝ := Real.exp (Real.log x / α)
    have ht4 : 4 ≤ t := by
      have h1 : 4 ≤ Real.log x / α := by
        rw [le_div_iff₀ (by linarith [hα.1])]
        nlinarith [hα.2]
      have h2 : (4 : ℝ) ≤ Real.exp 4 := by
        have := Real.add_one_le_exp (4 : ℝ)
        linarith
      exact h2.trans (Real.exp_le_exp.mpr h1)
    have htx : t ≤ x := by
      calc
        t = Real.exp (Real.log x / α) := rfl
        _ ≤ Real.exp (Real.log x) :=
            Real.exp_le_exp.mpr (div_le_self (by linarith) (by linarith [hα.1]))
        _ = x := Real.exp_log (by linarith)
    have hnn : 0 ≤ g_dyad x α := by
      dsimp only [g_dyad]
      exact div_nonneg (div_nonneg (F_dyad_canon_nonneg hRH x t) (by positivity)) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    obtain ⟨Γt, hΓt⟩ := exists_full_Ioc hRH t
    have hdy := F_dyad_le_cum_add (x := x) hCc.le hcross ht4 le_rfl hΓt
    have hdy_eq : Fset x (Γt.filter (fun y => t / 2 < y ∧ y ≤ t)) = F_dyad_canon hRH x t :=
      (F_dyad_canon_eq hRH hΓt (by linarith) le_rfl x).symm
    have hcum_eq : Fset x (Γt.filter (fun y => y ≤ t)) = F_cum_canon hRH x t :=
      (F_cum_canon_eq hRH hΓt le_rfl x).symm
    rw [hdy_eq, hcum_eq] at hdy
    have htr := htriv x t (exists_full_Ioc hRH t).choose (by linarith) (exists_full_Ioc hRH t).choose_spec
    have hlog2t : Real.log (2 * t) ≤ 2 * Real.log x :=
      (Real.log_le_log (by linarith) (by linarith)).trans (log_two_mul_le_two_log hx16)
    have hsq2t : (Real.log (2 * t)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2t 2
      linarith [show (2 * Real.log x) ^ 2 = 4 * (Real.log x) ^ 2 by ring]
    have hFcum_le : F_cum_canon hRH x t ≤ 4 * Ct * t * (Real.log x) ^ 2 := by
      have htr' : F_cum_canon hRH x t ≤ Ct * t * (Real.log (2 * t)) ^ 2 := htr
      have hCt_t_nn : 0 ≤ Ct * t := by positivity
      nlinarith
    have hlogt3_le_2t : Real.log (t + 3) ≤ 2 * t := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < t + 3 by linarith)
      linarith
    have hlogt3_le_2L : Real.log (t + 3) ≤ 2 * Real.log x :=
      (Real.log_le_log (by linarith) (by linarith)).trans (log_add_three_le_two_log hx16)
    have hsqt3 : (Real.log (t + 3)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogt3_le_2L 2
      linarith [show (2 * Real.log x) ^ 2 = 4 * (Real.log x) ^ 2 by ring]
    have hcubet3 : (Real.log (t + 3)) ^ 3 ≤ 8 * t * (Real.log x) ^ 2 := by
      have h1 : (Real.log (t + 3)) ^ 3 = Real.log (t + 3) * (Real.log (t + 3)) ^ 2 := by ring
      rw [h1]
      have h2 := mul_le_mul hlogt3_le_2t hsqt3 (sq_nonneg _) (by linarith)
      linarith [show 2 * t * (4 * (Real.log x) ^ 2) = 8 * t * (Real.log x) ^ 2 by ring]
    have hFdy_le : F_dyad_canon hRH x t ≤ (4 * Ct + 16 * Cc) * t * (Real.log x) ^ 2 := by
      nlinarith
    have hdiv1 : F_dyad_canon hRH x t / (t * (Real.log x) ^ 2) ≤ 4 * Ct + 16 * Cc := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hα2 : 1 ≤ α ^ 2 := by nlinarith [hα.1]
    dsimp only [g_dyad]
    exact (div_le_self (div_nonneg (F_dyad_canon_nonneg hRH x t) (by positivity)) hα2).trans hdiv1
  · refine Filter.Eventually.of_forall fun α hα => ?_
    rw [Set.uIoc_of_le hM2] at hα
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨U, hU16, hU⟩ := h2' α hα.1 (η / 2) (by positivity)
    refine ⟨max 16 (Real.exp (α * Real.log U)), fun x hx => ?_⟩
    have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
    have hL : 2 ≤ Real.log x := log_ge_two_of_ge_sixteen hx16
    set t : ℝ := Real.exp (Real.log x / α)
    have ht_ge : U ≤ t := by
      have h1 : Real.exp (α * Real.log U) ≤ x := (le_max_right _ _).trans hx
      have h2 : α * Real.log U ≤ Real.log x := by
        rw [← Real.log_exp (α * Real.log U)]
        exact Real.log_le_log (Real.exp_pos _) h1
      have h3 : Real.log U ≤ Real.log x / α := by
        rw [le_div_iff₀ (by linarith [hα.1])]
        linarith
      calc
        U = Real.exp (Real.log U) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (Real.log x / α) := Real.exp_le_exp.mpr h3
    obtain ⟨Γ', hΓ'_raw, hbound⟩ := hU t ht_ge
    have hρ_eq : ∀ y : ℝ, (1 / 2 : ℂ) + Complex.I * (y : ℂ) = (1 / 2 : ℂ) + (y : ℂ) * Complex.I :=
      fun y => by ring
    have hΓ' : full (Set.Ioc (t / 2) t) Γ' := by
      intro y
      have h := hΓ'_raw y
      dsimp only [mult]
      simpa only [hρ_eq y] using h
    have hsum_eq : (∑ y ∈ Γ', ∑ z ∈ Γ',
        (analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (y : ℂ)) : ℝ) *
        (analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (z : ℂ)) : ℝ) *
        (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * α * Real.log t)) =
        F_dyad_canon hRH x t := by
      rw [F_dyad_canon_eq_full hRH (by linarith) hΓ' x]
      dsimp only [Fset, mult]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      have hαL : α * Real.log t = Real.log x := by
        dsimp only [t]
        rw [Real.log_exp]
        field_simp [show α ≠ 0 by linarith [hα.1]]
      rw [hρ_eq y, hρ_eq z, show (y - z) * α * Real.log t = (y - z) * (α * Real.log t) by ring, hαL]
      push_cast
      ring
    rw [hsum_eq, abs_of_nonneg (F_dyad_canon_nonneg hRH x t)] at hbound
    have hlogt : Real.log t ≤ Real.log x := by
      dsimp only [t]
      rw [Real.log_exp]
      exact div_le_self (by linarith) (by linarith [hα.1])
    have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    have hsqt : (Real.log t) ^ 2 ≤ (Real.log x) ^ 2 :=
      pow_le_pow_left₀ hlogt_nn hlogt 2
    have hF_le : F_dyad_canon hRH x t ≤ (η / 2) * t * (Real.log x) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsqt (show 0 ≤ (η / 2) * t by positivity)
      linarith
    have hnn : 0 ≤ g_dyad x α := by
      dsimp only [g_dyad]
      exact div_nonneg (div_nonneg (F_dyad_canon_nonneg hRH x t) (by positivity)) (by positivity)
    have hdiv1 : F_dyad_canon hRH x t / (t * (Real.log x) ^ 2) ≤ η / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hα2 : 1 ≤ α ^ 2 := by nlinarith [hα.1]
    have hgle : g_dyad x α ≤ η / 2 :=
      (div_le_self (div_nonneg (F_dyad_canon_nonneg hRH x t) (by positivity)) hα2).trans hdiv1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith

private lemma pc07_region2 (hRH : RiemannHypothesis) {Ct Cc M ε x : ℝ} {Γ : Finset ℝ}
    (hCt : 0 < Ct) (hCc : 0 < Cc) (hM2 : 2 ≤ M) (hM_pos : 0 < M) (hε : 0 < ε)
    (hx16 : 16 ≤ x) (hL_pos : 0 < Real.log x)
    (hLCt : 64 * Ct / ε ≤ Real.log x) (hLCc : M * (512 * Cc / ε) ≤ Real.log x)
    (ha4 : 4 ≤ Real.exp (Real.log x / M))
    (hab : Real.exp (Real.log x / M) ≤ Real.exp (Real.log x / 2))
    (hbx : Real.exp (Real.log x / 2) ≤ x) (hx4 : x ≤ 4 * x ^ 2)
    (hΓ : full (Set.Ioc 0 (4 * x ^ 2)) Γ)
    (htriv : ∀ x T : ℝ, ∀ Γ : Finset ℝ, 1 ≤ T → full (Set.Ioc 0 T) Γ →
      Fset x Γ ≤ Ct * T * (Real.log (2 * T)) ^ 2)
    (hcross : ∀ (T U : ℝ) (Γ : Finset ℝ), 2 ≤ T → T ≤ U → full (Set.Ioc 0 U) Γ →
      let A := Γ.filter (fun y => y ≤ T)
      let B := Γ.filter (fun y => T < y ∧ y ≤ U)
      (∑ y ∈ A, ∑ z ∈ B, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
        Cc * (Real.log (U + 3)) ^ 3)
    (hX2_bd : |∫ α in (2 : ℝ)..M,
      F_dyad_canon hRH x (Real.exp (Real.log x / α)) /
        (Real.exp (Real.log x / α) * (Real.log x) ^ 2) / α ^ 2| < ε / 16) :
    (∫ t in Set.Icc (Real.exp (Real.log x / M)) (Real.exp (Real.log x / 2)),
      Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2) ≤ (ε / 4) * (Real.log x) ^ 3 := by
  set a : ℝ := Real.exp (Real.log x / M)
  set b : ℝ := Real.exp (Real.log x / 2)
  let f : ℝ → ℝ := fun t => Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2
  let f_half : ℝ → ℝ := fun t => Fset x (Γ.filter (fun y => y ≤ t / 2)) / t ^ 2
  let f_dyad : ℝ → ℝ := fun t => Fset x (Γ.filter (fun y => t / 2 < y ∧ y ≤ t)) / t ^ 2
  let g_dyad : ℝ → ℝ → ℝ := fun x α =>
    F_dyad_canon hRH x (Real.exp (Real.log x / α)) /
      (Real.exp (Real.log x / α) * (Real.log x) ^ 2) / α ^ 2
  have hint_all : IntegrableOn f (Set.Icc (1 : ℝ) (4 * x ^ 2)) :=
    F_div_sq_integrable Γ x 1 (4 * x ^ 2) zero_lt_one
  have hf_ab : IntegrableOn f (Set.Icc a b) :=
    hint_all.mono_set (Set.Icc_subset_Icc (by linarith) (hbx.trans hx4))
  have h_pt : ∀ t ∈ Set.Icc a b,
      f t ≤ f_half t + f_dyad t + 2 * Cc * (Real.log (x + 3)) ^ 3 * ((1 : ℝ) / t ^ 2) := by
    intro t ht
    have ht4 : 4 ≤ t := ha4.trans ht.1
    have htx : t ≤ x := ht.2.trans hbx
    have hΓx : full (Set.Ioc 0 x) (Γ.filter (fun y => y ≤ x)) := full_filter_le hΓ hx4
    have hst := F_cum_le_half_add_dyad (x := x) hCc.le hcross ht4 htx hΓx
    have hf1 : (Γ.filter (fun y => y ≤ x)).filter (fun y => y ≤ t) =
        Γ.filter (fun y => y ≤ t) := by
      ext y; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hy, _⟩, h2⟩; exact ⟨hy, h2⟩
      · rintro ⟨hy, h2⟩; exact ⟨⟨hy, by linarith⟩, h2⟩
    have hf2 : (Γ.filter (fun y => y ≤ x)).filter (fun y => y ≤ t / 2) =
        Γ.filter (fun y => y ≤ t / 2) := by
      ext y; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hy, _⟩, h2⟩; exact ⟨hy, h2⟩
      · rintro ⟨hy, h2⟩; exact ⟨⟨hy, by linarith⟩, h2⟩
    have hf3 : (Γ.filter (fun y => y ≤ x)).filter (fun y => t / 2 < y ∧ y ≤ t) =
        Γ.filter (fun y => t / 2 < y ∧ y ≤ t) := by
      ext y; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hy, _⟩, h2⟩; exact ⟨hy, h2⟩
      · rintro ⟨hy, h2⟩; exact ⟨⟨hy, by linarith [h2.2]⟩, h2⟩
    rw [hf1, hf2, hf3] at hst
    have hdiv := div_le_div_of_nonneg_right hst (by positivity : (0 : ℝ) ≤ t ^ 2)
    dsimp only [f, f_half, f_dyad]
    rw [add_div, add_div] at hdiv
    rw [mul_one_div]
    exact hdiv
  have hint_dyad : IntegrableOn f_dyad (Set.Icc a b) :=
    F_dyad_div_sq_integrable Γ x a b (by linarith)
  have hint_invsq : IntegrableOn
      (fun t : ℝ => 2 * Cc * (Real.log (x + 3)) ^ 3 * ((1 : ℝ) / t ^ 2)) (Set.Icc a b) := by
    have hc : ContinuousOn
        (fun t : ℝ => 2 * Cc * (Real.log (x + 3)) ^ 3 * ((1 : ℝ) / t ^ 2)) (Set.Icc a b) :=
      continuousOn_const.mul (continuousOn_const.div (continuousOn_pow 2)
        (fun t ht => pow_ne_zero 2 (lt_of_lt_of_le (by linarith : (0 : ℝ) < a) ht.1).ne'))
    exact hc.integrableOn_Icc
  have hint_half : IntegrableOn f_half (Set.Icc a b) := by
    have hf_ab2 : IntegrableOn f (Set.Icc (a / 2) (b / 2)) :=
      hint_all.mono_set (Set.Icc_subset_Icc (by linarith) (by linarith [hbx, hx4]))
    have hf_ab2_ind : Integrable ((Set.Icc (a / 2) (b / 2)).indicator f) :=
      (integrable_indicator_iff measurableSet_Icc).mpr hf_ab2
    have hcomp_ind : Integrable (fun t : ℝ => (Set.Icc (a / 2) (b / 2)).indicator f ((1 / 2 : ℝ) * t)) :=
      hf_ab2_ind.comp_mul_left' (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have hcomp : IntegrableOn (fun t : ℝ => f (t / 2)) (Set.Icc a b) := by
      rw [← integrable_indicator_iff measurableSet_Icc]
      refine hcomp_ind.congr (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      by_cases ht : t ∈ Set.Icc a b
      · have ht2 : (1 / 2 : ℝ) * t ∈ Set.Icc (a / 2) (b / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [Set.indicator_of_mem ht2, Set.indicator_of_mem ht]
        congr 1; ring
      · have ht2 : (1 / 2 : ℝ) * t ∉ Set.Icc (a / 2) (b / 2) := by
          intro h; apply ht; exact ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem ht2, Set.indicator_of_notMem ht]
    have hmul : IntegrableOn (fun t : ℝ => (1 / 4 : ℝ) * f (t / 2)) (Set.Icc a b) :=
      hcomp.const_mul (1 / 4 : ℝ)
    refine hmul.congr_fun (fun t ht => ?_) measurableSet_Icc
    dsimp only [f, f_half]
    have hne : t ≠ 0 := (lt_of_lt_of_le (by linarith : (0 : ℝ) < a) ht.1).ne'
    set c : ℝ := Fset x (Γ.filter (fun y => y ≤ t / 2))
    have hsq2 : (t / 2) ^ 2 = t ^ 2 / 4 := by ring
    rw [hsq2]
    field_simp [hne]
  have hint_hd : IntegrableOn (fun t => f_half t + f_dyad t) (Set.Icc a b) :=
    hint_half.add hint_dyad
  have hint_rhs_all : IntegrableOn
      (fun t => (f_half t + f_dyad t) + 2 * Cc * (Real.log (x + 3)) ^ 3 * ((1 : ℝ) / t ^ 2))
      (Set.Icc a b) := hint_hd.add hint_invsq
  have hmono := MeasureTheory.setIntegral_mono_on hf_ab hint_rhs_all measurableSet_Icc h_pt
  rw [MeasureTheory.integral_add hint_hd hint_invsq,
      MeasureTheory.integral_add hint_half hint_dyad] at hmono
  have hhalf_eq : (∫ t in Set.Icc a b, f_half t) =
      (1 / 2 : ℝ) * (∫ u in Set.Icc (a / 2) (b / 2), f u) := by
    have h1 : (∫ t in Set.Icc a b, f_half t) =
        ∫ t in Set.Icc a b, (1 / 4 : ℝ) * f (t / 2) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      dsimp only [f, f_half]
      have hne : t ≠ 0 := (lt_of_lt_of_le (by linarith : (0 : ℝ) < a) ht.1).ne'
      set c : ℝ := Fset x (Γ.filter (fun y => y ≤ t / 2))
      have hsq2 : (t / 2) ^ 2 = t ^ 2 / 4 := by ring
      rw [hsq2]
      field_simp [hne]
    rw [h1, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_comp_div (f := f) (by norm_num : (2 : ℝ) ≠ 0), smul_eq_mul,
        intervalIntegral.integral_of_le (by linarith : a / 2 ≤ b / 2),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    ring
  have hhalf_le : (∫ u in Set.Icc (a / 2) (b / 2), f u) ≤
      (∫ u in Set.Icc (a / 2) a, f u) + (∫ u in Set.Icc a b, f u) := by
    have hf_a2b : IntegrableOn f (Set.Icc (a / 2) b) :=
      hint_all.mono_set (Set.Icc_subset_Icc (by linarith) (hbx.trans hx4))
    have hf_a2a : IntegrableOn f (Set.Icc (a / 2) a) :=
      hf_a2b.mono_set (Set.Icc_subset_Icc_right hab)
    have hsub_le : (∫ u in Set.Icc (a / 2) (b / 2), f u) ≤ ∫ u in Set.Icc (a / 2) b, f u :=
      MeasureTheory.setIntegral_mono_set hf_a2b
        (Filter.Eventually.of_forall fun u => div_nonneg (Fset_nonneg x _) (sq_nonneg _))
        (Filter.Eventually.of_forall fun u hu => ⟨hu.1, hu.2.trans (by linarith)⟩)
    rw [integral_Icc_split (by linarith : a / 2 ≤ a) hab hf_a2a hf_ab] at hsub_le
    exact hsub_le
  have hterm_a2a : (∫ u in Set.Icc (a / 2) a, f u) ≤ (ε / 16) * (Real.log x) ^ 3 := by
    have hf_a2a : IntegrableOn f (Set.Icc (a / 2) a) :=
      hint_all.mono_set (Set.Icc_subset_Icc (by linarith) (hab.trans (hbx.trans hx4)))
    have hdom : ∀ u ∈ Set.Icc (a / 2) a, f u ≤ (4 * Ct * (Real.log x) ^ 2) * ((1 : ℝ) / u) := by
      intro u hu
      have hu1 : 1 ≤ u := by linarith [hu.1]
      have hu4 : u ≤ 4 * x ^ 2 := hu.2.trans (hab.trans (hbx.trans hx4))
      have htr := htriv x u (Γ.filter (fun y => y ≤ u)) hu1 (full_filter_le hΓ hu4)
      have hlog2u : Real.log (2 * u) ≤ 2 * Real.log x :=
        (Real.log_le_log (by linarith) (by linarith [hu.2, hab, hbx])).trans
          (log_two_mul_le_two_log hx16)
      have hsq : (Real.log (2 * u)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
        have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2u 2
        linarith [show (2 * Real.log x) ^ 2 = 4 * (Real.log x) ^ 2 by ring]
      dsimp only [f]
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
      rw [div_le_iff₀ (sq_pos_of_pos hu_pos)]
      have hrhs : (4 * Ct * (Real.log x) ^ 2) * (1 / u) * u ^ 2 = 4 * Ct * u * (Real.log x) ^ 2 := by
        field_simp [hu_pos.ne']
      have htr' : Fset x (Γ.filter (fun y => y ≤ u)) ≤ Ct * u * (Real.log (2 * u)) ^ 2 := htr
      have hCt_u_nn : 0 ≤ Ct * u := by positivity
      nlinarith
    have hint_rhs : IntegrableOn (fun u : ℝ => (4 * Ct * (Real.log x) ^ 2) * ((1 : ℝ) / u))
        (Set.Icc (a / 2) a) := by
      have hc : ContinuousOn (fun u : ℝ => (4 * Ct * (Real.log x) ^ 2) * ((1 : ℝ) / u))
          (Set.Icc (a / 2) a) :=
        continuousOn_const.mul (continuousOn_const.div continuousOn_id
          (fun u hu => (lt_of_lt_of_le (by linarith : (0 : ℝ) < a / 2) hu.1).ne'))
      exact hc.integrableOn_Icc
    have hint_le := MeasureTheory.setIntegral_mono_on hf_a2a hint_rhs measurableSet_Icc hdom
    rw [MeasureTheory.integral_const_mul, integral_inv_Icc (by linarith) (by linarith)] at hint_le
    have hdiv2 : a / (a / 2) = 2 := by field_simp [show a ≠ 0 by linarith]
    rw [hdiv2] at hint_le
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [← Real.log_exp 1]
      exact Real.log_le_log (by norm_num) h2e
    have h1 : 4 * Ct * (Real.log x) ^ 2 * Real.log 2 ≤ 4 * Ct * (Real.log x) ^ 2 :=
      mul_le_of_le_one_right (by positivity) hlog2_le
    have h2 : 4 * Ct ≤ (ε / 16) * Real.log x := by
      have h := mul_le_mul_of_nonneg_left hLCt hε.le
      have heq : ε * (64 * Ct / ε) = 64 * Ct := by field_simp [hε.ne']
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.log x))
    linarith [show (ε / 16) * Real.log x * (Real.log x) ^ 2 = (ε / 16) * (Real.log x) ^ 3 by ring]
  have hterm_dyad : 2 * (∫ t in Set.Icc a b, f_dyad t) ≤ (ε / 8) * (Real.log x) ^ 3 := by
    have hsub := (integral_F_dyad_subst hRH hx16 (by norm_num : (1 : ℝ) ≤ 2) hM2).2
    have hcongr : (∫ t in Set.Icc a b, f_dyad t) =
        ∫ t in Set.Icc a b, F_dyad_canon hRH x t / t ^ 2 := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      dsimp only [f_dyad]
      rw [F_dyad_canon_eq hRH hΓ (by linarith [ht.1]) (ht.2.trans (hbx.trans hx4)) x]
    rw [hcongr]
    have hval : (∫ t in Set.Icc a b, F_dyad_canon hRH x t / t ^ 2) =
        (Real.log x) ^ 3 * (∫ α in (2 : ℝ)..M, g_dyad x α) := by
      have hsub' : (1 / (Real.log x) ^ 3) * (∫ t in Set.Icc a b, F_dyad_canon hRH x t / t ^ 2) =
          ∫ α in (2 : ℝ)..M, g_dyad x α := hsub
      rw [← hsub']
      field_simp [hL_pos.ne']
    rw [hval]
    have hlt := (abs_lt.mp hX2_bd).2
    have hprod := mul_le_mul_of_nonneg_left hlt.le (pow_nonneg hL_pos.le 3)
    linarith [show 2 * ((Real.log x) ^ 3 * (ε / 16)) = (ε / 8) * (Real.log x) ^ 3 by ring]
  have hterm_cr : 2 * (∫ t in Set.Icc a b,
      2 * Cc * (Real.log (x + 3)) ^ 3 * ((1 : ℝ) / t ^ 2)) ≤ (ε / 16) * (Real.log x) ^ 3 := by
    rw [MeasureTheory.integral_const_mul, integral_inv_sq_Icc (by linarith) hab]
    have hinv_le : 1 / a - 1 / b ≤ 1 / a := by
      have : 0 ≤ 1 / b := by positivity
      linarith
    have hlog3 : Real.log (x + 3) ≤ 2 * Real.log x := log_add_three_le_two_log hx16
    have hcube : (Real.log (x + 3)) ^ 3 ≤ 8 * (Real.log x) ^ 3 := by
      have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog3 3
      linarith [show (2 * Real.log x) ^ 3 = 8 * (Real.log x) ^ 3 by ring]
    have h1 : 2 * (2 * Cc * (Real.log (x + 3)) ^ 3 * (1 / a - 1 / b)) ≤
        32 * Cc * (Real.log x) ^ 3 / a := by
      have hnn : 0 ≤ 2 * Cc * (Real.log (x + 3)) ^ 3 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ x + 3 by linarith)
        positivity
      have ha1 := mul_le_mul_of_nonneg_left hinv_le hnn
      have ha2 : 4 * Cc * (Real.log (x + 3)) ^ 3 * (1 / a) ≤
          32 * Cc * (Real.log x) ^ 3 / a := by
        rw [mul_one_div, div_le_div_iff_of_pos_right (by linarith : 0 < a)]
        nlinarith
      linarith
    have ha_ge : 512 * Cc / ε ≤ a := by
      have hdivM : 512 * Cc / ε ≤ Real.log x / M := by
        rw [le_div_iff₀ hM_pos]
        linarith
      have hexp : Real.log x / M + 1 ≤ a := Real.add_one_le_exp (Real.log x / M)
      linarith
    have hdiv : 32 * Cc / a ≤ ε / 16 := by
      rw [div_le_iff₀ (by linarith)]
      have h := mul_le_mul_of_nonneg_left ha_ge hε.le
      have heq : ε * (512 * Cc / ε) = 512 * Cc := by field_simp [hε.ne']
      linarith
    have hprod := mul_le_mul_of_nonneg_right hdiv (pow_nonneg hL_pos.le 3)
    have hlhs_eq : 32 * Cc * (Real.log x) ^ 3 / a = (32 * Cc / a) * (Real.log x) ^ 3 := by ring
    linarith
  linarith

lemma pc07_main :
    (RiemannHypothesis →
      let ρ : ℝ → ℂ := fun y => (1 / 2 : ℂ) + (y : ℂ) * Complex.I
      let mult' : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
      let full' : Set ℝ → Finset ℝ → Prop := fun I Γ =>
        ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult' y
      ∀ α : ℝ, 1 < α → α ≤ 2 →
        ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 16 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          ∀ Γ : Finset ℝ, full' (Set.Ioc 0 T) Γ →
            let x : ℝ := Real.rpow T α
            let F : ℝ := ∑ y ∈ Γ, ∑ z ∈ Γ, ((mult' y * mult' z : ℕ) : ℝ) *
              (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
            F ≤ ε * T * (Real.log T) ^ 2) →
    (RiemannHypothesis →
      let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
      let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
      let full' := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y
      ∀ α : ℝ, 2 < α → ∀ ε : ℝ, 0 < ε →
       ∃ U : ℝ, 16 ≤ U ∧ ∀ T : ℝ, U ≤ T →
       ∃ Γ : Finset ℝ, full' Γ (Set.Ioc (T/2) T) ∧
       |∑ y ∈ Γ, ∑ z ∈ Γ, (m y:ℝ)*m z*(4/(4+(y-z)^2))*
          Real.cos ((y-z)*α*Real.log T)| ≤ ε*T*(Real.log T)^2) →
    (RiemannHypothesis →
      let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
      let S : ℕ → ℝ := fun N =>
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z a * z b
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |S N| ≤ ε * (N : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
  intro h1 h2 hRH
  refine Conjectures.TriangleLogSaving.Q08 hRH ?_
  intro ε hε
  obtain ⟨Ct, hCt, htriv⟩ := F_trivial_upper hRH
  obtain ⟨Cm, hCm, hmont⟩ := montgomery_F_upper hRH
  obtain ⟨Cc, hCc, hcross⟩ := cross_sum_bound hRH
  have h1' := h1 hRH
  have h2' := h2 hRH
  let M : ℝ := max 3 (16 * Ct / ε)
  have hM3 : 3 ≤ M := le_max_left _ _
  have hM2 : 2 ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  let g_cum : ℝ → ℝ → ℝ := fun x α =>
    F_cum_canon hRH x (Real.exp (Real.log x / α)) /
      (Real.exp (Real.log x / α) * (Real.log x) ^ 2) / α ^ 2
  let g_dyad : ℝ → ℝ → ℝ := fun x α =>
    F_dyad_canon hRH x (Real.exp (Real.log x / α)) /
      (Real.exp (Real.log x / α) * (Real.log x) ^ 2) / α ^ 2
  have htend_cum : Tendsto (fun x => ∫ α in (1 : ℝ)..2, g_cum x α) Filter.atTop (𝓝 0) :=
    pc07_tendsto_cum hRH hCt htriv h1'
  have htend_dyad : Tendsto (fun x => ∫ α in (2 : ℝ)..M, g_dyad x α) Filter.atTop (𝓝 0) :=
    pc07_tendsto_dyad hRH hCt hCc hM2 htriv hcross h2'
  -- Extract thresholds X1, X2 from htend_cum and htend_dyad
  have hX1_ex : ∃ X1 : ℝ, ∀ x : ℝ, X1 ≤ x → |∫ α in (1 : ℝ)..2, g_cum x α| < ε / 4 := by
    have h := (Metric.tendsto_atTop.mp htend_cum) (ε / 4) (by positivity)
    rcases h with ⟨X1, hX1⟩
    exact ⟨X1, fun x hx => by simpa only [Real.dist_eq, sub_zero] using hX1 x hx⟩
  have hX2_ex : ∃ X2 : ℝ, ∀ x : ℝ, X2 ≤ x → |∫ α in (2 : ℝ)..M, g_dyad x α| < ε / 16 := by
    have h := (Metric.tendsto_atTop.mp htend_dyad) (ε / 16) (by positivity)
    rcases h with ⟨X2, hX2⟩
    exact ⟨X2, fun x hx => by simpa only [Real.dist_eq, sub_zero] using hX2 x hx⟩
  obtain ⟨X1, hX1⟩ := hX1_ex
  obtain ⟨X2, hX2⟩ := hX2_ex
  let L0 : ℝ := max (4 * M) (max (16 * Cm / ε) (max (64 * Ct / ε) (M * (512 * Cc / ε))))
  let X : ℝ := max 16 (max (Real.exp L0) (max X1 X2))
  refine ⟨X, le_max_left _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hxL0 : L0 ≤ Real.log x := by
    rw [← Real.log_exp L0]
    exact Real.log_le_log (Real.exp_pos L0) (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
  have hxX1 : X1 ≤ x :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
  have hxX2 : X2 ≤ x :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
  have hL : 2 ≤ Real.log x := log_ge_two_of_ge_sixteen hx16
  have hL_pos : 0 < Real.log x := by linarith
  have hL4M : 4 * M ≤ Real.log x := (le_max_left _ _).trans hxL0
  have hLCm : 16 * Cm / ε ≤ Real.log x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hxL0
  have hLCt : 64 * Ct / ε ≤ Real.log x :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hxL0
  have hLCc : M * (512 * Cc / ε) ≤ Real.log x :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hxL0
  obtain ⟨Γ, hΓ⟩ := exists_full_Ioc hRH (4 * x ^ 2)
  have hF_eq_Fset : ∀ t : ℝ,
      (∑ y ∈ Γ.filter (fun y => y ≤ t), ∑ z ∈ Γ.filter (fun y => y ≤ t),
        ((analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) *
          analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (z : ℂ) * Complex.I) : ℕ) : ℝ) *
          4 / (4 + (y - z) ^ 2) * Real.cos ((y - z) * Real.log x)) =
      Fset x (Γ.filter (fun y => y ≤ t)) := by
    intro t
    dsimp only [Fset, mult]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  have hF_nn : ∀ t : ℝ, 0 ≤ Fset x (Γ.filter (fun y => y ≤ t)) := fun t => Fset_nonneg x _
  have hint_all : IntegrableOn
      (fun t => Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2)
      (Set.Icc (1 : ℝ) (4 * x ^ 2)) :=
    F_div_sq_integrable Γ x 1 (4 * x ^ 2) zero_lt_one
  refine ⟨Γ, hΓ, ?_, ?_⟩
  · refine hint_all.congr_fun (fun t _ => ?_) measurableSet_Icc
    dsimp only
    rw [hF_eq_Fset t, abs_of_nonneg (hF_nn t)]
  have hint_eq : (∫ t in Set.Icc (1 : ℝ) (4 * x ^ 2),
      |∑ y ∈ Γ.filter (fun y => y ≤ t), ∑ z ∈ Γ.filter (fun y => y ≤ t),
        ((analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) *
          analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (z : ℂ) * Complex.I) : ℕ) : ℝ) *
          4 / (4 + (y - z) ^ 2) * Real.cos ((y - z) * Real.log x)| / t ^ 2) =
      ∫ t in Set.Icc (1 : ℝ) (4 * x ^ 2), Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2 := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    rw [hF_eq_Fset t, abs_of_nonneg (hF_nn t)]
  dsimp only
  rw [hint_eq]
  -- Split [1, 4*x^2] at a = exp(L/M), b = exp(L/2), x
  set a : ℝ := Real.exp (Real.log x / M)
  set b : ℝ := Real.exp (Real.log x / 2)
  have ha4 : 4 ≤ a := by
    have h1 : 4 ≤ Real.log x / M := by rw [le_div_iff₀ hM_pos]; linarith
    have h2 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact h2.trans (Real.exp_le_exp.mpr h1)
  have h1a : 1 ≤ a := by linarith
  have hab : a ≤ b := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL_pos.le (by norm_num) hM2)
  have hbx : b ≤ x := by
    calc
      b = Real.exp (Real.log x / 2) := rfl
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by linarith)
      _ = x := Real.exp_log (by linarith)
  have hx4 : x ≤ 4 * x ^ 2 := by nlinarith
  let f : ℝ → ℝ := fun t => Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2
  have hf_1a : IntegrableOn f (Set.Icc 1 a) :=
    hint_all.mono_set (Set.Icc_subset_Icc_right (hab.trans (hbx.trans hx4)))
  have hf_ab : IntegrableOn f (Set.Icc a b) :=
    hint_all.mono_set (Set.Icc_subset_Icc h1a (hbx.trans hx4))
  have hf_bx : IntegrableOn f (Set.Icc b x) :=
    hint_all.mono_set (Set.Icc_subset_Icc (h1a.trans hab) hx4)
  have hf_x4 : IntegrableOn f (Set.Icc x (4 * x ^ 2)) :=
    hint_all.mono_set (Set.Icc_subset_Icc_left (h1a.trans (hab.trans hbx)))
  have hsplit : (∫ t in Set.Icc (1 : ℝ) (4 * x ^ 2), f t) =
      (∫ t in Set.Icc 1 a, f t) + (∫ t in Set.Icc a b, f t) +
      (∫ t in Set.Icc b x, f t) + (∫ t in Set.Icc x (4 * x ^ 2), f t) := by
    have hf_1b : IntegrableOn f (Set.Icc 1 b) :=
      hint_all.mono_set (Set.Icc_subset_Icc_right (hbx.trans hx4))
    have hf_1x : IntegrableOn f (Set.Icc 1 x) :=
      hint_all.mono_set (Set.Icc_subset_Icc_right hx4)
    rw [integral_Icc_split (h1a.trans (hab.trans hbx)) hx4 hf_1x hf_x4,
        integral_Icc_split (h1a.trans hab) hbx hf_1b hf_bx,
        integral_Icc_split h1a hab hf_1a hf_ab]
  -- Region 1: [1, a]
  have hR1 : (∫ t in Set.Icc 1 a, f t) ≤ (ε / 4) * (Real.log x) ^ 3 := by
    have hdom : ∀ t ∈ Set.Icc (1 : ℝ) a, f t ≤ (4 * Ct * (Real.log x) ^ 2) * ((1 : ℝ) / t) := by
      intro t ht
      have ht4x2 : t ≤ 4 * x ^ 2 := ht.2.trans (hab.trans (hbx.trans hx4))
      have htr := htriv x t (Γ.filter (fun y => y ≤ t)) ht.1 (full_filter_le hΓ ht4x2)
      have hlog2t : Real.log (2 * t) ≤ 2 * Real.log x :=
        (Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2, hab, hbx])).trans
          (log_two_mul_le_two_log hx16)
      have hsq : (Real.log (2 * t)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
        have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith [ht.1])) hlog2t 2
        linarith [show (2 * Real.log x) ^ 2 = 4 * (Real.log x) ^ 2 by ring]
      dsimp only [f]
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      rw [div_le_iff₀ (sq_pos_of_pos ht_pos)]
      have hrhs : (4 * Ct * (Real.log x) ^ 2) * (1 / t) * t ^ 2 = 4 * Ct * t * (Real.log x) ^ 2 := by
        field_simp [ht_pos.ne']
      have htr' : Fset x (Γ.filter (fun y => y ≤ t)) ≤ Ct * t * (Real.log (2 * t)) ^ 2 := htr
      have hCt_t_nn : 0 ≤ Ct * t := by positivity
      nlinarith
    have hint_rhs : IntegrableOn (fun t : ℝ => (4 * Ct * (Real.log x) ^ 2) * ((1 : ℝ) / t))
        (Set.Icc 1 a) := by
      have hc : ContinuousOn (fun t : ℝ => (4 * Ct * (Real.log x) ^ 2) * ((1 : ℝ) / t))
          (Set.Icc 1 a) :=
        continuousOn_const.mul (continuousOn_const.div continuousOn_id
          (fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne'))
      exact hc.integrableOn_Icc
    have hint_le := MeasureTheory.setIntegral_mono_on hf_1a hint_rhs measurableSet_Icc hdom
    rw [MeasureTheory.integral_const_mul, integral_inv_Icc zero_lt_one h1a, div_one] at hint_le
    have hloga : Real.log a = Real.log x / M := Real.log_exp _
    rw [hloga] at hint_le
    have hM_ge : 16 * Ct / ε ≤ M := le_max_right _ _
    have hinv : 4 * Ct / M ≤ ε / 4 := by
      rw [div_le_iff₀ hM_pos]
      have h := mul_le_mul_of_nonneg_left hM_ge hε.le
      have heq : ε * (16 * Ct / ε) = 16 * Ct := by field_simp [hε.ne']
      linarith
    have hprod := mul_le_mul_of_nonneg_right hinv (pow_nonneg hL_pos.le 3)
    have hlhs_eq : 4 * Ct * (Real.log x) ^ 2 * (Real.log x / M) = (4 * Ct / M) * (Real.log x) ^ 3 := by
      ring
    linarith
  -- Region 4: [x, 4*x^2]
  have hR4 : (∫ t in Set.Icc x (4 * x ^ 2), f t) ≤ (ε / 4) * (Real.log x) ^ 3 := by
    have hdom : ∀ t ∈ Set.Icc x (4 * x ^ 2), f t ≤ (Cm * Real.log x) * ((1 : ℝ) / t) := by
      intro t ht
      have ht8 : t ≤ 8 * x ^ 2 := by nlinarith [ht.2]
      have hmt := hmont x t (by linarith) ht.1 ht8 (Γ.filter (fun y => y ≤ t))
        (full_filter_le hΓ ht.2)
      dsimp only [f]
      have ht_pos : 0 < t := lt_of_lt_of_le (by linarith : (0 : ℝ) < x) ht.1
      rw [div_le_iff₀ (sq_pos_of_pos ht_pos)]
      have hrhs : (Cm * Real.log x) * (1 / t) * t ^ 2 = Cm * t * Real.log x := by
        field_simp [ht_pos.ne']
      have hmt' : Fset x (Γ.filter (fun y => y ≤ t)) ≤ Cm * t * Real.log x := hmt
      linarith
    have hint_rhs : IntegrableOn (fun t : ℝ => (Cm * Real.log x) * ((1 : ℝ) / t))
        (Set.Icc x (4 * x ^ 2)) := by
      have hc : ContinuousOn (fun t : ℝ => (Cm * Real.log x) * ((1 : ℝ) / t))
          (Set.Icc x (4 * x ^ 2)) :=
        continuousOn_const.mul (continuousOn_const.div continuousOn_id
          (fun t ht => (lt_of_lt_of_le (by linarith : (0 : ℝ) < x) ht.1).ne'))
      exact hc.integrableOn_Icc
    have hint_le := MeasureTheory.setIntegral_mono_on hf_x4 hint_rhs measurableSet_Icc hdom
    rw [MeasureTheory.integral_const_mul, integral_inv_Icc (by linarith) hx4] at hint_le
    have hlog_le : Real.log (4 * x ^ 2 / x) ≤ 2 * Real.log x := by
      have hratio : 4 * x ^ 2 / x ≤ x ^ 2 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      calc
        Real.log (4 * x ^ 2 / x) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) hratio
        _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
    have h1 : Cm * Real.log x * Real.log (4 * x ^ 2 / x) ≤ 2 * Cm * (Real.log x) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ Cm * Real.log x)
      linarith [show Cm * Real.log x * (2 * Real.log x) = 2 * Cm * (Real.log x) ^ 2 by ring]
    have h2 : 2 * Cm ≤ (ε / 4) * Real.log x := by
      have h := mul_le_mul_of_nonneg_left hLCm hε.le
      have heq : ε * (16 * Cm / ε) = 16 * Cm := by field_simp [hε.ne']
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.log x))
    linarith [show (ε / 4) * Real.log x * (Real.log x) ^ 2 = (ε / 4) * (Real.log x) ^ 3 by ring]
  -- Region 3: [b, x] via subst + DCT 1
  have hR3 : (∫ t in Set.Icc b x, f t) ≤ (ε / 4) * (Real.log x) ^ 3 := by
    have hsub := (integral_F_cum_subst hRH hx16 le_rfl (by norm_num : (1 : ℝ) ≤ 2)).2
    have hx_exp : Real.exp (Real.log x / 1) = x := by
      rw [div_one, Real.exp_log (by linarith)]
    rw [hx_exp] at hsub
    have hcongr : (∫ t in Set.Icc b x, f t) = ∫ t in Set.Icc b x, F_cum_canon hRH x t / t ^ 2 := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      dsimp only [f]
      rw [F_cum_canon_eq hRH hΓ (ht.2.trans hx4) x]
    rw [hcongr]
    have hval : (∫ t in Set.Icc b x, F_cum_canon hRH x t / t ^ 2) =
        (Real.log x) ^ 3 * (∫ α in (1 : ℝ)..2, g_cum x α) := by
      have hsub' : (1 / (Real.log x) ^ 3) * (∫ t in Set.Icc b x, F_cum_canon hRH x t / t ^ 2) =
          ∫ α in (1 : ℝ)..2, g_cum x α := hsub
      rw [← hsub']
      field_simp [hL_pos.ne']
    rw [hval]
    have hlt := (abs_lt.mp (hX1 x hxX1)).2
    have hprod := mul_le_mul_of_nonneg_left hlt.le (pow_nonneg hL_pos.le 3)
    linarith [show (Real.log x) ^ 3 * (ε / 4) = (ε / 4) * (Real.log x) ^ 3 by ring]
  -- Region 2: [a, b] via pc07_region2
  have hR2 : (∫ t in Set.Icc a b, f t) ≤ (ε / 4) * (Real.log x) ^ 3 :=
    pc07_region2 hRH hCt hCc hM2 hM_pos hε hx16 hL_pos hLCt hLCc ha4 hab hbx hx4 hΓ
      htriv hcross (hX2 x hxX2)
  rw [hsplit]
  linarith

end

end Conjectures.TriangleLogSaving.Pc07Proof

theorem Conjectures.TriangleLogSaving.Pc07 : ((
  RiemannHypothesis →
    let ρ : ℝ → ℂ := fun y => (1 / 2 : ℂ) + (y : ℂ) * Complex.I
    let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
    let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
      ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
    ∀ α : ℝ, 1 < α → α ≤ 2 →
      ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 16 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
        ∀ Γ : Finset ℝ, full (Set.Ioc 0 T) Γ →
          let x : ℝ := Real.rpow T α
          let F : ℝ := ∑ y ∈ Γ, ∑ z ∈ Γ, ((mult y * mult z : ℕ) : ℝ) *
            (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
          F ≤ ε * T * (Real.log T) ^ 2
) →
(
  RiemannHypothesis →
  let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
  let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
  let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y

  ∀ α : ℝ, 2 < α → ∀ ε : ℝ, 0 < ε →
   ∃ U : ℝ, 16 ≤ U ∧ ∀ T : ℝ, U ≤ T →
   ∃ Γ : Finset ℝ, full Γ (Set.Ioc (T/2) T) ∧
   |∑ y ∈ Γ, ∑ z ∈ Γ, (m y:ℝ)*m z*(4/(4+(y-z)^2))*
      Real.cos ((y-z)*α*Real.log T)| ≤ ε*T*(Real.log T)^2
) →
(
  RiemannHypothesis →
    let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
    let S : ℕ → ℝ := fun N =>
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z a * z b
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      |S N| ≤ ε * (N : ℝ) * (Real.log (N : ℝ)) ^ 3
)) := Conjectures.TriangleLogSaving.Pc07Proof.pc07_main
