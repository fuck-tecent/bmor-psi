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

namespace Conjectures.TriangleLogSaving.Pc12Proof

open MeasureTheory Set Finset AnalyticNumberTheory.RiemannZeta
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

lemma full_filter_eq {U1 U2 t : ℝ} {Γ1 Γ2 : Finset ℝ}
    (h1 : full (Set.Ioc 0 U1) Γ1) (h2 : full (Set.Ioc 0 U2) Γ2)
    (ht1 : t ≤ U1) (ht2 : t ≤ U2) :
    Γ1.filter (fun y => y ≤ t) = Γ2.filter (fun y => y ≤ t) := by
  ext y
  simp only [Finset.mem_filter, h1 y, h2 y, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨h0, _⟩, hm⟩, hle⟩
    exact ⟨⟨⟨h0, hle.trans ht2⟩, hm⟩, hle⟩
  · rintro ⟨⟨⟨h0, _⟩, hm⟩, hle⟩
    exact ⟨⟨⟨h0, hle.trans ht1⟩, hm⟩, hle⟩

lemma full_dyad_eq {U1 U2 t : ℝ} {Γ1 Γ2 : Finset ℝ}
    (h1 : full (Set.Ioc 0 U1) Γ1) (h2 : full (Set.Ioc 0 U2) Γ2)
    (ht1 : t ≤ U1) (ht2 : t ≤ U2) :
    Γ1.filter (fun y => t / 2 < y ∧ y ≤ t) = Γ2.filter (fun y => t / 2 < y ∧ y ≤ t) := by
  ext y
  simp only [Finset.mem_filter, h1 y, h2 y, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨h0, _⟩, hm⟩, hlo, hhi⟩
    exact ⟨⟨⟨h0, hhi.trans ht2⟩, hm⟩, hlo, hhi⟩
  · rintro ⟨⟨⟨h0, _⟩, hm⟩, hlo, hhi⟩
    exact ⟨⟨⟨h0, hhi.trans ht1⟩, hm⟩, hlo, hhi⟩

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
  | zero =>
    simp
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

lemma exp_rpow_two_thirds_ge {x : ℝ} (hx : 16 ≤ x) :
    (Real.log x) ^ 2 / 6 ≤ Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) := by
  have hL : 2 ≤ Real.log x := log_ge_two_of_ge_sixteen hx
  set w : ℝ := (Real.log x) ^ (2 / 3 : ℝ)
  have hw_nn : 0 ≤ w := Real.rpow_nonneg (by linarith) _
  have hw3 : w ^ 3 = (Real.log x) ^ 2 := by
    dsimp only [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hsum := Real.sum_le_exp_of_nonneg hw_nn 4
  have hexp : ∑ i ∈ Finset.range 4, w ^ i / (i.factorial : ℝ) =
      1 + w + w ^ 2 / 2 + w ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hexp, hw3] at hsum
  nlinarith [sq_nonneg w]

lemma rpow_two_thirds_le_div {x c : ℝ} (hx : 16 ≤ x) (hc : 0 < c) (hL : c ^ 3 ≤ Real.log x) :
    (Real.log x) ^ (2 / 3 : ℝ) ≤ Real.log x / c := by
  have hL2 : 2 ≤ Real.log x := log_ge_two_of_ge_sixteen hx
  have hLpos : 0 < Real.log x := by linarith
  have hw3 : ((Real.log x) ^ (2 / 3 : ℝ)) ^ 3 = (Real.log x) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    norm_num
  refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
  rw [hw3, div_pow]
  rw [le_div_iff₀ (pow_pos hc 3)]
  have hcube : (Real.log x) ^ 3 = (Real.log x) ^ 2 * Real.log x := by ring
  rw [hcube]
  exact mul_le_mul_of_nonneg_left hL (sq_nonneg _)

lemma F_dyad_le_cum_add (_hRH : RiemannHypothesis) {Cc : ℝ}
    (hCc : ∀ (T U : ℝ) (Γ : Finset ℝ), 2 ≤ T → T ≤ U → full (Set.Ioc 0 U) Γ →
      let A := Γ.filter (fun y => y ≤ T)
      let B := Γ.filter (fun y => T < y ∧ y ≤ U)
      (∑ y ∈ A, ∑ z ∈ B, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
        Cc * (Real.log (U + 3)) ^ 3)
    {x U t : ℝ} {Γ : Finset ℝ} (ht4 : 4 ≤ t) (htU : t ≤ U) (hΓ : full (Set.Ioc 0 U) Γ) :
    Fset x (Γ.filter (fun y => t / 2 < y ∧ y ≤ t)) ≤
      Fset x (Γ.filter (fun y => y ≤ t)) + 2 * Cc * (Real.log (U + 3)) ^ 3 := by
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
  have hlog : Real.log (t + 3) ≤ Real.log (U + 3) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_nn : 0 ≤ Real.log (t + 3) := Real.log_nonneg (by linarith)
  have hcube : (Real.log (t + 3)) ^ 3 ≤ (Real.log (U + 3)) ^ 3 :=
    pow_le_pow_left₀ hlog_nn hlog 3
  have hCc_nn : 0 ≤ Cc := by
    have h0 : (0 : ℝ) ≤ ∑ y ∈ A, ∑ z ∈ Γ.filter (fun y => t / 2 < y ∧ y ≤ t),
        ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hlpos : 0 < (Real.log (t + 3)) ^ 3 := by
      have : 1 ≤ Real.log (t + 3) := by
        linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ t + 3)]
      positivity
    nlinarith
  have habs := abs_le.mp (hcross1.trans hcross2)
  nlinarith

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

lemma pc12_part1 :
    (RiemannHypothesis →
      let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
      let mult' : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
      let full' : Set ℝ → Finset ℝ → Prop := fun I Γ =>
        ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult' y
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∃ Γ : Finset ℝ, full' (Set.Ioc 0 x) Γ ∧
      let F : ℝ → ℝ := fun t =>
        let S := Γ.filter (fun y => y ≤ t)
        ∑ y ∈ S, ∑ z ∈ S, ((mult' y*mult' z:ℕ):ℝ) *
          (4/(4+(y-z)^2))*Real.cos ((y-z)*Real.log x)
      let M := (Finset.range (⌊Real.logb 2 x⌋₊+1)).filter (fun j : ℕ =>
        Real.exp ((Real.log x)^(2/3:ℝ)) ≤ (2:ℝ)^j ∧ (2:ℝ)^j < x)
      let R := fun j : ℕ => F ((2:ℝ)^j)/((2:ℝ)^j*Real.log x)
      ∀ u : ℝ, 1 ≤ u →
       let B := M.filter (fun j => u < R j)
       (B.card:ℝ) ≤ C*(Real.log x / u^2 + Real.sqrt (Real.log x / u))) →
    (RiemannHypothesis →
      let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
      let mult' : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
      let full' : Set ℝ → Finset ℝ → Prop := fun I Γ =>
        ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult' y
      ∀ ε δ : ℝ, 0 < ε → 0 < δ →
       ∃ X : ℝ, 16 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      ∃ Γ : Finset ℝ, full' (Set.Ioc 0 x) Γ ∧
      let F : ℝ → ℝ := fun t =>
        let S := Γ.filter (fun y => t/2 < y ∧ y ≤ t)
        ∑ y ∈ S, ∑ z ∈ S, ((mult' y*mult' z:ℕ):ℝ) *
          (4/(4+(y-z)^2))*Real.cos ((y-z)*Real.log x)
      let M := (Finset.range (⌊Real.logb 2 x⌋₊+1)).filter (fun j : ℕ =>
        Real.exp ((Real.log x)^(2/3:ℝ)) ≤ (2:ℝ)^j ∧ (2:ℝ)^j < x)
      let R := fun j : ℕ => F ((2:ℝ)^j)/((2:ℝ)^j*Real.log x)
      let bad := M.filter (fun j => ε*Real.log x < R j)
      (bad.card:ℝ) ≤ δ*Real.log x) := by
  intro hcum hRH
  dsimp only
  intro ε δ hε hδ
  obtain ⟨C, hC, hcum_x⟩ := hcum hRH
  obtain ⟨Cc, hCc, hcross⟩ := cross_sum_bound hRH
  let L0 : ℝ := max 16 (max (2 / ε) (max (192 * Cc / ε)
    (max (8 * C / (ε ^ 2 * δ)) (2 * C * Real.sqrt (2 / ε) / δ))))
  let X : ℝ := max 16 (Real.exp L0)
  refine ⟨X, le_max_left _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := (le_max_left 16 (Real.exp L0)).trans hx
  have hxL0 : L0 ≤ Real.log x := by
    have h1 : Real.exp L0 ≤ x := (le_max_right 16 (Real.exp L0)).trans hx
    rw [← Real.log_exp L0]
    exact Real.log_le_log (Real.exp_pos L0) h1
  have hL16 : 16 ≤ Real.log x := (le_max_left _ _).trans hxL0
  have hL_pos : 0 < Real.log x := by linarith
  have hL_u : 2 / ε ≤ Real.log x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hxL0
  have hL_Cc : 192 * Cc / ε ≤ Real.log x :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hxL0
  have hL_C1 : 8 * C / (ε ^ 2 * δ) ≤ Real.log x :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hxL0
  have hL_C2 : 2 * C * Real.sqrt (2 / ε) / δ ≤ Real.log x :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hxL0
  obtain ⟨Γ, hΓ, hB⟩ := hcum_x x hx16
  refine ⟨Γ, hΓ, ?_⟩
  set M := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
    Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
  set u : ℝ := (ε / 2) * Real.log x
  have hu1 : 1 ≤ u := by
    dsimp only [u]
    have h := mul_le_mul_of_nonneg_left hL_u hε.le
    have heq : ε * (2 / ε) = 2 := by field_simp [hε.ne']
    linarith
  have hT0_ge4 : 4 ≤ Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) := by
    have hge := exp_rpow_two_thirds_ge hx16
    nlinarith
  have hsub : M.filter (fun j => ε * Real.log x <
      Fset x (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) /
        ((2 : ℝ) ^ j * Real.log x)) ⊆
      M.filter (fun j => u <
      Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j)) / ((2 : ℝ) ^ j * Real.log x)) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have hjM := (Finset.mem_filter.mp hj.1).2
    have h2j_ge4 : 4 ≤ (2 : ℝ) ^ j := hT0_ge4.trans hjM.1
    have h2j_lt : (2 : ℝ) ^ j < x := hjM.2
    have hdy := F_dyad_le_cum_add (x := x) hRH hcross h2j_ge4 h2j_lt.le hΓ
    have hden_pos : 0 < (2 : ℝ) ^ j * Real.log x := by positivity
    have hdiv : Fset x (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) /
        ((2 : ℝ) ^ j * Real.log x) ≤
        Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j)) / ((2 : ℝ) ^ j * Real.log x) +
        (2 * Cc * (Real.log (x + 3)) ^ 3) / ((2 : ℝ) ^ j * Real.log x) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hdy hden_pos.le
    have herr : (2 * Cc * (Real.log (x + 3)) ^ 3) / ((2 : ℝ) ^ j * Real.log x) ≤
        (ε / 2) * Real.log x := by
      have hlog3 : Real.log (x + 3) ≤ 2 * Real.log x := log_add_three_le_two_log hx16
      have hcube : (Real.log (x + 3)) ^ 3 ≤ 8 * (Real.log x) ^ 3 := by
        have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog3 3
        linarith [show (2 * Real.log x) ^ 3 = 8 * (Real.log x) ^ 3 by ring]
      have h2j_ge : (Real.log x) ^ 2 / 6 ≤ (2 : ℝ) ^ j :=
        (exp_rpow_two_thirds_ge hx16).trans hjM.1
      have hnum_le : 2 * Cc * (Real.log (x + 3)) ^ 3 ≤ 16 * Cc * (Real.log x) ^ 3 := by
        nlinarith
      have hden_ge : (Real.log x) ^ 3 / 6 ≤ (2 : ℝ) ^ j * Real.log x := by
        have h := mul_le_mul_of_nonneg_right h2j_ge hL_pos.le
        linarith [show (Real.log x) ^ 2 / 6 * Real.log x = (Real.log x) ^ 3 / 6 by ring]
      have hfrac_le : (2 * Cc * (Real.log (x + 3)) ^ 3) / ((2 : ℝ) ^ j * Real.log x) ≤ 96 * Cc := by
        rw [div_le_iff₀ hden_pos]
        nlinarith
      have h96 : 96 * Cc ≤ (ε / 2) * Real.log x := by
        have h := mul_le_mul_of_nonneg_left hL_Cc hε.le
        have heq : ε * (192 * Cc / ε) = 192 * Cc := by field_simp [hε.ne']
        linarith
      exact hfrac_le.trans h96
    dsimp only [u]
    linarith [hj.2]
  have hcard1 : ((M.filter (fun j => ε * Real.log x <
      Fset x (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) /
        ((2 : ℝ) ^ j * Real.log x))).card : ℝ) ≤
      C * (Real.log x / u ^ 2 + Real.sqrt (Real.log x / u)) := by
    have hle : (M.filter (fun j => ε * Real.log x <
        Fset x (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) /
          ((2 : ℝ) ^ j * Real.log x))).card ≤
        (M.filter (fun j => u <
        Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j)) / ((2 : ℝ) ^ j * Real.log x))).card :=
      Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hle).trans (hB u hu1)
  have ht1 : C * (Real.log x / u ^ 2) ≤ (δ / 2) * Real.log x := by
    have hsimp : Real.log x / u ^ 2 = 4 / (ε ^ 2 * Real.log x) := by
      dsimp only [u]
      field_simp [hε.ne', hL_pos.ne']
      ring
    rw [hsimp]
    have hmul := mul_le_mul_of_nonneg_left hL_C1 (show 0 ≤ ε ^ 2 * δ by positivity)
    have heq : ε ^ 2 * δ * (8 * C / (ε ^ 2 * δ)) = 8 * C := by
      field_simp [hε.ne', hδ.ne']
    have h8C : 8 * C ≤ ε ^ 2 * δ * Real.log x := by linarith
    have h8C' : 8 * C ≤ ε ^ 2 * δ * (Real.log x) ^ 2 := by
      have hsq : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
      exact h8C.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    rw [show C * (4 / (ε ^ 2 * Real.log x)) = (4 * C) / (ε ^ 2 * Real.log x) by ring,
        div_le_iff₀ (by positivity)]
    nlinarith
  have ht2 : C * Real.sqrt (Real.log x / u) ≤ (δ / 2) * Real.log x := by
    have hsimp : Real.log x / u = 2 / ε := by
      dsimp only [u]
      field_simp [hε.ne', hL_pos.ne']
    rw [hsimp]
    have hmul := mul_le_mul_of_nonneg_left hL_C2 hδ.le
    have heq : δ * (2 * C * Real.sqrt (2 / ε) / δ) = 2 * C * Real.sqrt (2 / ε) := by
      field_simp [hδ.ne']
    linarith
  have hcomb : C * (Real.log x / u ^ 2 + Real.sqrt (Real.log x / u)) ≤ δ * Real.log x := by
    linarith
  exact hcard1.trans hcomb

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

lemma integral_inv_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Set.Icc a b, (1 : ℝ) / t) = Real.log (b / a) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    rintro ⟨h1, _⟩
    linarith
  simpa only [one_div] using integral_inv h0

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

lemma sum_Icc_integral_two_pow {f : ℝ → ℝ} {j0 j1 : ℕ} (h01 : j0 ≤ j1)
    (hf : IntegrableOn f (Set.Icc ((2 : ℝ) ^ j0) ((2 : ℝ) ^ (j1 + 1)))) :
    (∑ j ∈ Finset.Icc j0 j1, ∫ t in Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)), f t) =
      ∫ t in Set.Icc ((2 : ℝ) ^ j0) ((2 : ℝ) ^ (j1 + 1)), f t := by
  induction j1, h01 using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hmem : k + 1 ∉ Finset.Icc j0 k := by simp
    have hIcc : Finset.Icc j0 (k + 1) = insert (k + 1) (Finset.Icc j0 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hmem]
    have hpow1 : (2 : ℝ) ^ j0 ≤ (2 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow2 : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hf1 : IntegrableOn f (Set.Icc ((2 : ℝ) ^ j0) ((2 : ℝ) ^ (k + 1))) :=
      hf.mono_set (Set.Icc_subset_Icc_right hpow2)
    have hf2 : IntegrableOn f (Set.Icc ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2))) :=
      hf.mono_set (Set.Icc_subset_Icc_left hpow1)
    rw [ih hf1, add_comm]
    exact (integral_Icc_split hpow1 hpow2 hf1 hf2).symm

lemma sum_inv_two_pow_Icc (a b : ℕ) :
    (∑ j ∈ Finset.Icc a b, (1 : ℝ) / (2 : ℝ) ^ j) ≤ 2 / (2 : ℝ) ^ a := by
  by_cases hab : a ≤ b
  · have hrew : (∑ j ∈ Finset.Icc a b, (1 : ℝ) / (2 : ℝ) ^ j) =
        ((1 : ℝ) / (2 : ℝ) ^ a) * ∑ k ∈ Finset.range (b - a + 1), (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - a) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_range]
        omega
      · intro j1 hj1 j2 hj2 heq
        rw [Finset.mem_Icc] at hj1 hj2
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨a + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        have hja : a ≤ j := (Finset.mem_Icc.mp hj).1
        have hpow : (2 : ℝ) ^ j = (2 : ℝ) ^ a * (2 : ℝ) ^ (j - a) := by
          rw [← pow_add, Nat.add_sub_cancel' hja]
        rw [hpow, one_div_pow]
        ring
    rw [hrew]
    have hgeom : (∑ k ∈ Finset.range (b - a + 1), (1 / 2 : ℝ) ^ k) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (b - a + 1) := by positivity
      linarith [show ((1 / 2 : ℝ) ^ (b - a + 1) - 1) / (1 / 2 - 1) =
        2 * (1 - (1 / 2 : ℝ) ^ (b - a + 1)) by ring]
    have h := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ a)
    linarith [show (1 : ℝ) / (2 : ℝ) ^ a * 2 = 2 / (2 : ℝ) ^ a by ring]
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty]
    positivity

private lemma pc12_tele {Cc x : ℝ} {Γ : Finset ℝ} {j0 j1 : ℕ}
    (hCc : 0 < Cc) (hx16 : 16 ≤ x)
    (hΓ : full (Set.Ioc 0 (4 * x ^ 2)) Γ)
    (hcross : ∀ (T U : ℝ) (Γ : Finset ℝ), 2 ≤ T → T ≤ U → full (Set.Ioc 0 U) Γ →
      let A := Γ.filter (fun y => y ≤ T)
      let B := Γ.filter (fun y => T < y ∧ y ≤ U)
      (∑ y ∈ A, ∑ z ∈ B, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
        Cc * (Real.log (U + 3)) ^ 3)
    (hT0_ge4 : 4 ≤ Real.exp ((Real.log x) ^ (2 / 3 : ℝ)))
    (hj0_le_j1 : j0 ≤ j1)
    (hM_eq_Icc : (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
      Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x) = Finset.Icc j0 j1) :
    let M := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
      Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
    (∑ j ∈ M, Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j) ≤
      2 * (Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j0)) / (2 : ℝ) ^ j0) +
      2 * (∑ j ∈ M, Fset x (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j) +
      8 * Cc * (Real.log (x + 3)) ^ 3 / (2 : ℝ) ^ j0 := by
  intro M
  change M = Finset.Icc j0 j1 at hM_eq_Icc
  set E_cum : ℝ := ∑ j ∈ M, Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j
  set E_dyad : ℝ := ∑ j ∈ M,
    Fset x (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j
  by_cases h01eq : j0 = j1
  · have hM_sing : M = {j0} := by rw [hM_eq_Icc, h01eq, Finset.Icc_self]
    have hEcum_s : E_cum = Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j0)) / (2 : ℝ) ^ j0 := by
      dsimp only [E_cum]; rw [hM_sing, Finset.sum_singleton]
    have hEdyad_nn : 0 ≤ E_dyad :=
      Finset.sum_nonneg fun j _ => div_nonneg (Fset_nonneg x _) (by positivity)
    have hterm_nn : 0 ≤ Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j0)) / (2 : ℝ) ^ j0 :=
      div_nonneg (Fset_nonneg x _) (by positivity)
    have hrem_nn : 0 ≤ 8 * Cc * (Real.log (x + 3)) ^ 3 / (2 : ℝ) ^ j0 := by
      have : 0 ≤ Real.log (x + 3) := Real.log_nonneg (by linarith)
      positivity
    linarith
  · have hj0_lt : j0 < j1 := lt_of_le_of_ne hj0_le_j1 h01eq
    have hM_split : M = insert j0 (Finset.Icc (j0 + 1) j1) := by
      rw [hM_eq_Icc]
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hj0_not : j0 ∉ Finset.Icc (j0 + 1) j1 := by simp
    have hE_split : E_cum =
        Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j0)) / (2 : ℝ) ^ j0 +
        ∑ j ∈ Finset.Icc (j0 + 1) j1,
          Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j := by
      dsimp only [E_cum]
      rw [hM_split, Finset.sum_insert hj0_not]
    have hstep : ∀ j ∈ Finset.Icc (j0 + 1) j1,
        Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j ≤
          (1 / 2 : ℝ) * (Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ (j - 1))) / (2 : ℝ) ^ (j - 1)) +
          Fset x (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j +
          2 * Cc * (Real.log (x + 3)) ^ 3 * ((1 : ℝ) / (2 : ℝ) ^ j) := by
      intro j hj
      have hj_mem : j ∈ M := by
        rw [hM_eq_Icc, Finset.mem_Icc]
        have := Finset.mem_Icc.mp hj
        omega
      have h2j_ge4 : 4 ≤ (2 : ℝ) ^ j := hT0_ge4.trans (Finset.mem_filter.mp hj_mem).2.1
      have h2j_lt : (2 : ℝ) ^ j < x := (Finset.mem_filter.mp hj_mem).2.2
      have hhalf : (2 : ℝ) ^ j / 2 = (2 : ℝ) ^ (j - 1) := by
        have hj1p : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
        rw [show (2 : ℝ) ^ j = (2 : ℝ) ^ (j - 1) * 2 by
          rw [← pow_succ, Nat.sub_add_cancel hj1p]]
        ring
      have hΓ_sub : full (Set.Ioc 0 x) (Γ.filter (fun y => y ≤ x)) :=
        full_filter_le hΓ (by nlinarith)
      have hstep0 := F_cum_le_half_add_dyad (x := x) hCc.le hcross h2j_ge4 h2j_lt.le hΓ_sub
      have hf1 : (Γ.filter (fun y => y ≤ x)).filter (fun y => y ≤ (2 : ℝ) ^ j) =
          Γ.filter (fun y => y ≤ (2 : ℝ) ^ j) := by
        ext y; simp only [Finset.mem_filter]; constructor
        · rintro ⟨⟨hy, _⟩, h2⟩; exact ⟨hy, h2⟩
        · rintro ⟨hy, h2⟩; exact ⟨⟨hy, by linarith⟩, h2⟩
      have hf2 : (Γ.filter (fun y => y ≤ x)).filter (fun y => y ≤ (2 : ℝ) ^ j / 2) =
          Γ.filter (fun y => y ≤ (2 : ℝ) ^ (j - 1)) := by
        rw [hhalf]; ext y; simp only [Finset.mem_filter]; constructor
        · rintro ⟨⟨hy, _⟩, h2⟩; exact ⟨hy, h2⟩
        · rintro ⟨hy, h2⟩; exact ⟨⟨hy, by linarith⟩, h2⟩
      have hf3 : (Γ.filter (fun y => y ≤ x)).filter
          (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j) =
          Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j) := by
        ext y; simp only [Finset.mem_filter]; constructor
        · rintro ⟨⟨hy, _⟩, h2⟩; exact ⟨hy, h2⟩
        · rintro ⟨hy, h2⟩; exact ⟨⟨hy, by linarith [h2.2]⟩, h2⟩
      rw [hf1, hf2, hf3] at hstep0
      have hdiv := div_le_div_of_nonneg_right hstep0 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)
      have hpow2 : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by linarith
      have hrhs_eq : (Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ (j - 1))) +
          Fset x (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) +
          2 * Cc * (Real.log (x + 3)) ^ 3) / (2 : ℝ) ^ j =
          (1 / 2 : ℝ) * (Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ (j - 1))) / (2 : ℝ) ^ (j - 1)) +
          Fset x (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j +
          2 * Cc * (Real.log (x + 3)) ^ 3 * ((1 : ℝ) / (2 : ℝ) ^ j) := by
        rw [add_div, add_div, mul_one_div]
        congr 2
        rw [hpow2]
        ring
      linarith
    have hsum_step := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum] at hsum_step
    have hshift_le : (∑ j ∈ Finset.Icc (j0 + 1) j1,
        Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ (j - 1))) / (2 : ℝ) ^ (j - 1)) ≤ E_cum := by
      have hbij : (∑ j ∈ Finset.Icc (j0 + 1) j1,
          Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ (j - 1))) / (2 : ℝ) ^ (j - 1)) =
          ∑ k ∈ Finset.Icc j0 (j1 - 1),
            Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ k)) / (2 : ℝ) ^ k := by
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro a ha b hb heq; rw [Finset.mem_Icc] at ha hb; omega
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hbij]
      dsimp only [E_cum]
      rw [hM_eq_Icc]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ =>
        div_nonneg (Fset_nonneg x _) (by positivity))
      rw [Finset.mem_Icc] at hk ⊢
      omega
    have hdy_sub : (∑ j ∈ Finset.Icc (j0 + 1) j1,
        Fset x (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j) ≤
        E_dyad := by
      dsimp only [E_dyad]
      rw [hM_eq_Icc]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ =>
        div_nonneg (Fset_nonneg x _) (by positivity))
      rw [Finset.mem_Icc] at hk ⊢
      omega
    have hgeo : (∑ j ∈ Finset.Icc (j0 + 1) j1, (1 : ℝ) / (2 : ℝ) ^ j) ≤ 2 / (2 : ℝ) ^ j0 := by
      have h1 := sum_inv_two_pow_Icc (j0 + 1) j1
      have h2 : (2 : ℝ) / (2 : ℝ) ^ (j0 + 1) ≤ 2 / (2 : ℝ) ^ j0 := by
        rw [pow_succ]
        have hp : (0 : ℝ) < (2 : ℝ) ^ j0 := by positivity
        rw [div_le_div_iff₀ (by positivity) hp]
        nlinarith
      exact h1.trans h2
    have hgeo_mul : 2 * Cc * (Real.log (x + 3)) ^ 3 *
        (∑ j ∈ Finset.Icc (j0 + 1) j1, (1 : ℝ) / (2 : ℝ) ^ j) ≤
        4 * Cc * (Real.log (x + 3)) ^ 3 / (2 : ℝ) ^ j0 := by
      have hnn : 0 ≤ 2 * Cc * (Real.log (x + 3)) ^ 3 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ x + 3 by linarith)
        positivity
      have h := mul_le_mul_of_nonneg_left hgeo hnn
      linarith [show 2 * Cc * (Real.log (x + 3)) ^ 3 * (2 / (2 : ℝ) ^ j0) =
        4 * Cc * (Real.log (x + 3)) ^ 3 / (2 : ℝ) ^ j0 by ring]
    have hcomb : E_cum ≤ Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j0)) / (2 : ℝ) ^ j0 +
        (1 / 2 : ℝ) * E_cum + E_dyad + 4 * Cc * (Real.log (x + 3)) ^ 3 / (2 : ℝ) ^ j0 := by
      linarith [hE_split, hsum_step, hshift_le, hdy_sub, hgeo_mul]
    have hdbl : 2 * (4 * Cc * (Real.log (x + 3)) ^ 3 / (2 : ℝ) ^ j0) =
        8 * Cc * (Real.log (x + 3)) ^ 3 / (2 : ℝ) ^ j0 := by ring
    linarith

private lemma pc12_edyad_bound (hRH : RiemannHypothesis) {Ct Cc ε x : ℝ}
    {Γ Γd : Finset ℝ}
    (hCt : 0 < Ct) (hCc : 0 < Cc) (hε : 0 < ε) (hx16 : 16 ≤ x)
    (hL16 : 16 ≤ Real.log x) (hL_pos : 0 < Real.log x)
    (hΓ : full (Set.Ioc 0 (4 * x ^ 2)) Γ)
    (hΓd : full (Set.Ioc 0 x) Γd)
    (htriv : ∀ x T : ℝ, ∀ Γ : Finset ℝ, 1 ≤ T → full (Set.Ioc 0 T) Γ →
      Fset x Γ ≤ Ct * T * (Real.log (2 * T)) ^ 2)
    (hcross : ∀ (T U : ℝ) (Γ : Finset ℝ), 2 ≤ T → T ≤ U → full (Set.Ioc 0 U) Γ →
      let A := Γ.filter (fun y => y ≤ T)
      let B := Γ.filter (fun y => T < y ∧ y ≤ U)
      (∑ y ∈ A, ∑ z ∈ B, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
        Cc * (Real.log (U + 3)) ^ 3)
    (hT0_ge4 : 4 ≤ Real.exp ((Real.log x) ^ (2 / 3 : ℝ)))
    (hlog2_pos : 0 < Real.log 2)
    (hbad_card : ((((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
        Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)).filter
        (fun j => (ε / 24) * Real.log x <
          Fset x (Γd.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) /
            ((2 : ℝ) ^ j * Real.log x))).card : ℝ) ≤
      (ε / (8 * (4 * Ct + 96 * Cc + 1))) * Real.log x) :
    let M := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
      Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
    2 * (∑ j ∈ M, Fset x (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j) ≤
      (ε / 2) * (Real.log x) ^ 3 := by
  intro M
  let Bbad : ℝ := 4 * Ct + 96 * Cc + 1
  have hBbad_pos : 0 < Bbad := by positivity
  let ε1 : ℝ := ε / 24
  let δ1 : ℝ := ε / (8 * Bbad)
  set E_dyad : ℝ := ∑ j ∈ M,
    Fset x (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j
  set bad := M.filter (fun j => ε1 * Real.log x <
    Fset x (Γd.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) /
      ((2 : ℝ) ^ j * Real.log x))
  set good := M.filter (fun j => ¬ (ε1 * Real.log x <
    Fset x (Γd.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) /
      ((2 : ℝ) ^ j * Real.log x)))
  have hEdyad_eq : E_dyad = ∑ j ∈ M,
      Fset x (Γd.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have h2j_lt : (2 : ℝ) ^ j < x := (Finset.mem_filter.mp hj).2.2
    rw [full_dyad_eq hΓ hΓd (by nlinarith) h2j_lt.le]
  have hM_card_le : (M.card : ℝ) ≤ 3 * Real.log x := by
    have hsub : M ⊆ Finset.range (⌊Real.logb 2 x⌋₊ + 1) := Finset.filter_subset _ _
    have hc1 : (M.card : ℝ) ≤ (⌊Real.logb 2 x⌋₊ : ℝ) + 1 := by
      have := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      exact_mod_cast this
    have hlogbx_nn : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith)
    have hc2 : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x := Nat.floor_le hlogbx_nn
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogb_le : Real.logb 2 x ≤ 2 * Real.log x := by
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      nlinarith
    linarith
  have hgood_sum : (∑ j ∈ good,
      Fset x (Γd.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j) ≤
      3 * ε1 * (Real.log x) ^ 3 := by
    have hterm : ∀ j ∈ good,
        Fset x (Γd.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j ≤
          ε1 * (Real.log x) ^ 2 := by
      intro j hj
      have hnot := (Finset.mem_filter.mp hj).2
      push Not at hnot
      have h1 : Fset x (Γd.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) /
          (2 : ℝ) ^ j / Real.log x ≤ ε1 * Real.log x := by
        rwa [div_div]
      rw [div_le_iff₀ hL_pos] at h1
      linarith [show ε1 * Real.log x * Real.log x = ε1 * (Real.log x) ^ 2 by ring]
    calc
      ∑ j ∈ good,
          Fset x (Γd.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j
        ≤ ∑ _j ∈ good, ε1 * (Real.log x) ^ 2 := Finset.sum_le_sum hterm
      _ = (good.card : ℝ) * (ε1 * (Real.log x) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M.card : ℝ) * (ε1 * (Real.log x) ^ 2) := by
          have hc : (good.card : ℝ) ≤ (M.card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ (3 * Real.log x) * (ε1 * (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_right hM_card_le (by positivity)
      _ = 3 * ε1 * (Real.log x) ^ 3 := by ring
  have hbad_sum : (∑ j ∈ bad,
      Fset x (Γd.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j) ≤
      δ1 * Bbad * (Real.log x) ^ 3 := by
    have hterm : ∀ j ∈ bad,
        Fset x (Γd.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j ≤
          Bbad * (Real.log x) ^ 2 := by
      intro j hj
      have hjM := (Finset.mem_filter.mp hj).1
      have hjP := (Finset.mem_filter.mp hjM).2
      have h2j_ge4 : 4 ≤ (2 : ℝ) ^ j := hT0_ge4.trans hjP.1
      have h2j_lt : (2 : ℝ) ^ j < x := hjP.2
      have hdy := F_dyad_le_cum_add (x := x) hRH hcross h2j_ge4 h2j_lt.le hΓd
      have htr := htriv x ((2 : ℝ) ^ j) (Γd.filter (fun y => y ≤ (2 : ℝ) ^ j))
        (by linarith) (full_filter_le hΓd h2j_lt.le)
      have hlog2 : Real.log (2 * (2 : ℝ) ^ j) ≤ 2 * Real.log x :=
        (Real.log_le_log (by positivity) (by linarith)).trans (log_two_mul_le_two_log hx16)
      have hsq2 : (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2 2
        linarith [show (2 * Real.log x) ^ 2 = 4 * (Real.log x) ^ 2 by ring]
      have hcum_le : Fset x (Γd.filter (fun y => y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j ≤
          4 * Ct * (Real.log x) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have htr' : Fset x (Γd.filter (fun y => y ≤ (2 : ℝ) ^ j)) ≤
            Ct * (2 : ℝ) ^ j * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 := htr
        have hnn : 0 ≤ Ct * (2 : ℝ) ^ j := by positivity
        nlinarith
      have hlog3 : Real.log (x + 3) ≤ 2 * Real.log x := log_add_three_le_two_log hx16
      have hcube : (Real.log (x + 3)) ^ 3 ≤ 8 * (Real.log x) ^ 3 := by
        have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog3 3
        linarith [show (2 * Real.log x) ^ 3 = 8 * (Real.log x) ^ 3 by ring]
      have h2j_ge : (Real.log x) ^ 2 / 6 ≤ (2 : ℝ) ^ j :=
        (exp_rpow_two_thirds_ge hx16).trans hjP.1
      have hcr_le : 2 * Cc * (Real.log (x + 3)) ^ 3 / (2 : ℝ) ^ j ≤ 96 * Cc * (Real.log x) ^ 2 := by
        have h1 : 2 * Cc * (Real.log (x + 3)) ^ 3 / (2 : ℝ) ^ j ≤ 96 * Cc * Real.log x := by
          rw [div_le_iff₀ (by positivity)]
          have hCcL : 0 ≤ 96 * Cc * Real.log x := by positivity
          nlinarith [show 96 * Cc * Real.log x * ((Real.log x) ^ 2 / 6) =
            16 * Cc * (Real.log x) ^ 3 by ring]
        have h2 : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hdy (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)
      rw [add_div] at hdiv
      dsimp only [Bbad]
      nlinarith [sq_nonneg (Real.log x)]
    calc
      ∑ j ∈ bad,
          Fset x (Γd.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j
        ≤ ∑ _j ∈ bad, Bbad * (Real.log x) ^ 2 := Finset.sum_le_sum hterm
      _ = (bad.card : ℝ) * (Bbad * (Real.log x) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (δ1 * Real.log x) * (Bbad * (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_right hbad_card (by positivity)
      _ = δ1 * Bbad * (Real.log x) ^ 3 := by ring
  have hEdyad_split : E_dyad =
      (∑ j ∈ bad,
        Fset x (Γd.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j) +
      (∑ j ∈ good,
        Fset x (Γd.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j) := by
    rw [hEdyad_eq]
    exact (Finset.sum_filter_add_sum_filter_not M _ _).symm
  have h1 : 2 * (3 * ε1 * (Real.log x) ^ 3) = (ε / 4) * (Real.log x) ^ 3 := by
    dsimp only [ε1]; ring
  have h2 : 2 * (δ1 * Bbad * (Real.log x) ^ 3) = (ε / 4) * (Real.log x) ^ 3 := by
    dsimp only [δ1]; field_simp [hBbad_pos.ne']; ring
  linarith

private lemma pc12_pieceB (hRH : RiemannHypothesis) {C01 Ct Cc ε x : ℝ}
    {Γ Γx Γd : Finset ℝ} {j0 j1 : ℕ}
    (hCt : 0 < Ct) (hCc : 0 < Cc) (hε : 0 < ε) (hx16 : 16 ≤ x)
    (hL16 : 16 ≤ Real.log x) (hL_pos : 0 < Real.log x)
    (hL_rem : 4 * (C01 + 8 * Ct + 384 * Cc) / ε ≤ Real.log x)
    (hΓ : full (Set.Ioc 0 (4 * x ^ 2)) Γ)
    (hΓx : full (Set.Ioc 0 (2 * x)) Γx)
    (hΓd : full (Set.Ioc 0 x) Γd)
    (htriv : ∀ x T : ℝ, ∀ Γ : Finset ℝ, 1 ≤ T → full (Set.Ioc 0 T) Γ →
      Fset x Γ ≤ Ct * T * (Real.log (2 * T)) ^ 2)
    (hcross : ∀ (T U : ℝ) (Γ : Finset ℝ), 2 ≤ T → T ≤ U → full (Set.Ioc 0 U) Γ →
      let A := Γ.filter (fun y => y ≤ T)
      let B := Γ.filter (fun y => T < y ∧ y ≤ U)
      (∑ y ∈ A, ∑ z ∈ B, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
        Cc * (Real.log (U + 3)) ^ 3)
    (hT0_ge4 : 4 ≤ Real.exp ((Real.log x) ^ (2 / 3 : ℝ)))
    (hlog2_pos : 0 < Real.log 2)
    (hj0_le_j1 : j0 ≤ j1)
    (h1_le_2j0 : (1 : ℝ) ≤ (2 : ℝ) ^ j0)
    (h2j0_le_2j1 : (2 : ℝ) ^ j0 ≤ (2 : ℝ) ^ (j1 + 1))
    (h2j1_le_4x2 : (2 : ℝ) ^ (j1 + 1) ≤ 4 * x ^ 2)
    (hg_mid : IntegrableOn (fun t => Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2)
      (Set.Icc ((2 : ℝ) ^ j0) ((2 : ℝ) ^ (j1 + 1))))
    (hM_eq_Icc : (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
      Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x) = Finset.Icc j0 j1)
    (hj0_mem : j0 ∈ (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
      Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x))
    (hI_le_E : (∑ j ∈ (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
        Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x),
        ∫ t in Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)),
          Fset x (Γx.filter (fun y => y ≤ t)) / t ^ 2) ≤
      (∑ j ∈ (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
        Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x),
        Fset x (Γx.filter (fun y => y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j) +
      C01 * (Real.log x) ^ 2)
    (hbad_card : ((((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
        Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)).filter
        (fun j => (ε / 24) * Real.log x <
          Fset x (Γd.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) /
            ((2 : ℝ) ^ j * Real.log x))).card : ℝ) ≤
      (ε / (8 * (4 * Ct + 96 * Cc + 1))) * Real.log x) :
    (∫ t in Set.Icc ((2 : ℝ) ^ j0) ((2 : ℝ) ^ (j1 + 1)),
      Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2) ≤ (3 * ε / 4) * (Real.log x) ^ 3 := by
  let g : ℝ → ℝ := fun t => Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2
  set T0 : ℝ := Real.exp ((Real.log x) ^ (2 / 3 : ℝ))
  set M := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
    T0 ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
  have hsum_mid := sum_Icc_integral_two_pow hj0_le_j1 hg_mid
  rw [← hM_eq_Icc] at hsum_mid
  have hI_eq : (∑ j ∈ M, ∫ t in Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)), g t) =
      ∑ j ∈ M, ∫ t in Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)),
        Fset x (Γx.filter (fun y => y ≤ t)) / t ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have h2j_lt : (2 : ℝ) ^ j < x := (Finset.mem_filter.mp hj).2.2
    have ht_le2x : t ≤ 2 * x := ht.2.trans (by rw [pow_succ]; linarith)
    have hfeq := full_filter_eq hΓ hΓx (ht_le2x.trans (by nlinarith)) ht_le2x
    dsimp only [g]
    rw [hfeq]
  have hE_eq : (∑ j ∈ M, Fset x (Γx.filter (fun y => y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j) =
      ∑ j ∈ M, Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have h2j_lt : (2 : ℝ) ^ j < x := (Finset.mem_filter.mp hj).2.2
    have hfeq := full_filter_eq hΓx hΓ (by linarith) (by nlinarith)
    rw [hfeq]
  have hI_le_E' : (∫ t in Set.Icc ((2 : ℝ) ^ j0) ((2 : ℝ) ^ (j1 + 1)), g t) ≤
      (∑ j ∈ M, Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j) +
      C01 * (Real.log x) ^ 2 := by
    rw [← hsum_mid, hI_eq, ← hE_eq]
    exact hI_le_E
  have htele := pc12_tele hCc hx16 hΓ hcross hT0_ge4 hj0_le_j1 hM_eq_Icc
  have hrem1 : 2 * (Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j0)) / (2 : ℝ) ^ j0) ≤
      8 * Ct * (Real.log x) ^ 2 := by
    have h2j0_le : (2 : ℝ) ^ j0 ≤ 4 * x ^ 2 := h2j0_le_2j1.trans h2j1_le_4x2
    have htr := htriv x ((2 : ℝ) ^ j0) (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j0))
      h1_le_2j0 (full_filter_le hΓ h2j0_le)
    have h2j0_lt : (2 : ℝ) ^ j0 < x := (Finset.mem_filter.mp hj0_mem).2.2
    have hlog : Real.log (2 * (2 : ℝ) ^ j0) ≤ 2 * Real.log x :=
      (Real.log_le_log (by positivity) (by linarith)).trans (log_two_mul_le_two_log hx16)
    have hsq : (Real.log (2 * (2 : ℝ) ^ j0)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2
      linarith [show (2 * Real.log x) ^ 2 = 4 * (Real.log x) ^ 2 by ring]
    have hdiv : Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j0)) / (2 : ℝ) ^ j0 ≤
        Ct * (Real.log (2 * (2 : ℝ) ^ j0)) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have htr' : Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j0)) ≤
          Ct * (2 : ℝ) ^ j0 * (Real.log (2 * (2 : ℝ) ^ j0)) ^ 2 := htr
      linarith
    nlinarith
  have hrem2 : 8 * Cc * (Real.log (x + 3)) ^ 3 / (2 : ℝ) ^ j0 ≤ 384 * Cc * (Real.log x) ^ 2 := by
    have hlog3 : Real.log (x + 3) ≤ 2 * Real.log x := log_add_three_le_two_log hx16
    have hcube : (Real.log (x + 3)) ^ 3 ≤ 8 * (Real.log x) ^ 3 := by
      have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog3 3
      linarith [show (2 * Real.log x) ^ 3 = 8 * (Real.log x) ^ 3 by ring]
    have h2j0_ge : (Real.log x) ^ 2 / 6 ≤ (2 : ℝ) ^ j0 :=
      (exp_rpow_two_thirds_ge hx16).trans (Finset.mem_filter.mp hj0_mem).2.1
    have h1 : 8 * Cc * (Real.log (x + 3)) ^ 3 / (2 : ℝ) ^ j0 ≤ 384 * Cc * Real.log x := by
      rw [div_le_iff₀ (by positivity)]
      have hCcL : 0 ≤ 384 * Cc * Real.log x := by positivity
      nlinarith [show 384 * Cc * Real.log x * ((Real.log x) ^ 2 / 6) =
        64 * Cc * (Real.log x) ^ 3 by ring]
    have h2 : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
    nlinarith
  have hrem_tot : C01 * (Real.log x) ^ 2 +
      2 * (Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j0)) / (2 : ℝ) ^ j0) +
      8 * Cc * (Real.log (x + 3)) ^ 3 / (2 : ℝ) ^ j0 ≤ (ε / 4) * (Real.log x) ^ 3 := by
    have hsum : C01 * (Real.log x) ^ 2 +
        2 * (Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j0)) / (2 : ℝ) ^ j0) +
        8 * Cc * (Real.log (x + 3)) ^ 3 / (2 : ℝ) ^ j0 ≤
        (C01 + 8 * Ct + 384 * Cc) * (Real.log x) ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hL_rem hε.le
    have heq : ε * (4 * (C01 + 8 * Ct + 384 * Cc) / ε) = 4 * (C01 + 8 * Ct + 384 * Cc) := by
      field_simp [hε.ne']
    have hc : C01 + 8 * Ct + 384 * Cc ≤ (ε / 4) * Real.log x := by linarith
    have h3 := mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.log x))
    linarith [show (ε / 4) * Real.log x * (Real.log x) ^ 2 = (ε / 4) * (Real.log x) ^ 3 by ring]
  have h2Edyad := pc12_edyad_bound hRH hCt hCc hε hx16 hL16 hL_pos hΓ hΓd htriv hcross
    hT0_ge4 hlog2_pos hbad_card
  linarith

private lemma pc12_pieceA {Ct ε x Klow : ℝ} {Γ : Finset ℝ} {j0 j1 : ℕ}
    (hCt : 0 < Ct) (hε : 0 < ε) (hx16 : 16 ≤ x) (hL_pos : 0 < Real.log x)
    (hKlow_pos : 0 < Klow) (hKlow_ge : 64 * Ct / ε ≤ Klow)
    (hL_Klow : Klow ^ 3 ≤ Real.log x) (hL_Ct : 64 * Ct / ε ≤ Real.log x)
    (hΓ : full (Set.Ioc 0 (4 * x ^ 2)) Γ)
    (htriv : ∀ x T : ℝ, ∀ Γ : Finset ℝ, 1 ≤ T → full (Set.Ioc 0 T) Γ →
      Fset x Γ ≤ Ct * T * (Real.log (2 * T)) ^ 2)
    (h1_le_2j0 : (1 : ℝ) ≤ (2 : ℝ) ^ j0)
    (h2j0_lt_x : (2 : ℝ) ^ j0 < x)
    (h2j0_le_2j1 : (2 : ℝ) ^ j0 ≤ (2 : ℝ) ^ (j1 + 1))
    (h2j1_le_4x2 : (2 : ℝ) ^ (j1 + 1) ≤ 4 * x ^ 2)
    (h2j0_lt_2T0 : (2 : ℝ) ^ j0 < 2 * Real.exp ((Real.log x) ^ (2 / 3 : ℝ)))
    (hg_low : IntegrableOn (fun t => Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2)
      (Set.Icc (1 : ℝ) ((2 : ℝ) ^ j0))) :
    (∫ t in Set.Icc (1 : ℝ) ((2 : ℝ) ^ j0),
      Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2) ≤ (ε / 8) * (Real.log x) ^ 3 := by
  have hdom : ∀ t ∈ Set.Icc (1 : ℝ) ((2 : ℝ) ^ j0),
      Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2 ≤ (4 * Ct * (Real.log x) ^ 2) * ((1 : ℝ) / t) := by
    intro t ht
    have ht1 : 1 ≤ t := ht.1
    have htle : t ≤ 4 * x ^ 2 := ht.2.trans (h2j0_le_2j1.trans h2j1_le_4x2)
    have htr := htriv x t (Γ.filter (fun y => y ≤ t)) ht1 (full_filter_le hΓ htle)
    have h2t_le : 2 * t ≤ 2 * x := by linarith [ht.2]
    have hlog2t : Real.log (2 * t) ≤ 2 * Real.log x :=
      (Real.log_le_log (by linarith) h2t_le).trans (log_two_mul_le_two_log hx16)
    have hsq : (Real.log (2 * t)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2t 2
      linarith [show (2 * Real.log x) ^ 2 = 4 * (Real.log x) ^ 2 by ring]
    have hF_le : Fset x (Γ.filter (fun y => y ≤ t)) ≤ 4 * Ct * t * (Real.log x) ^ 2 := by
      have h1 : Fset x (Γ.filter (fun y => y ≤ t)) ≤ Ct * t * (Real.log (2 * t)) ^ 2 := htr
      have hCt_t_nn : 0 ≤ Ct * t := by positivity
      nlinarith
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    rw [div_le_iff₀ (sq_pos_of_pos ht_pos)]
    have hrhs : (4 * Ct * (Real.log x) ^ 2) * (1 / t) * t ^ 2 = 4 * Ct * t * (Real.log x) ^ 2 := by
      field_simp [ht_pos.ne']
    linarith
  have hint_rhs : IntegrableOn (fun t : ℝ => (4 * Ct * (Real.log x) ^ 2) * ((1 : ℝ) / t))
      (Set.Icc (1 : ℝ) ((2 : ℝ) ^ j0)) := by
    have hc : ContinuousOn (fun t : ℝ => (4 * Ct * (Real.log x) ^ 2) * ((1 : ℝ) / t))
        (Set.Icc (1 : ℝ) ((2 : ℝ) ^ j0)) :=
      continuousOn_const.mul (continuousOn_const.div continuousOn_id
        (fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne'))
    exact hc.integrableOn_Icc
  have hint_le := MeasureTheory.setIntegral_mono_on hg_low hint_rhs measurableSet_Icc hdom
  rw [MeasureTheory.integral_const_mul, integral_inv_Icc zero_lt_one h1_le_2j0, div_one] at hint_le
  have hlog2j0 : Real.log ((2 : ℝ) ^ j0) ≤ Real.log 2 + (Real.log x) ^ (2 / 3 : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ j0) ≤ Real.log (2 * Real.exp ((Real.log x) ^ (2 / 3 : ℝ))) :=
      Real.log_le_log (by positivity) h2j0_lt_2T0.le
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    exact h1
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) h2e
  have hrpow_le : (Real.log x) ^ (2 / 3 : ℝ) ≤ Real.log x / Klow :=
    rpow_two_thirds_le_div hx16 hKlow_pos hL_Klow
  have h1_le : (1 : ℝ) ≤ (ε / (64 * Ct)) * Real.log x := by
    have h := mul_le_mul_of_nonneg_left hL_Ct hε.le
    have heq : ε * (64 * Ct / ε) = 64 * Ct := by field_simp [hε.ne']
    rw [show (ε / (64 * Ct)) * Real.log x = (ε * Real.log x) / (64 * Ct) by ring,
        le_div_iff₀ (by positivity)]
    linarith
  have hK_le : Real.log x / Klow ≤ (ε / (64 * Ct)) * Real.log x := by
    have hinv : 1 / Klow ≤ ε / (64 * Ct) := by
      rw [div_le_div_iff₀ hKlow_pos (by positivity)]
      have h := mul_le_mul_of_nonneg_left hKlow_ge hε.le
      have heq : ε * (64 * Ct / ε) = 64 * Ct := by field_simp [hε.ne']
      linarith
    have h := mul_le_mul_of_nonneg_right hinv hL_pos.le
    linarith [show 1 / Klow * Real.log x = Real.log x / Klow by ring]
  have hlog_bound : Real.log ((2 : ℝ) ^ j0) ≤ (ε / (32 * Ct)) * Real.log x := by
    have hsum : Real.log ((2 : ℝ) ^ j0) ≤ 1 + Real.log x / Klow := by linarith
    linarith [show (ε / (64 * Ct)) * Real.log x + (ε / (64 * Ct)) * Real.log x =
      (ε / (32 * Ct)) * Real.log x by ring]
  have hprod := mul_le_mul_of_nonneg_left hlog_bound (show 0 ≤ 4 * Ct * (Real.log x) ^ 2 by positivity)
  have heq : 4 * Ct * (Real.log x) ^ 2 * ((ε / (32 * Ct)) * Real.log x) =
      (ε / 8) * (Real.log x) ^ 3 := by
    field_simp [hCt.ne']
    ring
  linarith

private lemma pc12_pieceC {Cm ε x : ℝ} {Γ : Finset ℝ} {j1 : ℕ}
    (hCm : 0 < Cm) (hε : 0 < ε) (hx16 : 16 ≤ x) (hL_pos : 0 < Real.log x)
    (hL_Cm : 16 * Cm / ε ≤ Real.log x)
    (hΓ : full (Set.Ioc 0 (4 * x ^ 2)) Γ)
    (hmont : ∀ x T : ℝ, 2 ≤ x → x ≤ T → T ≤ 8 * x ^ 2 → ∀ Γ : Finset ℝ,
      full (Set.Ioc 0 T) Γ → Fset x Γ ≤ Cm * T * Real.log x)
    (hx_le_2j1 : x ≤ (2 : ℝ) ^ (j1 + 1))
    (h2j1_le_4x2 : (2 : ℝ) ^ (j1 + 1) ≤ 4 * x ^ 2)
    (hg_hi : IntegrableOn (fun t => Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2)
      (Set.Icc ((2 : ℝ) ^ (j1 + 1)) (4 * x ^ 2))) :
    (∫ t in Set.Icc ((2 : ℝ) ^ (j1 + 1)) (4 * x ^ 2),
      Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2) ≤ (ε / 8) * (Real.log x) ^ 3 := by
  have hdom : ∀ t ∈ Set.Icc ((2 : ℝ) ^ (j1 + 1)) (4 * x ^ 2),
      Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2 ≤ (Cm * Real.log x) * ((1 : ℝ) / t) := by
    intro t ht
    have hxt : x ≤ t := hx_le_2j1.trans ht.1
    have ht8 : t ≤ 8 * x ^ 2 := by nlinarith [ht.2]
    have hmt := hmont x t (by linarith) hxt ht8 (Γ.filter (fun y => y ≤ t))
      (full_filter_le hΓ ht.2)
    have ht_pos : 0 < t := lt_of_lt_of_le (by linarith : (0 : ℝ) < x) hxt
    rw [div_le_iff₀ (sq_pos_of_pos ht_pos)]
    have hrhs : (Cm * Real.log x) * (1 / t) * t ^ 2 = Cm * t * Real.log x := by
      field_simp [ht_pos.ne']
    have hmt' : Fset x (Γ.filter (fun y => y ≤ t)) ≤ Cm * t * Real.log x := hmt
    linarith
  have hint_rhs : IntegrableOn (fun t : ℝ => (Cm * Real.log x) * ((1 : ℝ) / t))
      (Set.Icc ((2 : ℝ) ^ (j1 + 1)) (4 * x ^ 2)) := by
    have hc : ContinuousOn (fun t : ℝ => (Cm * Real.log x) * ((1 : ℝ) / t))
        (Set.Icc ((2 : ℝ) ^ (j1 + 1)) (4 * x ^ 2)) :=
      continuousOn_const.mul (continuousOn_const.div continuousOn_id (fun t ht =>
        (lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j1 + 1)) ht.1).ne'))
    exact hc.integrableOn_Icc
  have hint_le := MeasureTheory.setIntegral_mono_on hg_hi hint_rhs measurableSet_Icc hdom
  rw [MeasureTheory.integral_const_mul,
      integral_inv_Icc (by positivity) h2j1_le_4x2] at hint_le
  have hratio : 4 * x ^ 2 / (2 : ℝ) ^ (j1 + 1) ≤ x ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hlog_le : Real.log (4 * x ^ 2 / (2 : ℝ) ^ (j1 + 1)) ≤ 2 * Real.log x := by
    calc
      Real.log (4 * x ^ 2 / (2 : ℝ) ^ (j1 + 1)) ≤ Real.log (x ^ 2) :=
        Real.log_le_log (by positivity) hratio
      _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
  have h1 : Cm * Real.log x * Real.log (4 * x ^ 2 / (2 : ℝ) ^ (j1 + 1)) ≤
      2 * Cm * (Real.log x) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ Cm * Real.log x)
    linarith [show Cm * Real.log x * (2 * Real.log x) = 2 * Cm * (Real.log x) ^ 2 by ring]
  have h2 : 2 * Cm ≤ (ε / 8) * Real.log x := by
    have h := mul_le_mul_of_nonneg_left hL_Cm hε.le
    have heq : ε * (16 * Cm / ε) = 16 * Cm := by field_simp [hε.ne']
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.log x))
  linarith [show (ε / 8) * Real.log x * (Real.log x) ^ 2 = (ε / 8) * (Real.log x) ^ 3 by ring]

lemma pc12_part2 :
    (RiemannHypothesis →
      let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
      let mult' : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
      let full' : Set ℝ → Finset ℝ → Prop := fun I Γ =>
        ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult' y
      ∀ ε δ : ℝ, 0 < ε → 0 < δ →
       ∃ X : ℝ, 16 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      ∃ Γ : Finset ℝ, full' (Set.Ioc 0 x) Γ ∧
      let F : ℝ → ℝ := fun t =>
        let S := Γ.filter (fun y => t/2 < y ∧ y ≤ t)
        ∑ y ∈ S, ∑ z ∈ S, ((mult' y*mult' z:ℕ):ℝ) *
          (4/(4+(y-z)^2))*Real.cos ((y-z)*Real.log x)
      let M := (Finset.range (⌊Real.logb 2 x⌋₊+1)).filter (fun j : ℕ =>
        Real.exp ((Real.log x)^(2/3:ℝ)) ≤ (2:ℝ)^j ∧ (2:ℝ)^j < x)
      let R := fun j : ℕ => F ((2:ℝ)^j)/((2:ℝ)^j*Real.log x)
      let bad := M.filter (fun j => ε*Real.log x < R j)
      (bad.card:ℝ) ≤ δ*Real.log x) →
    (RiemannHypothesis →
      let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
      let S : ℕ → ℝ := fun N =>
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z a * z b
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |S N| ≤ ε * (N : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
  intro hdyad hRH
  refine Conjectures.TriangleLogSaving.Q08 hRH ?_
  intro ε hε
  obtain ⟨C01, hC01, hPc01⟩ := Conjectures.TriangleLogSaving.Pc01 hRH
  obtain ⟨Ct, hCt, htriv⟩ := F_trivial_upper hRH
  obtain ⟨Cm, hCm, hmont⟩ := montgomery_F_upper hRH
  obtain ⟨Cc, hCc, hcross⟩ := cross_sum_bound hRH
  let Bbad : ℝ := 4 * Ct + 96 * Cc + 1
  have hBbad_pos : 0 < Bbad := by positivity
  let ε1 : ℝ := ε / 24
  let δ1 : ℝ := ε / (8 * Bbad)
  have hε1 : 0 < ε1 := by positivity
  have hδ1 : 0 < δ1 := by positivity
  obtain ⟨Xdy, hXdy16, hdy_x⟩ := hdyad hRH ε1 δ1 hε1 hδ1
  let Klow : ℝ := 64 * Ct / ε + 1
  have hKlow_pos : 0 < Klow := by positivity
  let L0 : ℝ := max 16 (max (Klow ^ 3) (max (64 * Ct / ε)
    (max (16 * Cm / ε) (4 * (C01 + 8 * Ct + 384 * Cc) / ε))))
  let X : ℝ := max Xdy (Real.exp L0)
  refine ⟨X, hXdy16.trans (le_max_left _ _), fun x hx => ?_⟩
  have hxXdy : Xdy ≤ x := (le_max_left _ _).trans hx
  have hx16 : 16 ≤ x := hXdy16.trans hxXdy
  have hxL0 : L0 ≤ Real.log x := by
    have h1 : Real.exp L0 ≤ x := (le_max_right _ _).trans hx
    rw [← Real.log_exp L0]
    exact Real.log_le_log (Real.exp_pos L0) h1
  have hL16 : 16 ≤ Real.log x := (le_max_left _ _).trans hxL0
  have hL_pos : 0 < Real.log x := by linarith
  have hL_Klow : Klow ^ 3 ≤ Real.log x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hxL0
  have hL_Ct : 64 * Ct / ε ≤ Real.log x :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hxL0
  have hL_Cm : 16 * Cm / ε ≤ Real.log x :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hxL0
  have hL_rem : 4 * (C01 + 8 * Ct + 384 * Cc) / ε ≤ Real.log x :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hxL0
  have h2x2_ge16 : 16 ≤ 2 * x ^ 2 := by nlinarith
  obtain ⟨Γ, hΓ_raw, _⟩ := hPc01 (2 * x ^ 2) h2x2_ge16
  have hΓ : full (Set.Ioc 0 (4 * x ^ 2)) Γ := by
    have h4 : 2 * (2 * x ^ 2) = 4 * x ^ 2 := by ring
    rwa [h4] at hΓ_raw
  obtain ⟨Γx, hΓx, _, _, hI_le_E⟩ := hPc01 x hx16
  obtain ⟨Γd, hΓd, hbad_card⟩ := hdy_x x hxXdy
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
  have hF_nn : ∀ t : ℝ, 0 ≤ Fset x (Γ.filter (fun y => y ≤ t)) :=
    fun t => Fset_nonneg x _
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
      ∫ t in Set.Icc (1 : ℝ) (4 * x ^ 2),
        Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2 := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    rw [hF_eq_Fset t, abs_of_nonneg (hF_nn t)]
  dsimp only
  rw [hint_eq]
  set T0 : ℝ := Real.exp ((Real.log x) ^ (2 / 3 : ℝ))
  set M := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
    T0 ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
  have hT0_ge4 : 4 ≤ T0 := by
    have hge := exp_rpow_two_thirds_ge hx16
    nlinarith
  have h4T0_lt : 4 * T0 < x := by
    have hpow2 : (Real.log x) ^ (2 / 3 : ℝ) ≤ Real.log x / 2 :=
      rpow_two_thirds_le_div hx16 (by norm_num) (by linarith)
    have hlog4 : Real.log 4 < 2 := by
      have h4e : (4 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        have he1 := Real.exp_one_gt_d9
        nlinarith
      rw [← Real.log_exp 2]
      exact Real.log_lt_log (by norm_num) h4e
    have hsum_lt : Real.log 4 + (Real.log x) ^ (2 / 3 : ℝ) < Real.log x := by linarith
    have hexp_lt := Real.exp_lt_exp.mpr hsum_lt
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4),
        Real.exp_log (by linarith : (0 : ℝ) < x)] at hexp_lt
    exact hexp_lt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM_ne : M.Nonempty := by
    let k : ℕ := ⌊Real.logb 2 T0⌋₊ + 1
    have hlogb_nn : 0 ≤ Real.logb 2 T0 := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith)
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩⟩
    · rw [Nat.lt_succ_iff]
      have hk_le : (k : ℝ) ≤ Real.logb 2 T0 + 1 := by
        dsimp only [k]; push_cast
        linarith [Nat.floor_le hlogb_nn]
      have hT0_log : Real.logb 2 T0 + 1 < Real.logb 2 x := by
        have h2T0 : 2 * T0 < x := by linarith
        have h1 : Real.logb 2 (2 * T0) = Real.logb 2 T0 + 1 := by
          rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
          ring
        rw [← h1]
        exact Real.logb_lt_logb (by norm_num) (by linarith) h2T0
      exact Nat.le_floor (by linarith)
    · have hlt : Real.logb 2 T0 < (k : ℝ) := by
        dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _
      have h1 : (2 : ℝ) ^ (Real.logb 2 T0) = T0 := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
      rw [← h1, ← Real.rpow_natCast]
      exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt).le
    · have hle : (k : ℝ) ≤ Real.logb 2 T0 + 1 := by
        dsimp only [k]; push_cast
        linarith [Nat.floor_le hlogb_nn]
      have h1 : (2 : ℝ) ^ (Real.logb 2 T0 + 1) = 2 * T0 := by
        rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
            Real.rpow_one]
        ring
      have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (Real.logb 2 T0 + 1) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
      linarith
  set j0 : ℕ := M.min' hM_ne
  set j1 : ℕ := M.max' hM_ne
  have hj0_mem : j0 ∈ M := Finset.min'_mem M hM_ne
  have hj1_mem : j1 ∈ M := Finset.max'_mem M hM_ne
  have hj0_le_j1 : j0 ≤ j1 := Finset.min'_le M j1 hj1_mem
  have hM_eq_Icc : M = Finset.Icc j0 j1 := by
    ext j
    simp only [Finset.mem_Icc]
    constructor
    · intro hj
      exact ⟨Finset.min'_le M j hj, Finset.le_max' M j hj⟩
    · rintro ⟨h1, h2⟩
      have hj0p := (Finset.mem_filter.mp hj0_mem).2
      have hj1p := Finset.mem_filter.mp hj1_mem
      have h2j_lo : T0 ≤ (2 : ℝ) ^ j :=
        hj0p.1.trans (pow_le_pow_right₀ (by norm_num) h1)
      have h2j_hi : (2 : ℝ) ^ j < x :=
        lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) h2) hj1p.2.2
      have hj_rng : j ∈ Finset.range (⌊Real.logb 2 x⌋₊ + 1) := by
        rw [Finset.mem_range] at hj1p ⊢
        omega
      exact Finset.mem_filter.mpr ⟨hj_rng, h2j_lo, h2j_hi⟩
  have h2j0_ge4 : 4 ≤ (2 : ℝ) ^ j0 := hT0_ge4.trans (Finset.mem_filter.mp hj0_mem).2.1
  have hj0_ge2 : 2 ≤ j0 := by
    by_contra hlt
    push Not at hlt
    have : j0 ≤ 1 := by omega
    have hle : (2 : ℝ) ^ j0 ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) this
    norm_num at hle
    linarith
  have h2j0_lt_2T0 : (2 : ℝ) ^ j0 < 2 * T0 := by
    have hnot : j0 - 1 ∉ M := fun hm => by
      have := Finset.min'_le M (j0 - 1) hm
      omega
    have hrng : j0 - 1 ∈ Finset.range (⌊Real.logb 2 x⌋₊ + 1) := by
      have := (Finset.mem_filter.mp hj0_mem).1
      rw [Finset.mem_range] at this ⊢
      omega
    have hlt_x : (2 : ℝ) ^ (j0 - 1) < x :=
      lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (Nat.sub_le j0 1))
        (Finset.mem_filter.mp hj0_mem).2.2
    have hlt_T0 : (2 : ℝ) ^ (j0 - 1) < T0 := by
      by_contra hge
      push Not at hge
      exact hnot (Finset.mem_filter.mpr ⟨hrng, hge, hlt_x⟩)
    have hpow : (2 : ℝ) ^ j0 = 2 * (2 : ℝ) ^ (j0 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j0)]
    linarith
  have hx_le_2j1 : x ≤ (2 : ℝ) ^ (j1 + 1) := by
    by_contra hlt
    push Not at hlt
    have hlog_lt : ((j1 + 1 : ℕ) : ℝ) < Real.logb 2 x := by
      have h1 : Real.logb 2 ((2 : ℝ) ^ (j1 + 1)) = ((j1 + 1 : ℕ) : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      rw [← h1]
      exact Real.logb_lt_logb (by norm_num) (by positivity) hlt
    have hrng : j1 + 1 ∈ Finset.range (⌊Real.logb 2 x⌋₊ + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.le_floor hlog_lt.le
    have hlo : T0 ≤ (2 : ℝ) ^ (j1 + 1) :=
      (Finset.mem_filter.mp hj1_mem).2.1.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j1))
    have hmem : j1 + 1 ∈ M := Finset.mem_filter.mpr ⟨hrng, hlo, hlt⟩
    have := Finset.le_max' M (j1 + 1) hmem
    omega
  have h2j1_lt_2x : (2 : ℝ) ^ (j1 + 1) < 2 * x := by
    rw [pow_succ]
    linarith [(Finset.mem_filter.mp hj1_mem).2.2]
  have h1_le_2j0 : (1 : ℝ) ≤ (2 : ℝ) ^ j0 := by linarith
  have h2j0_le_2j1 : (2 : ℝ) ^ j0 ≤ (2 : ℝ) ^ (j1 + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2j1_le_4x2 : (2 : ℝ) ^ (j1 + 1) ≤ 4 * x ^ 2 := by nlinarith
  let g : ℝ → ℝ := fun t => Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2
  have hg_low : IntegrableOn g (Set.Icc (1 : ℝ) ((2 : ℝ) ^ j0)) :=
    hint_all.mono_set (Set.Icc_subset_Icc_right (h2j0_le_2j1.trans h2j1_le_4x2))
  have hg_mid : IntegrableOn g (Set.Icc ((2 : ℝ) ^ j0) ((2 : ℝ) ^ (j1 + 1))) :=
    hint_all.mono_set (Set.Icc_subset_Icc h1_le_2j0 h2j1_le_4x2)
  have hg_hi : IntegrableOn g (Set.Icc ((2 : ℝ) ^ (j1 + 1)) (4 * x ^ 2)) :=
    hint_all.mono_set (Set.Icc_subset_Icc_left (h1_le_2j0.trans h2j0_le_2j1))
  have hg_1_mid : IntegrableOn g (Set.Icc (1 : ℝ) ((2 : ℝ) ^ (j1 + 1))) :=
    hint_all.mono_set (Set.Icc_subset_Icc_right h2j1_le_4x2)
  have hsplit_all : (∫ t in Set.Icc (1 : ℝ) (4 * x ^ 2), g t) =
      (∫ t in Set.Icc (1 : ℝ) ((2 : ℝ) ^ j0), g t) +
      (∫ t in Set.Icc ((2 : ℝ) ^ j0) ((2 : ℝ) ^ (j1 + 1)), g t) +
      (∫ t in Set.Icc ((2 : ℝ) ^ (j1 + 1)) (4 * x ^ 2), g t) := by
    rw [integral_Icc_split (h1_le_2j0.trans h2j0_le_2j1) h2j1_le_4x2 hg_1_mid hg_hi,
        integral_Icc_split h1_le_2j0 h2j0_le_2j1 hg_low hg_mid]
  -- Piece A: [1, 2^j0] via pc12_pieceA
  have hPieceA : (∫ t in Set.Icc (1 : ℝ) ((2 : ℝ) ^ j0), g t) ≤ (ε / 8) * (Real.log x) ^ 3 :=
    pc12_pieceA hCt hε hx16 hL_pos hKlow_pos (by dsimp only [Klow]; linarith) hL_Klow hL_Ct hΓ
      htriv h1_le_2j0 (Finset.mem_filter.mp hj0_mem).2.2 h2j0_le_2j1 h2j1_le_4x2 h2j0_lt_2T0 hg_low
  -- Piece C: [2^(j1+1), 4*x^2] via pc12_pieceC
  have hPieceC : (∫ t in Set.Icc ((2 : ℝ) ^ (j1 + 1)) (4 * x ^ 2), g t) ≤
      (ε / 8) * (Real.log x) ^ 3 :=
    pc12_pieceC hCm hε hx16 hL_pos hL_Cm hΓ hmont hx_le_2j1 h2j1_le_4x2 hg_hi
  -- Piece B: [2^j0, 2^(j1+1)] via pc12_pieceB
  have hPieceB : (∫ t in Set.Icc ((2 : ℝ) ^ j0) ((2 : ℝ) ^ (j1 + 1)), g t) ≤
      (3 * ε / 4) * (Real.log x) ^ 3 :=
    pc12_pieceB hRH hCt hCc hε hx16 hL16 hL_pos hL_rem hΓ hΓx hΓd htriv hcross hT0_ge4
      hlog2_pos hj0_le_j1 h1_le_2j0 h2j0_le_2j1 h2j1_le_4x2 hg_mid hM_eq_Icc hj0_mem
      hI_le_E hbad_card
  rw [hsplit_all]
  linarith

end

end Conjectures.TriangleLogSaving.Pc12Proof

theorem Conjectures.TriangleLogSaving.Pc12 : ((
  (
    RiemannHypothesis →
    let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
    let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
    let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
      ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
    ∃ Γ : Finset ℝ, full (Set.Ioc 0 x) Γ ∧
    let F : ℝ → ℝ := fun t =>
      let S := Γ.filter (fun y => y ≤ t)
      ∑ y ∈ S, ∑ z ∈ S, ((mult y*mult z:ℕ):ℝ) *
        (4/(4+(y-z)^2))*Real.cos ((y-z)*Real.log x)
    let M := (Finset.range (⌊Real.logb 2 x⌋₊+1)).filter (fun j : ℕ =>
      Real.exp ((Real.log x)^(2/3:ℝ)) ≤ (2:ℝ)^j ∧ (2:ℝ)^j < x)
    let R := fun j : ℕ => F ((2:ℝ)^j)/((2:ℝ)^j*Real.log x)
    ∀ u : ℝ, 1 ≤ u →
     let B := M.filter (fun j => u < R j)
     (B.card:ℝ) ≤ C*(Real.log x / u^2 + Real.sqrt (Real.log x / u))
  ) →
  (
    RiemannHypothesis →
    let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
    let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
    let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
      ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
     ∃ X : ℝ, 16 ≤ X ∧ ∀ x : ℝ, X ≤ x →
    ∃ Γ : Finset ℝ, full (Set.Ioc 0 x) Γ ∧
    let F : ℝ → ℝ := fun t =>
      let S := Γ.filter (fun y => t/2 < y ∧ y ≤ t)
      ∑ y ∈ S, ∑ z ∈ S, ((mult y*mult z:ℕ):ℝ) *
        (4/(4+(y-z)^2))*Real.cos ((y-z)*Real.log x)
    let M := (Finset.range (⌊Real.logb 2 x⌋₊+1)).filter (fun j : ℕ =>
      Real.exp ((Real.log x)^(2/3:ℝ)) ≤ (2:ℝ)^j ∧ (2:ℝ)^j < x)
    let R := fun j : ℕ => F ((2:ℝ)^j)/((2:ℝ)^j*Real.log x)
    let bad := M.filter (fun j => ε*Real.log x < R j)
    (bad.card:ℝ) ≤ δ*Real.log x
  )
) ∧
(
  (
    RiemannHypothesis →
    let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
    let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
    let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
      ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
     ∃ X : ℝ, 16 ≤ X ∧ ∀ x : ℝ, X ≤ x →
    ∃ Γ : Finset ℝ, full (Set.Ioc 0 x) Γ ∧
    let F : ℝ → ℝ := fun t =>
      let S := Γ.filter (fun y => t/2 < y ∧ y ≤ t)
      ∑ y ∈ S, ∑ z ∈ S, ((mult y*mult z:ℕ):ℝ) *
        (4/(4+(y-z)^2))*Real.cos ((y-z)*Real.log x)
    let M := (Finset.range (⌊Real.logb 2 x⌋₊+1)).filter (fun j : ℕ =>
      Real.exp ((Real.log x)^(2/3:ℝ)) ≤ (2:ℝ)^j ∧ (2:ℝ)^j < x)
    let R := fun j : ℕ => F ((2:ℝ)^j)/((2:ℝ)^j*Real.log x)
    let bad := M.filter (fun j => ε*Real.log x < R j)
    (bad.card:ℝ) ≤ δ*Real.log x
  ) →
  (
    RiemannHypothesis →
      let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
      let S : ℕ → ℝ := fun N =>
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z a * z b
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |S N| ≤ ε * (N : ℝ) * (Real.log (N : ℝ)) ^ 3
  )
)) := ⟨Conjectures.TriangleLogSaving.Pc12Proof.pc12_part1,
       Conjectures.TriangleLogSaving.Pc12Proof.pc12_part2⟩
