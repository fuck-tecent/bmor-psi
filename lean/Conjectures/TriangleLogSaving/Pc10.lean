import Mathlib
import Conjectures.TriangleLogSaving.Pc08
import Conjectures.Goldbach.ZetaZeroCountExplicit

noncomputable section

namespace Pc10Proof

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

private lemma full_eq_of_full {I : Set ℝ} {Γ1 Γ2 : Finset ℝ}
    (h1 : full I Γ1) (h2 : full I Γ2) : Γ1 = Γ2 := by
  ext y
  rw [h1 y, h2 y]

-- ============================================================
-- Part 1: H(U) -> H(B)
-- ============================================================

private def S_pref (Γ : Finset ℝ) (x t : ℝ) (k : ℕ) (b : ℝ) : ℂ :=
  let Y := Γ.filter (fun y => t / 2 < y ∧ y ≤ t ∧ (k : ℝ) < y ∧ y ≤ b)
  ∑ y ∈ Y, (mult y : ℂ) * Complex.exp (Complex.I * (y * Real.log x : ℝ))

private def cellMax (Γ : Finset ℝ) (x t : ℝ) (k : ℕ) : ℝ :=
  (insert (0 : ℝ) (Γ.image (fun y => ‖S_pref Γ x t k (min y ((k : ℝ) + 1))‖ ^ 2))).max'
    (Finset.insert_nonempty _ _)

private def FU (Γ : Finset ℝ) (x t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range ⌈t⌉₊, cellMax Γ x t k

private def FB (Γ : Finset ℝ) (x t : ℝ) : ℝ :=
  let S := Γ.filter (fun y => t / 2 < y ∧ y ≤ t)
  ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) *
    (max 0 (1 - |y - z|)) * Real.cos ((y - z) * Real.log x)

private lemma cellMax_nonneg (Γ : Finset ℝ) (x t : ℝ) (k : ℕ) :
    0 ≤ cellMax Γ x t k :=
  Finset.le_max' _ 0 (Finset.mem_insert_self 0 _)

private lemma norm_sq_S_pref_le_cellMax (Γ : Finset ℝ) (x t : ℝ) (k : ℕ) {b : ℝ}
    (hb : b ≤ (k : ℝ) + 1) :
    ‖S_pref Γ x t k b‖ ^ 2 ≤ cellMax Γ x t k := by
  let Y := Γ.filter (fun y => t / 2 < y ∧ y ≤ t ∧ (k : ℝ) < y ∧ y ≤ b)
  by_cases hY : Y.Nonempty
  · let ymax := Y.max' hY
    have hymax_mem : ymax ∈ Y := Finset.max'_mem Y hY
    have hymax_Γ : ymax ∈ Γ := (Finset.mem_filter.mp hymax_mem).1
    have hymax_le_b : ymax ≤ b := (Finset.mem_filter.mp hymax_mem).2.2.2.2
    have hmin_eq : min ymax ((k : ℝ) + 1) = ymax := min_eq_left (hymax_le_b.trans hb)
    have hfilter_eq : Y = Γ.filter (fun y =>
        t / 2 < y ∧ y ≤ t ∧ (k : ℝ) < y ∧ y ≤ min ymax ((k : ℝ) + 1)) := by
      rw [hmin_eq]
      ext y
      simp only [Y, Finset.mem_filter]
      constructor
      · intro hy
        exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, Finset.le_max' Y y (Finset.mem_filter.mpr hy)⟩
      · intro hy
        exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.trans hymax_le_b⟩
    have hSeq : S_pref Γ x t k b = S_pref Γ x t k (min ymax ((k : ℝ) + 1)) := by
      unfold S_pref
      rw [← hfilter_eq]
    rw [hSeq]
    exact Finset.le_max'
      (insert (0 : ℝ) (Γ.image (fun y => ‖S_pref Γ x t k (min y ((k : ℝ) + 1))‖ ^ 2))) _
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ymax, hymax_Γ, rfl⟩))
  · have hYe : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY
    have hS0 : S_pref Γ x t k b = 0 := by
      unfold S_pref
      change ∑ y ∈ Y, _ = 0
      rw [hYe, Finset.sum_empty]
    rw [hS0, norm_zero, zero_pow (by norm_num)]
    exact cellMax_nonneg Γ x t k

private lemma norm_sq_sum_exp (S : Finset ℝ) (a : ℝ → ℝ) (L : ℝ) :
    ‖∑ y ∈ S, (a y : ℂ) * Complex.exp (Complex.I * (y * L : ℝ))‖ ^ 2 =
      ∑ y ∈ S, ∑ z ∈ S, a y * a z * Real.cos ((y - z) * L) := by
  let f : ℝ → ℂ := fun y => (a y : ℂ) * Complex.exp (Complex.I * (y * L : ℝ))
  have h1 : ‖∑ y ∈ S, f y‖ ^ 2 = ((∑ y ∈ S, f y) * conj (∑ z ∈ S, f z)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only [f]
  have hconj : conj ((a z : ℂ) * Complex.exp (Complex.I * (z * L : ℝ))) =
      (a z : ℂ) * Complex.exp (Complex.I * (-(z * L) : ℝ)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
    congr 2
    push_cast
    ring
  rw [hconj]
  have hprod : ((a y : ℂ) * Complex.exp (Complex.I * (y * L : ℝ))) *
      ((a z : ℂ) * Complex.exp (Complex.I * (-(z * L) : ℝ))) =
      ((a y * a z : ℝ) : ℂ) * Complex.exp ((((y - z) * L : ℝ) : ℂ) * Complex.I) := by
    calc
      ((a y : ℂ) * Complex.exp (Complex.I * (y * L : ℝ))) *
          ((a z : ℂ) * Complex.exp (Complex.I * (-(z * L) : ℝ)))
        = ((a y : ℂ) * (a z : ℂ)) *
          (Complex.exp (Complex.I * (y * L : ℝ)) * Complex.exp (Complex.I * (-(z * L) : ℝ))) := by
            ring
      _ = ((a y * a z : ℝ) : ℂ) *
          Complex.exp (Complex.I * (y * L : ℝ) + Complex.I * (-(z * L) : ℝ)) := by
            rw [← Complex.exp_add]; push_cast; ring
      _ = ((a y * a z : ℝ) : ℂ) * Complex.exp ((((y - z) * L : ℝ) : ℂ) * Complex.I) := by
            congr 2; push_cast; ring
  rw [hprod, Complex.exp_ofReal_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma mem_Ico_inter_iff (u y z : ℝ) :
    (u ∈ Set.Ico (y - 1) y ∧ u ∈ Set.Ico (z - 1) z) ↔ u ∈ Set.Ico (max y z - 1) (min y z) := by
  simp only [Set.mem_Ico]
  constructor
  · rintro ⟨⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩
    exact ⟨by linarith [max_le (show y ≤ u + 1 by linarith) (show z ≤ u + 1 by linarith)],
      lt_min hy2 hz2⟩
  · rintro ⟨h1, h2⟩
    have hy1 : y - 1 ≤ u := by linarith [le_max_left y z]
    have hz1 : z - 1 ≤ u := by linarith [le_max_right y z]
    have hy2 : u < y := lt_of_lt_of_le h2 (min_le_left y z)
    have hz2 : u < z := lt_of_lt_of_le h2 (min_le_right y z)
    exact ⟨⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩

private lemma integral_Ico_indicator_inter' {y z : ℝ} {N : ℕ}
    (hy0 : 0 < y) (hyN : y ≤ N) (_hz0 : 0 < z) (_hzN : z ≤ N) :
    (∫ u in (-1 : ℝ)..(N : ℝ),
      (if u ∈ Set.Ico (y - 1) y ∧ u ∈ Set.Ico (z - 1) z then (1 : ℝ) else 0)) =
      max 0 (1 - |y - z|) := by
  let a : ℝ := max y z - 1
  let b : ℝ := min y z
  have hcond : (fun u : ℝ =>
      if u ∈ Set.Ico (y - 1) y ∧ u ∈ Set.Ico (z - 1) z then (1 : ℝ) else 0) =
      (Set.Ico a b).indicator (fun _ => (1 : ℝ)) := by
    funext u
    by_cases h : u ∈ Set.Ico a b
    · have h' := (mem_Ico_inter_iff u y z).mpr h
      rw [Set.indicator_of_mem h]
      exact ite_eq_left h'
    · have h' : ¬(u ∈ Set.Ico (y - 1) y ∧ u ∈ Set.Ico (z - 1) z) := fun hc =>
        h ((mem_Ico_inter_iff u y z).mp hc)
      rw [Set.indicator_of_notMem h]
      exact ite_eq_right h'
  rw [hcond]
  have hle : (-1 : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_indicator measurableSet_Ico,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      Measure.restrict_apply measurableSet_Ico]
  have hsub : Set.Ico a b ⊆ Set.Ioc (-1 : ℝ) (N : ℝ) := by
    intro u hu
    simp only [Set.mem_Ico, Set.mem_Ioc, a, b] at hu ⊢
    have h1 : (-1 : ℝ) < max y z - 1 := by linarith [le_max_left y z]
    have h2 : min y z ≤ (N : ℝ) := (min_le_left y z).trans hyN
    exact ⟨lt_of_lt_of_le h1 hu.1, le_of_lt (lt_of_lt_of_le hu.2 h2)⟩
  rw [Set.inter_eq_self_of_subset_left hsub, Real.volume_Ico]
  have hba : b - a = 1 - |y - z| := by
    dsimp only [a, b]
    rcases le_total y z with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]; ring
  rw [hba]
  by_cases hpos : 0 ≤ 1 - |y - z|
  · rw [ENNReal.toReal_ofReal hpos, max_eq_right hpos]
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hpos), ENNReal.toReal_zero,
        max_eq_left (le_of_not_ge hpos)]

private lemma intervalIntegrable_indicator_Ico (a b c d : ℝ) (v : ℝ) :
    IntervalIntegrable (fun u => if u ∈ Set.Ico c d then v else 0) volume a b := by
  have heq : (fun u => if u ∈ Set.Ico c d then v else 0) =
      (Set.Ico c d).indicator (fun _ => v) := by
    funext u; by_cases h : u ∈ Set.Ico c d <;> simp [h]
  rw [heq]
  exact ⟨(integrable_const v : Integrable (fun _ => v) (volume.restrict (Set.Ioc a b))).indicator measurableSet_Ico,
    (integrable_const v : Integrable (fun _ => v) (volume.restrict (Set.Ioc b a))).indicator measurableSet_Ico⟩

private lemma intervalIntegrable_finset_sum_aux {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsum : (fun u => ∑ i ∈ insert x s, f i u) = fun u => f x u + ∑ i ∈ s, f i u := by
      funext u; exact Finset.sum_insert hx
    rw [hsum]
    exact h1.add h2

private lemma integral_finset_sum_aux {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 := intervalIntegrable_finset_sum_aux s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsum : (fun u => ∑ i ∈ insert x s, f i u) = fun u => f x u + ∑ i ∈ s, f i u := by
      funext u; exact Finset.sum_insert hx
    rw [hsum, intervalIntegral.integral_add h1 h2, Finset.sum_insert hx,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma norm_add_three_sq_le (a b c : ℂ) :
    ‖a - b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a - b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    have h1a : ‖a - b + c‖ ≤ ‖a - b‖ + ‖c‖ := norm_add_le _ _
    have h1b : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
    linarith
  have h2 : ‖a - b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

private lemma FB_le_nine_FU {Γ : Finset ℝ} {x t : ℝ} (ht : 0 < t)
    (hΓ_pos : ∀ y ∈ Γ, 0 < y) :
    FB Γ x t ≤ 9 * FU Γ x t := by
  let S := Γ.filter (fun y => t / 2 < y ∧ y ≤ t)
  let N : ℕ := ⌈t⌉₊
  have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ht).ne'
  have ht_le_N : t ≤ (N : ℝ) := Nat.le_ceil t
  let W : ℝ → ℂ := fun u =>
    ∑ y ∈ S, ((if u ∈ Set.Ico (y - 1) y then (mult y : ℝ) else 0 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (y * Real.log x : ℝ))
  have hW_sq : ∀ u : ℝ, ‖W u‖ ^ 2 =
      ∑ y ∈ S, ∑ z ∈ S,
        ((mult y * mult z : ℕ) : ℝ) * Real.cos ((y - z) * Real.log x) *
          (if u ∈ Set.Ico (y - 1) y ∧ u ∈ Set.Ico (z - 1) z then (1 : ℝ) else 0) := by
    intro u
    rw [norm_sq_sum_exp S (fun y => if u ∈ Set.Ico (y - 1) y then (mult y : ℝ) else 0) (Real.log x)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    by_cases hy : u ∈ Set.Ico (y - 1) y <;> by_cases hz : u ∈ Set.Ico (z - 1) z <;>
      simp [hy, hz, Nat.cast_mul]
  have hpair_int : ∀ (a b : ℝ) (y z : ℝ),
      IntervalIntegrable (fun u =>
        ((mult y * mult z : ℕ) : ℝ) * Real.cos ((y - z) * Real.log x) *
          (if u ∈ Set.Ico (y - 1) y ∧ u ∈ Set.Ico (z - 1) z then (1 : ℝ) else 0)) volume a b := by
    intro a b y z
    have heq : (fun u =>
        ((mult y * mult z : ℕ) : ℝ) * Real.cos ((y - z) * Real.log x) *
          (if u ∈ Set.Ico (y - 1) y ∧ u ∈ Set.Ico (z - 1) z then (1 : ℝ) else 0)) =
        (fun u => if u ∈ Set.Ico (max y z - 1) (min y z) then
          ((mult y * mult z : ℕ) : ℝ) * Real.cos ((y - z) * Real.log x) else 0) := by
      funext u
      by_cases h : u ∈ Set.Ico (max y z - 1) (min y z)
      · have h' := (mem_Ico_inter_iff u y z).mpr h
        rw [ite_eq_left h', ite_eq_left h, mul_one]
      · have h' : ¬(u ∈ Set.Ico (y - 1) y ∧ u ∈ Set.Ico (z - 1) z) := fun hc =>
          h ((mem_Ico_inter_iff u y z).mp hc)
        rw [ite_eq_right h', ite_eq_right h, mul_zero]
    rw [heq]
    exact intervalIntegrable_indicator_Ico a b _ _ _
  have hW_int : ∀ a b : ℝ, IntervalIntegrable (fun u => ‖W u‖ ^ 2) volume a b := by
    intro a b
    simp_rw [hW_sq]
    exact intervalIntegrable_finset_sum_aux S _ fun y _ =>
      intervalIntegrable_finset_sum_aux S _ fun z _ => hpair_int a b y z
  have hFB_eq : FB Γ x t = ∫ u in (-1 : ℝ)..(N : ℝ), ‖W u‖ ^ 2 := by
    simp_rw [hW_sq]
    rw [integral_finset_sum_aux S _ fun y _ =>
          intervalIntegrable_finset_sum_aux S _ fun z _ => hpair_int (-1) N y z]
    unfold FB
    change ∑ y ∈ S, ∑ z ∈ S, _ = ∑ y ∈ S, _
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [integral_finset_sum_aux S _ fun z _ => hpair_int (-1) N y z]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [intervalIntegral.integral_const_mul]
    have hy0 : 0 < y := hΓ_pos y (Finset.mem_filter.mp hy).1
    have hyN : y ≤ (N : ℝ) := (Finset.mem_filter.mp hy).2.2.trans ht_le_N
    have hz0 : 0 < z := hΓ_pos z (Finset.mem_filter.mp hz).1
    have hzN : z ≤ (N : ℝ) := (Finset.mem_filter.mp hz).2.2.trans ht_le_N
    rw [integral_Ico_indicator_inter' hy0 hyN hz0 hzN]
    ring
  have hW_as_filter : ∀ u : ℝ, W u =
      ∑ y ∈ S.filter (fun y => u < y ∧ y ≤ u + 1),
        (mult y : ℂ) * Complex.exp (Complex.I * (y * Real.log x : ℝ)) := by
    intro u
    dsimp only [W]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : u < y ∧ y ≤ u + 1
    · have h' : u ∈ Set.Ico (y - 1) y := ⟨by linarith [h.2], h.1⟩
      rw [ite_eq_left h', ite_eq_left h]
      simp
    · have h' : u ∉ Set.Ico (y - 1) y := fun hc => h ⟨hc.2, by linarith [hc.1]⟩
      rw [ite_eq_right h', ite_eq_right h]
      simp
  have hW_neg_interval : ∀ u ∈ Set.Icc (-1 : ℝ) 0, ‖W u‖ ^ 2 ≤ cellMax Γ x t 0 := by
    intro u hu
    have hW_eq : W u = S_pref Γ x t 0 (u + 1) := by
      rw [hW_as_filter u]
      unfold S_pref
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y
      simp only [S, Finset.mem_filter, Nat.cast_zero]
      constructor
      · rintro ⟨⟨hyΓ, ht1, ht2⟩, _, hu2⟩
        exact ⟨hyΓ, ht1, ht2, hΓ_pos y hyΓ, hu2⟩
      · rintro ⟨hyΓ, ht1, ht2, hy0, hu2⟩
        exact ⟨⟨hyΓ, ht1, ht2⟩, lt_of_le_of_lt hu.2 hy0, hu2⟩
    rw [hW_eq]
    exact norm_sq_S_pref_le_cellMax Γ x t 0 (by simp; linarith [hu.2])
  have hW_unit_interval : ∀ m ∈ Finset.range N, ∀ u ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
      ‖W u‖ ^ 2 ≤ 6 * cellMax Γ x t m +
        3 * (if m + 1 < N then cellMax Γ x t (m + 1) else 0) := by
    intro m hm u hu
    let A := S_pref Γ x t m ((m : ℝ) + 1)
    let B := S_pref Γ x t m u
    let C := if m + 1 < N then S_pref Γ x t (m + 1) (u + 1) else 0
    have hW_eq : W u = A - B + C := by
      rw [hW_as_filter u]
      have hAB : A - B =
          ∑ y ∈ Γ.filter (fun y => t / 2 < y ∧ y ≤ t ∧ u < y ∧ y ≤ (m : ℝ) + 1),
            (mult y : ℂ) * Complex.exp (Complex.I * (y * Real.log x : ℝ)) := by
        dsimp only [A, B, S_pref]
        rw [sub_eq_iff_eq_add]
        have hdisj : Disjoint
            (Γ.filter (fun y => t / 2 < y ∧ y ≤ t ∧ u < y ∧ y ≤ (m : ℝ) + 1))
            (Γ.filter (fun y => t / 2 < y ∧ y ≤ t ∧ (m : ℝ) < y ∧ y ≤ u)) := by
          refine Finset.disjoint_left.mpr fun y h1 h2 => ?_
          simp only [Finset.mem_filter] at h1 h2
          linarith
        rw [← Finset.sum_union hdisj]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext y
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hyΓ, ht1, ht2, hm0, hm1⟩
          by_cases hyu : y ≤ u
          · exact Or.inr ⟨hyΓ, ht1, ht2, hm0, hyu⟩
          · exact Or.inl ⟨hyΓ, ht1, ht2, lt_of_not_ge hyu, hm1⟩
        · rintro (⟨hyΓ, ht1, ht2, hu1, hm1⟩ | ⟨hyΓ, ht1, ht2, hm0, hu2⟩)
          · exact ⟨hyΓ, ht1, ht2, lt_of_le_of_lt hu.1 hu1, hm1⟩
          · exact ⟨hyΓ, ht1, ht2, hm0, hu2.trans hu.2⟩
      have hC_eq : C =
          ∑ y ∈ Γ.filter (fun y => t / 2 < y ∧ y ≤ t ∧ (m : ℝ) + 1 < y ∧ y ≤ u + 1),
            (mult y : ℂ) * Complex.exp (Complex.I * (y * Real.log x : ℝ)) := by
        dsimp only [C]
        by_cases hm1 : m + 1 < N
        · simp only [hm1, ↓reduceIte]
          unfold S_pref
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext y; simp [Nat.cast_add, Nat.cast_one]
        · simp only [hm1, ↓reduceIte]
          have hempty : Γ.filter (fun y => t / 2 < y ∧ y ≤ t ∧ (m : ℝ) + 1 < y ∧ y ≤ u + 1) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro y hy
            simp only [Finset.mem_filter] at hy
            have hmN : N ≤ m + 1 := le_of_not_gt hm1
            have hmNr : (N : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hmN
            linarith [hy.2.2.1, hy.2.2.2.1, ht_le_N]
          rw [hempty, Finset.sum_empty]
      rw [hAB, hC_eq]
      have hdisj2 : Disjoint
          (Γ.filter (fun y => t / 2 < y ∧ y ≤ t ∧ u < y ∧ y ≤ (m : ℝ) + 1))
          (Γ.filter (fun y => t / 2 < y ∧ y ≤ t ∧ (m : ℝ) + 1 < y ∧ y ≤ u + 1)) := by
        refine Finset.disjoint_left.mpr fun y h1 h2 => ?_
        simp only [Finset.mem_filter] at h1 h2
        linarith
      rw [← Finset.sum_union hdisj2]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y
      simp only [S, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hyΓ, ht1, ht2⟩, hu1, hu2⟩
        by_cases hym : y ≤ (m : ℝ) + 1
        · exact Or.inl ⟨hyΓ, ht1, ht2, hu1, hym⟩
        · exact Or.inr ⟨hyΓ, ht1, ht2, lt_of_not_ge hym, hu2⟩
      · rintro (⟨hyΓ, ht1, ht2, hu1, hym⟩ | ⟨hyΓ, ht1, ht2, hym, hu2⟩)
        · exact ⟨⟨hyΓ, ht1, ht2⟩, hu1, hym.trans (by linarith [hu.1])⟩
        · exact ⟨⟨hyΓ, ht1, ht2⟩, lt_of_le_of_lt hu.2 hym, hu2⟩
    rw [hW_eq]
    have hA : ‖A‖ ^ 2 ≤ cellMax Γ x t m :=
      norm_sq_S_pref_le_cellMax Γ x t m le_rfl
    have hB : ‖B‖ ^ 2 ≤ cellMax Γ x t m :=
      norm_sq_S_pref_le_cellMax Γ x t m hu.2
    have hC : ‖C‖ ^ 2 ≤ if m + 1 < N then cellMax Γ x t (m + 1) else 0 := by
      dsimp only [C]
      by_cases hm1 : m + 1 < N
      · simp only [hm1, ↓reduceIte]
        exact norm_sq_S_pref_le_cellMax Γ x t (m + 1) (by push_cast; linarith [hu.2])
      · simp only [hm1, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
        exact le_rfl
    calc
      ‖A - B + C‖ ^ 2 ≤ 3 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2) := norm_add_three_sq_le A B C
      _ ≤ 6 * cellMax Γ x t m + 3 * (if m + 1 < N then cellMax Γ x t (m + 1) else 0) := by
          linarith
  have hsplit_all : (∫ u in (-1 : ℝ)..(N : ℝ), ‖W u‖ ^ 2) =
      (∫ u in (-1 : ℝ)..(0 : ℝ), ‖W u‖ ^ 2) +
        ∑ m ∈ Finset.range N, ∫ u in (m : ℝ)..((m : ℝ) + 1), ‖W u‖ ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hW_int (-1) 0) (hW_int 0 N)]
    congr 1
    have hind : ∀ n : ℕ, (∫ u in (0 : ℝ)..(n : ℝ), ‖W u‖ ^ 2) =
        ∑ m ∈ Finset.range n, ∫ u in (m : ℝ)..((m : ℝ) + 1), ‖W u‖ ^ 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih, Nat.cast_succ]
        exact (intervalIntegral.integral_add_adjacent_intervals (hW_int 0 n)
          (hW_int n ((n : ℝ) + 1))).symm
    exact hind N
  have hint0 : (∫ u in (-1 : ℝ)..(0 : ℝ), ‖W u‖ ^ 2) ≤ cellMax Γ x t 0 := by
    calc
      (∫ u in (-1 : ℝ)..(0 : ℝ), ‖W u‖ ^ 2)
        ≤ ∫ _ in (-1 : ℝ)..(0 : ℝ), cellMax Γ x t 0 :=
          intervalIntegral.integral_mono_on (by norm_num) (hW_int (-1) 0)
            intervalIntegrable_const (fun u hu => hW_neg_interval u hu)
      _ = cellMax Γ x t 0 := by simp
  have hintm : ∀ m ∈ Finset.range N,
      (∫ u in (m : ℝ)..((m : ℝ) + 1), ‖W u‖ ^ 2) ≤
        6 * cellMax Γ x t m + 3 * (if m + 1 < N then cellMax Γ x t (m + 1) else 0) := by
    intro m hm
    calc
      (∫ u in (m : ℝ)..((m : ℝ) + 1), ‖W u‖ ^ 2)
        ≤ ∫ _ in (m : ℝ)..((m : ℝ) + 1),
            (6 * cellMax Γ x t m + 3 * (if m + 1 < N then cellMax Γ x t (m + 1) else 0)) :=
          intervalIntegral.integral_mono_on (by linarith) (hW_int m ((m : ℝ) + 1))
            intervalIntegrable_const (fun u hu => hW_unit_interval m hm u hu)
      _ = 6 * cellMax Γ x t m + 3 * (if m + 1 < N then cellMax Γ x t (m + 1) else 0) := by
          simp
  have hsum_le :
      (∑ m ∈ Finset.range N, ∫ u in (m : ℝ)..((m : ℝ) + 1), ‖W u‖ ^ 2) ≤
      6 * (∑ m ∈ Finset.range N, cellMax Γ x t m) +
        3 * (∑ m ∈ Finset.range N, if m + 1 < N then cellMax Γ x t (m + 1) else 0) := by
    calc
      (∑ m ∈ Finset.range N, ∫ u in (m : ℝ)..((m : ℝ) + 1), ‖W u‖ ^ 2)
        ≤ ∑ m ∈ Finset.range N,
            (6 * cellMax Γ x t m + 3 * (if m + 1 < N then cellMax Γ x t (m + 1) else 0)) :=
          Finset.sum_le_sum hintm
      _ = 6 * (∑ m ∈ Finset.range N, cellMax Γ x t m) +
          3 * (∑ m ∈ Finset.range N, if m + 1 < N then cellMax Γ x t (m + 1) else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hexact : cellMax Γ x t 0 +
      (∑ m ∈ Finset.range N, if m + 1 < N then cellMax Γ x t (m + 1) else 0) =
      ∑ k ∈ Finset.range N, cellMax Γ x t k := by
    have hgen : ∀ M : ℕ, 1 ≤ M → cellMax Γ x t 0 +
        (∑ m ∈ Finset.range M, if m + 1 < M then cellMax Γ x t (m + 1) else 0) =
        ∑ k ∈ Finset.range M, cellMax Γ x t k := by
      intro M hM
      cases M with
      | zero => omega
      | succ n =>
        have hfilt : (∑ m ∈ Finset.range (n + 1),
            if m + 1 < n + 1 then cellMax Γ x t (m + 1) else 0) =
            ∑ m ∈ Finset.range n, cellMax Γ x t (m + 1) := by
          rw [Finset.sum_range_succ]
          simp only [lt_self_iff_false, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmn : m < n := Finset.mem_range.mp hm
          have hlt : m + 1 < n + 1 := by omega
          simp only [hlt, ↓reduceIte]
        rw [hfilt]
        conv_rhs => rw [Finset.sum_range_succ']
        ring
    exact hgen N hN_pos
  rw [hFB_eq, hsplit_all]
  change _ ≤ 9 * ∑ k ∈ Finset.range N, cellMax Γ x t k
  linarith [cellMax_nonneg Γ x t 0]

private lemma two_le_log_of_ge_16 {x : ℝ} (hx : 16 ≤ x) : 2 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

private lemma logb_two_le_two_mul_log {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ 2 * Real.log x := by
  rw [Real.logb]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma M_card_le_three_log {x : ℝ} (hx : 16 ≤ x) :
    (((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
      Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)).card : ℝ) ≤
      3 * Real.log x := by
  have h1 : (((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
      Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)).card : ℝ) ≤
      ((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  rw [Finset.card_range, Nat.cast_add, Nat.cast_one] at h1
  have hlb_nn : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) (by linarith)
  have hfl : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x := Nat.floor_le hlb_nn
  have h2 := logb_two_le_two_mul_log (by linarith : (1 : ℝ) ≤ x)
  have h3 := two_le_log_of_ge_16 hx
  linarith

private lemma part1_U_to_B :
    (RiemannHypothesis →
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∃ Γ : Finset ℝ, full (Set.Ioc 0 x) Γ ∧
      let M := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
        Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
      let R := fun j : ℕ => FU Γ x ((2 : ℝ) ^ j) / ((2 : ℝ) ^ j * Real.log x)
      ∀ u : ℝ, 1 ≤ u →
        ((M.filter (fun j => u < R j)).card : ℝ) ≤
          C * (Real.log x / u ^ 2 + Real.sqrt (Real.log x / u))) →
    (RiemannHypothesis →
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∃ Γ : Finset ℝ, full (Set.Ioc 0 x) Γ ∧
      let M := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
        Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
      let R := fun j : ℕ => FB Γ x ((2 : ℝ) ^ j) / ((2 : ℝ) ^ j * Real.log x)
      ∀ u : ℝ, 1 ≤ u →
        ((M.filter (fun j => u < R j)).card : ℝ) ≤
          C * (Real.log x / u ^ 2 + Real.sqrt (Real.log x / u))) := by
  intro hU hRH
  obtain ⟨CU, hCU_pos, hCU⟩ := hU hRH
  refine ⟨max (81 * CU) 243, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro x hx
  obtain ⟨Γ, hΓ, hU_x⟩ := hCU x hx
  refine ⟨Γ, hΓ, ?_⟩
  intro M R u hu
  have hlogx : 2 ≤ Real.log x := two_le_log_of_ge_16 hx
  have hlogx_pos : 0 < Real.log x := by linarith
  by_cases hu9 : 9 ≤ u
  · have hu9_ge1 : 1 ≤ u / 9 := by linarith
    have hsub : M.filter (fun j => u < R j) ⊆
        M.filter (fun j => u / 9 < FU Γ x ((2 : ℝ) ^ j) / ((2 : ℝ) ^ j * Real.log x)) := by
      intro j hj
      have ⟨hjM, hjR⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨hjM, ?_⟩
      have hpos : 0 < (2 : ℝ) ^ j * Real.log x := by positivity
      have hFBle : FB Γ x ((2 : ℝ) ^ j) ≤ 9 * FU Γ x ((2 : ℝ) ^ j) :=
        FB_le_nine_FU (by positivity) (fun y hy => ((hΓ y).mp hy).1.1)
      have hRle : R j ≤ 9 * (FU Γ x ((2 : ℝ) ^ j) / ((2 : ℝ) ^ j * Real.log x)) := by
        dsimp only [R]
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hFBle hpos.le
      linarith
    have hcard : ((M.filter (fun j => u < R j)).card : ℝ) ≤
        ((M.filter (fun j => u / 9 < FU Γ x ((2 : ℝ) ^ j) / ((2 : ℝ) ^ j * Real.log x))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hbound := hU_x (u / 9) hu9_ge1
    have hdiv1 : Real.log x / (u / 9) ^ 2 = 81 * (Real.log x / u ^ 2) := by
      field_simp; ring
    have hdiv2 : Real.sqrt (Real.log x / (u / 9)) = 3 * Real.sqrt (Real.log x / u) := by
      rw [show Real.log x / (u / 9) = 9 * (Real.log x / u) by field_simp,
          Real.sqrt_mul (by norm_num)]
      have hsq9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq9]
    have hsqrt_nn : 0 ≤ Real.sqrt (Real.log x / u) := Real.sqrt_nonneg _
    have hq_nn : 0 ≤ Real.log x / u ^ 2 := by positivity
    calc
      ((M.filter (fun j => u < R j)).card : ℝ)
        ≤ CU * (Real.log x / (u / 9) ^ 2 + Real.sqrt (Real.log x / (u / 9))) :=
          hcard.trans hbound
      _ = CU * (81 * (Real.log x / u ^ 2) + 3 * Real.sqrt (Real.log x / u)) := by
          rw [hdiv1, hdiv2]
      _ ≤ (81 * CU) * (Real.log x / u ^ 2 + Real.sqrt (Real.log x / u)) := by nlinarith
      _ ≤ max (81 * CU) 243 * (Real.log x / u ^ 2 + Real.sqrt (Real.log x / u)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hq_nn hsqrt_nn)
  · have hu_lt9 : u < 9 := lt_of_not_ge hu9
    have hcard_le : ((M.filter (fun j => u < R j)).card : ℝ) ≤ (M.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    have hM3 : (M.card : ℝ) ≤ 3 * Real.log x := M_card_le_three_log hx
    have hu2 : u ^ 2 ≤ 81 := by nlinarith
    have hfrac : 3 * Real.log x ≤ 243 * (Real.log x / u ^ 2) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    have hsqrt_nn : 0 ≤ Real.sqrt (Real.log x / u) := Real.sqrt_nonneg _
    have hq_nn : 0 ≤ Real.log x / u ^ 2 := by positivity
    calc
      ((M.filter (fun j => u < R j)).card : ℝ)
        ≤ 3 * Real.log x := hcard_le.trans hM3
      _ ≤ 243 * (Real.log x / u ^ 2) := hfrac
      _ ≤ 243 * (Real.log x / u ^ 2 + Real.sqrt (Real.log x / u)) := by nlinarith
      _ ≤ max (81 * CU) 243 * (Real.log x / u ^ 2 + Real.sqrt (Real.log x / u)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hq_nn hsqrt_nn)

-- ============================================================
-- Step 2: Explicit zero counts & trivial F_top_bound under RH
-- ============================================================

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
      exact Finset.mem_image.mpr ⟨rho y, Finset.mem_filter.mpr ⟨hmemZ, hpos⟩, rho_im y⟩
  have hsum_eq : ∑ y ∈ Γ, mult y = ∑ s ∈ Z, analyticOrderNatAt riemannZeta s := by
    have hinj : Set.InjOn Complex.im (Zpos : Set ℂ) := by
      intro s1 hs1 s2 hs2 him
      have h1 := hre_half s1 (Finset.mem_filter.mp hs1).1
      have h2 := hre_half s2 (Finset.mem_filter.mp hs2).1
      exact Complex.ext (h1.trans h2.symm) him
    rw [Finset.sum_image hinj]
    have hcongr : ∑ s ∈ Zpos, mult s.im = ∑ s ∈ Zpos, analyticOrderNatAt riemannZeta s := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hseq : rho s.im = s :=
        Complex.ext (by rw [rho_re]; exact (hre_half s (Finset.mem_filter.mp hs).1).symm) (rho_im s.im)
      simp [mult, hseq]
    rw [hcongr]
    exact Finset.sum_filter_of_ne (fun s _ hne => Nat.pos_of_ne_zero hne)
  refine ⟨Γ, hfull, ?_⟩
  rw [hsum_eq]
  exact hZcnt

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
      linarith [((hΓa y).mp hmem).1.2]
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
    have hraw : ((∑ y ∈ Γb, mult y : ℕ) : ℝ) - ((∑ y ∈ Γa, mult y : ℕ) : ℝ) ≤
        (Real.log b + 1) + 0.2 * Real.log b + 0.2 * Real.log a + 10 := by
      dsimp only [a, b] at hmain_diff ⊢
      linarith
    nlinarith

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

private lemma inv_one_add_sq_sum_le (K : ℕ) :
    (∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (1 + (m : ℝ) ^ 2)) ≤ 3 / 2 := by
  have hterm : ∀ m ∈ Finset.Icc 1 K,
      (1 : ℝ) / (1 + (m : ℝ) ^ 2) ≤
        if m = 1 then 1 / 2 else 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    by_cases heq : m = 1
    · subst heq; norm_num
    · simp only [heq, ↓reduceIte]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
      have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hdiff : 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / (((m : ℝ) - 1) * (m : ℝ)) := by
        field_simp [hm_sub_pos.ne', hm_pos.ne']
        ring
      rw [hdiff, div_le_div_iff₀ (by positivity) (mul_pos hm_sub_pos hm_pos)]
      nlinarith
  have htel : ∀ n : ℕ,
      (∑ m ∈ Finset.Icc 1 n, (if m = 1 then (1 / 2 : ℝ) else 1 / ((m : ℝ) - 1) - 1 / (m : ℝ))) ≤
        3 / 2 := by
    intro n
    cases n with
    | zero => norm_num
    | succ k =>
      have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
        ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [↓reduceIte]
      have hcongr : ∑ m ∈ Finset.Icc 2 (k + 1),
          (if m = 1 then (1 / 2 : ℝ) else 1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
          ∑ m ∈ Finset.Icc 2 (k + 1), (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) :=
        Finset.sum_congr rfl fun m hm => by
          have hne : m ≠ 1 := by have := (Finset.mem_Icc.mp hm).1; omega
          simp only [hne, ↓reduceIte]
      rw [hcongr]
      have htele : ∀ r : ℕ,
          (∑ m ∈ Finset.Icc 2 (r + 1), (1 / ((m : ℝ) - 1) - 1 / (m : ℝ))) =
            1 - 1 / ((r : ℝ) + 1) := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          have hI : Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
            ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hI, Finset.sum_insert (by simp), ih]
          push_cast
          ring
      rw [htele k]
      have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      linarith
  exact (Finset.sum_le_sum hterm).trans (htel K)

private lemma F_top_bound (hRH : RiemannHypothesis) {x T : ℝ} (hT : 3 ≤ T)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 T) Γ) :
    (∑ y ∈ Γ, ∑ z ∈ Γ, ((mult y * mult z : ℕ) : ℝ) *
      (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) / T ≤
      10000 * (Real.log (T + 4)) ^ 2 := by
  let K : ℕ := ⌊T⌋₊ + 1
  let W : ℕ → ℝ := fun b => ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b), mult y : ℕ) : ℝ)
  have hW_bound : ∀ b < K, W b ≤ 24 * Real.log (T + 4) := by
    intro b hb
    exact bin_mult_bound hRH hT hΓ b
      ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp hb)).trans (Nat.floor_le (by linarith)))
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
      exact ⟨⌊y⌋₊, Nat.lt_succ_of_le (Nat.floor_mono ((hΓ y).mp hy).1.2), hy, rfl⟩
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
          have hle : b1 ≤ b2 := le_of_lt (Finset.mem_filter.mp hb2).2
          simp only [hle, ↓reduceIte]
      rw [h1]
      have hinj : Set.InjOn (fun b2 => b2 - b1)
          (((Finset.range K).filter (fun b2 => b1 < b2)) : Set ℕ) := by
        intro u hu v hv huv
        dsimp only at huv
        have hu' := (Finset.mem_filter.mp hu).2
        have hv' := (Finset.mem_filter.mp hv).2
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
          have hnot : ¬b1 ≤ b2 := not_le_of_gt (Finset.mem_filter.mp hb2).2
          simp only [hnot, ↓reduceIte]
      rw [h1]
      have hinj : Set.InjOn (fun b2 => b1 - b2)
          (((Finset.range K).filter (fun b2 => b2 < b1)) : Set ℕ) := by
        intro u hu v hv huv
        dsimp only at huv
        have hu' := (Finset.mem_filter.mp hu).2
        have hv' := (Finset.mem_filter.mp hv).2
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
            · simp only [h12, ↓reduceIte]
              rw [Nat.cast_sub h12, abs_sub_comm]
              exact (show (b2 : ℝ) - (b1 : ℝ) - 1 ≤ z - y by linarith).trans (le_abs_self _)
            · simp only [h12, ↓reduceIte]
              rw [Nat.cast_sub (le_of_not_ge h12)]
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
                  rw [← Finset.sum_mul, ← Finset.mul_sum]
                rw [Finset.sum_congr rfl h1]
                dsimp only [W]
                push_cast
                rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ ∑ b1 ∈ Finset.range K, W b1 * (64 * (24 * Real.log (T + 4))) := by
          refine Finset.sum_le_sum fun b1 hb1 => ?_
          calc
            ∑ b2 ∈ Finset.range K,
                W b1 * W b2 * (16 / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2))
              ≤ ∑ b2 ∈ Finset.range K,
                  W b1 * (24 * Real.log (T + 4)) *
                    (16 / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2)) := by
                refine Finset.sum_le_sum fun b2 hb2 => ?_
                have hW2 := hW_bound b2 (Finset.mem_range.mp hb2)
                have hW1_nn : 0 ≤ W b1 := by dsimp only [W]; positivity
                have hc_nn : 0 ≤ (16 : ℝ) / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2) := by positivity
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW2 hW1_nn) hc_nn
            _ = W b1 * (24 * Real.log (T + 4)) *
                  ∑ b2 ∈ Finset.range K,
                    (16 / (1 + ((if b1 ≤ b2 then b2 - b1 else b1 - b2 : ℕ) : ℝ) ^ 2)) := by
                rw [← Finset.mul_sum]
            _ ≤ W b1 * (24 * Real.log (T + 4)) * 64 := by
                have hW1_nn : 0 ≤ W b1 := by dsimp only [W]; positivity
                have hlog_nn : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
                exact mul_le_mul_of_nonneg_left (hrow_sum b1 hb1) (by positivity)
            _ = W b1 * (64 * (24 * Real.log (T + 4))) := by ring
      _ = ((∑ y ∈ Γ, mult y : ℕ) : ℝ) * (64 * (24 * Real.log (T + 4))) := by
          rw [← Finset.sum_mul, hsum_W]
  have htot := total_mult_bound hRH hT hΓ
  have hlog34 : Real.log (T + 3) ≤ Real.log (T + 4) := Real.log_le_log (by linarith) (by linarith)
  have hlog_nn : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  rw [div_le_iff₀ (by linarith : 0 < T)]
  have htot' : ((∑ y ∈ Γ, mult y : ℕ) : ℝ) ≤ 6 * T * Real.log (T + 4) := by nlinarith
  nlinarith

-- ============================================================
-- Step 3: Pc08 Finset Adapter & PSD Cauchy-Schwarz
-- ============================================================

private def QP (S : Finset ℝ) (a : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ y ∈ S, ∑ z ∈ S, a y * a z * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * s)

private def QB (S : Finset ℝ) (a : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ y ∈ S, ∑ z ∈ S, a y * a z * max 0 (1 - |y - z|) * Real.cos ((y - z) * s)

private def BP (S1 S2 : Finset ℝ) (a : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ y ∈ S1, ∑ z ∈ S2, a y * a z * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * s)

private lemma pc08_finset :
    ∃ C8 : ℝ, 0 < C8 ∧ ∀ (S : Finset ℝ) (a : ℝ → ℝ) (s : ℝ),
      0 ≤ QB S a s ∧ 0 ≤ QP S a s ∧ QP S a s ≤ C8 * (QB S a s + QB S a (s + Real.pi)) := by
  obtain ⟨⟨C8, hC8_pos, hC8⟩, _⟩ := Conjectures.TriangleLogSaving.Pc08
  refine ⟨C8, hC8_pos, ?_⟩
  intro S a s
  let e : Fin S.card ≃ S := S.equivFin.symm
  let y : Fin S.card → ℝ := fun i => (e i : ℝ)
  let af : Fin S.card → ℝ := fun i => a (e i)
  have hQ_eq : ∀ (w : ℝ → ℝ) (u : ℝ),
      (∑ x1 ∈ S, ∑ x2 ∈ S, a x1 * a x2 * w (x1 - x2) * Real.cos ((x1 - x2) * u)) =
      ∑ i : Fin S.card, ∑ j : Fin S.card,
        af i * af j * w (y i - y j) * Real.cos ((y i - y j) * u) := by
    intro w u
    rw [← Finset.sum_coe_sort S]
    refine (Fintype.sum_equiv e.symm _ _ fun x1 => ?_)
    rw [← Finset.sum_coe_sort S]
    refine (Fintype.sum_equiv e.symm _ _ fun x2 => ?_)
    simp [y, af]
  have h := hC8 S.card y af s
  dsimp only [QP, QB]
  rw [hQ_eq (fun t => max 0 (1 - |t|)) s, hQ_eq (fun t => 4 / (4 + t ^ 2)) s,
      hQ_eq (fun t => max 0 (1 - |t|)) (s + Real.pi)]
  exact h

private lemma BP_symm (S1 S2 : Finset ℝ) (a : ℝ → ℝ) (s : ℝ) :
    BP S2 S1 a s = BP S1 S2 a s := by
  unfold BP
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  have h1 : (z - y) ^ 2 = (y - z) ^ 2 := by ring
  have h2 : Real.cos ((z - y) * s) = Real.cos ((y - z) * s) := by
    rw [show (z - y) * s = -((y - z) * s) by ring, Real.cos_neg]
  rw [h1, h2]
  ring

private lemma QP_cauchy_schwarz {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (B : ι → Finset ℝ) (hdisj : (I : Set ι).PairwiseDisjoint B)
    (w : ι → ℝ) (hw : ∀ i ∈ I, 0 < w i) (a : ℝ → ℝ) (s : ℝ) :
    QP (I.biUnion B) a s ≤ (∑ i ∈ I, (w i)⁻¹) * (∑ i ∈ I, w i * QP (B i) a s) := by
  obtain ⟨_, _, hpc⟩ := pc08_finset
  let S := I.biUnion B
  have hB_sub : ∀ i ∈ I, B i ⊆ S := fun i hi => Finset.subset_biUnion_of_mem B hi
  have hpair_nn : ∀ i ∈ I, ∀ l ∈ I,
      0 ≤ (w i / w l) * QP (B i) a s + (w l / w i) * QP (B l) a s - 2 * BP (B i) (B l) a s := by
    intro i hi l hl
    have hwi : 0 < w i := hw i hi
    have hwl : 0 < w l := hw l hl
    let c1 : ℝ := Real.sqrt (w i / w l)
    let c2 : ℝ := Real.sqrt (w l / w i)
    have hc1_sq : c1 ^ 2 = w i / w l := Real.sq_sqrt (by positivity)
    have hc2_sq : c2 ^ 2 = w l / w i := Real.sq_sqrt (by positivity)
    have hc12 : c1 * c2 = 1 := by
      dsimp only [c1, c2]
      rw [← Real.sqrt_mul (by positivity)]
      have : (w i / w l) * (w l / w i) = 1 := by field_simp [hwi.ne', hwl.ne']
      rw [this, Real.sqrt_one]
    let v : ℝ → ℝ := fun y =>
      (if y ∈ B i then c1 * a y else 0) - (if y ∈ B l then c2 * a y else 0)
    have hv_nn : 0 ≤ QP S v s := (hpc S v s).2.1
    let K : ℝ → ℝ → ℝ := fun y z => (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * s)
    have hsum_ind : ∀ (T1 T2 : Finset ℝ) (_h1 : T1 ⊆ S) (_h2 : T2 ⊆ S),
        (∑ y ∈ S, ∑ z ∈ S,
          (if y ∈ T1 then a y else 0) * (if z ∈ T2 then a z else 0) * K y z) =
        BP T1 T2 a s := by
      intro T1 T2 h1 h2
      have hfilt1 : ∀ y ∈ S,
          (∑ z ∈ S, (if y ∈ T1 then a y else 0) * (if z ∈ T2 then a z else 0) * K y z) =
          if y ∈ T1 then ∑ z ∈ T2, a y * a z * K y z else 0 := by
        intro y _
        by_cases hy : y ∈ T1
        · simp only [hy, ↓reduceIte]
          have h2eq : (∑ z ∈ S, a y * (if z ∈ T2 then a z else 0) * K y z) =
              ∑ z ∈ S.filter (· ∈ T2), a y * a z * K y z := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hz : z ∈ T2 <;> simp [hz]
          rw [h2eq]
          have hsf : S.filter (· ∈ T2) = T2 := by
            ext z; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨h2 h, h⟩⟩
          rw [hsf]
        · simp [hy]
      rw [Finset.sum_congr rfl hfilt1, ← Finset.sum_filter]
      have hsf1 : S.filter (· ∈ T1) = T1 := by
        ext y; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨h1 h, h⟩⟩
      rw [hsf1]
      unfold BP
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by dsimp only [K]; ring
    have hexpand : QP S v s =
        c1 ^ 2 * BP (B i) (B i) a s + c2 ^ 2 * BP (B l) (B l) a s -
          c1 * c2 * BP (B i) (B l) a s - c1 * c2 * BP (B l) (B i) a s := by
      have hQP_K : QP S v s = ∑ y ∈ S, ∑ z ∈ S, v y * v z * K y z := by
        unfold QP
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by dsimp only [K]; ring
      rw [hQP_K]
      have hpoint : ∀ y z : ℝ,
          v y * v z * K y z =
          c1 ^ 2 * ((if y ∈ B i then a y else 0) * (if z ∈ B i then a z else 0) * K y z) +
          c2 ^ 2 * ((if y ∈ B l then a y else 0) * (if z ∈ B l then a z else 0) * K y z) -
          c1 * c2 * ((if y ∈ B i then a y else 0) * (if z ∈ B l then a z else 0) * K y z) -
          c1 * c2 * ((if y ∈ B l then a y else 0) * (if z ∈ B i then a z else 0) * K y z) := by
        intro y z
        dsimp only [v]
        by_cases hyi : y ∈ B i <;> by_cases hyl : y ∈ B l <;>
          by_cases hzi : z ∈ B i <;> by_cases hzl : z ∈ B l <;>
          simp [hyi, hyl, hzi, hzl] <;> ring
      simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_ind (B i) (B i) (hB_sub i hi) (hB_sub i hi),
          hsum_ind (B l) (B l) (hB_sub l hl) (hB_sub l hl),
          hsum_ind (B i) (B l) (hB_sub i hi) (hB_sub l hl),
          hsum_ind (B l) (B i) (hB_sub l hl) (hB_sub i hi)]
    rw [hexpand, hc1_sq, hc2_sq, hc12, BP_symm (B i) (B l) a s] at hv_nn
    have hBP_eq : ∀ T : Finset ℝ, BP T T a s = QP T a s := fun _ => rfl
    rw [hBP_eq (B i), hBP_eq (B l)] at hv_nn
    linarith
  have hsum_nn : 0 ≤ ∑ i ∈ I, ∑ l ∈ I,
      ((w i / w l) * QP (B i) a s + (w l / w i) * QP (B l) a s - 2 * BP (B i) (B l) a s) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun l hl => hpair_nn i hi l hl
  have hQP_biUnion : ∑ i ∈ I, ∑ l ∈ I, BP (B i) (B l) a s = QP S a s := by
    unfold QP BP
    dsimp only [S]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Finset.sum_biUnion hdisj]
    exact Finset.sum_comm.symm
  have hterm1 : ∑ i ∈ I, ∑ l ∈ I, (w i / w l) * QP (B i) a s =
      (∑ l ∈ I, (w l)⁻¹) * (∑ i ∈ I, w i * QP (B i) a s) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [div_eq_mul_inv]; ring
  have hterm2 : ∑ i ∈ I, ∑ l ∈ I, (w l / w i) * QP (B l) a s =
      (∑ i ∈ I, (w i)⁻¹) * (∑ l ∈ I, w l * QP (B l) a s) := by
    rw [Finset.sum_comm]
    exact hterm1
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_nn
  rw [hterm1, hterm2, hQP_biUnion] at hsum_nn
  linarith

-- ============================================================
-- Step 4: Elementary Numeric & Geometric Sum Helpers
-- ============================================================

private lemma cbrt_sq_diff_le_four {L : ℝ} (hL : 2 ≤ L) :
    (L + Real.pi) ^ (2 / 3 : ℝ) - L ^ (2 / 3 : ℝ) ≤ 4 := by
  let a : ℝ := L ^ (1 / 3 : ℝ)
  let b : ℝ := (L + Real.pi) ^ (1 / 3 : ℝ)
  have hL_pos : 0 < L := by linarith
  have hLp_pos : 0 < L + Real.pi := by linarith [Real.pi_pos]
  have ha_ge1 : 1 ≤ a := Real.one_le_rpow (by linarith) (by norm_num)
  have hb_ge_a : a ≤ b := Real.rpow_le_rpow hL_pos.le (by linarith [Real.pi_pos]) (by norm_num)
  have ha3 : a ^ 3 = L := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hb3 : b ^ 3 = L + Real.pi := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLp_pos.le]; norm_num
  have ha2 : a ^ 2 = L ^ (2 / 3 : ℝ) := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hb2 : b ^ 2 = (L + Real.pi) ^ (2 / 3 : ℝ) := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLp_pos.le]; norm_num
  rw [← ha2, ← hb2]
  have h1 : a * (b ^ 2 - a ^ 2) ≤ b ^ 3 - a ^ 3 := by
    have : b ^ 3 - a ^ 3 - a * (b ^ 2 - a ^ 2) = (b - a) * b ^ 2 := by ring
    have hnn : 0 ≤ (b - a) * b ^ 2 := mul_nonneg (by linarith) (sq_nonneg b)
    linarith
  have h2 : b ^ 3 - a ^ 3 = Real.pi := by linarith [ha3, hb3]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hba_nn : 0 ≤ b ^ 2 - a ^ 2 := by nlinarith
  nlinarith

private lemma geom_sum_rpow_le {r B : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hB : 1 ≤ B * (1 - r)) (n : ℕ) :
    (∑ d ∈ Finset.range n, r ^ d) ≤ B := by
  have h1 := geom_sum_eq (ne_of_lt hr1) n
  have hden : 0 < 1 - r := by linarith
  have hpow : 0 ≤ r ^ n := pow_nonneg hr0 n
  have hle : (∑ d ∈ Finset.range n, r ^ d) = (1 - r ^ n) / (1 - r) := by
    rw [h1, ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hle, div_le_iff₀ hden]
  linarith

private lemma two_rpow_neg_div (c : ℝ) (d : ℕ) :
    (2 : ℝ) ^ (-(d : ℝ) / c) = ((2 : ℝ) ^ (-(1 : ℝ) / c)) ^ d := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

private lemma two_rpow_neg_half_lt : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≤ 3 / 4 := by
  have h1 : ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hnn : 0 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2) := by positivity
  nlinarith

private lemma two_rpow_neg_quarter_lt : (2 : ℝ) ^ (-(1 : ℝ) / 4) ≤ 6 / 7 := by
  have h1 : ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ 4 = (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : (1 / 2 : ℝ) ≤ (6 / 7 : ℝ) ^ 4 := by norm_num
  by_contra hgt
  have hlt : (6 / 7 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) / 4) := lt_of_not_ge hgt
  have hp : (6 / 7 : ℝ) ^ 4 < ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ 4 :=
    pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
  linarith

private lemma two_rpow_neg_eighth_lt : (2 : ℝ) ^ (-(1 : ℝ) / 8) ≤ 12 / 13 := by
  have h1 : ((2 : ℝ) ^ (-(1 : ℝ) / 8)) ^ 8 = (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : (1 / 2 : ℝ) ≤ (12 / 13 : ℝ) ^ 8 := by norm_num
  by_contra hgt
  have hlt : (12 / 13 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) / 8) := lt_of_not_ge hgt
  have hp : (12 / 13 : ℝ) ^ 8 < ((2 : ℝ) ^ (-(1 : ℝ) / 8)) ^ 8 :=
    pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
  linarith

private lemma geom_sum_half_le_four (n : ℕ) :
    (∑ d ∈ Finset.range n, (2 : ℝ) ^ (-(d : ℝ) / 2)) ≤ 4 := by
  simp_rw [two_rpow_neg_div 2]
  have hr := two_rpow_neg_half_lt
  exact geom_sum_rpow_le (by positivity) (by linarith) (by linarith) n

private lemma geom_sum_quarter_le_seven (n : ℕ) :
    (∑ d ∈ Finset.range n, (2 : ℝ) ^ (-(d : ℝ) / 4)) ≤ 7 := by
  simp_rw [two_rpow_neg_div 4]
  have hr := two_rpow_neg_quarter_lt
  exact geom_sum_rpow_le (by positivity) (by linarith) (by linarith) n

private lemma geom_sum_eighth_le_thirteen (n : ℕ) :
    (∑ d ∈ Finset.range n, (2 : ℝ) ^ (-(d : ℝ) / 8)) ≤ 13 := by
  simp_rw [two_rpow_neg_div 8]
  have hr := two_rpow_neg_eighth_lt
  exact geom_sum_rpow_le (by positivity) (by linarith) (by linarith) n

private lemma sq_le_sixteen_mul_two_pow (r : ℕ) :
    (r : ℝ) ^ 2 ≤ 16 * (2 : ℝ) ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    by_cases hr : r ≤ 3
    · interval_cases r <;> norm_num
    · have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 4 ≤ r by omega)
      have hpow : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by rw [pow_succ]; ring
      have hcast : ((r + 1 : ℕ) : ℝ) ^ 2 = (r : ℝ) ^ 2 + 2 * (r : ℝ) + 1 := by push_cast; ring
      rw [hpow, hcast]
      nlinarith

-- ============================================================
-- Step 5: Modular Helpers for Part 2 (H(B) -> H(P))
-- ============================================================

private def FP (Γ : Finset ℝ) (x t : ℝ) : ℝ :=
  let S := Γ.filter (fun y => y ≤ t)
  ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) *
    (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)

private def Mset (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
    Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)

private lemma three_le_exp_pow_two_thirds {L : ℝ} (hL : 2 ≤ L) :
    3 ≤ Real.exp (L ^ (2 / 3 : ℝ)) := by
  have h1 : (3 / 2 : ℝ) ≤ L ^ (2 / 3 : ℝ) := by
    have hpow : ((3 / 2 : ℝ) ^ 3) ≤ L ^ 2 := by nlinarith
    have hL2 : (L ^ (2 / 3 : ℝ)) ^ 3 = L ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    by_contra hlt
    have hgt : L ^ (2 / 3 : ℝ) < 3 / 2 := lt_of_not_ge hlt
    have hp : (L ^ (2 / 3 : ℝ)) ^ 3 < (3 / 2 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    linarith
  have hexp1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp32 : 3 ≤ Real.exp (3 / 2 : ℝ) := by
    have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 = Real.exp 3 := by
      rw [sq, ← Real.exp_add]; norm_num
    have he3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have hnn : 0 ≤ Real.exp (3 / 2 : ℝ) := (Real.exp_pos _).le
    nlinarith
  exact hexp32.trans (Real.exp_le_exp.mpr h1)

private lemma four_le_exp_Lp_two_thirds {L : ℝ} (hL : 2 ≤ L) :
    4 < Real.exp ((L + Real.pi) ^ (2 / 3 : ℝ)) := by
  have hLp : 5 < L + Real.pi := by linarith [Real.pi_gt_three]
  have h2 : (2 : ℝ) ≤ (L + Real.pi) ^ (2 / 3 : ℝ) := by
    have hpow : (2 : ℝ) ^ 3 ≤ (L + Real.pi) ^ 2 := by nlinarith
    have hL2 : ((L + Real.pi) ^ (2 / 3 : ℝ)) ^ 3 = (L + Real.pi) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    by_contra hlt
    have hgt : (L + Real.pi) ^ (2 / 3 : ℝ) < 2 := lt_of_not_ge hlt
    have hp : ((L + Real.pi) ^ (2 / 3 : ℝ)) ^ 3 < (2 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    linarith
  have hexp1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  exact hexp2.trans_le (Real.exp_le_exp.mpr h2)

private lemma part2_RP_triv (hRH : RiemannHypothesis) {x T : ℝ} (hx : 16 ≤ x)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 x) Γ)
    (hT3 : 3 ≤ T) (hTexp : T < Real.exp ((Real.log x + Real.pi) ^ (2 / 3 : ℝ)))
    (hTx : T ≤ x) :
    FP Γ x T / (T * Real.log x) ≤ 360000 * (Real.log x) ^ (1 / 3 : ℝ) := by
  let L : ℝ := Real.log x
  let L' : ℝ := L + Real.pi
  have hL2 : 2 ≤ L := two_le_log_of_ge_16 hx
  have hL_pos : 0 < L := by linarith
  have hL'_pos : 0 < L' := by dsimp only [L']; linarith [Real.pi_pos]
  have hL'_le : L' ≤ 3 * L := by dsimp only [L']; linarith [Real.pi_lt_four]
  have h4_lt : 4 < Real.exp (L' ^ (2 / 3 : ℝ)) := four_le_exp_Lp_two_thirds hL2
  have hfullT : full (Set.Ioc 0 T) (Γ.filter (fun y => y ≤ T)) := by
    intro y
    simp only [Finset.mem_filter, Set.mem_Ioc]
    constructor
    · rintro ⟨hyΓ, hyT⟩
      exact ⟨⟨((hΓ y).mp hyΓ).1.1, hyT⟩, ((hΓ y).mp hyΓ).2⟩
    · rintro ⟨⟨hy0, hyT⟩, hmp⟩
      exact ⟨(hΓ y).mpr ⟨⟨hy0, hyT.trans hTx⟩, hmp⟩, hyT⟩
  have htop := F_top_bound hRH (x := x) hT3 hfullT
  have hlogT : Real.log (T + 4) ≤ 6 * L ^ (2 / 3 : ℝ) := by
    have hT4 : T + 4 ≤ 2 * Real.exp (L' ^ (2 / 3 : ℝ)) := by linarith
    have hlog1 : Real.log (T + 4) ≤ Real.log 2 + L' ^ (2 / 3 : ℝ) := by
      calc
        Real.log (T + 4) ≤ Real.log (2 * Real.exp (L' ^ (2 / 3 : ℝ))) :=
          Real.log_le_log (by linarith) hT4
        _ = Real.log 2 + L' ^ (2 / 3 : ℝ) := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hL'p_ge1 : 1 ≤ L' ^ (2 / 3 : ℝ) := Real.one_le_rpow (by dsimp only [L']; linarith [Real.pi_pos]) (by norm_num)
    have h3r : (3 : ℝ) ^ (2 / 3 : ℝ) ≤ 3 := by
      calc (3 : ℝ) ^ (2 / 3 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    have hLp_le : L' ^ (2 / 3 : ℝ) ≤ 3 * L ^ (2 / 3 : ℝ) := by
      calc
        L' ^ (2 / 3 : ℝ) ≤ (3 * L) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow hL'_pos.le hL'_le (by norm_num)
        _ = (3 : ℝ) ^ (2 / 3 : ℝ) * L ^ (2 / 3 : ℝ) :=
          Real.mul_rpow (by norm_num) hL_pos.le
        _ ≤ 3 * L ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right h3r (by positivity)
    linarith
  have hlogT_nn : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  have hsq : (Real.log (T + 4)) ^ 2 ≤ 36 * L ^ (4 / 3 : ℝ) := by
    have hL43 : (L ^ (2 / 3 : ℝ)) ^ 2 = L ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
    have h1 : (Real.log (T + 4)) ^ 2 ≤ (6 * L ^ (2 / 3 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogT_nn hlogT 2
    rw [mul_pow, hL43] at h1
    linarith
  have hL43_div : L ^ (4 / 3 : ℝ) / L = L ^ (1 / 3 : ℝ) := by
    rw [div_eq_iff hL_pos.ne', ← Real.rpow_add_one hL_pos.ne']
    congr 1; norm_num
  change FP Γ x T / (T * L) ≤ 360000 * L ^ (1 / 3 : ℝ)
  rw [← div_div]
  calc
    (FP Γ x T / T) / L ≤ (10000 * (Real.log (T + 4)) ^ 2) / L :=
      div_le_div_of_nonneg_right htop hL_pos.le
    _ ≤ (10000 * (36 * L ^ (4 / 3 : ℝ))) / L :=
      div_le_div_of_nonneg_right (by linarith) hL_pos.le
    _ = 360000 * (L ^ (4 / 3 : ℝ) / L) := by ring
    _ = 360000 * L ^ (1 / 3 : ℝ) := by rw [hL43_div]

private lemma part2_Blow_bound (hRH : RiemannHypothesis) {x u : ℝ} (hx : 16 ≤ x) (hu : 1 ≤ u)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 x) Γ)
    {k0 : ℕ} (hk0_min : ∀ k < k0, (2 : ℝ) ^ k < Real.exp ((Real.log x + Real.pi) ^ (2 / 3 : ℝ))) :
    ((((Mset x).filter (fun j => u < FP Γ x ((2 : ℝ) ^ j) / ((2 : ℝ) ^ j * Real.log x))).filter
      (fun j => j < k0)).card : ℝ) ≤ 4200 * Real.sqrt (Real.log x / u) := by
  let L := Real.log x
  have hL2 : 2 ≤ L := two_le_log_of_ge_16 hx
  have hL_pos : 0 < L := by linarith
  let B_low := ((Mset x).filter (fun j => u < FP Γ x ((2 : ℝ) ^ j) / ((2 : ℝ) ^ j * L))).filter
    (fun j => j < k0)
  change (B_low.card : ℝ) ≤ 4200 * Real.sqrt (L / u)
  by_cases hne : B_low.Nonempty
  · obtain ⟨j0, hj0⟩ := hne
    have hj0B := (Finset.mem_filter.mp hj0).1
    have hj0lt := (Finset.mem_filter.mp hj0).2
    have hj0M := (Finset.mem_filter.mp hj0B).1
    have hj0u := (Finset.mem_filter.mp hj0B).2
    have hj0_ge3 : 3 ≤ (2 : ℝ) ^ j0 :=
      (three_le_exp_pow_two_thirds hL2).trans (Finset.mem_filter.mp hj0M).2.1
    have hj0_ltx : (2 : ℝ) ^ j0 ≤ x := (Finset.mem_filter.mp hj0M).2.2.le
    have htriv0 := part2_RP_triv hRH hx hΓ hj0_ge3 (hk0_min j0 hj0lt) hj0_ltx
    have hu_lt_triv : u < 360000 * L ^ (1 / 3 : ℝ) := lt_of_lt_of_le hj0u htriv0
    have hL13_le_L : L ^ (1 / 3 : ℝ) ≤ L := by
      calc L ^ (1 / 3 : ℝ) ≤ L ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = L := Real.rpow_one L
    have hLu_ge : 1 / 360000 ≤ L / u := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    have hsqrt_ge : 1 / 600 ≤ Real.sqrt (L / u) := by
      have h1 : (1 / 600 : ℝ) = Real.sqrt (1 / 360000) := by
        rw [show (1 / 360000 : ℝ) = (1 / 600 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h1]
      exact Real.sqrt_le_sqrt hLu_ge
    let jmin := B_low.min' ⟨j0, hj0⟩
    have hjmin_mem : jmin ∈ B_low := Finset.min'_mem B_low ⟨j0, hj0⟩
    have hjmin_M := (Finset.mem_filter.mp (Finset.mem_filter.mp hjmin_mem).1).1
    have hjmin_exp : Real.exp (L ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ jmin :=
      (Finset.mem_filter.mp hjmin_M).2.1
    have hexp4 : Real.exp 4 < 128 := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      have hlt81 : (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
    have hBlow_sub : B_low ⊆ Finset.Ico jmin (jmin + 7) := by
      intro j hj
      have hj_ge : jmin ≤ j := Finset.min'_le B_low j hj
      have hj_lt : j < k0 := (Finset.mem_filter.mp hj).2
      have h2j_lt := hk0_min j hj_lt
      have hdiff4 := cbrt_sq_diff_le_four hL2
      have hpow_lt : (2 : ℝ) ^ (j - jmin) < 128 := by
        have hpow_eq : (2 : ℝ) ^ (j - jmin) = (2 : ℝ) ^ j / (2 : ℝ) ^ jmin := by
          rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hj_ge]
        rw [hpow_eq, div_lt_iff₀ (by positivity)]
        calc
          (2 : ℝ) ^ j < Real.exp ((L + Real.pi) ^ (2 / 3 : ℝ)) := h2j_lt
          _ = Real.exp ((L + Real.pi) ^ (2 / 3 : ℝ) - L ^ (2 / 3 : ℝ)) * Real.exp (L ^ (2 / 3 : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp 4 * (2 : ℝ) ^ jmin :=
            mul_le_mul (Real.exp_le_exp.mpr hdiff4) hjmin_exp (Real.exp_pos _).le (Real.exp_pos _).le
          _ < 128 * (2 : ℝ) ^ jmin := mul_lt_mul_of_pos_right hexp4 (by positivity)
      have hsub_lt7 : j - jmin < 7 := by
        by_contra hge7
        have h7 : 7 ≤ j - jmin := le_of_not_gt hge7
        have h128 : (128 : ℝ) ≤ (2 : ℝ) ^ (j - jmin) := by
          calc (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
            _ ≤ (2 : ℝ) ^ (j - jmin) := pow_le_pow_right₀ (by norm_num) h7
        linarith
      exact Finset.mem_Ico.mpr ⟨hj_ge, by omega⟩
    have hcard7 : (B_low.card : ℝ) ≤ 7 := by
      have h1 := Finset.card_le_card hBlow_sub
      rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h1
      exact_mod_cast h1
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma part2_dyadic_bound {x C8 : ℝ} (hx : 16 ≤ x) (hC8_pos : 0 < C8)
    (hpc08 : ∀ (S : Finset ℝ) (a : ℝ → ℝ) (s : ℝ),
      0 ≤ QB S a s ∧ 0 ≤ QP S a s ∧ QP S a s ≤ C8 * (QB S a s + QB S a (s + Real.pi)))
    {Γ Γ' : Finset ℝ} (hΓ : full (Set.Ioc 0 x) Γ)
    (hΓ' : full (Set.Ioc 0 (Real.exp Real.pi * x)) Γ')
    {k0 j : ℕ} (hk0_ge3 : 3 ≤ k0) (hjk0 : k0 ≤ j) (hj_ltx : (2 : ℝ) ^ j < x) :
    let x' := Real.exp Real.pi * x
    let L := Real.log x
    let L' := Real.log x'
    let T0 : ℝ := (2 : ℝ) ^ (k0 - 1)
    let RBx : ℕ → ℝ := fun k => FB Γ x ((2 : ℝ) ^ k) / ((2 : ℝ) ^ k * L)
    let RBx' : ℕ → ℝ := fun k => FB Γ' x' ((2 : ℝ) ^ k) / ((2 : ℝ) ^ k * L')
    FP Γ x ((2 : ℝ) ^ j) / ((2 : ℝ) ^ j * L) ≤
      4 * (2 : ℝ) ^ (-((j - (k0 - 1) : ℕ) : ℝ) / 2) * (FP Γ x T0 / (T0 * L)) +
      12 * C8 * ∑ d ∈ Finset.range (j - k0 + 1), (2 : ℝ) ^ (-(d : ℝ) / 2) * RBx (j - d) +
      12 * C8 * ∑ d ∈ Finset.range (j - k0 + 1), (2 : ℝ) ^ (-(d : ℝ) / 2) * RBx' (j - d) := by
  intro x' L L' T0 RBx RBx'
  have hL2 : 2 ≤ L := two_le_log_of_ge_16 hx
  have hL_pos : 0 < L := by linarith
  have hL'_eq : L' = L + Real.pi := by
    dsimp only [L', L, x']
    rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]
    ring
  have hL'_pos : 0 < L' := by rw [hL'_eq]; linarith [Real.pi_pos]
  have hL'_le : L' ≤ 3 * L := by rw [hL'_eq]; linarith [Real.pi_lt_four]
  let I : Finset ℕ := Finset.Icc (k0 - 1) j
  let Bk : ℕ → Finset ℝ := fun k =>
    if k = k0 - 1 then Γ.filter (fun y => y ≤ T0)
    else Γ.filter (fun y => (2 : ℝ) ^ k / 2 < y ∧ y ≤ (2 : ℝ) ^ k)
  have hdisj : (I : Set ℕ).PairwiseDisjoint Bk := by
    intro k1 hk1 k2 hk2 hne
    refine Finset.disjoint_left.mpr fun y h1 h2 => ?_
    wlog hlt : k1 < k2 generalizing k1 k2
    · exact this hk2 hk1 hne.symm h2 h1 (by omega)
    have hk1' := Finset.mem_Icc.mp hk1
    have hk2' := Finset.mem_Icc.mp hk2
    have hk2_ne : k2 ≠ k0 - 1 := by omega
    have hBk2 : Bk k2 = Γ.filter (fun y => (2 : ℝ) ^ k2 / 2 < y ∧ y ≤ (2 : ℝ) ^ k2) := by
      dsimp only [Bk]; simp only [hk2_ne, ↓reduceIte]
    rw [hBk2] at h2
    have hy_gt : (2 : ℝ) ^ k2 / 2 < y := (Finset.mem_filter.mp h2).2.1
    have hy_le : y ≤ (2 : ℝ) ^ k1 := by
      dsimp only [Bk] at h1
      by_cases hk1_eq : k1 = k0 - 1
      · simp only [hk1_eq, ↓reduceIte] at h1; rw [hk1_eq]; exact (Finset.mem_filter.mp h1).2
      · simp only [hk1_eq, ↓reduceIte] at h1; exact (Finset.mem_filter.mp h1).2.2
    have hpow_le : (2 : ℝ) ^ k1 ≤ (2 : ℝ) ^ k2 / 2 := by
      have hk2_pos : 1 ≤ k2 := by omega
      have hsub : (2 : ℝ) ^ k2 / 2 = (2 : ℝ) ^ (k2 - 1) := by
        rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), ← pow_succ, Nat.sub_add_cancel hk2_pos]
      rw [hsub]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hbiUnion : I.biUnion Bk = Γ.filter (fun y => y ≤ (2 : ℝ) ^ j) := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_filter, I, Finset.mem_Icc]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, hyB⟩
      dsimp only [Bk] at hyB
      by_cases hkeq : k = k0 - 1
      · simp only [hkeq, ↓reduceIte] at hyB
        have ⟨hyΓ, hyT0⟩ := Finset.mem_filter.mp hyB
        exact ⟨hyΓ, hyT0.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
      · simp only [hkeq, ↓reduceIte] at hyB
        have ⟨hyΓ, _, hyk⟩ := Finset.mem_filter.mp hyB
        exact ⟨hyΓ, hyk.trans (pow_le_pow_right₀ (by norm_num) hk2)⟩
    · rintro ⟨hyΓ, hyj⟩
      by_cases hyT0 : y ≤ T0
      · refine ⟨k0 - 1, ⟨le_rfl, by omega⟩, ?_⟩
        dsimp only [Bk]; simp only [↓reduceIte]
        exact Finset.mem_filter.mpr ⟨hyΓ, hyT0⟩
      · have hex : ∃ k : ℕ, k0 ≤ k ∧ y ≤ (2 : ℝ) ^ k := ⟨j, hjk0, hyj⟩
        let k := Nat.find hex
        have hk_spec := Nat.find_spec hex
        have hk_le_j : k ≤ j := Nat.find_min' hex ⟨hjk0, hyj⟩
        have hy_gt : (2 : ℝ) ^ k / 2 < y := by
          have hdiv : (2 : ℝ) ^ k / 2 = (2 : ℝ) ^ (k - 1) := by
            rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), ← pow_succ,
                Nat.sub_add_cancel (by omega : 1 ≤ k)]
          rw [hdiv]
          by_cases hkk0 : k = k0
          · rw [hkk0]; exact lt_of_not_ge hyT0
          · have hmin := Nat.find_min hex (show k - 1 < k by omega)
            by_contra hle
            exact hmin ⟨by omega, le_of_not_gt hle⟩
        refine ⟨k, ⟨by omega, hk_le_j⟩, ?_⟩
        have hkne : k ≠ k0 - 1 := by omega
        dsimp only [Bk]; simp only [hkne, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨hyΓ, hy_gt, hk_spec.2⟩
  let w : ℕ → ℝ := fun k => (2 : ℝ) ^ (((j - k : ℕ) : ℝ) / 2)
  have hw_pos : ∀ k ∈ I, 0 < w k := fun _ _ => by dsimp only [w]; positivity
  have hCS := QP_cauchy_schwarz I Bk hdisj w hw_pos (fun y => (mult y : ℝ)) L
  rw [hbiUnion] at hCS
  have hFP_eq : FP Γ x ((2 : ℝ) ^ j) =
      QP (Γ.filter (fun y => y ≤ (2 : ℝ) ^ j)) (fun y => (mult y : ℝ)) L := by
    unfold FP QP; dsimp only [L]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    push_cast; ring
  have hw_inv_sum : (∑ k ∈ I, (w k)⁻¹) ≤ 4 := by
    let g : ℕ → ℝ := fun d => (2 : ℝ) ^ (-(d : ℝ) / 2)
    have hinj : Set.InjOn (fun k => j - k) (I : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' := Finset.mem_Icc.mp ha
      have hb' := Finset.mem_Icc.mp hb
      omega
    have hrew : (∑ k ∈ I, (w k)⁻¹) = ∑ k ∈ I, g (j - k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [w, g]
      rw [← Real.rpow_neg (by norm_num), neg_div]
    rw [hrew, ← Finset.sum_image hinj]
    have hsub : I.image (fun k => j - k) ⊆ Finset.range (j - (k0 - 1) + 1) := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    calc
      ∑ d ∈ I.image (fun k => j - k), g d
        ≤ ∑ d ∈ Finset.range (j - (k0 - 1) + 1), g d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp only [g]; positivity
      _ ≤ 4 := geom_sum_half_le_four _
  have hQP_nn : ∀ k ∈ I, 0 ≤ w k * QP (Bk k) (fun y => (mult y : ℝ)) L := fun k hk =>
    mul_nonneg (hw_pos k hk).le (hpc08 (Bk k) (fun y => (mult y : ℝ)) L).2.1
  have hFP_le4 : FP Γ x ((2 : ℝ) ^ j) ≤
      4 * ∑ k ∈ I, w k * QP (Bk k) (fun y => (mult y : ℝ)) L := by
    rw [hFP_eq]
    exact hCS.trans (mul_le_mul_of_nonneg_right hw_inv_sum (Finset.sum_nonneg hQP_nn))
  have hI_split : I = insert (k0 - 1) (Finset.Icc k0 j) := by
    ext k; simp only [I, Finset.mem_insert, Finset.mem_Icc]; omega
  have hk0m1_not_mem : k0 - 1 ∉ Finset.Icc k0 j := by
    simp only [Finset.mem_Icc]; omega
  rw [hI_split, Finset.sum_insert hk0m1_not_mem] at hFP_le4
  have hBk_bound : ∀ k ∈ Finset.Icc k0 j,
      w k * QP (Bk k) (fun y => (mult y : ℝ)) L / ((2 : ℝ) ^ j * L) ≤
      3 * C8 * ((2 : ℝ) ^ (-((j - k : ℕ) : ℝ) / 2) * (RBx k + RBx' k)) := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hkne : k ≠ k0 - 1 := by omega
    have hBk_eq : Bk k = Γ.filter (fun y => (2 : ℝ) ^ k / 2 < y ∧ y ≤ (2 : ℝ) ^ k) := by
      dsimp only [Bk]; simp only [hkne, ↓reduceIte]
    have hpc := (hpc08 (Bk k) (fun y => (mult y : ℝ)) L).2.2
    have hQB_x : QB (Bk k) (fun y => (mult y : ℝ)) L = FB Γ x ((2 : ℝ) ^ k) := by
      rw [hBk_eq]; unfold QB FB; dsimp only [L]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      push_cast; ring
    have hBk_eq' : Bk k = Γ'.filter (fun y => (2 : ℝ) ^ k / 2 < y ∧ y ≤ (2 : ℝ) ^ k) := by
      rw [hBk_eq]
      ext y
      simp only [Finset.mem_filter]
      have h2k_le_x : (2 : ℝ) ^ k ≤ x :=
        (pow_le_pow_right₀ (by norm_num) hk'.2).trans hj_ltx.le
      have hx_le_x' : x ≤ x' := by
        have hep : (1 : ℝ) ≤ Real.exp Real.pi := Real.one_le_exp Real.pi_pos.le
        dsimp only [x']; nlinarith
      constructor
      · rintro ⟨hyΓ, h1, h2⟩
        have ⟨⟨hy0, _⟩, hmp⟩ := (hΓ y).mp hyΓ
        exact ⟨(hΓ' y).mpr ⟨⟨hy0, h2.trans (h2k_le_x.trans hx_le_x')⟩, hmp⟩, h1, h2⟩
      · rintro ⟨hyΓ', h1, h2⟩
        have ⟨⟨hy0, _⟩, hmp⟩ := (hΓ' y).mp hyΓ'
        exact ⟨(hΓ y).mpr ⟨⟨hy0, h2.trans h2k_le_x⟩, hmp⟩, h1, h2⟩
    have hQB_x' : QB (Bk k) (fun y => (mult y : ℝ)) (L + Real.pi) = FB Γ' x' ((2 : ℝ) ^ k) := by
      rw [hBk_eq', ← hL'_eq]; unfold QB FB; dsimp only [L']
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      push_cast; ring
    rw [hQB_x, hQB_x'] at hpc
    have hpow_ratio : w k / (2 : ℝ) ^ j =
        (2 : ℝ) ^ (-((j - k : ℕ) : ℝ) / 2) / (2 : ℝ) ^ k := by
      dsimp only [w]
      have h2j : (2 : ℝ) ^ j = (2 : ℝ) ^ k * (2 : ℝ) ^ (j - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk'.2]
      rw [h2j, div_eq_div_iff (by positivity) (by positivity)]
      have hsub : (2 : ℝ) ^ (((j - k : ℕ) : ℝ) / 2) =
          (2 : ℝ) ^ (-((j - k : ℕ) : ℝ) / 2) * (2 : ℝ) ^ (j - k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
        congr 1; ring
      rw [hsub]; ring
    have hFB'_nn : 0 ≤ FB Γ' x' ((2 : ℝ) ^ k) := by
      rw [← hQB_x']; exact (hpc08 (Bk k) (fun y => (mult y : ℝ)) (L + Real.pi)).1
    have hFB'_div : FB Γ' x' ((2 : ℝ) ^ k) / ((2 : ℝ) ^ k * L) ≤ 3 * RBx' k := by
      dsimp only [RBx']
      have hrew : FB Γ' x' ((2 : ℝ) ^ k) / ((2 : ℝ) ^ k * L) =
          (L' / L) * (FB Γ' x' ((2 : ℝ) ^ k) / ((2 : ℝ) ^ k * L')) := by
        field_simp [hL_pos.ne', hL'_pos.ne']
      rw [hrew]
      have hL'L : L' / L ≤ 3 := (div_le_iff₀ hL_pos).mpr hL'_le
      exact mul_le_mul_of_nonneg_right hL'L (by positivity)
    have hFB_nn : 0 ≤ RBx k := by
      dsimp only [RBx]
      rw [← hQB_x]
      exact div_nonneg (hpc08 (Bk k) (fun y => (mult y : ℝ)) L).1 (by positivity)
    calc
      w k * QP (Bk k) (fun y => (mult y : ℝ)) L / ((2 : ℝ) ^ j * L)
        = (w k / (2 : ℝ) ^ j) * (QP (Bk k) (fun y => (mult y : ℝ)) L / L) := by ring
      _ = (2 : ℝ) ^ (-((j - k : ℕ) : ℝ) / 2) *
            (QP (Bk k) (fun y => (mult y : ℝ)) L / ((2 : ℝ) ^ k * L)) := by
          rw [hpow_ratio]; ring
      _ ≤ (2 : ℝ) ^ (-((j - k : ℕ) : ℝ) / 2) *
            (C8 * (FB Γ x ((2 : ℝ) ^ k) + FB Γ' x' ((2 : ℝ) ^ k)) / ((2 : ℝ) ^ k * L)) := by
          refine mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hpc (by positivity)) (by positivity)
      _ = C8 * (2 : ℝ) ^ (-((j - k : ℕ) : ℝ) / 2) *
            (RBx k + FB Γ' x' ((2 : ℝ) ^ k) / ((2 : ℝ) ^ k * L)) := by
          dsimp only [RBx]; ring
      _ ≤ C8 * (2 : ℝ) ^ (-((j - k : ℕ) : ℝ) / 2) * (RBx k + 3 * RBx' k) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 3 * C8 * ((2 : ℝ) ^ (-((j - k : ℕ) : ℝ) / 2) * (RBx k + RBx' k)) := by
          have hprod : 0 ≤ C8 * (2 : ℝ) ^ (-((j - k : ℕ) : ℝ) / 2) * RBx k := by positivity
          linarith
  have hT0_term :
      w (k0 - 1) * QP (Bk (k0 - 1)) (fun y => (mult y : ℝ)) L / ((2 : ℝ) ^ j * L) =
      (2 : ℝ) ^ (-((j - (k0 - 1) : ℕ) : ℝ) / 2) * (FP Γ x T0 / (T0 * L)) := by
    have hBk0 : QP (Bk (k0 - 1)) (fun y => (mult y : ℝ)) L = FP Γ x T0 := by
      dsimp only [Bk]; simp only [↓reduceIte]; unfold QP FP; dsimp only [L]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      push_cast; ring
    rw [hBk0]
    have hpow_ratio : w (k0 - 1) / (2 : ℝ) ^ j =
        (2 : ℝ) ^ (-((j - (k0 - 1) : ℕ) : ℝ) / 2) / T0 := by
      dsimp only [w, T0]
      have h2j : (2 : ℝ) ^ j = (2 : ℝ) ^ (k0 - 1) * (2 : ℝ) ^ (j - (k0 - 1)) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [h2j, div_eq_div_iff (by positivity) (by positivity)]
      have hsub : (2 : ℝ) ^ (((j - (k0 - 1) : ℕ) : ℝ) / 2) =
          (2 : ℝ) ^ (-((j - (k0 - 1) : ℕ) : ℝ) / 2) * (2 : ℝ) ^ (j - (k0 - 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
        congr 1; ring
      rw [hsub]; ring
    calc
      w (k0 - 1) * FP Γ x T0 / ((2 : ℝ) ^ j * L)
        = (w (k0 - 1) / (2 : ℝ) ^ j) * (FP Γ x T0 / L) := by ring
      _ = (2 : ℝ) ^ (-((j - (k0 - 1) : ℕ) : ℝ) / 2) * (FP Γ x T0 / (T0 * L)) := by
          rw [hpow_ratio]; ring
  have hreindex :
      (∑ k ∈ Finset.Icc k0 j,
        (2 : ℝ) ^ (-((j - k : ℕ) : ℝ) / 2) * (RBx k + RBx' k)) =
      (∑ d ∈ Finset.range (j - k0 + 1), (2 : ℝ) ^ (-(d : ℝ) / 2) * RBx (j - d)) +
      (∑ d ∈ Finset.range (j - k0 + 1), (2 : ℝ) ^ (-(d : ℝ) / 2) * RBx' (j - d)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun k _ => j - k) ?_ ?_ ?_ ?_
    · intro k hk; have hk' := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
    · intro k1 hk1 k2 hk2 h12
      have hk1' := Finset.mem_Icc.mp hk1
      have hk2' := Finset.mem_Icc.mp hk2
      omega
    · intro d hd
      have hd' := Finset.mem_range.mp hd
      exact ⟨j - d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hjk : j - (j - k) = k := by omega
      rw [hjk]; ring
  have hdiv_all :
      FP Γ x ((2 : ℝ) ^ j) / ((2 : ℝ) ^ j * L) ≤
      4 * (w (k0 - 1) * QP (Bk (k0 - 1)) (fun y => (mult y : ℝ)) L / ((2 : ℝ) ^ j * L) +
        ∑ k ∈ Finset.Icc k0 j,
          w k * QP (Bk k) (fun y => (mult y : ℝ)) L / ((2 : ℝ) ^ j * L)) := by
    have h1 := div_le_div_of_nonneg_right hFP_le4 (show 0 ≤ (2 : ℝ) ^ j * L by positivity)
    rw [mul_div_assoc, add_div, Finset.sum_div] at h1
    exact h1
  calc
    FP Γ x ((2 : ℝ) ^ j) / ((2 : ℝ) ^ j * L)
      ≤ 4 * ((2 : ℝ) ^ (-((j - (k0 - 1) : ℕ) : ℝ) / 2) * (FP Γ x T0 / (T0 * L)) +
          ∑ k ∈ Finset.Icc k0 j,
            3 * C8 * ((2 : ℝ) ^ (-((j - k : ℕ) : ℝ) / 2) * (RBx k + RBx' k))) := by
        rw [← hT0_term]
        refine hdiv_all.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (Finset.sum_le_sum hBk_bound)) (by norm_num))
    _ = 4 * (2 : ℝ) ^ (-((j - (k0 - 1) : ℕ) : ℝ) / 2) * (FP Γ x T0 / (T0 * L)) +
        12 * C8 * ∑ k ∈ Finset.Icc k0 j,
          (2 : ℝ) ^ (-((j - k : ℕ) : ℝ) / 2) * (RBx k + RBx' k) := by
        rw [← Finset.mul_sum]; ring
    _ = _ := by rw [hreindex]; ring

private lemma part2_B1_bound {L u T0val : ℝ} (hL2 : 2 ≤ L) (hu : 1 ≤ u)
    (hT0_nn : 0 ≤ T0val) (hT0_le : T0val ≤ 360000 * L ^ (1 / 3 : ℝ))
    (k0 : ℕ) (hk0_ge3 : 3 ≤ k0) (S : Finset ℕ) (hS_ge : ∀ j ∈ S, k0 ≤ j)
    (hS_gt : ∀ j ∈ S, u / 3 < 4 * (2 : ℝ) ^ (-((j - (k0 - 1) : ℕ) : ℝ) / 2) * T0val) :
    (S.card : ℝ) ≤ 5 * (4320000 : ℝ) ^ 2 * Real.sqrt (L / u) := by
  have hL_pos : 0 < L := by linarith
  let Ci : ℝ := 4320000
  let D : ℝ := Ci * L ^ (1 / 3 : ℝ) / u
  have hD_pos : 0 < D := by dsimp only [D, Ci]; positivity
  by_cases hD1 : D ≤ 1
  · have hS_empty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have hjgt := hS_gt j hj
      have hpow_le1 : (2 : ℝ) ^ (-((j - (k0 - 1) : ℕ) : ℝ) / 2) ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        have : (0 : ℝ) ≤ ((j - (k0 - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have h1 : 4 * (2 : ℝ) ^ (-((j - (k0 - 1) : ℕ) : ℝ) / 2) * T0val ≤
          4 * 1 * (360000 * L ^ (1 / 3 : ℝ)) := by
        calc
          4 * (2 : ℝ) ^ (-((j - (k0 - 1) : ℕ) : ℝ) / 2) * T0val
            ≤ 4 * 1 * T0val :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le1 (by norm_num)) hT0_nn
          _ ≤ 4 * 1 * (360000 * L ^ (1 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left hT0_le (by norm_num)
      have h2 : Ci * L ^ (1 / 3 : ℝ) ≤ u := (div_le_one (by linarith)).mp hD1
      dsimp only [Ci] at h2
      linarith
    rw [hS_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have h1D : 1 < D := lt_of_not_ge hD1
    have hS_sub : S ⊆ Finset.Ico k0 (k0 + ⌈4 * D⌉₊) := by
      intro j hj
      have hjk0 := hS_ge j hj
      have hjgt := hS_gt j hj
      let r : ℕ := j - k0
      have hr_eq : j - (k0 - 1) = r + 1 := by omega
      have hlt_D : (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 2) < D := by
        have hinv : (2 : ℝ) ^ (-((r + 1 : ℕ) : ℝ) / 2) =
            ((2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 2))⁻¹ := by
          rw [← Real.rpow_neg (by norm_num), neg_div]
        rw [hr_eq, hinv] at hjgt
        have hle1 : u / 3 < 4 * ((2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 2))⁻¹ * (360000 * L ^ (1 / 3 : ℝ)) :=
          lt_of_lt_of_le hjgt (mul_le_mul_of_nonneg_left hT0_le (by positivity))
        have hpos : 0 < (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 2) := by positivity
        have hmul := mul_lt_mul_of_pos_right hle1 hpos
        have hcancel : 4 * ((2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 2))⁻¹ * (360000 * L ^ (1 / 3 : ℝ)) *
            (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 2) = 1440000 * L ^ (1 / 3 : ℝ) := by
          field_simp [hpos.ne']; ring
        rw [hcancel] at hmul
        dsimp only [D, Ci]
        rw [lt_div_iff₀ (by linarith)]
        linarith
      have h2r_lt : (2 : ℝ) ^ r < D ^ 2 := by
        have h1 : (2 : ℝ) ^ (r + 1) = ((2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 2)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        have h2 : ((2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 2)) ^ 2 < D ^ 2 :=
          pow_lt_pow_left₀ hlt_D (by positivity) (by norm_num)
        have h3 : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (r + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ r)
        linarith
      have hr_sq : (r : ℝ) ^ 2 < (4 * D) ^ 2 := by
        have hsq := sq_le_sixteen_mul_two_pow r
        nlinarith
      have hr_lt : (r : ℝ) < 4 * D := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have hr_lt_ceil : r < ⌈4 * D⌉₊ := Nat.lt_ceil.mpr hr_lt
      exact Finset.mem_Ico.mpr ⟨hjk0, by omega⟩
    have hS_le_ceil : (S.card : ℝ) ≤ (⌈4 * D⌉₊ : ℝ) := by
      have h1 := Finset.card_le_card hS_sub
      rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h1
      exact_mod_cast h1
    have hceil_le : (⌈4 * D⌉₊ : ℝ) ≤ 5 * D := by
      have h1 : (⌈4 * D⌉₊ : ℝ) < 4 * D + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hD_le : D ≤ Ci * L ^ (1 / 3 : ℝ) := div_le_self (by positivity) hu
    have hu_lt_Ci : u < Ci * L ^ (1 / 3 : ℝ) := (one_lt_div (by linarith)).mp h1D
    have hL13_le_sqrt : L ^ (1 / 3 : ℝ) ≤ Ci * Real.sqrt (L / u) := by
      have hL23 : (L ^ (1 / 3 : ℝ)) ^ 2 = L ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
      have hL_prod : L = L ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have hsq : (L ^ (1 / 3 : ℝ)) ^ 2 ≤ Ci ^ 2 * (L / u) := by
        rw [hL23, ← mul_div_assoc, le_div_iff₀ (by linarith)]
        have h1 : L ^ (2 / 3 : ℝ) * u ≤ L ^ (2 / 3 : ℝ) * (Ci * L ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hu_lt_Ci.le (by positivity)
        have h2 : L ^ (2 / 3 : ℝ) * (Ci * L ^ (1 / 3 : ℝ)) = Ci * L := by
          calc L ^ (2 / 3 : ℝ) * (Ci * L ^ (1 / 3 : ℝ))
              = Ci * (L ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ)) := by ring
            _ = Ci * L := by rw [← hL_prod]
        have hCi1 : (1 : ℝ) ≤ Ci := by dsimp only [Ci]; norm_num
        nlinarith
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (sq_nonneg Ci),
          Real.sqrt_sq (by dsimp only [Ci]; positivity)] at hsqrt
      exact hsqrt
    have hCi_nn : 0 ≤ Ci := by dsimp only [Ci]; positivity
    calc
      (S.card : ℝ) ≤ 5 * D := hS_le_ceil.trans hceil_le
      _ ≤ 5 * (Ci * L ^ (1 / 3 : ℝ)) := by linarith
      _ ≤ 5 * (Ci * (Ci * Real.sqrt (L / u))) := by nlinarith
      _ = 5 * Ci ^ 2 * Real.sqrt (L / u) := by ring

private lemma part2_union_bound {CB C8 L_tgt u : ℝ}
    (hCB_pos : 0 < CB) (hC8_pos : 0 < C8) (hL_pos : 0 < L_tgt) (hu_big : 252 * C8 ≤ u)
    (k0 Nmax : ℕ) (S M_tgt : Finset ℕ) (R_tgt : ℕ → ℝ)
    (hS_props : ∀ j ∈ S, k0 ≤ j ∧ j < Nmax ∧
      u / 3 < 12 * C8 * ∑ d ∈ Finset.range (j - k0 + 1), (2 : ℝ) ^ (-(d : ℝ) / 2) * R_tgt (j - d))
    (hshift_mem : ∀ j ∈ S, ∀ d : ℕ, k0 + d ≤ j → j - d ∈ M_tgt)
    (hM_bound : ∀ v : ℝ, 1 ≤ v →
      ((M_tgt.filter (fun k => v < R_tgt k)).card : ℝ) ≤
        CB * (L_tgt / v ^ 2 + Real.sqrt (L_tgt / v))) :
    let c : ℝ := 1 / (252 * C8)
    (S.card : ℝ) ≤ CB * (4 / c ^ 2 + 13 / Real.sqrt c) *
      (L_tgt / u ^ 2 + Real.sqrt (L_tgt / u)) := by
  intro c
  have hc_pos : 0 < c := by positivity
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_big
  have hcu_ge1 : 1 ≤ c * u := by
    dsimp only [c]; rw [one_div_mul_eq_div, one_le_div (by positivity)]; exact hu_big
  let Ed : ℕ → Finset ℕ := fun d =>
    S.filter (fun j => k0 + d ≤ j ∧ c * u * (2 : ℝ) ^ ((d : ℝ) / 4) < R_tgt (j - d))
  have hS_sub : S ⊆ (Finset.range Nmax).biUnion Ed := by
    intro j hj
    obtain ⟨hjk0, hj_lt_Nmax, hjgt⟩ := hS_props j hj
    by_contra hnot
    have hall : ∀ d ∈ Finset.range (j - k0 + 1),
        (2 : ℝ) ^ (-(d : ℝ) / 2) * R_tgt (j - d) ≤ (c * u) * (2 : ℝ) ^ (-(d : ℝ) / 4) := by
      intro d hd
      have hd_le : d ≤ j - k0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hd_Nmax : d ∈ Finset.range Nmax := Finset.mem_range.mpr (by omega)
      have hnot_d : j ∉ Ed d := fun h => hnot (Finset.mem_biUnion.mpr ⟨d, hd_Nmax, h⟩)
      have hle_d : R_tgt (j - d) ≤ c * u * (2 : ℝ) ^ ((d : ℝ) / 4) := by
        by_contra hlt
        exact hnot_d (Finset.mem_filter.mpr ⟨hj, by omega, lt_of_not_ge hlt⟩)
      calc
        (2 : ℝ) ^ (-(d : ℝ) / 2) * R_tgt (j - d)
          ≤ (2 : ℝ) ^ (-(d : ℝ) / 2) * (c * u * (2 : ℝ) ^ ((d : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hle_d (by positivity)
        _ = (c * u) * ((2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 4)) := by ring
        _ = (c * u) * (2 : ℝ) ^ (-(d : ℝ) / 4) := by
            rw [← Real.rpow_add (by norm_num)]; congr 2; ring
    have hsum_le :
        (∑ d ∈ Finset.range (j - k0 + 1), (2 : ℝ) ^ (-(d : ℝ) / 2) * R_tgt (j - d)) ≤
          (c * u) * 7 := by
      calc
        (∑ d ∈ Finset.range (j - k0 + 1), (2 : ℝ) ^ (-(d : ℝ) / 2) * R_tgt (j - d))
          ≤ ∑ d ∈ Finset.range (j - k0 + 1), (c * u) * (2 : ℝ) ^ (-(d : ℝ) / 4) :=
            Finset.sum_le_sum hall
        _ = (c * u) * ∑ d ∈ Finset.range (j - k0 + 1), (2 : ℝ) ^ (-(d : ℝ) / 4) := by
            rw [← Finset.mul_sum]
        _ ≤ (c * u) * 7 :=
            mul_le_mul_of_nonneg_left (geom_sum_quarter_le_seven _) (by positivity)
    have h12 : 12 * C8 * ((c * u) * 7) = u / 3 := by
      dsimp only [c]; field_simp [hC8_pos.ne']; ring
    nlinarith [mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 12 * C8 by positivity)]
  have hEd_card : ∀ d ∈ Finset.range Nmax,
      ((Ed d).card : ℝ) ≤
        CB * ((2 : ℝ) ^ (-(d : ℝ) / 2) / c ^ 2 * (L_tgt / u ^ 2) +
          (2 : ℝ) ^ (-(d : ℝ) / 8) / Real.sqrt c * Real.sqrt (L_tgt / u)) := by
    intro d _
    let ud : ℝ := c * u * (2 : ℝ) ^ ((d : ℝ) / 4)
    have hud_ge1 : 1 ≤ ud := by
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 4) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      dsimp only [ud]; nlinarith
    have hinj : Set.InjOn (fun j => j - d) ((Ed d) : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' := (Finset.mem_filter.mp ha).2.1
      have hb' := (Finset.mem_filter.mp hb).2.1
      omega
    have himg_sub : (Ed d).image (fun j => j - d) ⊆ M_tgt.filter (fun k => ud < R_tgt k) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      have ⟨hjS, hkd, hgt⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hshift_mem j hjS d hkd, hgt⟩
    have hcard1 : ((Ed d).card : ℝ) ≤ ((M_tgt.filter (fun k => ud < R_tgt k)).card : ℝ) := by
      have h1 : (Ed d).card = ((Ed d).image (fun j => j - d)).card :=
        (Finset.card_image_of_injOn hinj).symm
      rw [h1]
      exact_mod_cast Finset.card_le_card himg_sub
    have hbound := hM_bound ud hud_ge1
    have hterm1 : L_tgt / ud ^ 2 = (2 : ℝ) ^ (-(d : ℝ) / 2) / c ^ 2 * (L_tgt / u ^ 2) := by
      dsimp only [ud]
      have hsq : ((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2 = (2 : ℝ) ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      have hneg : (2 : ℝ) ^ (-(d : ℝ) / 2) = ((2 : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg (by norm_num), neg_div]
      rw [mul_pow, hsq, hneg]
      have hp2 : (2 : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
      field_simp [hc_pos.ne', hp2]
    have hterm2 : Real.sqrt (L_tgt / ud) =
        (2 : ℝ) ^ (-(d : ℝ) / 8) / Real.sqrt c * Real.sqrt (L_tgt / u) := by
      dsimp only [ud]
      have hsqrt2 : Real.sqrt ((2 : ℝ) ^ (-(d : ℝ) / 4)) = (2 : ℝ) ^ (-(d : ℝ) / 8) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      have hrew : L_tgt / (c * u * (2 : ℝ) ^ ((d : ℝ) / 4)) =
          ((2 : ℝ) ^ (-(d : ℝ) / 4) / c) * (L_tgt / u) := by
        have hneg : (2 : ℝ) ^ (-(d : ℝ) / 4) = ((2 : ℝ) ^ ((d : ℝ) / 4))⁻¹ := by
          rw [← Real.rpow_neg (by norm_num), neg_div]
        rw [hneg]
        have hp4 : (2 : ℝ) ^ ((d : ℝ) / 4) ≠ 0 := by positivity
        field_simp [hc_pos.ne', hp4]
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), hsqrt2]
    calc
      ((Ed d).card : ℝ) ≤ CB * (L_tgt / ud ^ 2 + Real.sqrt (L_tgt / ud)) := hcard1.trans hbound
      _ = CB * ((2 : ℝ) ^ (-(d : ℝ) / 2) / c ^ 2 * (L_tgt / u ^ 2) +
            (2 : ℝ) ^ (-(d : ℝ) / 8) / Real.sqrt c * Real.sqrt (L_tgt / u)) := by
        rw [hterm1, hterm2]
  have hcard_bi : (S.card : ℝ) ≤ ∑ d ∈ Finset.range Nmax, ((Ed d).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hS_sub).trans Finset.card_biUnion_le
  have hq_nn : 0 ≤ L_tgt / u ^ 2 := by positivity
  have hsqrt_nn : 0 ≤ Real.sqrt (L_tgt / u) := Real.sqrt_nonneg _
  calc
    (S.card : ℝ) ≤ ∑ d ∈ Finset.range Nmax,
        CB * ((2 : ℝ) ^ (-(d : ℝ) / 2) / c ^ 2 * (L_tgt / u ^ 2) +
          (2 : ℝ) ^ (-(d : ℝ) / 8) / Real.sqrt c * Real.sqrt (L_tgt / u)) :=
      hcard_bi.trans (Finset.sum_le_sum hEd_card)
    _ = CB * ((∑ d ∈ Finset.range Nmax, (2 : ℝ) ^ (-(d : ℝ) / 2)) / c ^ 2 * (L_tgt / u ^ 2) +
          (∑ d ∈ Finset.range Nmax, (2 : ℝ) ^ (-(d : ℝ) / 8)) / Real.sqrt c *
            Real.sqrt (L_tgt / u)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
            ← Finset.sum_mul, ← Finset.sum_div]
    _ ≤ CB * (4 / c ^ 2 * (L_tgt / u ^ 2) + 13 / Real.sqrt c * Real.sqrt (L_tgt / u)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hCB_pos.le
        · exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (geom_sum_half_le_four Nmax) (by positivity)) hq_nn
        · exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (geom_sum_eighth_le_thirteen Nmax) (by positivity)) hsqrt_nn
    _ ≤ CB * (4 / c ^ 2 + 13 / Real.sqrt c) * (L_tgt / u ^ 2 + Real.sqrt (L_tgt / u)) := by
        have h1 : 0 ≤ CB * (4 / c ^ 2) * Real.sqrt (L_tgt / u) := by positivity
        have h2 : 0 ≤ CB * (13 / Real.sqrt c) * (L_tgt / u ^ 2) := by positivity
        linarith

private lemma part2_B_to_P :
    (RiemannHypothesis →
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∃ Γ : Finset ℝ, full (Set.Ioc 0 x) Γ ∧
      let M := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
        Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
      let R := fun j : ℕ => FB Γ x ((2 : ℝ) ^ j) / ((2 : ℝ) ^ j * Real.log x)
      ∀ u : ℝ, 1 ≤ u →
        ((M.filter (fun j => u < R j)).card : ℝ) ≤
          C * (Real.log x / u ^ 2 + Real.sqrt (Real.log x / u))) →
    (RiemannHypothesis →
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∃ Γ : Finset ℝ, full (Set.Ioc 0 x) Γ ∧
      let M := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
        Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
      let R := fun j : ℕ => FP Γ x ((2 : ℝ) ^ j) / ((2 : ℝ) ^ j * Real.log x)
      ∀ u : ℝ, 1 ≤ u →
        ((M.filter (fun j => u < R j)).card : ℝ) ≤
          C * (Real.log x / u ^ 2 + Real.sqrt (Real.log x / u))) := by
  intro hB hRH
  obtain ⟨CB, hCB_pos, hCB⟩ := hB hRH
  obtain ⟨C8, hC8_pos, hpc08⟩ := pc08_finset
  let c : ℝ := 1 / (252 * C8)
  have hc_pos : 0 < c := by positivity
  let CP : ℝ :=
    max (3 * (252 * C8) ^ 2)
      (4200 + 5 * (4320000 : ℝ) ^ 2 + 4 * CB * (4 / c ^ 2 + 13 / Real.sqrt c))
  have hCP_pos : 0 < CP := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨CP, hCP_pos, ?_⟩
  intro x hx
  obtain ⟨Γ, hΓ, hBx⟩ := hCB x hx
  let x' : ℝ := Real.exp Real.pi * x
  have hx_le_x' : x ≤ x' := by
    have hep : (1 : ℝ) ≤ Real.exp Real.pi := Real.one_le_exp Real.pi_pos.le
    dsimp only [x']; nlinarith
  have hx' : 16 ≤ x' := hx.trans hx_le_x'
  obtain ⟨Γ', hΓ', hBx'⟩ := hCB x' hx'
  refine ⟨Γ, hΓ, ?_⟩
  intro M RP u hu
  let L : ℝ := Real.log x
  let L' : ℝ := Real.log x'
  have hL2 : 2 ≤ L := two_le_log_of_ge_16 hx
  have hL_pos : 0 < L := by linarith
  have hL'_eq : L' = L + Real.pi := by
    dsimp only [L', L, x']
    rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]
    ring
  have hL'_le : L' ≤ 3 * L := by rw [hL'_eq]; linarith [Real.pi_lt_four]
  have hL'_pos : 0 < L' := by rw [hL'_eq]; linarith [Real.pi_pos]
  have hsqrt_nn : 0 ≤ Real.sqrt (L / u) := Real.sqrt_nonneg _
  have hq_nn : 0 ≤ L / u ^ 2 := by positivity
  by_cases hu_big : 252 * C8 ≤ u
  swap
  · have hu_lt : u < 252 * C8 := lt_of_not_ge hu_big
    have hcard_le : ((M.filter (fun j => u < RP j)).card : ℝ) ≤ (M.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    have hM3 : (M.card : ℝ) ≤ 3 * L := M_card_le_three_log hx
    have hu2 : u ^ 2 ≤ (252 * C8) ^ 2 := by nlinarith
    have hfrac : 3 * L ≤ 3 * (252 * C8) ^ 2 * (L / u ^ 2) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    calc
      ((M.filter (fun j => u < RP j)).card : ℝ)
        ≤ 3 * L := hcard_le.trans hM3
      _ ≤ 3 * (252 * C8) ^ 2 * (L / u ^ 2) := hfrac
      _ ≤ 3 * (252 * C8) ^ 2 * (L / u ^ 2 + Real.sqrt (L / u)) := by nlinarith
      _ ≤ CP * (L / u ^ 2 + Real.sqrt (L / u)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hq_nn hsqrt_nn)
  have hex_k : ∃ k : ℕ, Real.exp (L' ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp (L' ^ (2 / 3 : ℝ)))
    exact ⟨k, le_of_lt (hk.trans (by exact_mod_cast Nat.lt_two_pow_self))⟩
  let k0 : ℕ := Nat.find hex_k
  have hk0_spec : Real.exp (L' ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ k0 := Nat.find_spec hex_k
  have hk0_min : ∀ k < k0, (2 : ℝ) ^ k < Real.exp (L' ^ (2 / 3 : ℝ)) := fun k hk =>
    lt_of_not_ge (Nat.find_min hex_k hk)
  have hk0_ge3 : 3 ≤ k0 := by
    have h4_lt : 4 < Real.exp (L' ^ (2 / 3 : ℝ)) := by
      rw [hL'_eq]; exact four_le_exp_Lp_two_thirds hL2
    by_contra hlt
    have hk0_le2 : k0 ≤ 2 := by omega
    have h2k0 : (2 : ℝ) ^ k0 ≤ 4 := by interval_cases k0 <;> norm_num
    linarith
  let B := M.filter (fun j => u < RP j)
  let B_low := B.filter (fun j => j < k0)
  let B_hi := B.filter (fun j => k0 ≤ j)
  have hB_card : (B.card : ℝ) ≤ (B_low.card : ℝ) + (B_hi.card : ℝ) := by
    have hsub : B ⊆ B_low ∪ B_hi := by
      intro j hj
      by_cases h : j < k0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, le_of_not_gt h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hBlow_bound : (B_low.card : ℝ) ≤ 4200 * Real.sqrt (L / u) := by
    have hk0_min' : ∀ k < k0, (2 : ℝ) ^ k < Real.exp ((Real.log x + Real.pi) ^ (2 / 3 : ℝ)) := by
      intro k hk; rw [← hL'_eq]; exact hk0_min k hk
    exact part2_Blow_bound hRH hx hu hΓ hk0_min'
  have hBhi_bound : (B_hi.card : ℝ) ≤
      (5 * (4320000 : ℝ) ^ 2 + 4 * CB * (4 / c ^ 2 + 13 / Real.sqrt c)) *
        (L / u ^ 2 + Real.sqrt (L / u)) := by
    by_cases hBhi_ne : B_hi.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBhi_ne, Finset.card_empty, Nat.cast_zero]
      positivity
    obtain ⟨j_wit, hj_wit⟩ := hBhi_ne
    have hj_wit_k0 : k0 ≤ j_wit := (Finset.mem_filter.mp hj_wit).2
    have hj_wit_M := (Finset.mem_filter.mp (Finset.mem_filter.mp hj_wit).1).1
    have hj_wit_ltx : (2 : ℝ) ^ j_wit < x := (Finset.mem_filter.mp hj_wit_M).2.2
    let T0 : ℝ := (2 : ℝ) ^ (k0 - 1)
    have hT0_ge3 : 3 ≤ T0 := by
      dsimp only [T0]
      calc (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (k0 - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hT0_lt_exp : T0 < Real.exp ((Real.log x + Real.pi) ^ (2 / 3 : ℝ)) := by
      rw [← hL'_eq]; exact hk0_min (k0 - 1) (by omega)
    have hT0_le_x : T0 ≤ x :=
      (pow_le_pow_right₀ (by norm_num) (by omega : k0 - 1 ≤ j_wit)).trans hj_wit_ltx.le
    have hT0_triv : FP Γ x T0 / (T0 * L) ≤ 360000 * L ^ (1 / 3 : ℝ) :=
      part2_RP_triv hRH hx hΓ hT0_ge3 hT0_lt_exp hT0_le_x
    have hT0_nn : 0 ≤ FP Γ x T0 / (T0 * L) := by
      have heq : FP Γ x T0 = QP (Γ.filter (fun y => y ≤ T0)) (fun y => (mult y : ℝ)) L := by
        unfold FP QP; dsimp only [L]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        push_cast; ring
      rw [heq]; exact div_nonneg (hpc08 _ _ _).2.1 (by positivity)
    let RBx : ℕ → ℝ := fun k => FB Γ x ((2 : ℝ) ^ k) / ((2 : ℝ) ^ k * L)
    let RBx' : ℕ → ℝ := fun k => FB Γ' x' ((2 : ℝ) ^ k) / ((2 : ℝ) ^ k * L')
    let B1 := B_hi.filter (fun j =>
      u / 3 < 4 * (2 : ℝ) ^ (-((j - (k0 - 1) : ℕ) : ℝ) / 2) * (FP Γ x T0 / (T0 * L)))
    let B2 := B_hi.filter (fun j =>
      u / 3 < 12 * C8 * ∑ d ∈ Finset.range (j - k0 + 1), (2 : ℝ) ^ (-(d : ℝ) / 2) * RBx (j - d))
    let B3 := B_hi.filter (fun j =>
      u / 3 < 12 * C8 * ∑ d ∈ Finset.range (j - k0 + 1), (2 : ℝ) ^ (-(d : ℝ) / 2) * RBx' (j - d))
    have hBhi_sub : B_hi ⊆ B1 ∪ (B2 ∪ B3) := by
      intro j hj
      have hjB := (Finset.mem_filter.mp hj).1
      have hjk0 := (Finset.mem_filter.mp hj).2
      have hjM := (Finset.mem_filter.mp hjB).1
      have hjRP := (Finset.mem_filter.mp hjB).2
      have hdy := part2_dyadic_bound hx hC8_pos hpc08 hΓ hΓ' hk0_ge3 hjk0
        (Finset.mem_filter.mp hjM).2.2
      by_contra hnot
      simp only [Finset.mem_union, B1, B2, B3, Finset.mem_filter, not_or] at hnot
      have h1 : ¬(u / 3 < 4 * (2 : ℝ) ^ (-((j - (k0 - 1) : ℕ) : ℝ) / 2) * (FP Γ x T0 / (T0 * L))) :=
        fun h => hnot.1 ⟨hj, h⟩
      have h2 : ¬(u / 3 < 12 * C8 * ∑ d ∈ Finset.range (j - k0 + 1), (2 : ℝ) ^ (-(d : ℝ) / 2) * RBx (j - d)) :=
        fun h => hnot.2.1 ⟨hj, h⟩
      have h3 : ¬(u / 3 < 12 * C8 * ∑ d ∈ Finset.range (j - k0 + 1), (2 : ℝ) ^ (-(d : ℝ) / 2) * RBx' (j - d)) :=
        fun h => hnot.2.2 ⟨hj, h⟩
      linarith
    have hBhi_split : (B_hi.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by
      have h1 : B_hi.card ≤ B1.card + (B2.card + B3.card) :=
        (Finset.card_le_card hBhi_sub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      have h1r : (B_hi.card : ℝ) ≤ (B1.card : ℝ) + ((B2.card : ℝ) + (B3.card : ℝ)) := by
        exact_mod_cast h1
      linarith
    have hB1 : (B1.card : ℝ) ≤ 5 * (4320000 : ℝ) ^ 2 * Real.sqrt (L / u) :=
      part2_B1_bound hL2 hu hT0_nn hT0_triv k0 hk0_ge3 B1
        (fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2)
        (fun j hj => (Finset.mem_filter.mp hj).2)
    let Nmax : ℕ := ⌊Real.logb 2 x⌋₊ + 1
    have hB2 : (B2.card : ℝ) ≤
        CB * (4 / c ^ 2 + 13 / Real.sqrt c) * (L / u ^ 2 + Real.sqrt (L / u)) := by
      refine part2_union_bound hCB_pos hC8_pos hL_pos hu_big k0 Nmax B2 M RBx ?_ ?_ hBx
      · intro j hj
        have ⟨hjhi, hjgt⟩ := Finset.mem_filter.mp hj
        have hjk0 := (Finset.mem_filter.mp hjhi).2
        have hjM := (Finset.mem_filter.mp (Finset.mem_filter.mp hjhi).1).1
        exact ⟨hjk0, Finset.mem_range.mp (Finset.mem_filter.mp hjM).1, hjgt⟩
      · intro j hj d hkd
        have hjhi := (Finset.mem_filter.mp hj).1
        have hjM := (Finset.mem_filter.mp (Finset.mem_filter.mp hjhi).1).1
        have ⟨hj_rng, _, hj_ltx⟩ := Finset.mem_filter.mp hjM
        have hk_rng : j - d ∈ Finset.range Nmax :=
          Finset.mem_range.mpr (by have := Finset.mem_range.mp hj_rng; omega)
        have hLL' : L ^ (2 / 3 : ℝ) ≤ L' ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow hL_pos.le (by rw [hL'_eq]; linarith [Real.pi_pos]) (by norm_num)
        have hk_exp : Real.exp (L ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ (j - d) :=
          (Real.exp_le_exp.mpr hLL').trans
            (hk0_spec.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
        have hk_ltx : (2 : ℝ) ^ (j - d) < x :=
          lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (Nat.sub_le j d)) hj_ltx
        exact Finset.mem_filter.mpr ⟨hk_rng, hk_exp, hk_ltx⟩
    let M' := Mset x'
    have hB3_raw : (B3.card : ℝ) ≤
        CB * (4 / c ^ 2 + 13 / Real.sqrt c) * (L' / u ^ 2 + Real.sqrt (L' / u)) := by
      refine part2_union_bound hCB_pos hC8_pos hL'_pos hu_big k0 Nmax B3 M' RBx' ?_ ?_ hBx'
      · intro j hj
        have ⟨hjhi, hjgt⟩ := Finset.mem_filter.mp hj
        have hjk0 := (Finset.mem_filter.mp hjhi).2
        have hjM := (Finset.mem_filter.mp (Finset.mem_filter.mp hjhi).1).1
        exact ⟨hjk0, Finset.mem_range.mp (Finset.mem_filter.mp hjM).1, hjgt⟩
      · intro j hj d hkd
        have hjhi := (Finset.mem_filter.mp hj).1
        have hjM := (Finset.mem_filter.mp (Finset.mem_filter.mp hjhi).1).1
        have ⟨hj_rng, _, hj_ltx⟩ := Finset.mem_filter.mp hjM
        have hfl_le : ⌊Real.logb 2 x⌋₊ ≤ ⌊Real.logb 2 x'⌋₊ :=
          Nat.floor_mono (Real.logb_le_logb_of_le (by norm_num) (by linarith) hx_le_x')
        have hk_rng : j - d ∈ Finset.range (⌊Real.logb 2 x'⌋₊ + 1) :=
          Finset.mem_range.mpr (by have := Finset.mem_range.mp hj_rng; omega)
        have hk_exp : Real.exp (L' ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ (j - d) :=
          hk0_spec.trans (pow_le_pow_right₀ (by norm_num) (by omega))
        have hk_ltx' : (2 : ℝ) ^ (j - d) < x' :=
          lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (Nat.sub_le j d))
            (lt_of_lt_of_le hj_ltx hx_le_x')
        exact Finset.mem_filter.mpr ⟨hk_rng, hk_exp, hk_ltx'⟩
    have hL'u : L' / u ^ 2 + Real.sqrt (L' / u) ≤ 3 * (L / u ^ 2 + Real.sqrt (L / u)) := by
      have h1 : L' / u ^ 2 ≤ 3 * (L / u ^ 2) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hL'_le (by positivity)
      have h2 : Real.sqrt (L' / u) ≤ 3 * Real.sqrt (L / u) := by
        calc
          Real.sqrt (L' / u) ≤ Real.sqrt (9 * (L / u)) :=
            Real.sqrt_le_sqrt (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (by linarith))
          _ = 3 * Real.sqrt (L / u) := by
            rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hB3 : (B3.card : ℝ) ≤
        3 * CB * (4 / c ^ 2 + 13 / Real.sqrt c) * (L / u ^ 2 + Real.sqrt (L / u)) := by
      have hfac_nn : 0 ≤ CB * (4 / c ^ 2 + 13 / Real.sqrt c) := by positivity
      calc
        (B3.card : ℝ) ≤ CB * (4 / c ^ 2 + 13 / Real.sqrt c) * (L' / u ^ 2 + Real.sqrt (L' / u)) := hB3_raw
        _ ≤ CB * (4 / c ^ 2 + 13 / Real.sqrt c) * (3 * (L / u ^ 2 + Real.sqrt (L / u))) :=
          mul_le_mul_of_nonneg_left hL'u hfac_nn
        _ = 3 * CB * (4 / c ^ 2 + 13 / Real.sqrt c) * (L / u ^ 2 + Real.sqrt (L / u)) := by ring
    have hB1' : (B1.card : ℝ) ≤ 5 * (4320000 : ℝ) ^ 2 * (L / u ^ 2 + Real.sqrt (L / u)) := by nlinarith
    linarith
  have hBlow' : (B_low.card : ℝ) ≤ 4200 * (L / u ^ 2 + Real.sqrt (L / u)) := by linarith
  calc
    (B.card : ℝ) ≤ (B_low.card : ℝ) + (B_hi.card : ℝ) := hB_card
    _ ≤ (4200 + 5 * (4320000 : ℝ) ^ 2 + 4 * CB * (4 / c ^ 2 + 13 / Real.sqrt c)) *
          (L / u ^ 2 + Real.sqrt (L / u)) := by linarith
    _ ≤ CP * (L / u ^ 2 + Real.sqrt (L / u)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hq_nn hsqrt_nn)

end Pc10Proof

theorem Conjectures.TriangleLogSaving.Pc10 : ((
  (
    RiemannHypothesis →
    let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
    let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
    let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
      ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
    ∃ Γ : Finset ℝ, full (Set.Ioc 0 x) Γ ∧
    let S := fun (t : ℝ) (k : ℕ) (b : ℝ) =>
     let Y := Γ.filter (fun y => t/2 < y ∧ y ≤ t ∧ (k:ℝ) < y ∧ y ≤ b)
     ∑ y ∈ Y, (mult y:ℂ)*Complex.exp (Complex.I*(y*Real.log x:ℝ))
    let F := fun t : ℝ => ∑ k ∈ Finset.range ⌈t⌉₊,
     (insert (0:ℝ) (Γ.image (fun y => ‖S t k (min y ((k:ℝ)+1))‖^2))).max' (Finset.insert_nonempty _ _)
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
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
    ∃ Γ : Finset ℝ, full (Set.Ioc 0 x) Γ ∧
    let F : ℝ → ℝ := fun t =>
      let S := Γ.filter (fun y => t/2 < y ∧ y ≤ t)
      ∑ y ∈ S, ∑ z ∈ S, ((mult y*mult z:ℕ):ℝ) *
        (max 0 (1-|y-z|))*Real.cos ((y-z)*Real.log x)
    let M := (Finset.range (⌊Real.logb 2 x⌋₊+1)).filter (fun j : ℕ =>
      Real.exp ((Real.log x)^(2/3:ℝ)) ≤ (2:ℝ)^j ∧ (2:ℝ)^j < x)
    let R := fun j : ℕ => F ((2:ℝ)^j)/((2:ℝ)^j*Real.log x)
    ∀ u : ℝ, 1 ≤ u →
     let B := M.filter (fun j => u < R j)
     (B.card:ℝ) ≤ C*(Real.log x / u^2 + Real.sqrt (Real.log x / u))
  )
) ∧
(
  (
    RiemannHypothesis →
    let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
    let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
    let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
      ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
    ∃ Γ : Finset ℝ, full (Set.Ioc 0 x) Γ ∧
    let F : ℝ → ℝ := fun t =>
      let S := Γ.filter (fun y => t/2 < y ∧ y ≤ t)
      ∑ y ∈ S, ∑ z ∈ S, ((mult y*mult z:ℕ):ℝ) *
        (max 0 (1-|y-z|))*Real.cos ((y-z)*Real.log x)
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
  )
)) :=
  ⟨Pc10Proof.part1_U_to_B, Pc10Proof.part2_B_to_P⟩
