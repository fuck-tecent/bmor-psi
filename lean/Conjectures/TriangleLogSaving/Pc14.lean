import Mathlib
import Conjectures.TriangleLogSaving.Pc08
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace Conjectures.TriangleLogSaving.Pc14Aux

open Finset MeasureTheory Real Complex Filter

noncomputable section

def rho (y : ℝ) : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I

def mult (y : ℝ) : ℕ := analyticOrderNatAt riemannZeta (rho y)

def full (I : Set ℝ) (Γ : Finset ℝ) : Prop :=
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y

def tri (d : ℝ) : ℝ := max 0 (1 - |d|)

def rat (d : ℝ) : ℝ := 4 / (4 + d ^ 2)

def Qsum (S : Finset ℝ) (w : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) * w (y - z) * Real.cos ((y - z) * s)

lemma Qsum_eq_Pc08 (S : Finset ℝ) (w : ℝ → ℝ) (s : ℝ) :
    Qsum S w s =
      ∑ i : Fin S.card, ∑ j : Fin S.card,
        ((mult ((S.equivFin.symm i : ℝ)) : ℝ) * (mult ((S.equivFin.symm j : ℝ)) : ℝ)) *
          w ((S.equivFin.symm i : ℝ) - (S.equivFin.symm j : ℝ)) *
          Real.cos (((S.equivFin.symm i : ℝ) - (S.equivFin.symm j : ℝ)) * s) := by
  let e := S.equivFin
  let y : Fin S.card → ℝ := fun i => (e.symm i : ℝ)
  have h1 : ∀ a : S,
      (∑ z ∈ S, ((mult (a : ℝ) * mult z : ℕ) : ℝ) * w ((a : ℝ) - z) * Real.cos (((a : ℝ) - z) * s)) =
      ∑ j : Fin S.card,
        ((mult (a : ℝ) : ℝ) * (mult (y j) : ℝ)) * w ((a : ℝ) - y j) * Real.cos (((a : ℝ) - y j) * s) := by
    intro a
    rw [← Finset.sum_coe_sort S (fun z =>
      ((mult (a : ℝ) * mult z : ℕ) : ℝ) * w ((a : ℝ) - z) * Real.cos (((a : ℝ) - z) * s))]
    refine Fintype.sum_equiv e _ _ (fun z => ?_)
    simp only [y, Nat.cast_mul, Equiv.symm_apply_apply]
  unfold Qsum
  rw [← Finset.sum_coe_sort S (fun a =>
    ∑ z ∈ S, ((mult a * mult z : ℕ) : ℝ) * w (a - z) * Real.cos ((a - z) * s))]
  have h1' : (∑ a : S, ∑ z ∈ S, ((mult (a : ℝ) * mult z : ℕ) : ℝ) * w ((a : ℝ) - z) * Real.cos (((a : ℝ) - z) * s)) =
      ∑ a : S, ∑ j : Fin S.card,
        ((mult (a : ℝ) : ℝ) * (mult (y j) : ℝ)) * w ((a : ℝ) - y j) * Real.cos (((a : ℝ) - y j) * s) :=
    Finset.sum_congr rfl (fun a _ => h1 a)
  rw [h1']
  refine Fintype.sum_equiv e _ _ (fun a => ?_)
  dsimp only [y, e]
  rw [Equiv.symm_apply_apply]

lemma pc08_bound_exists :
    ∃ C0 : ℝ, 0 < C0 ∧
      (∀ (n : ℕ) (y a : Fin n → ℝ) (s : ℝ),
        0 ≤ (∑ i : Fin n, ∑ j : Fin n, a i * a j * tri (y i - y j) * Real.cos ((y i - y j) * s)) ∧
        0 ≤ (∑ i : Fin n, ∑ j : Fin n, a i * a j * rat (y i - y j) * Real.cos ((y i - y j) * s)) ∧
        (∑ i : Fin n, ∑ j : Fin n, a i * a j * rat (y i - y j) * Real.cos ((y i - y j) * s)) ≤
          C0 * ((∑ i : Fin n, ∑ j : Fin n, a i * a j * tri (y i - y j) * Real.cos ((y i - y j) * s)) +
                (∑ i : Fin n, ∑ j : Fin n, a i * a j * tri (y i - y j) * Real.cos ((y i - y j) * (s + Real.pi))))) :=
  Conjectures.TriangleLogSaving.Pc08.1

lemma Qsum_rat_nonneg (S : Finset ℝ) (s : ℝ) : 0 ≤ Qsum S rat s := by
  obtain ⟨_, _, h⟩ := pc08_bound_exists
  rw [Qsum_eq_Pc08]
  exact (h S.card (fun i => (S.equivFin.symm i : ℝ))
    (fun i => (mult (S.equivFin.symm i : ℝ) : ℝ)) s).2.1

lemma Qsum_rat_le_tri (C0 : ℝ)
    (h0 : ∀ (n : ℕ) (y a : Fin n → ℝ) (s : ℝ),
      0 ≤ (∑ i : Fin n, ∑ j : Fin n, a i * a j * tri (y i - y j) * Real.cos ((y i - y j) * s)) ∧
      0 ≤ (∑ i : Fin n, ∑ j : Fin n, a i * a j * rat (y i - y j) * Real.cos ((y i - y j) * s)) ∧
      (∑ i : Fin n, ∑ j : Fin n, a i * a j * rat (y i - y j) * Real.cos ((y i - y j) * s)) ≤
        C0 * ((∑ i : Fin n, ∑ j : Fin n, a i * a j * tri (y i - y j) * Real.cos ((y i - y j) * s)) +
              (∑ i : Fin n, ∑ j : Fin n, a i * a j * tri (y i - y j) * Real.cos ((y i - y j) * (s + Real.pi)))))
    (S : Finset ℝ) (s : ℝ) :
    Qsum S rat s ≤ C0 * (Qsum S tri s + Qsum S tri (s + Real.pi)) := by
  rw [Qsum_eq_Pc08 S rat s, Qsum_eq_Pc08 S tri s, Qsum_eq_Pc08 S tri (s + Real.pi)]
  exact (h0 S.card (fun i => (S.equivFin.symm i : ℝ))
    (fun i => (mult (S.equivFin.symm i : ℝ) : ℝ)) s).2.2

lemma zeta_analytic_rho (y : ℝ) : AnalyticAt ℂ riemannZeta (rho y) := by
  apply analyticOn_riemannZeta
  intro he
  have h := congrArg Complex.re he
  simp [rho] at h

lemma discrete_zero_mult : {y : ℝ | mult y = 0} ∈ codiscrete ℝ := by
  rw [mem_codiscrete_iff_forall_mem_nhdsNE]
  intro x
  have hc : Continuous rho := by unfold rho; fun_prop
  rcases (zeta_analytic_rho x).eventually_eq_zero_or_eventually_ne_zero with h | h
  · have hu := (hc.continuousAt (x := x)).eventually (eventually_eventually_nhds.mpr h)
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds] with y hy
    simp [mult, analyticOrderNatAt, analyticOrderAt_eq_top.mpr hy]
  · have hm : Set.MapsTo rho {x}ᶜ {rho x}ᶜ := by
      intro y hy he
      apply hy
      simpa [rho] using congrArg Complex.im he
    have ht := (hc.continuousWithinAt (s := {x}ᶜ) (x := x)).tendsto_nhdsWithin hm
    filter_upwards [ht.eventually h] with y hy
    simp [mult, analyticOrderNatAt, (zeta_analytic_rho y).analyticOrderAt_eq_zero.mpr hy]

lemma full_exists_Ioc (T : ℝ) : ∃ Γ : Finset ℝ, full (Set.Ioc 0 T) Γ := by
  have h : (Set.Icc 0 T \ {y : ℝ | mult y = 0}).Finite :=
    isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin
      (((codiscreteWithin_le_codiscrete_inf_principal _).trans inf_le_left) discrete_zero_mult)
  have hf : {y : ℝ | y ∈ Set.Ioc 0 T ∧ 0 < mult y}.Finite :=
    h.subset (fun _ hy => ⟨Set.Ioc_subset_Icc_self hy.1, ne_of_gt hy.2⟩)
  exact ⟨hf.toFinset, fun y => hf.mem_toFinset⟩

lemma ind_mul_eq_indicator (y z : ℝ) :
    (fun s : ℝ => (if s < y ∧ y ≤ s + 1 then (1 : ℝ) else 0) *
      (if s < z ∧ z ≤ s + 1 then (1 : ℝ) else 0)) =
    Set.indicator (Set.Ico (max y z - 1) (min y z)) (fun _ => (1 : ℝ)) := by
  ext s
  by_cases hs : s ∈ Set.Ico (max y z - 1) (min y z)
  · rw [Set.mem_Ico] at hs
    have h1 : s < y ∧ y ≤ s + 1 := ⟨lt_of_lt_of_le hs.2 (min_le_left y z), by linarith [le_max_left y z]⟩
    have h2 : s < z ∧ z ≤ s + 1 := ⟨lt_of_lt_of_le hs.2 (min_le_right y z), by linarith [le_max_right y z]⟩
    simp [h1, h2, hs]
  · by_cases h1 : s < y ∧ y ≤ s + 1
    · by_cases h2 : s < z ∧ z ≤ s + 1
      · exfalso
        apply hs
        rw [Set.mem_Ico, sub_le_iff_le_add]
        exact ⟨max_le h1.2 h2.2, lt_min h1.1 h2.1⟩
      · simp [h1, h2, hs]
    · simp [h1, hs]

lemma ind_interval_integral {y z T : ℝ} (hy0 : 0 < y) (hyT : y ≤ T) (_hz0 : 0 < z) (_hzT : z ≤ T) :
    (∫ s in (-1 : ℝ)..T, (if s < y ∧ y ≤ s + 1 then (1 : ℝ) else 0) *
      (if s < z ∧ z ≤ s + 1 then (1 : ℝ) else 0)) = tri (y - z) := by
  have hT : (-1 : ℝ) ≤ T := by linarith
  let a : ℝ := max y z - 1
  let b : ℝ := min y z
  have ha : (-1 : ℝ) < a := by
    dsimp only [a]
    linarith [lt_of_lt_of_le hy0 (le_max_left y z)]
  have hb : b ≤ T := le_trans (min_le_left y z) hyT
  simp_rw [ind_mul_eq_indicator y z]
  rw [intervalIntegral.integral_of_le hT]
  have hsub : Set.Ico a b ⊆ Set.Ioc (-1) T := fun s hs => ⟨lt_of_lt_of_le ha hs.1, hs.2.le.trans hb⟩
  have heq : (∫ s in Set.Ioc (-1) T, Set.indicator (Set.Ico a b) (fun _ => (1 : ℝ)) s) =
      ∫ s in Set.Ico a b, (1 : ℝ) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ico]
    congr 1
    ext s
    by_cases hs1 : s ∈ Set.Ioc (-1) T <;> by_cases hs2 : s ∈ Set.Ico a b <;> simp [hs1, hs2]
    · exact absurd (hsub hs2) hs1
  rw [heq, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Ico]
  have hdiff : b - a = 1 - |y - z| := by
    rcases le_total y z with hyz | hzy
    · have hm1 : max y z = z := max_eq_right hyz
      have hm2 : min y z = y := min_eq_left hyz
      have habs : |y - z| = z - y := by rw [abs_of_nonpos (by linarith)]; ring
      dsimp only [a, b]; rw [hm1, hm2, habs]; ring
    · have hm1 : max y z = y := max_eq_left hzy
      have hm2 : min y z = z := min_eq_right hzy
      have habs : |y - z| = y - z := abs_of_nonneg (by linarith)
      dsimp only [a, b]; rw [hm1, hm2, habs]; ring
  by_cases hab : a ≤ b
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hab), hdiff]
    dsimp only [tri]
    rw [max_comm, max_eq_left (by linarith)]
  · have hle0 : b - a ≤ 0 := by linarith
    rw [ENNReal.ofReal_of_nonpos hle0, ENNReal.toReal_zero]
    dsimp only [tri]
    rw [max_comm, max_eq_right (by linarith)]

lemma ind_intervalIntegrable (y z c a b : ℝ) :
    IntervalIntegrable (fun s : ℝ =>
      c * ((if s < y ∧ y ≤ s + 1 then (1 : ℝ) else 0) *
           (if s < z ∧ z ≤ s + 1 then (1 : ℝ) else 0))) volume a b := by
  have heq : (fun s : ℝ =>
      c * ((if s < y ∧ y ≤ s + 1 then (1 : ℝ) else 0) *
           (if s < z ∧ z ≤ s + 1 then (1 : ℝ) else 0))) =
      Set.indicator (Set.Ico (max y z - 1) (min y z)) (fun _ => c) := by
    ext s
    have hm : (if s < y ∧ y ≤ s + 1 then (1 : ℝ) else 0) *
        (if s < z ∧ z ≤ s + 1 then (1 : ℝ) else 0) =
        Set.indicator (Set.Ico (max y z - 1) (min y z)) (fun _ => (1 : ℝ)) s :=
      congrFun (ind_mul_eq_indicator y z) s
    rw [hm]
    by_cases hs : s ∈ Set.Ico (max y z - 1) (min y z) <;> simp [hs]
  rw [heq]
  have hconst : IntegrableOn (fun _ : ℝ => c) (Set.Ico (max y z - 1) (min y z)) volume :=
    integrableOn_const (hs := measure_Ico_lt_top.ne)
  exact (hconst.integrable_indicator measurableSet_Ico).integrableOn.intervalIntegrable

lemma norm_sq_exp_sum_eq_list (I : Finset ℕ) (seq : ℕ → ℝ) (L : ℝ) :
    ‖∑ i ∈ I, Complex.exp (Complex.I * (seq i * L : ℝ))‖ ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, Real.cos ((seq i - seq j) * L) := by
  let f : ℕ → ℂ := fun i => Complex.exp (Complex.I * (seq i * L : ℝ))
  have hnorm : ‖∑ i ∈ I, f i‖ ^ 2 = ((∑ i ∈ I, f i) * star (∑ j ∈ I, f j)).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hnorm, star_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconj : star (f j) = Complex.exp (-Complex.I * (seq j * L : ℝ)) := by
    dsimp only [f]
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      neg_mul]
  rw [show f i * star (f j) =
      Complex.exp (((((seq i - seq j) * L : ℝ) : ℂ)) * Complex.I) by
    rw [hconj, ← Complex.exp_add]
    congr 1
    push_cast
    ring]
  exact Complex.exp_ofReal_mul_I_re _

lemma zeta_mult_sum_Ioc_le (T : ℝ) (hT : 3 ≤ T) (S : Finset ℝ)
    (hS : ∀ y ∈ S, 0 < y ∧ y ≤ T ∧ 0 < mult y) :
    (∑ y ∈ S, (mult y : ℝ)) ≤ (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) +
      7 / 8 + 0.2 * Real.log T + 5 := by
  obtain ⟨Z, hZmem, hZbd⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T hT
  have hsub : S.image rho ⊆ Z := by
    intro s hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hy0, hyT, hym⟩ := hS y hy
    have him : (rho y).im = y := by simp [rho]
    rw [hZmem]
    refine ⟨by simp [rho], by simp [rho]; norm_num, by rw [him]; exact hy0,
      by rw [him]; exact hyT, ?_⟩
    by_contra hne
    have ho := (zeta_analytic_rho y).analyticOrderAt_eq_zero.mpr hne
    have hm0 : mult y = 0 := by simp [mult, analyticOrderNatAt, ho]
    omega
  have hinj : Function.Injective rho := fun a b h => by
    simpa [rho] using congrArg Complex.im h
  have hsum : ∑ y ∈ S, mult y ≤ ∑ r ∈ Z, analyticOrderNatAt riemannZeta r := by
    have h1 := Finset.sum_le_sum_of_subset (f := analyticOrderNatAt riemannZeta) hsub
    rw [Finset.sum_image hinj.injOn] at h1
    exact h1
  have hcast : (∑ y ∈ S, (mult y : ℝ)) ≤
      ((∑ r ∈ Z, analyticOrderNatAt riemannZeta r : ℕ) : ℝ) := by exact_mod_cast hsum
  linarith [(abs_le.mp hZbd).2]

lemma zeta_unit_diff_le {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) (S : Finset ℝ)
    (hS : ∀ y ∈ S, a < y ∧ y ≤ b ∧ 0 < mult y) :
    (∑ y ∈ S, (mult y : ℝ)) ≤
      (b / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1)) -
      (a / (2 * Real.pi)) * Real.log (a / (2 * Real.pi * Real.exp 1)) +
      0.2 * Real.log b + 0.2 * Real.log a + 10 := by
  obtain ⟨Zhi, hZhimem, hZhibd⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit b (ha.trans hab)
  obtain ⟨Zlo, hZlomem, hZlobd⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit a ha
  have hsub : Zlo ⊆ Zhi := fun s hs => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := (hZlomem s).mp hs
    exact (hZhimem s).mpr ⟨h1, h2, h3, h4.trans hab, h5⟩
  have hSS : S.image rho ⊆ Zhi \ Zlo := by
    intro s hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hya, hyb, hym⟩ := hS y hy
    have hz : riemannZeta (rho y) = 0 := by
      by_contra hne
      have ho := (zeta_analytic_rho y).analyticOrderAt_eq_zero.mpr hne
      have hm0 : mult y = 0 := by simp [mult, analyticOrderNatAt, ho]
      omega
    have him : (rho y).im = y := by simp [rho]
    rw [Finset.mem_sdiff, hZhimem, hZlomem]
    refine ⟨⟨by simp [rho], by simp [rho]; norm_num,
      by rw [him]; linarith, by rw [him]; exact hyb, hz⟩, ?_⟩
    intro h
    linarith [h.2.2.2.1, him]
  have hinj : Function.Injective rho := fun u v h => by
    simpa [rho] using congrArg Complex.im h
  have hsum : ∑ y ∈ S, mult y + ∑ r ∈ Zlo, analyticOrderNatAt riemannZeta r ≤
      ∑ r ∈ Zhi, analyticOrderNatAt riemannZeta r := by
    have h1 := Finset.sum_le_sum_of_subset (f := analyticOrderNatAt riemannZeta) hSS
    rw [Finset.sum_image hinj.injOn] at h1
    exact (Nat.add_le_add_right h1 _).trans_eq (Finset.sum_sdiff hsub)
  have hcast : (∑ y ∈ S, (mult y : ℝ)) ≤
      ((∑ r ∈ Zhi, analyticOrderNatAt riemannZeta r : ℕ) : ℝ) -
      ((∑ r ∈ Zlo, analyticOrderNatAt riemannZeta r : ℕ) : ℝ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hsum
  linarith [(abs_le.mp hZhibd).2, (abs_le.mp hZlobd).1]

lemma unit_mult_sum_le {T : ℝ} (hT : 1 ≤ T) (S : Finset ℝ)
    (hS : ∀ y ∈ S, 0 < y ∧ y ≤ T ∧ 0 < mult y) (s : ℝ) :
    (∑ z ∈ S.filter (fun z => s < z ∧ z ≤ s + 1), (mult z : ℝ)) ≤
      40 * Real.log (2 * T) := by
  have hlog2 : 1 / 2 ≤ Real.log (2 * T) := by
    have h := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 2 * T by linarith)
    linarith [Real.log_two_gt_d9]
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have he2 : 2 < Real.exp 1 := Real.exp_one_gt_two
  have hc_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hc_ge12 : 12 ≤ 2 * Real.pi * Real.exp 1 := by nlinarith
  let Sy := S.filter (fun z => s < z ∧ z ≤ s + 1)
  change (∑ z ∈ Sy, (mult z : ℝ)) ≤ 40 * Real.log (2 * T)
  by_cases hs4 : s ≤ 4
  · have hS5 : ∀ z ∈ Sy, 0 < z ∧ z ≤ 5 ∧ 0 < mult z := by
      intro z hz
      have hm := hS z (Finset.mem_filter.mp hz).1
      exact ⟨hm.1, by linarith [(Finset.mem_filter.mp hz).2.2], hm.2.2⟩
    have hb := zeta_mult_sum_Ioc_le 5 (by norm_num) Sy hS5
    have hlog5 : Real.log (5 / (2 * Real.pi * Real.exp 1)) ≤ 0 := by
      apply Real.log_nonpos (by positivity)
      rw [div_le_one hc_pos]
      linarith
    have hlog5' : Real.log 5 ≤ 2 := by
      have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hesq : 5 ≤ Real.exp 2 := by
        have h2e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have h := Real.log_le_log (by norm_num) hesq
      rwa [Real.log_exp] at h
    have hmul_nonpos : (5 / (2 * Real.pi)) * Real.log (5 / (2 * Real.pi * Real.exp 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog5
    linarith
  · have hs4' : 4 < s := not_le.mp hs4
    have hs_pos : 0 < s := by linarith
    by_cases hsT : s < T
    · have hSa : ∀ z ∈ Sy, s < z ∧ z ≤ s + 1 ∧ 0 < mult z := fun z hz =>
        let hm := hS z (Finset.mem_filter.mp hz).1
        let hcond := (Finset.mem_filter.mp hz).2
        ⟨hcond.1, hcond.2, hm.2.2⟩
      have hb := zeta_unit_diff_le (by linarith : 3 ≤ s) (by linarith : s ≤ s + 1) Sy hSa
      have hs1_le : s + 1 ≤ 2 * T := by linarith
      have hlog_eq : Real.log ((s + 1) / (2 * Real.pi * Real.exp 1)) -
          Real.log (s / (2 * Real.pi * Real.exp 1)) = Real.log ((s + 1) / s) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp [hc_pos.ne']
      have hlog_rat : Real.log ((s + 1) / s) ≤ 1 / s := by
        have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < s + 1) hs_pos)
        have heq : (s + 1) / s - 1 = 1 / s := by field_simp [hs_pos.ne']; ring
        linarith
      have hterm2 : s * Real.log ((s + 1) / s) ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left hlog_rat hs_pos.le
        have hc : s * (1 / s) = 1 := by field_simp [hs_pos.ne']
        linarith
      have hterm1 : Real.log ((s + 1) / (2 * Real.pi * Real.exp 1)) ≤ Real.log (2 * T) := by
        refine Real.log_le_log (by positivity) ?_
        calc (s + 1) / (2 * Real.pi * Real.exp 1) ≤ (s + 1) / 1 :=
              div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
          _ = s + 1 := div_one _
          _ ≤ 2 * T := hs1_le
      have hlog_lo : Real.log s ≤ Real.log (2 * T) := Real.log_le_log hs_pos (by linarith)
      have hlog_hi : Real.log (s + 1) ≤ Real.log (2 * T) := Real.log_le_log (by linarith) hs1_le
      have hid : ((s + 1) / (2 * Real.pi)) * Real.log ((s + 1) / (2 * Real.pi * Real.exp 1)) -
          (s / (2 * Real.pi)) * Real.log (s / (2 * Real.pi * Real.exp 1)) =
          (Real.log ((s + 1) / (2 * Real.pi * Real.exp 1)) +
            s * (Real.log ((s + 1) / (2 * Real.pi * Real.exp 1)) -
              Real.log (s / (2 * Real.pi * Real.exp 1)))) / (2 * Real.pi) := by ring
      rw [hid, hlog_eq] at hb
      have hdiv_le : (Real.log ((s + 1) / (2 * Real.pi * Real.exp 1)) +
          s * Real.log ((s + 1) / s)) / (2 * Real.pi) ≤ (Real.log (2 * T) + 1) / 6 := by
        have hnum : Real.log ((s + 1) / (2 * Real.pi * Real.exp 1)) +
            s * Real.log ((s + 1) / s) ≤ Real.log (2 * T) + 1 := by linarith
        by_cases hnum_nn : 0 ≤ Real.log ((s + 1) / (2 * Real.pi * Real.exp 1)) +
            s * Real.log ((s + 1) / s)
        · calc _ ≤ (Real.log (2 * T) + 1) / (2 * Real.pi) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ ≤ (Real.log (2 * T) + 1) / 6 :=
                div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
        · have hneg : (Real.log ((s + 1) / (2 * Real.pi * Real.exp 1)) +
              s * Real.log ((s + 1) / s)) / (2 * Real.pi) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (not_le.mp hnum_nn).le (by positivity)
          linarith
      linarith
    · have hsT' : T ≤ s := not_lt.mp hsT
      have hSy_empty : Sy = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        simp only [Sy, Finset.mem_filter] at hz
        linarith [(hS z hz.1).2.1, hz.2.1]
      rw [hSy_empty, Finset.sum_empty]
      linarith

lemma total_mult_sum_le {T : ℝ} (hT : 1 ≤ T) (S : Finset ℝ)
    (hS : ∀ y ∈ S, 0 < y ∧ y ≤ T ∧ 0 < mult y) :
    (∑ y ∈ S, (mult y : ℝ)) ≤ 25 * T * Real.log (2 * T) := by
  have hlog2 : 1 / 2 ≤ Real.log (2 * T) := by
    have h := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 2 * T by linarith)
    linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log (2 * T) := by linarith
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have he2 : 2 < Real.exp 1 := Real.exp_one_gt_two
  have hc_ge12 : 12 ≤ 2 * Real.pi * Real.exp 1 := by nlinarith
  have hS3 : ∀ y ∈ S, 0 < y ∧ y ≤ max 3 T ∧ 0 < mult y := fun y hy =>
    let hm := hS y hy
    ⟨hm.1, hm.2.1.trans (le_max_right 3 T), hm.2.2⟩
  have hb := zeta_mult_sum_Ioc_le (max 3 T) (le_max_left 3 T) S hS3
  have hmax_le : max 3 T ≤ 3 * T := max_le (by linarith) (by linarith)
  have hlog_max : Real.log (max 3 T / (2 * Real.pi * Real.exp 1)) ≤ Real.log (2 * T) := by
    apply Real.log_le_log (by positivity)
    calc max 3 T / (2 * Real.pi * Real.exp 1) ≤ (3 * T) / 12 :=
          div_le_div₀ (by positivity) hmax_le (by norm_num) hc_ge12
      _ ≤ 2 * T := by linarith
  have hlog_max2 : Real.log (max 3 T) ≤ 2 * Real.log (2 * T) := by
    have hsq : max 3 T ≤ (2 * T) ^ 2 := by nlinarith
    have h := Real.log_le_log (by positivity) hsq
    rw [Real.log_pow] at h
    simpa using h
  have hm1 : (max 3 T / (2 * Real.pi)) * Real.log (max 3 T / (2 * Real.pi * Real.exp 1)) ≤
      (3 * T / 6) * Real.log (2 * T) := by
    by_cases hl0 : 0 ≤ Real.log (max 3 T / (2 * Real.pi * Real.exp 1))
    · calc _ ≤ (3 * T / (2 * Real.pi)) * Real.log (2 * T) :=
            mul_le_mul (div_le_div_of_nonneg_right hmax_le (by positivity)) hlog_max hl0 (by positivity)
        _ ≤ (3 * T / 6) * Real.log (2 * T) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
              hlog2_pos.le
    · have hnp : (max 3 T / (2 * Real.pi)) * Real.log (max 3 T / (2 * Real.pi * Real.exp 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.mp hl0).le
      exact hnp.trans (by positivity)
  have hconst : (7 / 8 : ℝ) + 0.2 * Real.log (max 3 T) + 5 ≤ 24 * T * Real.log (2 * T) := by
    have h1 : (1 : ℝ) ≤ 2 * T * Real.log (2 * T) := by nlinarith
    nlinarith
  have hm1' : (3 * T / 6) * Real.log (2 * T) = (1 / 2) * (T * Real.log (2 * T)) := by ring
  have h24 : 24 * T * Real.log (2 * T) = 24 * (T * Real.log (2 * T)) := by ring
  have h25 : 25 * T * Real.log (2 * T) = 25 * (T * Real.log (2 * T)) := by ring
  have hTL_nn : 0 ≤ T * Real.log (2 * T) := mul_nonneg (by linarith) hlog2_pos.le
  linarith

lemma B_full_crude_bound (x T : ℝ) (hT : 1 ≤ T) (S : Finset ℝ)
    (hS : ∀ y ∈ S, 0 < y ∧ y ≤ T ∧ 0 < mult y) :
    Qsum S tri (Real.log x) ≤ 2000 * T * (Real.log (2 * T)) ^ 2 := by
  have hlog2 : 1 / 2 ≤ Real.log (2 * T) := by
    have h := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 2 * T by linarith)
    linarith [Real.log_two_gt_d9]
  have hQ_le : Qsum S tri (Real.log x) ≤ ∑ y ∈ S, (mult y : ℝ) * (80 * Real.log (2 * T)) := by
    unfold Qsum
    refine Finset.sum_le_sum fun y _ => ?_
    let S1 := S.filter (fun z => y - 1 < z ∧ z ≤ y)
    let S2 := S.filter (fun z => y < z ∧ z ≤ y + 1)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [S1, S2, Finset.mem_filter] at hz1 hz2; linarith [hz1.2.2, hz2.2.1]
    have hrow : (∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) * tri (y - z) * Real.cos ((y - z) * Real.log x)) ≤
        ∑ z ∈ S1 ∪ S2, ((mult y : ℝ) * (mult z : ℝ)) := by
      have hsum_eq : (∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) * tri (y - z) * Real.cos ((y - z) * Real.log x)) =
          ∑ z ∈ S1 ∪ S2, ((mult y * mult z : ℕ) : ℝ) * tri (y - z) * Real.cos ((y - z) * Real.log x) := by
        symm
        refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
        intro z hz hn
        have hnot : ¬ (y - 1 < z ∧ z ≤ y ∨ y < z ∧ z ≤ y + 1) := by
          intro h; apply hn; rw [Finset.mem_union]; rcases h with h1 | h2
          · exact Or.inl (Finset.mem_filter.mpr ⟨hz, h1⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hz, h2⟩)
        have hge : 1 ≤ |y - z| := by
          by_contra! hlt
          apply hnot
          have ha := abs_lt.mp hlt
          by_cases hyz : z ≤ y
          · exact Or.inl ⟨by linarith, hyz⟩
          · exact Or.inr ⟨not_le.mp hyz, by linarith⟩
        have htri0 : tri (y - z) = 0 := max_eq_left (by linarith)
        rw [htri0, mul_zero, zero_mul]
      rw [hsum_eq]
      refine Finset.sum_le_sum fun z _ => ?_
      have htri1 : tri (y - z) ≤ 1 := max_le (by norm_num) (by linarith [abs_nonneg (y - z)])
      have htri0 : 0 ≤ tri (y - z) := le_max_left _ _
      have hcos1 : Real.cos ((y - z) * Real.log x) ≤ 1 := Real.cos_le_one _
      have hprod : tri (y - z) * Real.cos ((y - z) * Real.log x) ≤ 1 := by
        by_cases hc0 : 0 ≤ Real.cos ((y - z) * Real.log x)
        · exact (mul_le_mul htri1 hcos1 hc0 (by norm_num)).trans (by norm_num)
        · exact (mul_nonpos_of_nonneg_of_nonpos htri0 (not_le.mp hc0).le).trans (by norm_num)
      rw [Nat.cast_mul]
      calc (mult y : ℝ) * (mult z : ℝ) * tri (y - z) * Real.cos ((y - z) * Real.log x)
          = ((mult y : ℝ) * (mult z : ℝ)) * (tri (y - z) * Real.cos ((y - z) * Real.log x)) := by ring
        _ ≤ ((mult y : ℝ) * (mult z : ℝ)) * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = _ := mul_one _
    have hS1_eq : S1 = S.filter (fun z => y - 1 < z ∧ z ≤ (y - 1) + 1) := by
      ext z; simp only [S1, Finset.mem_filter]; constructor <;>
        rintro ⟨hz, h1, h2⟩ <;> exact ⟨hz, h1, by linarith⟩
    have hS1_bd : (∑ z ∈ S1, (mult z : ℝ)) ≤ 40 * Real.log (2 * T) := by
      rw [hS1_eq]; exact unit_mult_sum_le hT S hS (y - 1)
    have hS2_bd : (∑ z ∈ S2, (mult z : ℝ)) ≤ 40 * Real.log (2 * T) :=
      unit_mult_sum_le hT S hS y
    calc _ ≤ ∑ z ∈ S1 ∪ S2, ((mult y : ℝ) * (mult z : ℝ)) := hrow
      _ = (mult y : ℝ) * ((∑ z ∈ S1, (mult z : ℝ)) + (∑ z ∈ S2, (mult z : ℝ))) := by
          rw [Finset.sum_union hdisj, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
      _ ≤ (mult y : ℝ) * (40 * Real.log (2 * T) + 40 * Real.log (2 * T)) :=
          mul_le_mul_of_nonneg_left (add_le_add hS1_bd hS2_bd) (Nat.cast_nonneg _)
      _ = (mult y : ℝ) * (80 * Real.log (2 * T)) := by ring
  rw [← Finset.sum_mul] at hQ_le
  calc Qsum S tri (Real.log x)
      ≤ (∑ y ∈ S, (mult y : ℝ)) * (80 * Real.log (2 * T)) := hQ_le
    _ ≤ (25 * T * Real.log (2 * T)) * (80 * Real.log (2 * T)) :=
        mul_le_mul_of_nonneg_right (total_mult_sum_le hT S hS) (by positivity)
    _ = 2000 * T * (Real.log (2 * T)) ^ 2 := by ring

lemma M_card_le (x : ℝ) (hx : 16 ≤ x) :
    (((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
      Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)).card : ℝ) ≤
      3 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hL : 2 ≤ Real.log x := by
    have h16 : Real.exp 2 ≤ x := by
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have he := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact (Real.le_log_iff_exp_le hx0).mpr h16
  have hsub : ((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
      Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)).card ≤
      ⌊Real.logb 2 x⌋₊ + 1 :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hcast : (((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
      Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)).card : ℝ) ≤
      (⌊Real.logb 2 x⌋₊ : ℝ) + 1 := by exact_mod_cast hsub
  have hfl : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x :=
    Nat.floor_le (Real.logb_nonneg (by norm_num) (by linarith))
  have hlog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogb : Real.logb 2 x ≤ 2 * Real.log x := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

-- Step 3: Tent kernel integral + R-block Cauchy-Schwarz + shift averaging

lemma sum_range_sq_decomp (R : ℕ) (f : ℕ → ℕ → ℝ) (hdiag : ∀ k, f k k = 1)
    (hsym : ∀ a b, f a b = f b a) :
    (∑ k1 ∈ Finset.range R, ∑ k2 ∈ Finset.range R, f k1 k2) =
      (R : ℝ) + 2 * ∑ r ∈ Finset.Icc 1 (R - 1), ∑ k ∈ Finset.range (R - r), f (k + r) k := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ]
    have hinner : ∀ k1 ∈ Finset.range R,
        (∑ k2 ∈ Finset.range (R + 1), f k1 k2) =
        f k1 R + ∑ k2 ∈ Finset.range R, f k1 k2 := fun k1 _ => by
      rw [Finset.sum_range_succ, add_comm]
    rw [Finset.sum_range_succ, Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ih, hdiag R]
    have hsym_sum : (∑ x ∈ Finset.range R, f R x) = ∑ x ∈ Finset.range R, f x R :=
      Finset.sum_congr rfl fun x _ => hsym R x
    have hIcc_eq : (∑ r ∈ Finset.Icc 1 R, ∑ k ∈ Finset.range (R + 1 - r), f (k + r) k) =
        (∑ r ∈ Finset.Icc 1 (R - 1), ∑ k ∈ Finset.range (R - r), f (k + r) k) +
        ∑ k ∈ Finset.range R, f R k := by
      cases R with
      | zero => simp
      | succ m =>
        have hIcc_ins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hIcc_ins, Finset.sum_insert (by simp)]
        have hlast : (∑ k ∈ Finset.range (m + 1 + 1 - (m + 1)), f (k + (m + 1)) k) = f (m + 1) 0 := by
          simp
        have hprev : (∑ r ∈ Finset.Icc 1 m, ∑ k ∈ Finset.range (m + 1 + 1 - r), f (k + r) k) =
            (∑ r ∈ Finset.Icc 1 m, ∑ k ∈ Finset.range (m + 1 - r), f (k + r) k) +
            ∑ r ∈ Finset.Icc 1 m, f (m + 1) (m + 1 - r) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr1 := (Finset.mem_Icc.mp hr).1
          have hr2 := (Finset.mem_Icc.mp hr).2
          rw [show m + 1 + 1 - r = (m + 1 - r) + 1 by omega, Finset.sum_range_succ,
              show m + 1 - r + r = m + 1 by omega]
        rw [hprev, hlast]
        have hbij : (∑ r ∈ Finset.Icc 1 m, f (m + 1) (m + 1 - r)) + f (m + 1) 0 =
            ∑ k ∈ Finset.range (m + 1), f (m + 1) k := by
          rw [Finset.sum_range_succ']
          congr 1
          symm
          refine Finset.sum_bij (fun k _ => m + 1 - (k + 1)) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
          · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
          · intro r hr; simp only [Finset.mem_Icc] at hr
            refine ⟨m - r, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k hk; simp only [Finset.mem_range] at hk; congr 1; omega
        have hsym2 : ∑ k ∈ Finset.range (m + 1), f (m + 1) k = ∑ k ∈ Finset.range (m + 1), f k (m + 1) :=
          Finset.sum_congr rfl fun k _ => hsym (m + 1) k
        rw [Nat.add_sub_cancel m 1]
        linarith
    have hcast : ((R + 1 : ℕ) : ℝ) = (R : ℝ) + 1 := by push_cast; ring
    have hRsub : (R + 1 - 1) = R := Nat.add_sub_cancel R 1
    rw [hcast, hRsub, hIcc_eq]
    linarith

lemma list_sum_eq_band_sum {Y T : ℝ} (hT : 1 ≤ T) (hTY : T < Y)
    (Γ : Finset ℝ) (hΓ : full (Set.Ioc 0 Y) Γ)
    (n : ℕ) (seq : ℕ → ℝ)
    (hcnt : ∀ v : ℝ, ((Finset.range n).filter (fun i => seq i = v)).card =
      if T / 2 < v ∧ v ≤ T then mult v else 0) :
    (∀ i ∈ Finset.range n, seq i ∈ Γ.filter (fun v => T / 2 < v ∧ v ≤ T)) ∧
    (Qsum (Γ.filter (fun v => T / 2 < v ∧ v ≤ T)) tri (Real.log Y) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        tri (seq i - seq j) * Real.cos ((seq i - seq j) * Real.log Y)) ∧
    ((n : ℝ) = ∑ v ∈ Γ.filter (fun v => T / 2 < v ∧ v ≤ T), (mult v : ℝ)) := by
  let S := Γ.filter (fun v => T / 2 < v ∧ v ≤ T)
  have hmaps : ∀ i ∈ Finset.range n, seq i ∈ S := by
    intro i hi
    have hpos_card : 0 < ((Finset.range n).filter (fun idx => seq idx = seq i)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    rw [hcnt (seq i)] at hpos_card
    by_cases hband : T / 2 < seq i ∧ seq i ≤ T
    · simp [hband] at hpos_card
      refine Finset.mem_filter.mpr ⟨(hΓ (seq i)).mpr ⟨⟨by linarith, hband.2.trans hTY.le⟩, hpos_card⟩, hband⟩
    · simp [hband] at hpos_card
  have hfib : ∀ (f : ℝ → ℝ), (∑ i ∈ Finset.range n, f (seq i)) =
      ∑ v ∈ S, (mult v : ℝ) * f v := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun i => f (seq i))]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hband : T / 2 < v ∧ v ≤ T := (Finset.mem_filter.mp hv).2
    have hc := hcnt v
    simp [hband] at hc
    have hconst : ∑ i ∈ (Finset.range n).filter (fun i => seq i = v), f (seq i) =
        ∑ _i ∈ (Finset.range n).filter (fun i => seq i = v), f v :=
      Finset.sum_congr rfl fun i hi => congrArg f (Finset.mem_filter.mp hi).2
    rw [hconst, Finset.sum_const, hc, nsmul_eq_mul]
  refine ⟨hmaps, ?_, ?_⟩
  · unfold Qsum
    have h1 : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        tri (seq i - seq j) * Real.cos ((seq i - seq j) * Real.log Y)) =
        ∑ i ∈ Finset.range n, ∑ z ∈ S,
          (mult z : ℝ) * (tri (seq i - z) * Real.cos ((seq i - z) * Real.log Y)) := by
      refine Finset.sum_congr rfl fun i _ => hfib (fun z => tri (seq i - z) * Real.cos ((seq i - z) * Real.log Y))
    rw [h1]
    have h2 : (∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) * tri (y - z) * Real.cos ((y - z) * Real.log Y)) =
        ∑ y ∈ S, (mult y : ℝ) * ∑ z ∈ S, (mult z : ℝ) * (tri (y - z) * Real.cos ((y - z) * Real.log Y)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Nat.cast_mul]; ring
    rw [h2, ← hfib (fun y => ∑ z ∈ S, (mult z : ℝ) * (tri (y - z) * Real.cos ((y - z) * Real.log Y)))]
  · have h3 := hfib (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h3
    exact h3

lemma tent_band_E_integrable (n : ℕ) (seq : ℕ → ℝ) (L a b : ℝ) :
    IntervalIntegrable (fun s : ℝ =>
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ((if s < seq i ∧ seq i ≤ s + 1 then (1 : ℝ) else 0) *
         (if s < seq j ∧ seq j ≤ s + 1 then (1 : ℝ) else 0)) *
        Real.cos ((seq i - seq j) * L)) volume a b := by
  let F : ℕ → ℕ → ℝ → ℝ := fun i j s =>
    Real.cos ((seq i - seq j) * L) *
      ((if s < seq i ∧ seq i ≤ s + 1 then (1 : ℝ) else 0) *
       (if s < seq j ∧ seq j ≤ s + 1 then (1 : ℝ) else 0))
  have hF_int : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
      IntervalIntegrable (F i j) volume a b := fun i _ j _ =>
    ind_intervalIntegrable (seq i) (seq j) (Real.cos ((seq i - seq j) * L)) a b
  have hfun : (fun s : ℝ =>
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ((if s < seq i ∧ seq i ≤ s + 1 then (1 : ℝ) else 0) *
         (if s < seq j ∧ seq j ≤ s + 1 then (1 : ℝ) else 0)) *
        Real.cos ((seq i - seq j) * L)) =
      ∑ i ∈ Finset.range n, fun s => ∑ j ∈ Finset.range n, F i j s := by
    ext s
    simp only [Finset.sum_apply, F]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hfun]
  refine IntervalIntegrable.sum _ fun i hi => ?_
  have hfun_j : (fun s => ∑ j ∈ Finset.range n, F i j s) = ∑ j ∈ Finset.range n, F i j := by
    ext s; simp only [Finset.sum_apply]
  rw [hfun_j]
  exact IntervalIntegrable.sum _ fun j hj => hF_int i hi j hj

lemma tent_band_integral_eq {T : ℝ} (n : ℕ) (seq : ℕ → ℝ)
    (hseq_pos : ∀ i ∈ Finset.range n, 0 < seq i)
    (hseq_le : ∀ i ∈ Finset.range n, seq i ≤ T)
    (Ktop : ℕ) (htK : T ≤ (Ktop : ℝ)) (L : ℝ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      tri (seq i - seq j) * Real.cos ((seq i - seq j) * L)) =
    ∫ s in (-1 : ℝ)..(Ktop : ℝ),
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ((if s < seq i ∧ seq i ≤ s + 1 then (1 : ℝ) else 0) *
         (if s < seq j ∧ seq j ≤ s + 1 then (1 : ℝ) else 0)) *
        Real.cos ((seq i - seq j) * L) := by
  let F : ℕ → ℕ → ℝ → ℝ := fun i j s =>
    Real.cos ((seq i - seq j) * L) *
      ((if s < seq i ∧ seq i ≤ s + 1 then (1 : ℝ) else 0) *
       (if s < seq j ∧ seq j ≤ s + 1 then (1 : ℝ) else 0))
  have hF_int : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
      IntervalIntegrable (F i j) volume (-1) (Ktop : ℝ) := fun i _ j _ =>
    ind_intervalIntegrable (seq i) (seq j) (Real.cos ((seq i - seq j) * L)) (-1) (Ktop : ℝ)
  have hFj_int : ∀ i ∈ Finset.range n,
      IntervalIntegrable (fun s => ∑ j ∈ Finset.range n, F i j s) volume (-1) (Ktop : ℝ) :=
    fun i hi => by
      have hfun_j : (fun s => ∑ j ∈ Finset.range n, F i j s) = ∑ j ∈ Finset.range n, F i j := by
        ext s; simp only [Finset.sum_apply]
      rw [hfun_j]
      exact IntervalIntegrable.sum _ fun j hj => hF_int i hi j hj
  have hrew_int : (∫ s in (-1 : ℝ)..(Ktop : ℝ),
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ((if s < seq i ∧ seq i ≤ s + 1 then (1 : ℝ) else 0) *
         (if s < seq j ∧ seq j ≤ s + 1 then (1 : ℝ) else 0)) *
        Real.cos ((seq i - seq j) * L)) =
      ∫ s in (-1 : ℝ)..(Ktop : ℝ), ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j s := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      dsimp only [F]; ring
  rw [hrew_int, intervalIntegral.integral_finsetSum hFj_int]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_finsetSum (fun j hj => hF_int i hi j hj)]
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul,
    ind_interval_integral (hseq_pos i hi) ((hseq_le i hi).trans htK)
      (hseq_pos j hj) ((hseq_le j hj).trans htK)]
  ring

lemma tent_band_fejer_bound {Y T : ℝ} (hY : 2 ≤ Y) (hT : 1 ≤ T) (hTY : T < Y)
    (Γ : Finset ℝ) (hΓ : full (Set.Ioc 0 Y) Γ)
    (n : ℕ) (seq : ℕ → ℝ)
    (hmono : ∀ a b : ℕ, a ≤ b → b < n → seq a ≤ seq b)
    (hcnt : ∀ v : ℝ, ((Finset.range n).filter (fun i => seq i = v)).card =
      if T / 2 < v ∧ v ≤ T then mult v else 0)
    (R : ℕ) (hR : 1 ≤ R) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      tri (seq i - seq j) * Real.cos ((seq i - seq j) * Real.log Y)) ≤
    (160 * Real.log Y / (R : ℝ)) *
      ((1 / (R : ℝ)) * ∑ p ∈ (Finset.range n).filter (fun p => p + R ≤ n),
        ‖∑ k ∈ Finset.range R, Complex.exp (Complex.I * (seq (p + k) * Real.log Y : ℝ))‖ ^ 2) +
    8 * (R : ℝ) ^ 2 * ((⌈T⌉₊ : ℝ) + 1) := by
  let L := Real.log Y
  let S_band := Γ.filter (fun v => T / 2 < v ∧ v ≤ T)
  have hS_band : ∀ v ∈ S_band, 0 < v ∧ v ≤ T ∧ 0 < mult v := fun v hv =>
    let hm := (hΓ v).mp (Finset.mem_filter.mp hv).1
    let hb := (Finset.mem_filter.mp hv).2
    ⟨by linarith, hb.2, hm.2⟩
  have hmaps : ∀ i ∈ Finset.range n, seq i ∈ S_band :=
    (list_sum_eq_band_sum hT hTY Γ hΓ n seq hcnt).1
  have hseq_pos : ∀ i ∈ Finset.range n, 0 < seq i := fun i hi =>
    (hS_band (seq i) (hmaps i hi)).1
  have hseq_le_T : ∀ i ∈ Finset.range n, seq i ≤ T := fun i hi =>
    (hS_band (seq i) (hmaps i hi)).2.1
  let Ktop := ⌈T⌉₊
  have htK : T ≤ (Ktop : ℝ) := Nat.le_ceil T
  have hKtop : (-1 : ℝ) ≤ (Ktop : ℝ) := by linarith
  let ind : ℕ → ℝ → ℝ := fun i s => if s < seq i ∧ seq i ≤ s + 1 then 1 else 0
  let I_s : ℝ → Finset ℕ := fun s => (Finset.range n).filter (fun i => s < seq i ∧ seq i ≤ s + 1)
  let Z : ℕ → ℂ := fun p => ∑ k ∈ Finset.range R, Complex.exp (Complex.I * (seq (p + k) * L : ℝ))
  let E : ℝ → ℂ := fun s => ∑ i ∈ I_s s, Complex.exp (Complex.I * (seq i * L : ℝ))
  have hE_eq : ∀ s : ℝ,
      ‖E s‖ ^ 2 = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (ind i s * ind j s) * Real.cos ((seq i - seq j) * L) := by
    intro s
    have hE_rew : E s = ∑ i ∈ Finset.range n,
        (ind i s : ℂ) * Complex.exp (Complex.I * (seq i * L : ℝ)) := by
      dsimp only [E, I_s]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : s < seq i ∧ seq i ≤ s + 1 <;> simp [ind, h]
    rw [hE_rew]
    let f : ℕ → ℂ := fun i => (ind i s : ℂ) * Complex.exp (Complex.I * (seq i * L : ℝ))
    have hnorm : ‖∑ i ∈ Finset.range n, f i‖ ^ 2 =
        ((∑ i ∈ Finset.range n, f i) * star (∑ j ∈ Finset.range n, f j)).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hnorm, star_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconj : star (f j) = (ind j s : ℂ) * Complex.exp (-Complex.I * ((seq j * L : ℝ) : ℂ)) := by
      dsimp only [f]
      rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_I, Complex.conj_ofReal, neg_mul]
    rw [show f i * star (f j) = ((ind i s * ind j s : ℝ) : ℂ) *
        Complex.exp (((((seq i - seq j) * L : ℝ) : ℂ)) * Complex.I) by
      dsimp only [f]
      rw [hconj]
      calc ((ind i s : ℂ) * Complex.exp (Complex.I * ((seq i * L : ℝ) : ℂ))) *
            ((ind j s : ℂ) * Complex.exp (-Complex.I * ((seq j * L : ℝ) : ℂ)))
          = ((ind i s : ℂ) * (ind j s : ℂ)) *
              (Complex.exp (Complex.I * ((seq i * L : ℝ) : ℂ)) *
               Complex.exp (-Complex.I * ((seq j * L : ℝ) : ℂ))) := by ring
        _ = ((ind i s * ind j s : ℝ) : ℂ) *
              Complex.exp (((((seq i - seq j) * L : ℝ) : ℂ)) * Complex.I) := by
            rw [← Complex.exp_add, ← Complex.ofReal_mul]
            congr 1
            push_cast
            ring]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hE_eq_fn : (fun s : ℝ => ‖E s‖ ^ 2) = fun s : ℝ =>
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ((if s < seq i ∧ seq i ≤ s + 1 then (1 : ℝ) else 0) *
         (if s < seq j ∧ seq j ≤ s + 1 then (1 : ℝ) else 0)) *
        Real.cos ((seq i - seq j) * L) := funext fun s => hE_eq s
  have hE_int : IntervalIntegrable (fun s : ℝ => ‖E s‖ ^ 2) volume (-1) Ktop := by
    rw [hE_eq_fn]
    exact tent_band_E_integrable n seq L (-1) Ktop
  have hB_int : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      tri (seq i - seq j) * Real.cos ((seq i - seq j) * L)) =
      ∫ s in (-1 : ℝ)..(Ktop : ℝ), ‖E s‖ ^ 2 := by
    rw [hE_eq_fn]
    exact tent_band_integral_eq n seq hseq_pos hseq_le_T Ktop htK L
  rw [hB_int]
  have hI_card : ∀ s : ℝ, (I_s s).card ≤ 80 * Real.log Y := by
    intro s
    have hfib_I : ((I_s s).card : ℝ) = ∑ v ∈ S_band.filter (fun v => s < v ∧ v ≤ s + 1), (mult v : ℝ) := by
      have hmaps_s : ∀ i ∈ I_s s, seq i ∈ S_band.filter (fun v => s < v ∧ v ≤ s + 1) := by
        intro i hi
        have hi' := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hmaps i hi'.1, hi'.2⟩
      have hsum1 := Finset.sum_fiberwise_of_maps_to hmaps_s (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum1
      rw [← hsum1]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv_band : T / 2 < v ∧ v ≤ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      have hv_s : s < v ∧ v ≤ s + 1 := (Finset.mem_filter.mp hv).2
      have hfilt : (I_s s).filter (fun i => seq i = v) = (Finset.range n).filter (fun i => seq i = v) := by
        ext i; simp only [I_s, Finset.mem_filter]; constructor
        · intro h; exact ⟨h.1.1, h.2⟩
        · rintro ⟨hi, rfl⟩; exact ⟨⟨hi, hv_s⟩, rfl⟩
      rw [hfilt, hcnt v]
      simp [hv_band]
    rw [hfib_I]
    have h40 := unit_mult_sum_le hT S_band hS_band s
    have hlog_le : Real.log (2 * T) ≤ 2 * Real.log Y := by
      have hsq : 2 * T ≤ Y ^ 2 := by nlinarith
      have h := Real.log_le_log (by linarith) hsq
      rw [Real.log_pow] at h
      simpa using h
    linarith
  let P_all := (Finset.range n).filter (fun p => p + R ≤ n)
  let K_set : ℝ → ℕ → Finset ℕ := fun s r0 =>
    P_all.filter (fun p => Nat.mod p R = r0 ∧ s < seq p ∧ seq (p + R - 1) ≤ s + 1)
  have hpoint : ∀ s : ℝ, ∀ r0 ∈ Finset.range R,
      ‖E s‖ ^ 2 ≤ (160 * Real.log Y / (R : ℝ)) *
        (∑ p ∈ K_set s r0, ‖Z p‖ ^ 2) + 8 * (R : ℝ) ^ 2 := by
    intro s r0 hr0
    have hr0_lt : r0 < R := Finset.mem_range.mp hr0
    let Ks := K_set s r0
    let U_blocks := Ks.biUnion (fun p => Finset.Ico p (p + R))
    let Rem := I_s s \ U_blocks
    have hU_sub : U_blocks ⊆ I_s s := by
      intro i hi
      rw [Finset.mem_biUnion] at hi
      obtain ⟨p, hp, hip⟩ := hi
      have hp' := Finset.mem_filter.mp hp
      have hp_all := Finset.mem_filter.mp hp'.1
      have hip' := Finset.mem_Ico.mp hip
      have hin : i < n := lt_of_lt_of_le hip'.2 hp_all.2
      have hsp : s < seq p := hp'.2.2.1
      have hsp1 : seq (p + R - 1) ≤ s + 1 := hp'.2.2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin,
        lt_of_lt_of_le hsp (hmono p i hip'.1 hin),
        (hmono i (p + R - 1) (by omega) (by omega)).trans hsp1⟩
    have hsplit_E : E s = (∑ p ∈ Ks, Z p) + ∑ i ∈ Rem, Complex.exp (Complex.I * (seq i * L : ℝ)) := by
      have hIs_eq : I_s s = U_blocks ∪ Rem := (Finset.union_sdiff_of_subset hU_sub).symm
      have hdisj_UR : Disjoint U_blocks Rem := disjoint_sdiff_self_right
      dsimp only [E]
      rw [hIs_eq, Finset.sum_union hdisj_UR]
      congr 1
      dsimp only [U_blocks]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [Z]
        refine Finset.sum_bij (fun i _ => i - p) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨p + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          simp only [Finset.mem_Ico] at hi
          have heq : p + (i - p) = i := by omega
          rw [heq]
      · intro p1 hp1 p2 hp2 hne
        change Disjoint (Finset.Ico p1 (p1 + R)) (Finset.Ico p2 (p2 + R))
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have hp1' := (Finset.mem_filter.mp hp1).2.1
        have hp2' := (Finset.mem_filter.mp hp2).2.1
        change p1 % R = r0 at hp1'
        change p2 % R = r0 at hp2'
        simp only [Finset.mem_Ico] at hi1 hi2
        have hlt : p1 < p2 ∨ p2 < p1 := lt_or_gt_of_ne hne
        rcases hlt with h12 | h21
        · have h1 := Nat.div_add_mod p1 R
          have h2 := Nat.div_add_mod p2 R
          rw [hp1'] at h1; rw [hp2'] at h2
          have hq_pos : 0 < p2 / R - p1 / R := by
            by_contra! h0
            have hle : p2 / R ≤ p1 / R := by omega
            have : R * (p2 / R) ≤ R * (p1 / R) := Nat.mul_le_mul_left R hle
            omega
          have hsub : R * (p2 / R - p1 / R) = p2 - p1 := by
            rw [Nat.mul_sub]; omega
          have hRq : R ≤ R * (p2 / R - p1 / R) := Nat.le_mul_of_pos_right R hq_pos
          omega
        · have h1 := Nat.div_add_mod p1 R
          have h2 := Nat.div_add_mod p2 R
          rw [hp1'] at h1; rw [hp2'] at h2
          have hq_pos : 0 < p1 / R - p2 / R := by
            by_contra! h0
            have hle : p1 / R ≤ p2 / R := by omega
            have : R * (p1 / R) ≤ R * (p2 / R) := Nat.mul_le_mul_left R hle
            omega
          have hsub : R * (p1 / R - p2 / R) = p1 - p2 := by
            rw [Nat.mul_sub]; omega
          have hRq : R ≤ R * (p1 / R - p2 / R) := Nat.le_mul_of_pos_right R hq_pos
          omega
    have hK_card : (Ks.card : ℝ) ≤ 80 * Real.log Y / (R : ℝ) := by
      have hcard_U : U_blocks.card = Ks.card * R := by
        dsimp only [U_blocks]
        rw [Finset.card_biUnion]
        · have hcard_p : ∀ p ∈ Ks, (Finset.Ico p (p + R)).card = R := fun p _ => by
            rw [Nat.card_Ico]; omega
          rw [Finset.sum_congr rfl hcard_p, Finset.sum_const, smul_eq_mul]
        · intro p1 hp1 p2 hp2 hne
          change Disjoint (Finset.Ico p1 (p1 + R)) (Finset.Ico p2 (p2 + R))
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          have hp1' := (Finset.mem_filter.mp hp1).2.1
          have hp2' := (Finset.mem_filter.mp hp2).2.1
          change p1 % R = r0 at hp1'
          change p2 % R = r0 at hp2'
          simp only [Finset.mem_Ico] at hi1 hi2
          rcases lt_or_gt_of_ne hne with h12 | h21
          · have h1 := Nat.div_add_mod p1 R
            have h2 := Nat.div_add_mod p2 R
            rw [hp1'] at h1; rw [hp2'] at h2
            have hq_pos : 0 < p2 / R - p1 / R := by
              by_contra! h0
              have hle : p2 / R ≤ p1 / R := by omega
              have : R * (p2 / R) ≤ R * (p1 / R) := Nat.mul_le_mul_left R hle
              omega
            have hsub : R * (p2 / R - p1 / R) = p2 - p1 := by
              rw [Nat.mul_sub]; omega
            have hRq : R ≤ R * (p2 / R - p1 / R) := Nat.le_mul_of_pos_right R hq_pos
            omega
          · have h1 := Nat.div_add_mod p1 R
            have h2 := Nat.div_add_mod p2 R
            rw [hp1'] at h1; rw [hp2'] at h2
            have hq_pos : 0 < p1 / R - p2 / R := by
              by_contra! h0
              have hle : p1 / R ≤ p2 / R := by omega
              have : R * (p1 / R) ≤ R * (p2 / R) := Nat.mul_le_mul_left R hle
              omega
            have hsub : R * (p1 / R - p2 / R) = p1 - p2 := by
              rw [Nat.mul_sub]; omega
            have hRq : R ≤ R * (p1 / R - p2 / R) := Nat.le_mul_of_pos_right R hq_pos
            omega
      have hcard_le : (Ks.card * R : ℕ) ≤ (I_s s).card := by
        rw [← hcard_U]
        exact Finset.card_le_card hU_sub
      have hcard_real : (Ks.card : ℝ) * (R : ℝ) ≤ 80 * Real.log Y :=
        le_trans (by exact_mod_cast hcard_le) (hI_card s)
      exact (le_div_iff₀ (by positivity)).mpr hcard_real
    have hRem_card : Rem.card ≤ 2 * R := by
      by_cases hIs : (I_s s).Nonempty
      · let a := (I_s s).min' hIs
        let b := (I_s s).max' hIs + 1
        have ha_mem : a ∈ I_s s := Finset.min'_mem _ hIs
        have hb_mem : (I_s s).max' hIs ∈ I_s s := Finset.max'_mem _ hIs
        have hb_le_n : b ≤ n := by
          have h := Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1
          omega
        have hRem_sub : Rem ⊆ Finset.Ico a (a + R) ∪ Finset.Ico (b - R) b := by
          intro i hi
          have hi_sdiff := Finset.mem_sdiff.mp hi
          have hi_Is := hi_sdiff.1
          have ha_le_i : a ≤ i := Finset.min'_le _ i hi_Is
          have hi_lt_b : i < b := Nat.lt_succ_of_le (Finset.le_max' _ i hi_Is)
          rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
          by_contra! hnot
          have hai : a + R ≤ i := by omega
          have hib : i + R ≤ b := by omega
          have hr0_le_i : r0 ≤ i := by omega
          let k := (i - r0) / R
          let p := k * R + r0
          have hp_mod : Nat.mod p R = r0 := by
            dsimp only [p]
            change (k * R + r0) % R = r0
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
            exact Nat.mod_eq_of_lt hr0_lt
          have hp_le_i : p ≤ i := by
            dsimp only [p, k]
            have hdiv := Nat.div_add_mod (i - r0) R
            rw [mul_comm] at hdiv
            omega
          have hi_lt_pR : i < p + R := by
            dsimp only [p, k]
            have hdiv := Nat.div_add_mod (i - r0) R
            have hmod := Nat.mod_lt (i - r0) hR
            rw [mul_comm] at hdiv
            omega
          have ha_le_p : a ≤ p := by omega
          have hpR_le_b : p + R ≤ b := by omega
          have hpR_le_n : p + R ≤ n := hpR_le_b.trans hb_le_n
          have hp_Ks : p ∈ Ks := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpR_le_n⟩,
              hp_mod, ?_, ?_⟩
            · have ha_cond := (Finset.mem_filter.mp ha_mem).2.1
              exact lt_of_lt_of_le ha_cond (hmono a p ha_le_p (by omega))
            · have hb_cond := (Finset.mem_filter.mp hb_mem).2.2
              have hle_max : p + R - 1 ≤ (I_s s).max' hIs := by omega
              exact (hmono (p + R - 1) ((I_s s).max' hIs) hle_max
                (Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1)).trans hb_cond
          apply hi_sdiff.2
          exact Finset.mem_biUnion.mpr ⟨p, hp_Ks, Finset.mem_Ico.mpr ⟨hp_le_i, hi_lt_pR⟩⟩
        calc Rem.card ≤ (Finset.Ico a (a + R) ∪ Finset.Ico (b - R) b).card := Finset.card_le_card hRem_sub
          _ ≤ (Finset.Ico a (a + R)).card + (Finset.Ico (b - R) b).card := Finset.card_union_le _ _
          _ ≤ R + R := by simp only [Nat.card_Ico]; omega
          _ = 2 * R := by ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hIs
        have hRem0 : Rem = ∅ := by dsimp only [Rem]; rw [hIs, Finset.empty_sdiff]
        rw [hRem0, Finset.card_empty]
        omega
    have hcs1 : ‖∑ p ∈ Ks, Z p‖ ^ 2 ≤ (Ks.card : ℝ) * ∑ p ∈ Ks, ‖Z p‖ ^ 2 := by
      have h1 : ‖∑ p ∈ Ks, Z p‖ ≤ ∑ p ∈ Ks, ‖Z p‖ := norm_sum_le _ _
      have h2 : ‖∑ p ∈ Ks, Z p‖ ^ 2 ≤ (∑ p ∈ Ks, ‖Z p‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact h2.trans (sq_sum_le_card_mul_sum_sq)
    have hcs2 : ‖∑ i ∈ Rem, Complex.exp (Complex.I * (seq i * L : ℝ))‖ ^ 2 ≤ 4 * (R : ℝ) ^ 2 := by
      have h1 : ‖∑ i ∈ Rem, Complex.exp (Complex.I * (seq i * L : ℝ))‖ ≤
          ∑ i ∈ Rem, ‖Complex.exp (Complex.I * (seq i * L : ℝ))‖ := norm_sum_le _ _
      have h2 : (∑ i ∈ Rem, ‖Complex.exp (Complex.I * (seq i * L : ℝ))‖) = (Rem.card : ℝ) := by
        have hunit : ∀ i ∈ Rem, ‖Complex.exp (Complex.I * (seq i * L : ℝ))‖ = 1 := fun i _ => by
          rw [show Complex.I * ((seq i * L : ℝ) : ℂ) = ((seq i * L : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [Finset.sum_congr rfl hunit, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h3 : ‖∑ i ∈ Rem, Complex.exp (Complex.I * (seq i * L : ℝ))‖ ^ 2 ≤ (Rem.card : ℝ) ^ 2 := by
        rw [← h2]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h4 : (Rem.card : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hRem_card
      nlinarith
    have hadd_sq : ‖E s‖ ^ 2 ≤ 2 * ‖∑ p ∈ Ks, Z p‖ ^ 2 +
        2 * ‖∑ i ∈ Rem, Complex.exp (Complex.I * (seq i * L : ℝ))‖ ^ 2 := by
      rw [hsplit_E]
      have htri : ‖(∑ p ∈ Ks, Z p) + ∑ i ∈ Rem, Complex.exp (Complex.I * (seq i * L : ℝ))‖ ≤
          ‖∑ p ∈ Ks, Z p‖ + ‖∑ i ∈ Rem, Complex.exp (Complex.I * (seq i * L : ℝ))‖ := norm_add_le _ _
      have hsq : ‖(∑ p ∈ Ks, Z p) + ∑ i ∈ Rem, Complex.exp (Complex.I * (seq i * L : ℝ))‖ ^ 2 ≤
          (‖∑ p ∈ Ks, Z p‖ + ‖∑ i ∈ Rem, Complex.exp (Complex.I * (seq i * L : ℝ))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖∑ p ∈ Ks, Z p‖ - ‖∑ i ∈ Rem, Complex.exp (Complex.I * (seq i * L : ℝ))‖)]
    have hsum_Z_nn : 0 ≤ ∑ p ∈ Ks, ‖Z p‖ ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    have hmul_K : 2 * ((Ks.card : ℝ) * ∑ p ∈ Ks, ‖Z p‖ ^ 2) ≤
        (160 * Real.log Y / (R : ℝ)) * ∑ p ∈ Ks, ‖Z p‖ ^ 2 := by
      have h2K : 2 * (Ks.card : ℝ) ≤ 160 * Real.log Y / (R : ℝ) := by
        calc 2 * (Ks.card : ℝ) ≤ 2 * (80 * Real.log Y / (R : ℝ)) := by linarith [hK_card]
          _ = 160 * Real.log Y / (R : ℝ) := by ring
      calc 2 * ((Ks.card : ℝ) * ∑ p ∈ Ks, ‖Z p‖ ^ 2)
          = (2 * (Ks.card : ℝ)) * ∑ p ∈ Ks, ‖Z p‖ ^ 2 := by ring
        _ ≤ (160 * Real.log Y / (R : ℝ)) * ∑ p ∈ Ks, ‖Z p‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h2K hsum_Z_nn
    linarith
  have h_int_r0 : ∀ r0 ∈ Finset.range R,
      (∫ s in (-1 : ℝ)..(Ktop : ℝ), ‖E s‖ ^ 2) ≤
      (160 * Real.log Y / (R : ℝ)) * (∑ p ∈ P_all.filter (fun p => Nat.mod p R = r0), ‖Z p‖ ^ 2) +
      8 * (R : ℝ) ^ 2 * ((Ktop : ℝ) + 1) := by
    intro r0 hr0
    let Pr := P_all.filter (fun p => Nat.mod p R = r0)
    have hbound_s : ∀ s : ℝ, ‖E s‖ ^ 2 ≤ (160 * Real.log Y / (R : ℝ)) *
        (∑ p ∈ Pr, if s < seq p ∧ seq (p + R - 1) ≤ s + 1 then ‖Z p‖ ^ 2 else 0) +
        8 * (R : ℝ) ^ 2 := by
      intro s
      have hp := hpoint s r0 hr0
      have hK_eq : (∑ p ∈ K_set s r0, ‖Z p‖ ^ 2) =
          ∑ p ∈ Pr, if s < seq p ∧ seq (p + R - 1) ≤ s + 1 then ‖Z p‖ ^ 2 else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext p; simp only [K_set, Pr, Finset.mem_filter]; tauto
      rw [hK_eq] at hp
      exact hp
    let g_term : ℕ → ℝ → ℝ := fun p s =>
      if s < seq p ∧ seq (p + R - 1) ≤ s + 1 then ‖Z p‖ ^ 2 else 0
    have hg_int : ∀ p ∈ Pr, IntervalIntegrable (g_term p) volume (-1) Ktop := fun p _ => by
      have hrew : g_term p = Set.indicator (Set.Ico (seq (p + R - 1) - 1) (seq p)) (fun _ => ‖Z p‖ ^ 2) := by
        ext s
        by_cases h : s < seq p ∧ seq (p + R - 1) ≤ s + 1
        · have hm : s ∈ Set.Ico (seq (p + R - 1) - 1) (seq p) := ⟨by linarith, h.1⟩
          simp [g_term, h, hm]
        · have hm : s ∉ Set.Ico (seq (p + R - 1) - 1) (seq p) := by
            rw [Set.mem_Ico]; intro h'; apply h; exact ⟨h'.2, by linarith⟩
          simp [g_term, h, hm]
      rw [hrew]
      have hconst : IntegrableOn (fun _ : ℝ => ‖Z p‖ ^ 2)
          (Set.Ico (seq (p + R - 1) - 1) (seq p)) volume :=
        integrableOn_const (hs := measure_Ico_lt_top.ne)
      exact (hconst.integrable_indicator measurableSet_Ico).integrableOn.intervalIntegrable
    have hg_sum_int : IntervalIntegrable (fun s : ℝ => ∑ p ∈ Pr, g_term p s) volume (-1) Ktop := by
      have hfun : (fun s : ℝ => ∑ p ∈ Pr, g_term p s) = ∑ p ∈ Pr, g_term p := by
        ext s; simp only [Finset.sum_apply]
      rw [hfun]
      exact IntervalIntegrable.sum Pr hg_int
    have hRHS_int : IntervalIntegrable (fun s : ℝ =>
        (160 * Real.log Y / (R : ℝ)) * (∑ p ∈ Pr, g_term p s) + 8 * (R : ℝ) ^ 2) volume (-1) Ktop :=
      (hg_sum_int.const_mul _).add intervalIntegrable_const
    have hint_mono := intervalIntegral.integral_mono_on hKtop hE_int hRHS_int
      (fun s _ => hbound_s s)
    rw [intervalIntegral.integral_add (hg_sum_int.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum hg_int,
      intervalIntegral.integral_const, smul_eq_mul] at hint_mono
    have hg_le : ∀ p ∈ Pr, (∫ s in (-1 : ℝ)..(Ktop : ℝ), g_term p s) ≤ ‖Z p‖ ^ 2 := by
      intro p hp
      have hp_all := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      have hp_n : p < n := Finset.mem_range.mp hp_all.1
      have hpR_n : p + R ≤ n := hp_all.2
      have hle_ind : ∀ s : ℝ, g_term p s ≤
          ‖Z p‖ ^ 2 * ((if s < seq p ∧ seq p ≤ s + 1 then (1 : ℝ) else 0) *
            (if s < seq p ∧ seq p ≤ s + 1 then (1 : ℝ) else 0)) := by
        intro s
        have hmono_p : seq p ≤ seq (p + R - 1) := hmono p (p + R - 1) (by omega) (by omega)
        by_cases h : s < seq p ∧ seq (p + R - 1) ≤ s + 1
        · have h1 : s < seq p ∧ seq p ≤ s + 1 := ⟨h.1, hmono_p.trans h.2⟩
          simp [g_term, h, h1]
        · simp only [g_term, h, ↓reduceIte]
          split_ifs <;> positivity
      have hi1 := intervalIntegral.integral_mono_on hKtop (hg_int p hp)
        (ind_intervalIntegrable (seq p) (seq p) (‖Z p‖ ^ 2) (-1) Ktop) (fun s _ => hle_ind s)
      rw [intervalIntegral.integral_const_mul,
        ind_interval_integral (hseq_pos p (Finset.mem_range.mpr hp_n))
          ((hseq_le_T p (Finset.mem_range.mpr hp_n)).trans htK)
          (hseq_pos p (Finset.mem_range.mpr hp_n))
          ((hseq_le_T p (Finset.mem_range.mpr hp_n)).trans htK)] at hi1
      have htri0 : tri (seq p - seq p) = 1 := by simp [tri]
      rw [htri0, mul_one] at hi1
      exact hi1
    have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
    have hsum_g : (∑ p ∈ Pr, ∫ s in (-1 : ℝ)..(Ktop : ℝ), g_term p s) ≤ ∑ p ∈ Pr, ‖Z p‖ ^ 2 :=
      Finset.sum_le_sum hg_le
    have h160 : 0 ≤ 160 * Real.log Y / (R : ℝ) := by positivity
    calc ∫ s in (-1 : ℝ)..(Ktop : ℝ), ‖E s‖ ^ 2
        ≤ (160 * Real.log Y / (R : ℝ)) * (∑ p ∈ Pr, ∫ s in (-1 : ℝ)..(Ktop : ℝ), g_term p s) +
            ((Ktop : ℝ) - -1) * (8 * (R : ℝ) ^ 2) := hint_mono
      _ ≤ (160 * Real.log Y / (R : ℝ)) * (∑ p ∈ Pr, ‖Z p‖ ^ 2) +
            8 * (R : ℝ) ^ 2 * ((Ktop : ℝ) + 1) := by
          have := mul_le_mul_of_nonneg_left hsum_g h160
          linarith
  have hsum_r0 : (R : ℝ) * (∫ s in (-1 : ℝ)..(Ktop : ℝ), ‖E s‖ ^ 2) ≤
      (160 * Real.log Y / (R : ℝ)) * (∑ p ∈ P_all, ‖Z p‖ ^ 2) +
      (R : ℝ) * (8 * (R : ℝ) ^ 2 * ((Ktop : ℝ) + 1)) := by
    have hlhs : (∑ _r0 ∈ Finset.range R, ∫ s in (-1 : ℝ)..(Ktop : ℝ), ‖E s‖ ^ 2) =
        (R : ℝ) * (∫ s in (-1 : ℝ)..(Ktop : ℝ), ‖E s‖ ^ 2) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpart : (∑ r0 ∈ Finset.range R, ∑ p ∈ P_all.filter (fun p => Nat.mod p R = r0), ‖Z p‖ ^ 2) =
        ∑ p ∈ P_all, ‖Z p‖ ^ 2 := by
      have hrew : (∑ r0 ∈ Finset.range R, ∑ p ∈ P_all.filter (fun p => Nat.mod p R = r0), ‖Z p‖ ^ 2) =
          ∑ r0 ∈ Finset.range R, ∑ p ∈ P_all.filter (fun p => p % R = r0), ‖Z p‖ ^ 2 := by
        refine Finset.sum_congr rfl fun r0 _ => ?_
        congr 1
      rw [hrew]
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range R)
        (fun p _ => Finset.mem_range.mpr (Nat.mod_lt p hR)) (fun p => ‖Z p‖ ^ 2)]
    calc (R : ℝ) * (∫ s in (-1 : ℝ)..(Ktop : ℝ), ‖E s‖ ^ 2)
        = ∑ r0 ∈ Finset.range R, ∫ s in (-1 : ℝ)..(Ktop : ℝ), ‖E s‖ ^ 2 := hlhs.symm
      _ ≤ ∑ r0 ∈ Finset.range R,
            ((160 * Real.log Y / (R : ℝ)) * (∑ p ∈ P_all.filter (fun p => Nat.mod p R = r0), ‖Z p‖ ^ 2) +
              8 * (R : ℝ) ^ 2 * ((Ktop : ℝ) + 1)) := Finset.sum_le_sum h_int_r0
      _ = (160 * Real.log Y / (R : ℝ)) *
            (∑ r0 ∈ Finset.range R, ∑ p ∈ P_all.filter (fun p => Nat.mod p R = r0), ‖Z p‖ ^ 2) +
            (R : ℝ) * (8 * (R : ℝ) ^ 2 * ((Ktop : ℝ) + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = _ := by rw [hpart]
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hdiv := div_le_div_of_nonneg_right hsum_r0 hR_pos.le
  rw [mul_div_cancel_left₀ _ hR_pos.ne'] at hdiv
  calc ∫ s in (-1 : ℝ)..(Ktop : ℝ), ‖E s‖ ^ 2
      ≤ ((160 * Real.log Y / (R : ℝ)) * (∑ p ∈ P_all, ‖Z p‖ ^ 2) +
          (R : ℝ) * (8 * (R : ℝ) ^ 2 * ((Ktop : ℝ) + 1))) / (R : ℝ) := hdiv
    _ = (160 * Real.log Y / (R : ℝ)) * ((1 / (R : ℝ)) * ∑ p ∈ P_all, ‖Z p‖ ^ 2) +
          8 * (R : ℝ) ^ 2 * ((Ktop : ℝ) + 1) := by field_simp [hR_pos.ne']

lemma fejer_cos_bound (n : ℕ) (seq : ℕ → ℝ) (L : ℝ) (R : ℕ) (hR : 1 ≤ R) :
    (1 / (R : ℝ)) * (∑ p ∈ (Finset.range n).filter (fun p => p + R ≤ n),
      ‖∑ k ∈ Finset.range R, Complex.exp (Complex.I * (seq (p + k) * L : ℝ))‖ ^ 2) ≤
    (n : ℝ) + 2 * ∑ r ∈ Finset.Icc 1 (R - 1), (1 - (r : ℝ) / (R : ℝ)) *
      (∑ i ∈ Finset.range (n - r), Real.cos ((seq (i + r) - seq i) * L)) + 4 * (R : ℝ) ^ 2 := by
  let P := (Finset.range n).filter (fun p => p + R ≤ n)
  have hP_card : (P.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hZ_eq : ∀ p : ℕ,
      ‖∑ k ∈ Finset.range R, Complex.exp (Complex.I * (seq (p + k) * L : ℝ))‖ ^ 2 =
      (R : ℝ) + 2 * ∑ r ∈ Finset.Icc 1 (R - 1), ∑ k ∈ Finset.range (R - r),
        Real.cos ((seq (p + k + r) - seq (p + k)) * L) := by
    intro p
    rw [norm_sq_exp_sum_eq_list (Finset.range R) (fun k => seq (p + k)) L]
    rw [sum_range_sq_decomp R (fun k1 k2 => Real.cos ((seq (p + k1) - seq (p + k2)) * L))
      (fun k => by simp) (fun a b => by rw [← Real.cos_neg]; congr 1; ring)]
    have hrw : (∑ r ∈ Finset.Icc 1 (R - 1), ∑ k ∈ Finset.range (R - r),
          Real.cos ((seq (p + (k + r)) - seq (p + k)) * L)) =
        ∑ r ∈ Finset.Icc 1 (R - 1), ∑ k ∈ Finset.range (R - r),
          Real.cos ((seq (p + k + r) - seq (p + k)) * L) :=
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by
        have hidx : p + (k + r) = p + k + r := by omega
        rw [hidx]
    rw [hrw]
  have hsum_P : (∑ p ∈ P, ‖∑ k ∈ Finset.range R, Complex.exp (Complex.I * (seq (p + k) * L : ℝ))‖ ^ 2) =
      (P.card : ℝ) * (R : ℝ) + 2 * ∑ r ∈ Finset.Icc 1 (R - 1), ∑ k ∈ Finset.range (R - r),
        ∑ p ∈ P, Real.cos ((seq (p + k + r) - seq (p + k)) * L) := by
    simp_rw [hZ_eq]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hsw : (∑ p ∈ P, ∑ r ∈ Finset.Icc 1 (R - 1), ∑ k ∈ Finset.range (R - r),
          Real.cos ((seq (p + k + r) - seq (p + k)) * L)) =
        ∑ r ∈ Finset.Icc 1 (R - 1), ∑ k ∈ Finset.range (R - r), ∑ p ∈ P,
          Real.cos ((seq (p + k + r) - seq (p + k)) * L) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    rw [hsw]
  have hshift_err : ∀ r ∈ Finset.Icc 1 (R - 1), ∀ k ∈ Finset.range (R - r),
      |(∑ p ∈ P, Real.cos ((seq (p + k + r) - seq (p + k)) * L)) -
        (∑ i ∈ Finset.range (n - r), Real.cos ((seq (i + r) - seq i) * L))| ≤ 2 * (R : ℝ) := by
    intro r hr k hk
    have hr1 := (Finset.mem_Icc.mp hr).1
    have hr2 := (Finset.mem_Icc.mp hr).2
    have hk' := Finset.mem_range.mp hk
    let g : ℕ → ℝ := fun i => Real.cos ((seq (i + r) - seq i) * L)
    have hP_im : (∑ p ∈ P, Real.cos ((seq (p + k + r) - seq (p + k)) * L)) =
        ∑ i ∈ P.image (· + k), g i := by
      symm
      rw [Finset.sum_image (fun a _ b _ hab => by omega)]
    have him_sub : P.image (· + k) ⊆ Finset.range (n - r) := by
      intro i hi
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      have hpR := (Finset.mem_filter.mp hp).2
      exact Finset.mem_range.mpr (by omega)
    have hsdiff_sub : Finset.range (n - r) \ P.image (· + k) ⊆
        Finset.range R ∪ Finset.Ico (n - R) n := by
      intro i hi
      have hi' := Finset.mem_sdiff.mp hi
      have hir := Finset.mem_range.mp hi'.1
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      by_contra! hnot
      have hiR : R ≤ i := hnot.1
      have hi_nR' : i + R ≤ n := by
        by_cases h : n - R ≤ i
        · have := hnot.2 h; omega
        · omega
      apply hi'.2
      refine Finset.mem_image.mpr ⟨i - k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    have hcard_sdiff : (Finset.range (n - r) \ P.image (· + k)).card ≤ 2 * R := by
      calc (Finset.range (n - r) \ P.image (· + k)).card
          ≤ (Finset.range R ∪ Finset.Ico (n - R) n).card := Finset.card_le_card hsdiff_sub
        _ ≤ (Finset.range R).card + (Finset.Ico (n - R) n).card := Finset.card_union_le _ _
        _ ≤ R + R := by simp only [Finset.card_range, Nat.card_Ico]; omega
        _ = 2 * R := by ring
    have hdiff_eq : (∑ i ∈ Finset.range (n - r), g i) - (∑ i ∈ P.image (· + k), g i) =
        ∑ i ∈ Finset.range (n - r) \ P.image (· + k), g i := by
      rw [← Finset.sum_sdiff him_sub]; ring
    rw [hP_im, abs_sub_comm, hdiff_eq]
    calc |∑ i ∈ Finset.range (n - r) \ P.image (· + k), g i|
        ≤ ∑ i ∈ Finset.range (n - r) \ P.image (· + k), |g i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (n - r) \ P.image (· + k), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Real.abs_cos_le_one _
      _ = ((Finset.range (n - r) \ P.image (· + k)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 2 * (R : ℝ) := by exact_mod_cast hcard_sdiff
  have hr_sum_le : ∀ r ∈ Finset.Icc 1 (R - 1),
      (∑ k ∈ Finset.range (R - r), ∑ p ∈ P, Real.cos ((seq (p + k + r) - seq (p + k)) * L)) ≤
      ((R - r : ℕ) : ℝ) * (∑ i ∈ Finset.range (n - r), Real.cos ((seq (i + r) - seq i) * L)) +
      2 * (R : ℝ) ^ 2 := by
    intro r hr
    let target := ∑ i ∈ Finset.range (n - r), Real.cos ((seq (i + r) - seq i) * L)
    have h1 : ∀ k ∈ Finset.range (R - r),
        (∑ p ∈ P, Real.cos ((seq (p + k + r) - seq (p + k)) * L)) ≤ target + 2 * (R : ℝ) := fun k hk => by
      linarith [(abs_le.mp (hshift_err r hr k hk)).2]
    have h2 : (∑ k ∈ Finset.range (R - r), ∑ p ∈ P, Real.cos ((seq (p + k + r) - seq (p + k)) * L)) ≤
        ((R - r : ℕ) : ℝ) * (target + 2 * (R : ℝ)) := by
      calc _ ≤ ∑ _k ∈ Finset.range (R - r), (target + 2 * (R : ℝ)) := Finset.sum_le_sum h1
        _ = ((R - r : ℕ) : ℝ) * (target + 2 * (R : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hRr_le : ((R - r : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.sub_le R r
    nlinarith
  have hIcc_card : ((Finset.Icc 1 (R - 1)).card : ℝ) ≤ (R : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : R - 1 + 1 - 1 ≤ R)
  have hsum_all : (∑ r ∈ Finset.Icc 1 (R - 1), ∑ k ∈ Finset.range (R - r),
      ∑ p ∈ P, Real.cos ((seq (p + k + r) - seq (p + k)) * L)) ≤
      (∑ r ∈ Finset.Icc 1 (R - 1), ((R - r : ℕ) : ℝ) *
        (∑ i ∈ Finset.range (n - r), Real.cos ((seq (i + r) - seq i) * L))) +
      2 * (R : ℝ) ^ 3 := by
    calc _ ≤ ∑ r ∈ Finset.Icc 1 (R - 1),
          (((R - r : ℕ) : ℝ) * (∑ i ∈ Finset.range (n - r), Real.cos ((seq (i + r) - seq i) * L)) +
            2 * (R : ℝ) ^ 2) := Finset.sum_le_sum hr_sum_le
      _ = (∑ r ∈ Finset.Icc 1 (R - 1), ((R - r : ℕ) : ℝ) *
            (∑ i ∈ Finset.range (n - r), Real.cos ((seq (i + r) - seq i) * L))) +
            ((Finset.Icc 1 (R - 1)).card : ℝ) * (2 * (R : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have h1 : ((Finset.Icc 1 (R - 1)).card : ℝ) * (2 * (R : ℝ) ^ 2) ≤ (R : ℝ) * (2 * (R : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hIcc_card (by positivity)
          linarith
  rw [hsum_P]
  have hdiv : ((P.card : ℝ) * (R : ℝ) + 2 * ∑ r ∈ Finset.Icc 1 (R - 1), ∑ k ∈ Finset.range (R - r),
      ∑ p ∈ P, Real.cos ((seq (p + k + r) - seq (p + k)) * L)) / (R : ℝ) ≤
      ((n : ℝ) * (R : ℝ) + 2 * ((∑ r ∈ Finset.Icc 1 (R - 1), ((R - r : ℕ) : ℝ) *
        (∑ i ∈ Finset.range (n - r), Real.cos ((seq (i + r) - seq i) * L))) + 2 * (R : ℝ) ^ 3)) / (R : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hR_pos.le
    have hP' : (P.card : ℝ) * (R : ℝ) ≤ (n : ℝ) * (R : ℝ) :=
      mul_le_mul_of_nonneg_right hP_card hR_pos.le
    linarith
  have heq_lhs : (1 / (R : ℝ)) * ((P.card : ℝ) * (R : ℝ) + 2 * ∑ r ∈ Finset.Icc 1 (R - 1), ∑ k ∈ Finset.range (R - r),
      ∑ p ∈ P, Real.cos ((seq (p + k + r) - seq (p + k)) * L)) =
      ((P.card : ℝ) * (R : ℝ) + 2 * ∑ r ∈ Finset.Icc 1 (R - 1), ∑ k ∈ Finset.range (R - r),
        ∑ p ∈ P, Real.cos ((seq (p + k + r) - seq (p + k)) * L)) / (R : ℝ) := by ring
  have heq_rhs : ((n : ℝ) * (R : ℝ) + 2 * ((∑ r ∈ Finset.Icc 1 (R - 1), ((R - r : ℕ) : ℝ) *
      (∑ i ∈ Finset.range (n - r), Real.cos ((seq (i + r) - seq i) * L))) + 2 * (R : ℝ) ^ 3)) / (R : ℝ) =
      (n : ℝ) + 2 * ∑ r ∈ Finset.Icc 1 (R - 1), (1 - (r : ℝ) / (R : ℝ)) *
        (∑ i ∈ Finset.range (n - r), Real.cos ((seq (i + r) - seq i) * L)) + 4 * (R : ℝ) ^ 2 := by
    have hterm : ∀ r ∈ Finset.Icc 1 (R - 1),
        (((R - r : ℕ) : ℝ) * (∑ i ∈ Finset.range (n - r), Real.cos ((seq (i + r) - seq i) * L))) / (R : ℝ) =
        (1 - (r : ℝ) / (R : ℝ)) * (∑ i ∈ Finset.range (n - r), Real.cos ((seq (i + r) - seq i) * L)) := by
      intro r hr
      have hrle : r ≤ R := (Finset.mem_Icc.mp hr).2.trans (Nat.sub_le R 1)
      let Sr := ∑ i ∈ Finset.range (n - r), Real.cos ((seq (i + r) - seq i) * L)
      change ((R - r : ℕ) : ℝ) * Sr / (R : ℝ) = (1 - (r : ℝ) / (R : ℝ)) * Sr
      rw [Nat.cast_sub hrle]
      field_simp [hR_pos.ne']
    rw [add_div, mul_div_assoc, div_self hR_pos.ne', mul_one]
    let SumR := ∑ r ∈ Finset.Icc 1 (R - 1), ((R - r : ℕ) : ℝ) *
      ∑ i ∈ Finset.range (n - r), Real.cos ((seq (i + r) - seq i) * L)
    have hsplit2 : (2 * (SumR + 2 * (R : ℝ) ^ 3)) / (R : ℝ) =
        2 * (SumR / (R : ℝ)) + 4 * (R : ℝ) ^ 2 := by
      field_simp [hR_pos.ne']; ring
    rw [hsplit2]
    have hsumR_div : SumR / (R : ℝ) =
        ∑ r ∈ Finset.Icc 1 (R - 1), (1 - (r : ℝ) / (R : ℝ)) *
          (∑ i ∈ Finset.range (n - r), Real.cos ((seq (i + r) - seq i) * L)) := by
      dsimp only [SumR]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl hterm
    rw [hsumR_div]
    ring
  rw [heq_lhs]
  exact hdiv.trans_eq heq_rhs

lemma Qsum_tri_nonneg (S : Finset ℝ) (s : ℝ) : 0 ≤ Qsum S tri s := by
  obtain ⟨_, _, h⟩ := pc08_bound_exists
  rw [Qsum_eq_Pc08]
  exact (h S.card (fun i => (S.equivFin.symm i : ℝ))
    (fun i => (mult (S.equivFin.symm i : ℝ) : ℝ)) s).1

lemma tent_band_sum_le_of_hyp {Y : ℝ} (hY : 16 ≤ Y) {R : ℕ} (hR : 1 ≤ R)
    {η : ℝ} (_hη : 0 < η) (Γ : Finset ℝ) (hΓ : full (Set.Ioc 0 Y) Γ)
    (n : ℕ → ℕ) (seq : ℕ → ℕ → ℝ)
    (h_ord : ∀ j ∈ (Finset.range (⌊Real.logb 2 Y⌋₊ + 1)).filter (fun j : ℕ =>
        Real.exp ((Real.log Y) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < Y),
      (∀ a b : ℕ, a ≤ b → b < n j → seq j a ≤ seq j b) ∧
      (∀ v : ℝ, ((Finset.range (n j)).filter (fun i => seq j i = v)).card =
        if (2 : ℝ) ^ j / 2 < v ∧ v ≤ (2 : ℝ) ^ j then mult v else 0))
    (h_hyp : (∑ r ∈ Finset.Icc 1 R,
      |∑ j ∈ (Finset.range (⌊Real.logb 2 Y⌋₊ + 1)).filter (fun j : ℕ =>
          Real.exp ((Real.log Y) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < Y),
        (∑ i ∈ Finset.range (n j - r), Real.cos ((seq j (i + r) - seq j i) * Real.log Y)) /
          (2 : ℝ) ^ j|) ≤ η * (R : ℝ) * (Real.log Y) ^ 2) :
    (∑ j ∈ (Finset.range (⌊Real.logb 2 Y⌋₊ + 1)).filter (fun j : ℕ =>
        Real.exp ((Real.log Y) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < Y),
      Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
        (2 : ℝ) ^ j) ≤
      (320 * η + 24000 / (R : ℝ)) * (Real.log Y) ^ 3 +
      (1920 * (R : ℝ) + 72 * (R : ℝ) ^ 2) * (Real.log Y) ^ 2 := by
  let M_Y := (Finset.range (⌊Real.logb 2 Y⌋₊ + 1)).filter (fun j : ℕ =>
    Real.exp ((Real.log Y) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < Y)
  have hY2 : (2 : ℝ) ≤ Y := by linarith
  have hL : 2 ≤ Real.log Y := by
    have h16 : Real.exp 2 ≤ Y := by
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have he := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr h16
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hM_card : (M_Y.card : ℝ) ≤ 3 * Real.log Y := M_card_le Y hY
  let A : ℕ → ℝ := fun j => (1 / (R : ℝ)) *
    ∑ p ∈ (Finset.range (n j)).filter (fun p => p + R ≤ n j),
      ‖∑ k ∈ Finset.range R, Complex.exp (Complex.I * (seq j (p + k) * Real.log Y : ℝ))‖ ^ 2
  let C : ℕ → ℕ → ℝ := fun r j =>
    ∑ i ∈ Finset.range (n j - r), Real.cos ((seq j (i + r) - seq j i) * Real.log Y)
  have hj_prop : ∀ j ∈ M_Y, (1 : ℝ) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < Y := fun j hj => by
    have hmem := (Finset.mem_filter.mp hj).2
    have hrp : 0 ≤ (Real.log Y) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hexp1 : 1 ≤ Real.exp ((Real.log Y) ^ (2 / 3 : ℝ)) := Real.one_le_exp hrp
    exact ⟨hexp1.trans hmem.1, hmem.2⟩
  have hQ_div_le : ∀ j ∈ M_Y,
      Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
        (2 : ℝ) ^ j ≤
      (160 * Real.log Y / (R : ℝ)) * (A j / (2 : ℝ) ^ j) + 24 * (R : ℝ) ^ 2 := by
    intro j hj
    obtain ⟨hT1, hTY⟩ := hj_prop j hj
    obtain ⟨hmono_j, hcnt_j⟩ := h_ord j hj
    have hband_eq := (list_sum_eq_band_sum hT1 hTY Γ hΓ (n j) (seq j) hcnt_j).2.1
    have htent := tent_band_fejer_bound hY2 hT1 hTY Γ hΓ (n j) (seq j) hmono_j hcnt_j R hR
    have hQ_le : Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j))
          tri (Real.log Y) ≤
        (160 * Real.log Y / (R : ℝ)) * A j + 8 * (R : ℝ) ^ 2 * ((⌈(2 : ℝ) ^ j⌉₊ : ℝ) + 1) := by
      rw [hband_eq]
      exact htent
    have hdiv := div_le_div_of_nonneg_right hQ_le (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ j)
    have hceil : (⌈(2 : ℝ) ^ j⌉₊ : ℝ) < (2 : ℝ) ^ j + 1 := Nat.ceil_lt_add_one (by linarith)
    have hceil_le : (⌈(2 : ℝ) ^ j⌉₊ : ℝ) + 1 ≤ 3 * (2 : ℝ) ^ j := by linarith
    have herr_le : (8 * (R : ℝ) ^ 2 * ((⌈(2 : ℝ) ^ j⌉₊ : ℝ) + 1)) / (2 : ℝ) ^ j ≤ 24 * (R : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have hRsq : 0 ≤ 8 * (R : ℝ) ^ 2 := by positivity
      calc 8 * (R : ℝ) ^ 2 * ((⌈(2 : ℝ) ^ j⌉₊ : ℝ) + 1)
          ≤ 8 * (R : ℝ) ^ 2 * (3 * (2 : ℝ) ^ j) := mul_le_mul_of_nonneg_left hceil_le hRsq
        _ = 24 * (R : ℝ) ^ 2 * (2 : ℝ) ^ j := by ring
    have hmul_div : ((160 * Real.log Y / (R : ℝ)) * A j +
          8 * (R : ℝ) ^ 2 * ((⌈(2 : ℝ) ^ j⌉₊ : ℝ) + 1)) / (2 : ℝ) ^ j =
        (160 * Real.log Y / (R : ℝ)) * (A j / (2 : ℝ) ^ j) +
        (8 * (R : ℝ) ^ 2 * ((⌈(2 : ℝ) ^ j⌉₊ : ℝ) + 1)) / (2 : ℝ) ^ j := by ring
    linarith
  have hsum_Q : (∑ j ∈ M_Y, Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j))
        tri (Real.log Y) / (2 : ℝ) ^ j) ≤
      (160 * Real.log Y / (R : ℝ)) * (∑ j ∈ M_Y, A j / (2 : ℝ) ^ j) +
      72 * (R : ℝ) ^ 2 * (Real.log Y) ^ 2 := by
    have h1 := Finset.sum_le_sum hQ_div_le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (M_Y.card : ℝ) * (24 * (R : ℝ) ^ 2) ≤ 72 * (R : ℝ) ^ 2 * (Real.log Y) ^ 2 := by
      have hcard_sq : (M_Y.card : ℝ) ≤ 3 * (Real.log Y) ^ 2 := by nlinarith
      calc (M_Y.card : ℝ) * (24 * (R : ℝ) ^ 2)
          ≤ (3 * (Real.log Y) ^ 2) * (24 * (R : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_sq (by positivity)
        _ = 72 * (R : ℝ) ^ 2 * (Real.log Y) ^ 2 := by ring
    linarith
  have hn_le : ∀ j ∈ M_Y, (n j : ℝ) / (2 : ℝ) ^ j ≤ 50 * Real.log Y := by
    intro j hj
    obtain ⟨hT1, hTY⟩ := hj_prop j hj
    obtain ⟨_, hcnt_j⟩ := h_ord j hj
    let Sj := Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)
    have hn_eq : (n j : ℝ) = ∑ v ∈ Sj, (mult v : ℝ) :=
      (list_sum_eq_band_sum hT1 hTY Γ hΓ (n j) (seq j) hcnt_j).2.2
    have hSj : ∀ y ∈ Sj, 0 < y ∧ y ≤ (2 : ℝ) ^ j ∧ 0 < mult y := fun y hy =>
      let hm := (hΓ y).mp (Finset.mem_filter.mp hy).1
      let hb := (Finset.mem_filter.mp hy).2
      ⟨by linarith, hb.2, hm.2⟩
    have htot := total_mult_sum_le hT1 Sj hSj
    have hlog_le : Real.log (2 * (2 : ℝ) ^ j) ≤ 2 * Real.log Y := by
      have hsq : 2 * (2 : ℝ) ^ j ≤ Y ^ 2 := by nlinarith
      have h := Real.log_le_log (by linarith) hsq
      rw [Real.log_pow] at h
      simpa using h
    have hn_bd : (n j : ℝ) ≤ 50 * (2 : ℝ) ^ j * Real.log Y := by
      rw [hn_eq]
      calc (∑ v ∈ Sj, (mult v : ℝ)) ≤ 25 * (2 : ℝ) ^ j * Real.log (2 * (2 : ℝ) ^ j) := htot
        _ ≤ 25 * (2 : ℝ) ^ j * (2 * Real.log Y) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 50 * (2 : ℝ) ^ j * Real.log Y := by ring
    rw [div_le_iff₀ (by linarith)]
    calc (n j : ℝ) ≤ 50 * (2 : ℝ) ^ j * Real.log Y := hn_bd
      _ = 50 * Real.log Y * (2 : ℝ) ^ j := by ring
  have hA_div_le : ∀ j ∈ M_Y, A j / (2 : ℝ) ^ j ≤
      (n j : ℝ) / (2 : ℝ) ^ j +
      2 * ∑ r ∈ Finset.Icc 1 (R - 1), (1 - (r : ℝ) / (R : ℝ)) * (C r j / (2 : ℝ) ^ j) +
      4 * (R : ℝ) ^ 2 := by
    intro j hj
    obtain ⟨hT1, _⟩ := hj_prop j hj
    have hf := fejer_cos_bound (n j) (seq j) (Real.log Y) R hR
    have hdiv := div_le_div_of_nonneg_right hf (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ j)
    have hlast : 4 * (R : ℝ) ^ 2 / (2 : ℝ) ^ j ≤ 4 * (R : ℝ) ^ 2 :=
      div_le_self (by positivity) hT1
    have hrhs_eq : ((n j : ℝ) + 2 * ∑ r ∈ Finset.Icc 1 (R - 1),
          (1 - (r : ℝ) / (R : ℝ)) * C r j + 4 * (R : ℝ) ^ 2) / (2 : ℝ) ^ j =
        (n j : ℝ) / (2 : ℝ) ^ j +
        2 * ∑ r ∈ Finset.Icc 1 (R - 1), (1 - (r : ℝ) / (R : ℝ)) * (C r j / (2 : ℝ) ^ j) +
        4 * (R : ℝ) ^ 2 / (2 : ℝ) ^ j := by
      rw [add_div, add_div, mul_div_assoc, Finset.sum_div]
      congr 1
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    change A j / (2 : ℝ) ^ j ≤ _
    rw [hrhs_eq] at hdiv
    linarith
  have hsum_A : (∑ j ∈ M_Y, A j / (2 : ℝ) ^ j) ≤
      150 * (Real.log Y) ^ 2 + 2 * η * (R : ℝ) * (Real.log Y) ^ 2 +
      12 * (R : ℝ) ^ 2 * Real.log Y := by
    have h1 := Finset.sum_le_sum hA_div_le
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul] at h1
    have hterm1 : (∑ j ∈ M_Y, (n j : ℝ) / (2 : ℝ) ^ j) ≤ 150 * (Real.log Y) ^ 2 := by
      calc (∑ j ∈ M_Y, (n j : ℝ) / (2 : ℝ) ^ j)
          ≤ ∑ _j ∈ M_Y, 50 * Real.log Y := Finset.sum_le_sum hn_le
        _ = (M_Y.card : ℝ) * (50 * Real.log Y) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * Real.log Y) * (50 * Real.log Y) :=
            mul_le_mul_of_nonneg_right hM_card (by positivity)
        _ = 150 * (Real.log Y) ^ 2 := by ring
    have hterm2 : (∑ j ∈ M_Y, ∑ r ∈ Finset.Icc 1 (R - 1),
          (1 - (r : ℝ) / (R : ℝ)) * (C r j / (2 : ℝ) ^ j)) ≤
        η * (R : ℝ) * (Real.log Y) ^ 2 := by
      rw [Finset.sum_comm]
      have h2_each : ∀ r ∈ Finset.Icc 1 (R - 1),
          (∑ j ∈ M_Y, (1 - (r : ℝ) / (R : ℝ)) * (C r j / (2 : ℝ) ^ j)) ≤
          |∑ j ∈ M_Y, C r j / (2 : ℝ) ^ j| := fun r hr => by
        rw [← Finset.mul_sum]
        have hrle : (r : ℝ) ≤ (R : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hr).2.trans (Nat.sub_le R 1)
        have hcoef_nn : 0 ≤ 1 - (r : ℝ) / (R : ℝ) := sub_nonneg.mpr ((div_le_one hR_pos).mpr hrle)
        have hcoef_le1 : 1 - (r : ℝ) / (R : ℝ) ≤ 1 := by
          have : 0 ≤ (r : ℝ) / (R : ℝ) := by positivity
          linarith
        by_cases hS : 0 ≤ ∑ j ∈ M_Y, C r j / (2 : ℝ) ^ j
        · calc (1 - (r : ℝ) / (R : ℝ)) * ∑ j ∈ M_Y, C r j / (2 : ℝ) ^ j
              ≤ 1 * ∑ j ∈ M_Y, C r j / (2 : ℝ) ^ j := mul_le_mul_of_nonneg_right hcoef_le1 hS
            _ = |∑ j ∈ M_Y, C r j / (2 : ℝ) ^ j| := by rw [one_mul, abs_of_nonneg hS]
        · have hnp : (1 - (r : ℝ) / (R : ℝ)) * ∑ j ∈ M_Y, C r j / (2 : ℝ) ^ j ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hcoef_nn (not_le.mp hS).le
          exact hnp.trans (abs_nonneg _)
      calc (∑ r ∈ Finset.Icc 1 (R - 1), ∑ j ∈ M_Y,
            (1 - (r : ℝ) / (R : ℝ)) * (C r j / (2 : ℝ) ^ j))
          ≤ ∑ r ∈ Finset.Icc 1 (R - 1), |∑ j ∈ M_Y, C r j / (2 : ℝ) ^ j| :=
            Finset.sum_le_sum h2_each
        _ ≤ ∑ r ∈ Finset.Icc 1 R, |∑ j ∈ M_Y, C r j / (2 : ℝ) ^ j| :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.sub_le R 1)) (fun _ _ _ => abs_nonneg _)
        _ ≤ η * (R : ℝ) * (Real.log Y) ^ 2 := h_hyp
    have hterm3 : (M_Y.card : ℝ) * (4 * (R : ℝ) ^ 2) ≤ 12 * (R : ℝ) ^ 2 * Real.log Y := by
      calc (M_Y.card : ℝ) * (4 * (R : ℝ) ^ 2)
          ≤ (3 * Real.log Y) * (4 * (R : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hM_card (by positivity)
        _ = 12 * (R : ℝ) ^ 2 * Real.log Y := by ring
    linarith
  have hmul_A : (160 * Real.log Y / (R : ℝ)) * (∑ j ∈ M_Y, A j / (2 : ℝ) ^ j) ≤
      (320 * η + 24000 / (R : ℝ)) * (Real.log Y) ^ 3 + 1920 * (R : ℝ) * (Real.log Y) ^ 2 := by
    have hcoef_nn : 0 ≤ 160 * Real.log Y / (R : ℝ) := by positivity
    calc (160 * Real.log Y / (R : ℝ)) * (∑ j ∈ M_Y, A j / (2 : ℝ) ^ j)
        ≤ (160 * Real.log Y / (R : ℝ)) *
            (150 * (Real.log Y) ^ 2 + 2 * η * (R : ℝ) * (Real.log Y) ^ 2 +
              12 * (R : ℝ) ^ 2 * Real.log Y) :=
          mul_le_mul_of_nonneg_left hsum_A hcoef_nn
      _ = (320 * η + 24000 / (R : ℝ)) * (Real.log Y) ^ 3 + 1920 * (R : ℝ) * (Real.log Y) ^ 2 := by
          field_simp [hR_pos.ne']
          ring
  linarith

lemma diff_band_boundary_le {x : ℝ} (hx : 16 ≤ x) (Γ : Finset ℝ)
    (hΓ : full (Set.Ioc 0 (x * Real.exp Real.pi)) Γ) :
    let Y := x * Real.exp Real.pi
    let L := Real.log x
    let a := L ^ (1 / 3 : ℝ)
    let M_x := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
      Real.exp (L ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
    let M_Y := (Finset.range (⌊Real.logb 2 Y⌋₊ + 1)).filter (fun j : ℕ =>
      Real.exp ((Real.log Y) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < Y)
    (∑ j ∈ M_x \ M_Y,
      Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
        (2 : ℝ) ^ j) ≤
      216000 * a ^ 7 := by
  intro Y L a M_x M_Y
  have hL : 2 ≤ L := by
    have h16 : Real.exp 2 ≤ x := by
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have he := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr h16
  have ha1 : 1 ≤ a := Real.one_le_rpow (by linarith) (by norm_num)
  have ha3 : a ^ 3 = L := by
    dsimp only [a]
    rw [← Real.rpow_natCast (L ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by linarith)]
    norm_num
  have hlogY_eq : Real.log Y = L + Real.pi := by
    dsimp only [Y, L]
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hlogY23 : (Real.log Y) ^ (2 / 3 : ℝ) ≤ a ^ 2 + 4 := by
    rw [hlogY_eq]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hsq : (L + Real.pi) ^ 2 ≤ (a ^ 2 + 4) ^ 3 := by
      have h1 : (L + Real.pi) ^ 2 ≤ (a ^ 3 + 4) ^ 2 := by
        rw [ha3]
        nlinarith [Real.pi_pos]
      have h2 : (a ^ 3 + 4) ^ 2 ≤ (a ^ 2 + 4) ^ 3 := by
        have hid : (a ^ 2 + 4) ^ 3 - (a ^ 3 + 4) ^ 2 =
            4 * a ^ 3 * (3 * a - 2) + 48 * a ^ 2 + 48 := by ring
        have hpos : 0 ≤ 4 * a ^ 3 * (3 * a - 2) + 48 * a ^ 2 + 48 := by
          have h3a : 0 ≤ 3 * a - 2 := by linarith
          positivity
        linarith
      exact h1.trans h2
    have hpow := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hleft : ((L + Real.pi) ^ 2) ^ (1 / 3 : ℝ) = (L + Real.pi) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (L + Real.pi) 2, ← Real.rpow_mul (by linarith [Real.pi_pos])]
      norm_num
    have hright : ((a ^ 2 + 4) ^ 3) ^ (1 / 3 : ℝ) = a ^ 2 + 4 := by
      rw [← Real.rpow_natCast (a ^ 2 + 4) 3, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hleft, hright] at hpow
    exact hpow
  have hterm_le : ∀ j ∈ M_x \ M_Y,
      Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
        (2 : ℝ) ^ j ≤
      72000 * a ^ 4 := by
    intro j hj
    have hj_sdiff := Finset.mem_sdiff.mp hj
    have hj_x := Finset.mem_filter.mp hj_sdiff.1
    have hj_rng_x : j < ⌊Real.logb 2 x⌋₊ + 1 := Finset.mem_range.mp hj_x.1
    have hY_ge_x : x ≤ Y := by
      dsimp only [Y]
      exact le_mul_of_one_le_right (by linarith) (Real.one_le_exp Real.pi_pos.le)
    have hlogb_le : Real.logb 2 x ≤ Real.logb 2 Y := by
      rw [Real.logb, Real.logb]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hY_ge_x)
        (Real.log_pos (by norm_num)).le
    have hfl_le : ⌊Real.logb 2 x⌋₊ ≤ ⌊Real.logb 2 Y⌋₊ := Nat.floor_mono hlogb_le
    have hj_rng_Y : j ∈ Finset.range (⌊Real.logb 2 Y⌋₊ + 1) :=
      Finset.mem_range.mpr (by omega)
    have hTj_lt_Y : (2 : ℝ) ^ j < Y := hj_x.2.2.trans_le hY_ge_x
    have hTj_lt_exp : (2 : ℝ) ^ j < Real.exp ((Real.log Y) ^ (2 / 3 : ℝ)) := by
      by_contra! hge
      apply hj_sdiff.2
      exact Finset.mem_filter.mpr ⟨hj_rng_Y, hge, hTj_lt_Y⟩
    have hTj_lt_a : (2 : ℝ) ^ j < Real.exp (a ^ 2 + 4) :=
      hTj_lt_exp.trans_le (Real.exp_le_exp.mpr hlogY23)
    have h2Tj_le : 2 * (2 : ℝ) ^ j ≤ Real.exp (a ^ 2 + 5) := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
      calc 2 * (2 : ℝ) ^ j ≤ Real.exp 1 * Real.exp (a ^ 2 + 4) :=
            mul_le_mul he2 hTj_lt_a.le (by positivity) (by positivity)
        _ = Real.exp (a ^ 2 + 5) := by rw [← Real.exp_add]; ring_nf
    have hlog2Tj : Real.log (2 * (2 : ℝ) ^ j) ≤ 6 * a ^ 2 := by
      have h1 : Real.log (2 * (2 : ℝ) ^ j) ≤ a ^ 2 + 5 :=
        (Real.log_le_iff_le_exp (by positivity)).mpr h2Tj_le
      have ha2 : 1 ≤ a ^ 2 := by nlinarith
      linarith
    have hT1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := by
      have hrp : 0 ≤ L ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
      exact (Real.one_le_exp hrp).trans hj_x.2.1
    let Sj := Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)
    have hSj : ∀ y ∈ Sj, 0 < y ∧ y ≤ (2 : ℝ) ^ j ∧ 0 < mult y := fun y hy =>
      let hm := (hΓ y).mp (Finset.mem_filter.mp hy).1
      let hb := (Finset.mem_filter.mp hy).2
      ⟨by linarith, hb.2, hm.2⟩
    have hcrude := B_full_crude_bound Y ((2 : ℝ) ^ j) hT1 Sj hSj
    have hcrude_div : Qsum Sj tri (Real.log Y) / (2 : ℝ) ^ j ≤
        2000 * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      calc Qsum Sj tri (Real.log Y) ≤ 2000 * (2 : ℝ) ^ j * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 := hcrude
        _ = 2000 * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 * (2 : ℝ) ^ j := by ring
    have hlog_sq : (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 ≤ (6 * a ^ 2) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (2 * (2 : ℝ) ^ j) := by
        apply Real.log_nonneg; linarith
      exact pow_le_pow_left₀ hlog_nn hlog2Tj 2
    calc Qsum Sj tri (Real.log Y) / (2 : ℝ) ^ j
        ≤ 2000 * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 := hcrude_div
      _ ≤ 2000 * (6 * a ^ 2) ^ 2 := by linarith
      _ = 72000 * a ^ 4 := by ring
  have hcard_le : ((M_x \ M_Y).card : ℝ) ≤ 3 * a ^ 3 := by
    have h1 : (M_x \ M_Y).card ≤ M_x.card := Finset.card_le_card Finset.sdiff_subset
    have h2 : (M_x.card : ℝ) ≤ 3 * L := M_card_le x hx
    rw [ha3]
    exact le_trans (by exact_mod_cast h1) h2
  calc (∑ j ∈ M_x \ M_Y,
        Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
          (2 : ℝ) ^ j)
      ≤ ∑ _j ∈ M_x \ M_Y, 72000 * a ^ 4 := Finset.sum_le_sum hterm_le
    _ = ((M_x \ M_Y).card : ℝ) * (72000 * a ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * a ^ 3) * (72000 * a ^ 4) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 216000 * a ^ 7 := by ring

lemma pc14_main
    (h_hyp : RiemannHypothesis →
      let ρ : ℝ → ℂ := fun y => (1 / 2 : ℂ) + (y : ℂ) * Complex.I
      let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
      ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
        ∃ X : ℝ, 16 ≤ X ∧ ∀ x : ℝ, X ≤ x →
          let M := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
            Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
          ∃ (n : ℕ → ℕ) (y : ℕ → ℕ → ℝ),
            (∀ j ∈ M,
              (∀ a b : ℕ, a ≤ b → b < n j → y j a ≤ y j b) ∧
              (∀ v : ℝ, ((Finset.range (n j)).filter (fun i => y j i = v)).card =
                if (2 : ℝ) ^ j / 2 < v ∧ v ≤ (2 : ℝ) ^ j then mult v else 0)) ∧
            let C := fun r j : ℕ => ∑ i ∈ Finset.range (n j - r),
              Real.cos ((y j (i + r) - y j i) * Real.log x)
            (∑ r ∈ Finset.Icc 1 R, |∑ j ∈ M, C r j / (2 : ℝ) ^ j|) ≤ ε * R * (Real.log x) ^ 2)
    (hRH : RiemannHypothesis) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ X : ℝ, 16 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      ∃ Γ : Finset ℝ, full (Set.Ioc 0 x) Γ ∧
        let F : ℝ → ℝ := fun t =>
          let S := Γ.filter (fun y => t / 2 < y ∧ y ≤ t)
          ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) *
            (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
        let M := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
          Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
        let R := fun j : ℕ => F ((2 : ℝ) ^ j) / ((2 : ℝ) ^ j * Real.log x)
        let bad := M.filter (fun j => ε * Real.log x < R j)
        (bad.card : ℝ) ≤ δ * Real.log x := by
  have h_all := h_hyp hRH
  obtain ⟨C0, hC0_pos, hPc08⟩ := pc08_bound_exists
  let η : ℝ := ε * δ / (4 * 9 * 320 * C0)
  have hη : 0 < η := by positivity
  obtain ⟨R₀, hR₀_ge1, hR_fn⟩ := h_all η hη
  let R : ℕ := max R₀ (⌈4 * 9 * 24000 * C0 / (ε * δ)⌉₊ + 1)
  have hR_ge_R₀ : R₀ ≤ R := le_max_left _ _
  have hR_ge1 : 1 ≤ R := hR₀_ge1.trans hR_ge_R₀
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_ge1
  have hR_large : 4 * 9 * 24000 * C0 / (ε * δ) ≤ (R : ℝ) := by
    have h1 : 4 * 9 * 24000 * C0 / (ε * δ) ≤ (⌈4 * 9 * 24000 * C0 / (ε * δ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 * 9 * 24000 * C0 / (ε * δ)⌉₊ + 1 : ℕ) ≤ R := le_max_right _ _
    have h2' : (⌈4 * 9 * 24000 * C0 / (ε * δ)⌉₊ : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast h2
    linarith
  obtain ⟨X₁, hX₁_ge16, hX₁⟩ := hR_fn R hR_ge_R₀
  let K_rem : ℝ := 4 * C0 * 5 * (1920 * (R : ℝ) + 72 * (R : ℝ) ^ 2) / (ε * δ)
  let K_diff : ℝ := 4 * C0 * 216000 / (ε * δ)
  let X : ℝ := max (max 64 X₁) (Real.exp (max K_rem (K_diff ^ 3)))
  refine ⟨X, by have : (64 : ℝ) ≤ X := (le_max_left 64 X₁).trans (le_max_left _ _); linarith, ?_⟩
  intro x hx
  have hx64 : 64 ≤ x := ((le_max_left 64 X₁).trans (le_max_left _ _)).trans hx
  have hx16 : 16 ≤ x := by linarith
  have hx_X₁ : X₁ ≤ x := ((le_max_right 64 X₁).trans (le_max_left _ _)).trans hx
  let Y : ℝ := x * Real.exp Real.pi
  have hexp_pi_lt64 : Real.exp Real.pi ≤ 64 := by
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have he1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have h4 : Real.exp 4 = (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) := by
      simp only [← Real.exp_add]; congr 1; norm_num
    have he1_pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have h2 : Real.exp 1 * Real.exp 1 ≤ 2.72 * 2.72 := mul_le_mul he1 he1 he1_pos (by norm_num)
    have h4_le : Real.exp 4 ≤ (2.72 * 2.72) * (2.72 * 2.72) := by
      rw [h4]; exact mul_le_mul h2 h2 (by positivity) (by positivity)
    exact (Real.exp_le_exp.mpr hpi4).trans (h4_le.trans (by norm_num))
  have hY_ge_x : x ≤ Y := le_mul_of_one_le_right (by linarith) (Real.one_le_exp Real.pi_pos.le)
  have hY_ge_X₁ : X₁ ≤ Y := hx_X₁.trans hY_ge_x
  have hY_ge16 : 16 ≤ Y := hx16.trans hY_ge_x
  have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogY_eq : Real.log Y = Real.log x + Real.pi := by
    dsimp only [Y]; rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hlogY_le : Real.log Y ≤ 2 * Real.log x := by
    have hpi_le_logx : Real.pi ≤ Real.log x := by
      exact (Real.le_log_iff_exp_le (by linarith)).mpr (hexp_pi_lt64.trans hx64)
    linarith
  obtain ⟨Γ_Y, hΓ_Y⟩ := full_exists_Ioc Y
  let Γ := Γ_Y.filter (fun y => y ≤ x)
  have hΓ : full (Set.Ioc 0 x) Γ := by
    intro y
    simp only [Γ, Finset.mem_filter, hΓ_Y y, Set.mem_Ioc]
    refine ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨⟨h.1.1, h.1.2.trans hY_ge_x⟩, h.2⟩, h.1.2⟩⟩
  refine ⟨Γ, hΓ, ?_⟩
  dsimp only
  let M := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
    Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
  let M_Y := (Finset.range (⌊Real.logb 2 Y⌋₊ + 1)).filter (fun j : ℕ =>
    Real.exp ((Real.log Y) ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < Y)
  have hband_eq : ∀ j ∈ M,
      Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j) =
      Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j) := by
    intro j hj
    have hTj_lt_x : (2 : ℝ) ^ j < x := (Finset.mem_filter.mp hj).2.2
    ext y
    simp only [Γ, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hyY, _⟩, hyb⟩; exact ⟨hyY, hyb⟩
    · rintro ⟨hyY, hyb⟩; exact ⟨⟨hyY, hyb.2.trans hTj_lt_x.le⟩, hyb⟩
  obtain ⟨nx, yx, hord_x, hhyp_x⟩ := hX₁ x hx_X₁
  obtain ⟨nY, yY, hord_Y, hhyp_Y⟩ := hX₁ Y hY_ge_X₁
  have hΓ_x_in_Y : full (Set.Ioc 0 x) Γ := hΓ
  have hTx := tent_band_sum_le_of_hyp hx16 hR_ge1 hη Γ hΓ_x_in_Y nx yx hord_x hhyp_x
  have hTY := tent_band_sum_le_of_hyp hY_ge16 hR_ge1 hη Γ_Y hΓ_Y nY yY hord_Y hhyp_Y
  have hdiff := diff_band_boundary_le hx16 Γ_Y hΓ_Y
  have hrat_sum_le : (∑ j ∈ M,
      Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) rat (Real.log x) /
        (2 : ℝ) ^ j) ≤
      ε * δ * (Real.log x) ^ 3 := by
    have hpoint : ∀ j ∈ M,
        Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) rat (Real.log x) /
          (2 : ℝ) ^ j ≤
        C0 * (Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log x) /
                (2 : ℝ) ^ j +
              Qsum (Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
                (2 : ℝ) ^ j) := fun j hj => by
      have hTj_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hq := Qsum_rat_le_tri C0 hPc08
        (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) (Real.log x)
      rw [← hlogY_eq] at hq
      rw [hband_eq j hj] at hq ⊢
      have hdiv := div_le_div_of_nonneg_right hq hTj_pos.le
      calc Qsum (Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) rat (Real.log x) /
            (2 : ℝ) ^ j
          ≤ (C0 * (Qsum (Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log x) +
              Qsum (Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y))) /
            (2 : ℝ) ^ j := hdiv
        _ = C0 * (Qsum (Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log x) /
              (2 : ℝ) ^ j +
              Qsum (Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
              (2 : ℝ) ^ j) := by rw [← hband_eq j hj]; ring
    have hsplit_MY : (∑ j ∈ M,
          Qsum (Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
            (2 : ℝ) ^ j) ≤
        (∑ j ∈ M_Y,
          Qsum (Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
            (2 : ℝ) ^ j) +
        (∑ j ∈ M \ M_Y,
          Qsum (Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
            (2 : ℝ) ^ j) := by
      have hsub1 : M ⊆ (M ∩ M_Y) ∪ (M \ M_Y) := fun j hj => by
        rw [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases h : j ∈ M_Y <;> [exact Or.inl ⟨hj, h⟩; exact Or.inr ⟨hj, h⟩]
      have hpart1 : (∑ j ∈ M,
            Qsum (Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
              (2 : ℝ) ^ j) =
          (∑ j ∈ M ∩ M_Y,
            Qsum (Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
              (2 : ℝ) ^ j) +
          (∑ j ∈ M \ M_Y,
            Qsum (Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
              (2 : ℝ) ^ j) := by
        have hdisj_i : Disjoint (M ∩ M_Y) (M \ M_Y) := Finset.disjoint_left.mpr fun j hj1 hj2 =>
          (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2
        have hu_i : M = (M ∩ M_Y) ∪ (M \ M_Y) := by
          ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        conv_lhs => rw [hu_i]
        rw [Finset.sum_union hdisj_i]
      have hinter_le : (∑ j ∈ M ∩ M_Y,
            Qsum (Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
              (2 : ℝ) ^ j) ≤
          ∑ j ∈ M_Y,
            Qsum (Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
              (2 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun j _ _ => div_nonneg (Qsum_tri_nonneg _ _) (by positivity))
      linarith
    have hlogY3 : (Real.log Y) ^ 3 ≤ 8 * (Real.log x) ^ 3 := by
      have h1 : (Real.log Y) ^ 3 ≤ (2 * Real.log x) ^ 3 :=
        pow_le_pow_left₀ (by linarith only [hL_pos, Real.pi_pos, hlogY_eq]) hlogY_le 3
      linarith only [h1]
    have hlogY2 : (Real.log Y) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
      have h1 : (Real.log Y) ^ 2 ≤ (2 * Real.log x) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hL_pos, Real.pi_pos, hlogY_eq]) hlogY_le 2
      linarith only [h1]
    have hTY_x : (∑ j ∈ M_Y,
          Qsum (Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
            (2 : ℝ) ^ j) ≤
        8 * (320 * η + 24000 / (R : ℝ)) * (Real.log x) ^ 3 +
        4 * (1920 * (R : ℝ) + 72 * (R : ℝ) ^ 2) * (Real.log x) ^ 2 := by
      have hc1 : 0 ≤ 320 * η + 24000 / (R : ℝ) := by positivity
      have hc2 : 0 ≤ 1920 * (R : ℝ) + 72 * (R : ℝ) ^ 2 := by positivity
      have h3 : (320 * η + 24000 / (R : ℝ)) * (Real.log Y) ^ 3 ≤
          (320 * η + 24000 / (R : ℝ)) * (8 * (Real.log x) ^ 3) :=
        mul_le_mul_of_nonneg_left hlogY3 hc1
      have h2 : (1920 * (R : ℝ) + 72 * (R : ℝ) ^ 2) * (Real.log Y) ^ 2 ≤
          (1920 * (R : ℝ) + 72 * (R : ℝ) ^ 2) * (4 * (Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_left hlogY2 hc2
      linarith only [hTY, h3, h2]
    have hmain_coef : C0 * (9 * (320 * η + 24000 / (R : ℝ))) * (Real.log x) ^ 3 ≤
        (ε * δ / 2) * (Real.log x) ^ 3 := by
      have hη_part : C0 * (9 * (320 * η)) = ε * δ / 4 := by
        dsimp only [η]; field_simp [hC0_pos.ne']
      have hR_part : C0 * (9 * (24000 / (R : ℝ))) ≤ ε * δ / 4 := by
        have hpos_ed : 0 < ε * δ := mul_pos hε hδ
        have h1 : 4 * 9 * 24000 * C0 ≤ (R : ℝ) * (ε * δ) :=
          (div_le_iff₀ hpos_ed).mp hR_large
        rw [show C0 * (9 * (24000 / (R : ℝ))) = (4 * 9 * 24000 * C0) / (4 * (R : ℝ)) by ring]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (R : ℝ))]
        linarith only [h1]
      have hsum_c : C0 * (9 * (320 * η + 24000 / (R : ℝ))) ≤ ε * δ / 2 := by
        have hdist : C0 * (9 * (320 * η + 24000 / (R : ℝ))) =
            C0 * (9 * (320 * η)) + C0 * (9 * (24000 / (R : ℝ))) := by ring
        linarith only [hdist, hη_part, hR_part]
      exact mul_le_mul_of_nonneg_right hsum_c (pow_nonneg hL_pos.le 3)
    have hL_ge_max : max K_rem (K_diff ^ 3) ≤ Real.log x := by
      have hexp : Real.exp (max K_rem (K_diff ^ 3)) ≤ x := (le_max_right _ _).trans hx
      exact (Real.le_log_iff_exp_le (by linarith only [hx64])).mpr hexp
    have hrem_part : C0 * (5 * (1920 * (R : ℝ) + 72 * (R : ℝ) ^ 2) * (Real.log x) ^ 2) ≤
        (ε * δ / 4) * (Real.log x) ^ 3 := by
      have hLK : K_rem ≤ Real.log x := (le_max_left _ _).trans hL_ge_max
      have h1 : 4 * C0 * 5 * (1920 * (R : ℝ) + 72 * (R : ℝ) ^ 2) ≤ ε * δ * Real.log x := by
        dsimp only [K_rem] at hLK
        have h1' := (div_le_iff₀ (mul_pos hε hδ)).mp hLK
        linarith only [h1']
      have h2 : C0 * (5 * (1920 * (R : ℝ) + 72 * (R : ℝ) ^ 2)) ≤ (ε * δ / 4) * Real.log x := by
        linarith only [h1]
      calc C0 * (5 * (1920 * (R : ℝ) + 72 * (R : ℝ) ^ 2) * (Real.log x) ^ 2)
          = (C0 * (5 * (1920 * (R : ℝ) + 72 * (R : ℝ) ^ 2))) * (Real.log x) ^ 2 := by ring
        _ ≤ ((ε * δ / 4) * Real.log x) * (Real.log x) ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = (ε * δ / 4) * (Real.log x) ^ 3 := by ring
    have hdiff_part : C0 * (216000 * ((Real.log x) ^ (1 / 3 : ℝ)) ^ 7) ≤
        (ε * δ / 4) * (Real.log x) ^ 3 := by
      let a := (Real.log x) ^ (1 / 3 : ℝ)
      have hLK3 : K_diff ^ 3 ≤ Real.log x := (le_max_right _ _).trans hL_ge_max
      have ha3 : a ^ 3 = Real.log x := by
        dsimp only [a]
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hL_pos.le]
        norm_num
      have ha_pos : 0 ≤ a := Real.rpow_nonneg hL_pos.le _
      have ha_ge_K : K_diff ≤ a := by
        by_contra! hlt
        have hlt3 : a ^ 3 < K_diff ^ 3 := pow_lt_pow_left₀ hlt ha_pos (by norm_num)
        linarith only [hlt3, ha3, hLK3]
      have ha1 : 1 ≤ a := by
        have h16_L : 2 ≤ Real.log x := by
          have h16 : Real.exp 2 ≤ x := by
            have he := Real.exp_one_lt_d9
            have he_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
            have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            have hmul : Real.exp 1 * Real.exp 1 ≤ 2.72 * 2.72 :=
              mul_le_mul (by linarith only [he]) (by linarith only [he]) he_nn (by norm_num)
            linarith only [h2, hmul, hx64]
          exact (Real.le_log_iff_exp_le (by linarith only [hx64])).mpr h16
        exact Real.one_le_rpow (by linarith only [h16_L]) (by norm_num)
      have ha_le_sq : a ≤ a ^ 2 := by
        calc a = a * 1 := (mul_one a).symm
          _ ≤ a * a := mul_le_mul_of_nonneg_left ha1 ha_pos
          _ = a ^ 2 := (sq a).symm
      have ha2_ge_K : K_diff ≤ a ^ 2 := ha_ge_K.trans ha_le_sq
      have h1 : 4 * C0 * 216000 ≤ ε * δ * a ^ 2 := by
        dsimp only [K_diff] at ha2_ge_K
        have h1' := (div_le_iff₀ (mul_pos hε hδ)).mp ha2_ge_K
        linarith only [h1']
      have h2 : C0 * 216000 ≤ (ε * δ / 4) * a ^ 2 := by linarith only [h1]
      calc C0 * (216000 * a ^ 7) = (C0 * 216000) * a ^ 7 := by ring
        _ ≤ ((ε * δ / 4) * a ^ 2) * a ^ 7 :=
            mul_le_mul_of_nonneg_right h2 (pow_nonneg ha_pos 7)
        _ = (ε * δ / 4) * (a ^ 3) ^ 3 := by ring
        _ = (ε * δ / 4) * (Real.log x) ^ 3 := by rw [ha3]
    calc (∑ j ∈ M,
          Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) rat (Real.log x) /
            (2 : ℝ) ^ j)
        ≤ ∑ j ∈ M, C0 *
            (Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log x) /
              (2 : ℝ) ^ j +
             Qsum (Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
              (2 : ℝ) ^ j) := Finset.sum_le_sum hpoint
      _ = C0 * ((∑ j ∈ M,
              Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log x) /
                (2 : ℝ) ^ j) +
            (∑ j ∈ M,
              Qsum (Γ_Y.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) tri (Real.log Y) /
                (2 : ℝ) ^ j)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ C0 * (((320 * η + 24000 / (R : ℝ)) * (Real.log x) ^ 3 +
              (1920 * (R : ℝ) + 72 * (R : ℝ) ^ 2) * (Real.log x) ^ 2) +
            ((8 * (320 * η + 24000 / (R : ℝ)) * (Real.log x) ^ 3 +
              4 * (1920 * (R : ℝ) + 72 * (R : ℝ) ^ 2) * (Real.log x) ^ 2) +
             216000 * ((Real.log x) ^ (1 / 3 : ℝ)) ^ 7)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hTx ?_) hC0_pos.le
          linarith only [hsplit_MY, hTY_x, hdiff]
      _ = C0 * (9 * (320 * η + 24000 / (R : ℝ))) * (Real.log x) ^ 3 +
          C0 * (5 * (1920 * (R : ℝ) + 72 * (R : ℝ) ^ 2) * (Real.log x) ^ 2) +
          C0 * (216000 * ((Real.log x) ^ (1 / 3 : ℝ)) ^ 7) := by ring
      _ ≤ (ε * δ / 2) * (Real.log x) ^ 3 + (ε * δ / 4) * (Real.log x) ^ 3 +
          (ε * δ / 4) * (Real.log x) ^ 3 := by linarith only [hmain_coef, hrem_part, hdiff_part]
      _ = ε * δ * (Real.log x) ^ 3 := by ring
  let F : ℝ → ℝ := fun t =>
    let S := Γ.filter (fun y => t / 2 < y ∧ y ≤ t)
    ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) *
      (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
  let Rfn := fun j : ℕ => F ((2 : ℝ) ^ j) / ((2 : ℝ) ^ j * Real.log x)
  let bad := M.filter (fun j => ε * Real.log x < Rfn j)
  have hF_eq : ∀ t : ℝ, F t = Qsum (Γ.filter (fun y => t / 2 < y ∧ y ≤ t)) rat (Real.log x) :=
    fun t => rfl
  have hbad_sum : (bad.card : ℝ) * (ε * (Real.log x) ^ 2) ≤ ε * δ * (Real.log x) ^ 3 := by
    have h1 : (bad.card : ℝ) * (ε * (Real.log x) ^ 2) ≤
        ∑ j ∈ bad, Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) rat (Real.log x) /
          (2 : ℝ) ^ j := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj => ?_
      have hbad_j := (Finset.mem_filter.mp hj).2
      dsimp only [Rfn] at hbad_j
      rw [hF_eq ((2 : ℝ) ^ j)] at hbad_j
      have h_mul := mul_lt_mul_of_pos_right hbad_j hL_pos
      have heq_r : Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) rat (Real.log x) /
            ((2 : ℝ) ^ j * Real.log x) * Real.log x =
          Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) rat (Real.log x) /
            (2 : ℝ) ^ j := by
        have hTj_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        field_simp [hTj_pos.ne', hL_pos.ne']
      rw [heq_r] at h_mul
      have heq_l : ε * Real.log x * Real.log x = ε * (Real.log x) ^ 2 := by ring
      linarith
    have h2 : (∑ j ∈ bad, Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) rat (Real.log x) /
          (2 : ℝ) ^ j) ≤
        ∑ j ∈ M, Qsum (Γ.filter (fun y => (2 : ℝ) ^ j / 2 < y ∧ y ≤ (2 : ℝ) ^ j)) rat (Real.log x) /
          (2 : ℝ) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => div_nonneg (Qsum_rat_nonneg _ _) (by positivity))
    exact h1.trans (h2.trans hrat_sum_le)
  have hden_pos : 0 < ε * (Real.log x) ^ 2 := by positivity
  change (bad.card : ℝ) ≤ δ * Real.log x
  calc (bad.card : ℝ) = ((bad.card : ℝ) * (ε * (Real.log x) ^ 2)) / (ε * (Real.log x) ^ 2) := by
        field_simp [hden_pos.ne']
    _ ≤ (ε * δ * (Real.log x) ^ 3) / (ε * (Real.log x) ^ 2) :=
        div_le_div_of_nonneg_right hbad_sum hden_pos.le
    _ = δ * Real.log x := by
        field_simp [hden_pos.ne', hε.ne', hL_pos.ne']

end

end Conjectures.TriangleLogSaving.Pc14Aux

theorem Conjectures.TriangleLogSaving.Pc14 : ((
  RiemannHypothesis →
  let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
  let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
   ∃ X : ℝ, 16 ≤ X ∧ ∀ x : ℝ, X ≤ x →
  let M := (Finset.range (⌊Real.logb 2 x⌋₊+1)).filter (fun j : ℕ =>
    Real.exp ((Real.log x)^(2/3:ℝ)) ≤ (2:ℝ)^j ∧ (2:ℝ)^j < x)
  ∃ (n : ℕ → ℕ) (y : ℕ → ℕ → ℝ),
   (∀ j ∈ M,
     (∀ a b : ℕ, a ≤ b → b < n j → y j a ≤ y j b) ∧
     (∀ v : ℝ, ((Finset.range (n j)).filter (fun i => y j i = v)).card =
       if (2:ℝ)^j/2 < v ∧ v ≤ (2:ℝ)^j then mult v else 0)) ∧
   let C := fun r j : ℕ => ∑ i ∈ Finset.range (n j-r),
     Real.cos ((y j (i+r)-y j i)*Real.log x)
   (∑ r ∈ Finset.Icc 1 R, |∑ j ∈ M, C r j / (2:ℝ)^j|) ≤ ε*R*(Real.log x)^2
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
)) := fun h_hyp hRH ε δ hε hδ =>
  Conjectures.TriangleLogSaving.Pc14Aux.pc14_main h_hyp hRH ε δ hε hδ
