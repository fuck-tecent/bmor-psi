import Mathlib
import Main
import Conjectures.Goldbach.LinnikK3EhOnly.SelbergGrhMeanSquare
open Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.SingleN2sSelberg in
theorem kc119_meanSquare : ∃ C_S : ℝ, 0 < C_S ∧ ∀ X h : ℝ, 1000 ≤ X → 1 ≤ h → h ≤ X / 100 →
    ∫ t in (X/8)..(2*X),
      (|(∑ n ∈ Finset.Icc 1 ⌊4*X⌋₊,
          if t < (n:ℝ) ∧ (n:ℝ) ≤ t + h then ArithmeticFunction.vonMangoldt n else 0) - h|) ^ 2
      ≤ C_S * h * X * (Real.log X)^2 := by
  obtain ⟨C, hC, H⟩ := selberg_primitive_mean_square
    (fun Q _ χ s h0 h1 hz => LFunction_eq_zero_re Q χ s h0 h1 hz)
  refine ⟨C, hC, fun X h hX h1 hh => ?_⟩
  have key := H 1 (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one X h hX
    (by norm_num; linarith) h1 hh
  refine le_of_eq_of_le ?_ key
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  simp only [ite_true]
  have hχ : ∀ n : ℕ, (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := fun n =>
    MulChar.one_apply (isUnit_of_subsingleton _)
  simp only [hχ, one_mul]
  rw [← Real.norm_eq_abs]
  congr 1
  rw [← Complex.norm_real]
  push_cast
  congr 1
  refine congrArg₂ _ (Finset.sum_congr rfl fun n _ => ?_) rfl
  split_ifs <;> simp

namespace KC119

open Real Finset MeasureTheory

/-- window weight -/
noncomputable def W (h t : ℝ) (n : ℕ) : ℝ :=
  if t < (n:ℝ) ∧ (n:ℝ) ≤ t + h then ArithmeticFunction.vonMangoldt n else 0

noncomputable def S (X h t : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊4*X⌋₊, W h t n

noncomputable def PP (X h t : ℝ) : ℝ :=
  ∑ n ∈ (Icc 1 ⌊4*X⌋₊).filter (fun n => ¬ n.Prime), W h t n

lemma W_eq (h : ℝ) (n : ℕ) :
    (fun t => W h t n) = Set.indicator (Set.Ico ((n:ℝ) - h) n)
      (fun _ => ArithmeticFunction.vonMangoldt n) := by
  funext t
  simp only [W, Set.indicator, Set.mem_Ico]
  by_cases h1 : t < (n:ℝ) ∧ (n:ℝ) ≤ t + h
  · rw [if_pos h1, if_pos ⟨by linarith [h1.2], h1.1⟩]
  · rw [if_neg h1, if_neg]
    rintro ⟨h2, h3⟩; exact h1 ⟨h3, by linarith⟩

lemma W_nonneg (h t : ℝ) (n : ℕ) : 0 ≤ W h t n := by
  unfold W; split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

lemma W_le (h t : ℝ) (n : ℕ) : W h t n ≤ ArithmeticFunction.vonMangoldt n := by
  unfold W; split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

lemma W_measurable (h : ℝ) (n : ℕ) : Measurable (fun t => W h t n) := by
  rw [W_eq]; exact measurable_const.indicator measurableSet_Ico

lemma W_integrable (h : ℝ) (n : ℕ) : Integrable (fun t => W h t n) := by
  rw [W_eq]
  exact (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp [Real.volume_Ico]))

lemma W_integral_le (h a b : ℝ) (n : ℕ) (hh : 0 ≤ h) (hab : a ≤ b) :
    ∫ t in a..b, W h t n ≤ ArithmeticFunction.vonMangoldt n * h := by
  rw [intervalIntegral.integral_of_le hab]
  calc ∫ t in Set.Ioc a b, W h t n ≤ ∫ t, W h t n :=
        setIntegral_le_integral (W_integrable h n) (Filter.Eventually.of_forall fun t => W_nonneg h t n)
    _ = ArithmeticFunction.vonMangoldt n * h := by
        rw [W_eq, integral_indicator_const _ measurableSet_Ico, smul_eq_mul, Measure.real,
          Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
        ring

lemma S_measurable (X h : ℝ) : Measurable (fun t => S X h t) := by
  unfold S
  exact Finset.measurable_sum _ (fun n _ => W_measurable h n)

lemma PP_integrable (X h : ℝ) : Integrable (fun t => PP X h t) := by
  unfold PP
  exact integrable_finsetSum _ (fun n _ => W_integrable h n)

lemma S_nonneg (X h t : ℝ) : 0 ≤ S X h t := Finset.sum_nonneg fun n _ => W_nonneg h t n
lemma PP_nonneg (X h t : ℝ) : 0 ≤ PP X h t := Finset.sum_nonneg fun n _ => W_nonneg h t n

lemma S_le (X h t : ℝ) : S X h t ≤ ∑ n ∈ Icc 1 ⌊4*X⌋₊, ArithmeticFunction.vonMangoldt n :=
  Finset.sum_le_sum fun n _ => W_le h t n

lemma sq_integrable (X h a b : ℝ) :
    IntervalIntegrable (fun t => (|S X h t - h|) ^ 2) volume a b := by
  set B : ℝ := ∑ n ∈ Icc 1 ⌊4*X⌋₊, ArithmeticFunction.vonMangoldt n
  refine (intervalIntegrable_const (c := (B + |h|) ^ 2)).mono_fun' ?_ ?_
  · exact ((((S_measurable X h).sub measurable_const).abs).pow_const 2).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    simp only [Real.norm_eq_abs, abs_pow, abs_abs]
    have h0 := S_nonneg X h t
    have h1 := S_le X h t
    have : |S X h t - h| ≤ B + |h| := by
      calc |S X h t - h| ≤ |S X h t| + |h| := abs_sub _ _
        _ ≤ B + |h| := by rw [abs_of_nonneg h0]; linarith
    exact pow_le_pow_left₀ (abs_nonneg _) this 2

lemma PP_integral_le (X h a b : ℝ) (hh : 0 ≤ h) (hab : a ≤ b) :
    ∫ t in a..b, PP X h t ≤
      h * ∑ n ∈ (Icc 1 ⌊4*X⌋₊).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
  unfold PP
  rw [intervalIntegral.integral_finsetSum (fun n _ => (W_integrable h n).intervalIntegrable), Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => (W_integral_le h a b n hh hab).trans_eq (by ring)

lemma notPrime_sum_le (X : ℝ) (hX : 1 ≤ X) :
    ∑ n ∈ (Icc 1 ⌊4*X⌋₊).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n
      ≤ 2 * √(4*X) * Real.log (4*X) := by
  have h1 := Chebyshev.psi_sub_theta_eq_sum_not_prime (4*X)
  have h2 := Chebyshev.psi_sub_theta_le (x := 4*X) (by linarith)
  have h3 : (Icc 1 ⌊4*X⌋₊) = Ioc 0 ⌊4*X⌋₊ := by
    ext n; simp only [mem_Icc, mem_Ioc]; omega
  rw [h3]
  linarith

/-- the explicit multiplier -/
def r7 : Fin 7 → ℕ := ![3, 5, 7, 11, 13, 17, 19]

lemma r7_prod : (∏ i : Fin 7, r7 i) = 4849845 := by decide

lemma r7_prod_real : (∏ i : Fin 7, (r7 i : ℝ)) = 4849845 := by
  rw [← Nat.cast_prod, r7_prod]; norm_num

lemma r7_prime : ∀ i : Fin 7, Nat.Prime (r7 i) := by
  intro i; fin_cases i <;> norm_num [r7]

lemma r7_inj : Function.Injective r7 := by decide

/-- target conclusion predicate -/
def Good (x y : ℝ) : Prop :=
  ∃ N : ℕ, Even N ∧ x ≤ (N : ℝ) ∧ (N : ℝ) ≤ y ∧
      ∃ (p q : ℕ) (r : Fin 7 → ℕ),
        Nat.Prime p ∧ Nat.Prime q ∧ (∀ i : Fin 7, Nat.Prime (r i)) ∧ Function.Injective r ∧
        (∏ i : Fin 7, (r i : ℝ)) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) ∧
        N = p + (∏ i : Fin 7, r i) * q

lemma good_of (X x y h t : ℝ) (q n : ℕ) (hlogX : 4 ≤ Real.log X) (hX : 1000 ≤ X)
    (hxX : X ≤ x) (hxy : 2 * h ≤ y - x) (h2a : 2 * 4849845 ≤ h)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hn : n.Prime)
    (ht1 : x - 4849845 * q ≤ t) (ht2 : t < x - 4849845 * q + 2 * 4849845)
    (htX : X / 8 < t) (hw1 : t < (n:ℝ)) (hw2 : (n:ℝ) ≤ t + h) : Good x y := by
  refine ⟨n + 4849845 * q, ?_, ?_, ?_, n, q, r7, hn, hq, r7_prime, r7_inj, ?_, ?_⟩
  · have hn2 : n ≠ 2 := by
      intro h2; subst h2; norm_num at hw1; linarith
    have hnodd : Odd n := hn.odd_of_ne_two hn2
    have hqodd : Odd q := hq.odd_of_ne_two (by omega)
    have ha : Odd (4849845 * q) := Nat.odd_mul.2 ⟨by decide, hqodd⟩
    exact hnodd.add_odd ha
  · push_cast; linarith
  · push_cast; linarith
  · rw [r7_prod_real]
    have hN : X ≤ ((n + 4849845 * q : ℕ) : ℝ) := by push_cast; linarith
    have hlogN : 4 ≤ Real.log ((n + 4849845 * q : ℕ) : ℝ) :=
      hlogX.trans (Real.log_le_log (by linarith) hN)
    calc (4849845 : ℝ) ≤ 4 ^ (23:ℕ) := by norm_num
      _ ≤ (Real.log ((n + 4849845 * q : ℕ) : ℝ)) ^ (23:ℕ) := pow_le_pow_left₀ (by norm_num) hlogN 23
      _ = (Real.log ((n + 4849845 * q : ℕ) : ℝ)) ^ ((23:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (Real.log ((n + 4849845 * q : ℕ) : ℝ)) ^ (6300000000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  · rw [r7_prod]

/-- the core counting contradiction -/
theorem core (C_S X h x y : ℝ) (Z : ℕ)
    (hMS : ∫ t in (X/8)..(2*X), (|S X h t - h|) ^ 2 ≤ C_S * h * X * (Real.log X) ^ 2)
    (hX : 1000 ≤ X) (hlogX : 4 ≤ Real.log X) (h2a : 2 * 4849845 ≤ h)
    (hxX : X ≤ x) (hy : y ≤ 2 * X) (hxy : 2 * h ≤ y - x)
    (hZ : (4849845 : ℝ) * Z ≤ 3 * X / 4)
    (hcount : C_S * h * X * (Real.log X) ^ 2 + 2 * h * (h * (2 * √(4*X) * Real.log (4*X))) <
      (((Icc 3 Z).filter Nat.Prime).card : ℝ) * (2 * 4849845) * h ^ 2) :
    Good x y := by
  by_contra hbad
  set Q := (Icc 3 Z).filter Nat.Prime with hQ
  set a : ℝ := 4849845
  let I : ℕ → Set ℝ := fun q => Set.Ico (x - a * q) (x - a * q + 2 * a)
  let g : ℝ → ℝ := fun t => (|S X h t - h|) ^ 2 + 2 * h * PP X h t
  have hh0 : 0 ≤ h := by linarith
  have hab : X / 8 ≤ 2 * X := by linarith
  -- integrability of g on the big interval
  have hg_int : IntervalIntegrable g volume (X/8) (2*X) :=
    (sq_integrable X h _ _).add ((PP_integrable X h).intervalIntegrable.const_mul (2 * h))
  have hg_on : IntegrableOn g (Set.Ioc (X/8) (2*X)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hg_int
  have hg_nn : ∀ t, 0 ≤ g t := fun t => add_nonneg (sq_nonneg _)
    (mul_nonneg (by linarith) (PP_nonneg X h t))
  -- each I q sits inside (X/8, 2X]
  have hsub : ∀ q ∈ Q, I q ⊆ Set.Ioc (X/8) (2*X) := by
    intro q hq t ht
    simp only [hQ, mem_filter, mem_Icc] at hq
    have hqZ : (q:ℝ) ≤ Z := by exact_mod_cast hq.1.2
    have hq3 : (3:ℝ) ≤ q := by exact_mod_cast hq.1.1
    obtain ⟨ht1, ht2⟩ := ht
    constructor
    · nlinarith
    · nlinarith
  -- pointwise lower bound on each I q
  have hpt : ∀ q ∈ Q, ∀ t ∈ I q, h ^ 2 ≤ g t := by
    intro q hq t ht
    simp only [hQ, mem_filter, mem_Icc] at hq
    have hqZ : (q:ℝ) ≤ Z := by exact_mod_cast hq.1.2
    have hq3 : (3:ℝ) ≤ q := by exact_mod_cast hq.1.1
    obtain ⟨ht1, ht2⟩ := ht
    have htX : X / 8 < t := by nlinarith
    have hSP : S X h t = PP X h t := by
      unfold S PP
      rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 ⌊4*X⌋₊) Nat.Prime]
      have hz : ∑ n ∈ (Icc 1 ⌊4*X⌋₊).filter Nat.Prime, W h t n = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnp : n.Prime := (mem_filter.1 hn).2
        unfold W
        rw [if_neg]
        rintro ⟨hw1, hw2⟩
        exact hbad (good_of X x y h t q n hlogX hX hxX hxy h2a hq.2 hq.1.1 hnp ht1 ht2 htX hw1 hw2)
      rw [hz, zero_add]
    show h ^ 2 ≤ (|S X h t - h|) ^ 2 + 2 * h * PP X h t
    rw [hSP, sq_abs]
    nlinarith [PP_nonneg X h t]
  -- assemble
  have hdisj : Set.Pairwise (↑Q) (Function.onFun Disjoint I) := by
    intro q hq q' hq' hne
    rw [Finset.mem_coe] at hq hq'
    simp only [hQ, mem_filter, mem_Icc] at hq hq'
    have hqo : q % 2 = 1 := by rcases hq.2.eq_two_or_odd with h2 | h2 <;> omega
    have hqo' : q' % 2 = 1 := by rcases hq'.2.eq_two_or_odd with h2 | h2 <;> omega
    simp only [Function.onFun]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h2 : q + 2 ≤ q' := by omega
      have h2' : (q:ℝ) + 2 ≤ q' := by exact_mod_cast h2
      rw [Set.disjoint_left]
      intro t ht ht'
      obtain ⟨ht1, ht2⟩ := ht
      obtain ⟨ht1', ht2'⟩ := ht'
      have : a * q + 2 * a ≤ a * q' := by nlinarith
      linarith
    · have h2 : q' + 2 ≤ q := by omega
      have h2' : (q':ℝ) + 2 ≤ q := by exact_mod_cast h2
      rw [Set.disjoint_left]
      intro t ht ht'
      obtain ⟨ht1, ht2⟩ := ht
      obtain ⟨ht1', ht2'⟩ := ht'
      have : a * q' + 2 * a ≤ a * q := by nlinarith
      linarith
  have hunion : ∫ t in ⋃ q ∈ Q, I q, g t = ∑ q ∈ Q, ∫ t in I q, g t :=
    integral_biUnion_finset Q (fun q _ => measurableSet_Ico) hdisj
      (fun q hq => hg_on.mono_set (hsub q hq))
  have hle_big : ∫ t in ⋃ q ∈ Q, I q, g t ≤ ∫ t in Set.Ioc (X/8) (2*X), g t := by
    refine setIntegral_mono_set hg_on (Filter.Eventually.of_forall fun t => hg_nn t) ?_
    exact Filter.Eventually.of_forall (fun t ht => by
      simp only [Set.mem_iUnion] at ht
      obtain ⟨q, hq, htq⟩ := ht
      exact hsub q hq htq)
  have hlow : ∑ q ∈ Q, ∫ t in I q, g t ≥ (Q.card : ℝ) * (2 * a) * h ^ 2 := by
    have : ∀ q ∈ Q, (2 * a) * h ^ 2 ≤ ∫ t in I q, g t := by
      intro q hq
      have hc : ∫ t in I q, (h ^ 2) = (2 * a) * h ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
          ENNReal.toReal_ofReal (by simp only [a]; norm_num)]
        ring
      rw [← hc]
      exact setIntegral_mono_on (integrableOn_const measure_Ico_lt_top.ne)
        (hg_on.mono_set (hsub q hq)) measurableSet_Ico (fun t ht => hpt q hq t ht)
    calc (Q.card : ℝ) * (2 * a) * h ^ 2 = ∑ q ∈ Q, (2 * a) * h ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ q ∈ Q, ∫ t in I q, g t := Finset.sum_le_sum this
  have hbig : ∫ t in Set.Ioc (X/8) (2*X), g t ≤
      C_S * h * X * (Real.log X) ^ 2 + 2 * h * (h * (2 * √(4*X) * Real.log (4*X))) := by
    rw [← intervalIntegral.integral_of_le hab]
    have hsplit : ∫ t in (X/8)..(2*X), g t =
        (∫ t in (X/8)..(2*X), (|S X h t - h|) ^ 2) + 2 * h * ∫ t in (X/8)..(2*X), PP X h t := by
      rw [intervalIntegral.integral_add (sq_integrable X h _ _)
        ((PP_integrable X h).intervalIntegrable.const_mul (2 * h)), intervalIntegral.integral_const_mul]
    rw [hsplit]
    have h1 := PP_integral_le X h (X/8) (2*X) hh0 hab
    have h2 := notPrime_sum_le X (by linarith)
    have h3 : ∫ t in (X/8)..(2*X), PP X h t ≤ h * (2 * √(4*X) * Real.log (4*X)) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hh0)
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ 2 * h)
    linarith
  have : (Q.card : ℝ) * (2 * a) * h ^ 2 ≤
      C_S * h * X * (Real.log X) ^ 2 + 2 * h * (h * (2 * √(4*X) * Real.log (4*X))) := by
    linarith
  simp only [a] at this
  linarith

end KC119

namespace KC119

open Real Finset MeasureTheory Filter Asymptotics

lemma primeCounting_le_card (Z : ℕ) :
    (Nat.primeCounting Z : ℝ) ≤ (((Icc 3 Z).filter Nat.Prime).card : ℝ) + 1 := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hsub : Nat.primesLE Z ⊆ insert 2 ((Icc 3 Z).filter Nat.Prime) := by
    intro p hp
    simp only [Nat.primesLE, Nat.primesBelow, mem_filter, mem_range] at hp
    rw [mem_insert, mem_filter, mem_Icc]
    by_cases h2 : p = 2
    · exact Or.inl h2
    · right
      have := hp.2.two_le
      exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have := card_le_card hsub
  have h3 := card_insert_le 2 ((Icc 3 Z).filter Nat.Prime)
  exact_mod_cast this.trans h3

theorem final : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
  ∀ x y : ℝ, (X : ℝ) ≤ x → y ≤ 2 * X → 3 * (Real.log X) ^ (85000000 : ℝ) ≤ y - x →
    ∃ N : ℕ, Even N ∧ x ≤ (N : ℝ) ∧ (N : ℝ) ≤ y ∧
      ∃ (p q : ℕ) (r : Fin 7 → ℕ),
        Nat.Prime p ∧ Nat.Prime q ∧ (∀ i : Fin 7, Nat.Prime (r i)) ∧ Function.Injective r ∧
        (∏ i : Fin 7, (r i : ℝ)) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) ∧
        N = p + (∏ i : Fin 7, r i) * q := by
  obtain ⟨C, hC, hMS⟩ := kc119_meanSquare
  set a : ℝ := 4849845 with ha_def
  have ha : 0 < a := by norm_num [a]
  have E1 : ∀ᶠ X : ℝ in atTop, 1000 ≤ X := eventually_ge_atTop 1000
  have E2 : ∀ᶠ X : ℝ in atTop, max (max 4 (2 * C + 1)) (2 * a) ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have E3 : ∀ᶠ X : ℝ in atTop, ‖Real.log X ^ (85000000:ℝ)‖ ≤ (1/150) * ‖X ^ (1:ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop (85000000:ℝ) one_pos).bound (by norm_num)
  have E4 : ∀ᶠ X : ℝ in atTop, ‖Real.log X ^ (2:ℝ)‖ ≤ (1/32) * ‖X ^ (1/2:ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ) < 1/2)).bound (by norm_num)
  have E5 : ∀ᶠ X : ℝ in atTop, ‖Real.log X‖ ≤ (1 / (400 * a)) * ‖id X‖ :=
    Real.isLittleO_log_id_atTop.bound (by positivity)
  have E6 : ∀ᶠ X : ℝ in atTop, 400 * a ≤ X := eventually_ge_atTop _
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (E1.and (E2.and (E3.and (E4.and (E5.and E6)))))
  refine ⟨X₀, fun X hX x y hxX hy hL => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hX₀ X hX
  set ℓ := Real.log X with hℓ
  have hℓ4 : 4 ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) e2
  have hℓC : 2 * C + 1 ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) e2
  have hℓa : 2 * a ≤ ℓ := le_trans (le_max_right _ _) e2
  have hX0 : 0 < X := by linarith
  -- the rpow power
  set R := ℓ ^ (85000000:ℝ) with hR
  have hR4 : ℓ ^ (4:ℕ) ≤ R := by
    rw [hR, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hRX : R ≤ X / 150 := by
    have h1 : ‖R‖ = R := Real.norm_of_nonneg (by positivity)
    have h2 : ‖X ^ (1:ℝ)‖ = X := by rw [Real.rpow_one, Real.norm_of_nonneg hX0.le]
    rw [h1, h2] at e3; linarith
  have hsq : 32 * ℓ ^ 2 ≤ √X := by
    have h1 : ‖ℓ ^ (2:ℝ)‖ = ℓ ^ 2 := by
      rw [Real.rpow_two, Real.norm_of_nonneg (by positivity)]
    have h2 : ‖X ^ (1/2:ℝ)‖ = √X := by
      rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [h1, h2] at e4; linarith
  have hlogX : ℓ ≤ X / (400 * a) := by
    have h1 : ‖ℓ‖ = ℓ := Real.norm_of_nonneg (by linarith)
    have h2 : ‖id X‖ = X := by simp [Real.norm_of_nonneg hX0.le]
    rw [h1, h2] at e5
    calc ℓ ≤ 1 / (400 * a) * X := e5
      _ = X / (400 * a) := by ring
  have hℓaX : 400 * a * ℓ ≤ X := by
    have := mul_le_mul_of_nonneg_left hlogX (by positivity : (0:ℝ) ≤ 400 * a)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  -- window length
  set h : ℝ := 3 * R / 2 with hh
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓ4' : ℓ ≤ ℓ ^ (4:ℕ) := by
    calc ℓ = ℓ ^ (1:ℕ) := (pow_one ℓ).symm
      _ ≤ ℓ ^ (4:ℕ) := pow_le_pow_right₀ hℓ1 (by norm_num)
  have h2a : 2 * a ≤ h := by rw [hh]; linarith
  have hpos : 0 < h := by linarith
  have hxy : 2 * h ≤ y - x := by rw [hh]; linarith
  -- Z
  set Z : ℕ := ⌊3 * X / (4 * a)⌋₊ with hZdef
  have hZ1 : (Z:ℝ) ≤ 3 * X / (4 * a) := Nat.floor_le (by positivity)
  have hZ2 : 3 * X / (4 * a) < (Z:ℝ) + 1 := Nat.lt_floor_add_one _
  have hZ : a * Z ≤ 3 * X / 4 := by
    have := mul_le_mul_of_nonneg_left hZ1 ha.le
    calc a * Z ≤ a * (3 * X / (4 * a)) := this
      _ = 3 * X / 4 := by field_simp
  have hZ2' : 3 * X < 4 * a * ((Z:ℝ) + 1) := by
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < 4 * a)).1 hZ2
    linarith
  have hZ7 : 7 ≤ Z := by
    by_contra hlt
    have : (Z:ℝ) ≤ 6 := by exact_mod_cast (by omega : Z ≤ 6)
    have h7 : 4 * a * ((Z:ℝ) + 1) ≤ 4 * a * 7 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hZX : (Z:ℝ) ≤ X := by
    calc (Z:ℝ) ≤ 3 * X / (4 * a) := hZ1
      _ ≤ X := by
          rw [div_le_iff₀ (by positivity)]
          have : X ≤ X * a := le_mul_of_one_le_right hX0.le (by norm_num [a])
          linarith
  -- prime count
  set cQ : ℝ := (((Icc 3 Z).filter Nat.Prime).card : ℝ) with hcQ
  have hπ := primeCounting_le_card Z
  have hψ1 := Chebyshev.psi_le_primeCounting_mul_log Z
  have hψ2 := Chebyshev.psi_ge_of_seven_le hZ7
  have hlogZ : Real.log (Z:ℝ) ≤ ℓ := Real.log_le_log (by exact_mod_cast (by omega : 0 < Z)) hZX
  have hlogZ0 : 0 ≤ Real.log (Z:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Z))
  have hπ0 : (0:ℝ) ≤ Nat.primeCounting Z := Nat.cast_nonneg _
  have hcount1 : (Z:ℝ) * Real.log 2 ≤ (cQ + 1) * ℓ := by
    calc (Z:ℝ) * Real.log 2 ≤ Nat.primeCounting Z * Real.log Z := hψ2.trans hψ1
      _ ≤ (cQ + 1) * ℓ := mul_le_mul hπ hlogZ hlogZ0 (by linarith)
  have hlog2 := Real.log_two_gt_d9
  -- key: 2a cQ ℓ ≥ 1.02 X
  have hkey : (102/100) * X ≤ 2 * a * cQ * ℓ := by
    have h1 : 2 * a * (Z:ℝ) * Real.log 2 ≤ 2 * a * ((cQ + 1) * ℓ) := by
      have := mul_le_mul_of_nonneg_left hcount1 (by positivity : (0:ℝ) ≤ 2 * a); linarith
    have h2 : (3 * X - 4 * a) * Real.log 2 ≤ 2 * a * (Z:ℝ) * 2 * Real.log 2 := by
      have : 3 * X - 4 * a ≤ 4 * a * (Z:ℝ) := by linarith
      have := mul_le_mul_of_nonneg_right this (Real.log_nonneg (by norm_num) : (0:ℝ) ≤ Real.log 2)
      linarith
    have h3 : (3 * X - 4 * a) * 0.6931471803 ≤ (3 * X - 4 * a) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2.le (by linarith)
    linarith
  -- the error terms
  have hsqrt4 : √(4 * X) = 2 * √X := by
    rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog4 : Real.log (4 * X) ≤ 2 * ℓ := by
    rw [Real.log_mul (by norm_num) hX0.ne']
    have : Real.log 4 < 2 := by
      have := Real.log_two_lt_d9
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    linarith
  have hsX : √X * √X = X := Real.mul_self_sqrt hX0.le
  have hs0 : 0 ≤ √X := Real.sqrt_nonneg _
  have herr1 : C * ℓ ^ 3 ≤ h / 3 := by
    have : C * ℓ ^ 3 ≤ ℓ ^ 4 / 2 := by
      have : C ≤ ℓ / 2 := by linarith
      have h3 : 0 ≤ ℓ ^ 3 := by positivity
      calc C * ℓ ^ 3 ≤ ℓ / 2 * ℓ ^ 3 := mul_le_mul_of_nonneg_right this h3
        _ = ℓ ^ 4 / 2 := by ring
    rw [hh]; linarith
  have herr2 : 8 * √X * Real.log (4 * X) * ℓ ≤ X / 2 := by
    have h1 : 8 * √X * Real.log (4 * X) * ℓ ≤ 8 * √X * (2 * ℓ) * ℓ := by
      have : 0 ≤ 8 * √X := by positivity
      have := mul_le_mul_of_nonneg_left hlog4 this
      have := mul_le_mul_of_nonneg_right this (by linarith : (0:ℝ) ≤ ℓ)
      linarith
    have h2 : 16 * √X * ℓ ^ 2 ≤ X / 2 := by
      have := mul_le_mul_of_nonneg_right hsq hs0
      linarith
    linarith
  have hcount : C * h * X * ℓ ^ 2 + 2 * h * (h * (2 * √(4*X) * Real.log (4*X))) <
      cQ * (2 * a) * h ^ 2 := by
    rw [hsqrt4]
    have hℓ0 : 0 < ℓ := by linarith
    refine lt_of_mul_lt_mul_right ?_ hℓ0.le
    have t1 : C * h * X * ℓ ^ 2 * ℓ ≤ h ^ 2 * X / 3 := by
      have : C * h * X * ℓ ^ 2 * ℓ = (C * ℓ ^ 3) * (h * X) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right herr1 (by positivity : (0:ℝ) ≤ h * X)
      linarith
    have t2 : 2 * h * (h * (2 * (2 * √X) * Real.log (4*X))) * ℓ ≤ h ^ 2 * X / 2 := by
      have : 2 * h * (h * (2 * (2 * √X) * Real.log (4*X))) * ℓ =
          h ^ 2 * (8 * √X * Real.log (4 * X) * ℓ) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left herr2 (by positivity : (0:ℝ) ≤ h ^ 2)
      linarith
    have t3 : h ^ 2 * ((102/100) * X) ≤ cQ * (2 * a) * h ^ 2 * ℓ := by
      have := mul_le_mul_of_nonneg_left hkey (by positivity : (0:ℝ) ≤ h ^ 2)
      linarith
    have hX2 : 0 < h ^ 2 * X := by positivity
    linarith
  -- mean square instance
  have hMS' : ∫ t in (X/8)..(2*X), (|S X h t - h|) ^ 2 ≤ C * h * X * (Real.log X) ^ 2 :=
    hMS X h e1 (by linarith) (by rw [hh]; linarith)
  exact core C X h x y Z hMS' e1 hℓ4 h2a hxX hy hxy hZ hcount

end KC119
theorem Conjectures.Goldbach.KcTargetThm119ShortIntervals : (∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
  ∀ x y : ℝ, (X : ℝ) ≤ x → y ≤ 2 * X → 3 * (Real.log X) ^ (85000000 : ℝ) ≤ y - x →
    ∃ N : ℕ, Even N ∧ x ≤ (N : ℝ) ∧ (N : ℝ) ≤ y ∧
      ∃ (p q : ℕ) (r : Fin 7 → ℕ),
        Nat.Prime p ∧ Nat.Prime q ∧ (∀ i : Fin 7, Nat.Prime (r i)) ∧ Function.Injective r ∧
        (∏ i : Fin 7, (r i : ℝ)) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) ∧
        N = p + (∏ i : Fin 7, r i) * q) := by
  exact KC119.final

