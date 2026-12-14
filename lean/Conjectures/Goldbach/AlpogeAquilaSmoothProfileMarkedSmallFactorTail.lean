import Mathlib
import Conjectures.Goldbach.AlpogeAquilaSmoothProfileMarkedSmallFactorTail.PrimeSums
import Conjectures.Goldbach.AlpogeAquilaSmoothProfileMarkedSmallFactorTail.HenriotEuler
import Conjectures.Goldbach.AlpogeAquilaSmoothProfileMarkedSmallFactorTail.HenriotSieve

/-!
# Joint Small-Factor and High-Rank Loss for Smooth Profiles

Proves `Conjectures.Goldbach.AlpogeAquilaSmoothProfileMarkedSmallFactorTail`
via Fourier inversion, Euler-product factorization of the Möbius divisor sum,
3-regime frequency splitting (`PrimeSums`), and the shifted-prime Henriot
sieve upper bound (`HenriotSieve`).
-/

namespace AlpogeAquilaSmoothTail

open scoped BigOperators
open Filter MeasureTheory Topology

noncomputable section

/-! ## 1. Even Power-Decay Integrals over ℝ -/

private lemma integrableOn_Ioi_one_add_rpow {a c : ℝ} (ha : a < -1) (hc : 0 ≤ c) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ a) (Set.Ioi c) volume := by
  have hcont : ContinuousOn (fun x : ℝ => (1 + x) ^ a) (Set.Icc c (max c 1)) := by
    intro x hx
    refine (ContinuousAt.rpow_const (f := fun y : ℝ => 1 + y) (p := a)
      (continuousAt_const.add continuousAt_id) (Or.inl (by linarith [hx.1]))).continuousWithinAt
  have hint1 : IntegrableOn (fun x : ℝ => (1 + x) ^ a) (Set.Ioc c (max c 1)) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hdom : IntegrableOn (fun x : ℝ => x ^ a) (Set.Ioi (max c 1)) volume :=
    integrableOn_Ioi_rpow_of_lt ha (lt_of_lt_of_le zero_lt_one (le_max_right c 1))
  have hint2 : IntegrableOn (fun x : ℝ => (1 + x) ^ a) (Set.Ioi (max c 1)) volume := by
    have hcont2 : ContinuousOn (fun x : ℝ => (1 + x) ^ a) (Set.Ioi (max c 1)) := by
      intro x hx
      have hx1 : 1 < x := lt_of_le_of_lt (le_max_right c 1) hx
      exact (ContinuousAt.rpow_const (f := fun y : ℝ => 1 + y) (p := a)
        (continuousAt_const.add continuousAt_id) (Or.inl (by linarith))).continuousWithinAt
    refine hdom.mono' (hcont2.aestronglyMeasurable measurableSet_Ioi) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 < x := lt_of_le_of_lt (le_max_right c 1) hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) a)]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hsub : Set.Ioi c ⊆ Set.Ioc c (max c 1) ∪ Set.Ioi (max c 1) := by
    intro x hx
    by_cases h : x ≤ max c 1
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr (lt_of_not_ge h)
  exact (hint1.union hint2).mono_set hsub

private lemma integral_Ioi_one_add_rpow {a c : ℝ} (ha : a < -1) (hc : 0 ≤ c) :
    ∫ x in Set.Ioi c, (1 + x) ^ a = (1 + c) ^ (a + 1) / (-(a + 1)) := by
  have ha1 : a + 1 ≠ 0 := by linarith
  have hderiv : ∀ x ∈ Set.Ici c,
      HasDerivAt (fun y : ℝ => (1 + y) ^ (a + 1) / (a + 1)) ((1 + x) ^ a) x := by
    intro x hx
    have hpos : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => (1 + y) ^ (a + 1))
        ((a + 1) * (1 + x) ^ ((a + 1) - 1) * 1) x := by
      convert h1.rpow_const (p := a + 1) (Or.inl hpos.ne') using 1; ring
    have h3 : HasDerivAt (fun y : ℝ => (1 + y) ^ (a + 1) / (a + 1))
        (((a + 1) * (1 + x) ^ ((a + 1) - 1) * 1) / (a + 1)) x :=
      h2.div_const (a + 1)
    convert h3 using 1
    rw [show (a + 1) - 1 = a by ring, mul_one, mul_div_cancel_left₀ _ ha1]
  have htend : Tendsto (fun y : ℝ => (1 + y) ^ (a + 1) / (a + 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun y : ℝ => 1 + y) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    have h2 : Tendsto (fun u : ℝ => u ^ (a + 1)) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (show 0 < -(a + 1) by linarith) |> fun h => by
        simpa [neg_neg] using h
    have h3 := (h2.comp h1).div_const (a + 1)
    simpa using h3
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    hderiv (integrableOn_Ioi_one_add_rpow ha hc) htend
  rw [hval]
  field_simp [ha1]; ring

private lemma integrable_one_add_abs_rpow {a : ℝ} (ha : a < -1) :
    Integrable (fun x : ℝ => (1 + |x|) ^ a) volume := by
  have hint_pos : IntegrableOn (fun x : ℝ => (1 + |x|) ^ a) (Set.Ioi 0) volume := by
    refine (integrableOn_Ioi_one_add_rpow ha le_rfl).congr_fun ?_ measurableSet_Ioi
    intro x hx; dsimp only; rw [abs_of_pos (Set.mem_Ioi.mp hx)]
  have hint_neg : IntegrableOn (fun x : ℝ => (1 + |x|) ^ a) (Set.Iio 0) volume := by
    have h1 : Integrable (Set.indicator (Set.Ioi 0) (fun x : ℝ => (1 + |x|) ^ a)) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hint_pos
    have h2 := h1.comp_neg
    refine (integrable_indicator_iff measurableSet_Iio).mp ?_
    refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x < 0
    · have hx' : -x ∈ Set.Ioi (0 : ℝ) := by simp [Set.mem_Ioi]; linarith
      have hx'' : x ∈ Set.Iio (0 : ℝ) := hx
      simp [Set.indicator_of_mem hx', Set.indicator_of_mem hx'', abs_neg]
    · have hx' : -x ∉ Set.Ioi (0 : ℝ) := by simp [Set.mem_Ioi]; linarith
      have hx'' : x ∉ Set.Iio (0 : ℝ) := hx
      simp [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx'']
  have hcompl : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ))ᶜ = {(0 : ℝ)} := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_singleton_iff]
    constructor
    · intro h; push Not at h; linarith
    · intro h; subst h; simp
  have hunion : IntegrableOn (fun x : ℝ => (1 + |x|) ^ a) (Set.Iio 0 ∪ Set.Ioi 0) volume :=
    hint_neg.union hint_pos
  have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) =ᵐ[volume] (Set.univ : Set ℝ) := by
    rw [MeasureTheory.ae_eq_univ, hcompl]; simp
  rw [← integrableOn_univ]
  exact hunion.congr_set_ae hae.symm

private lemma setIntegral_abs_gt_one_add_rpow {a c : ℝ} (ha : a < -1) (hc : 0 ≤ c) :
    ∫ x in {x : ℝ | c < |x|}, (1 + |x|) ^ a = 2 * ((1 + c) ^ (a + 1) / (-(a + 1))) := by
  have hset : {x : ℝ | c < |x|} = Set.Iio (-c) ∪ Set.Ioi c := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint (Set.Iio (-c)) (Set.Ioi c) := by
    rw [Set.disjoint_left]; intro x h1 h2
    simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith
  have hint : Integrable (fun x : ℝ => (1 + |x|) ^ a) volume := integrable_one_add_abs_rpow ha
  rw [hset, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hpos_eq : ∫ x in Set.Ioi c, (1 + |x|) ^ a = (1 + c) ^ (a + 1) / (-(a + 1)) := by
    rw [← integral_Ioi_one_add_rpow ha hc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [abs_of_pos (lt_of_le_of_lt hc hx)]
  have hneg_eq : ∫ x in Set.Iio (-c), (1 + |x|) ^ a = ∫ x in Set.Ioi c, (1 + |x|) ^ a := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (Set.indicator (Set.Ioi c) (fun x : ℝ => (1 + |x|) ^ a)) (-1)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hcomp
    rw [← hcomp]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x < -c
    · have h1 : x ∈ Set.Iio (-c) := hx
      have h2 : -x ∈ Set.Ioi c := by simp only [Set.mem_Ioi]; linarith
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, abs_neg]
    · have h1 : x ∉ Set.Iio (-c) := hx
      have h2 : -x ∉ Set.Ioi c := by simp only [Set.mem_Ioi]; linarith
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hneg_eq, hpos_eq]; ring

private lemma integral_univ_one_add_abs_rpow {a : ℝ} (ha : a < -1) :
    ∫ x : ℝ, (1 + |x|) ^ a = 2 / (-(a + 1)) := by
  have hae : ({x : ℝ | (0 : ℝ) < |x|}) =ᵐ[volume] (Set.univ : Set ℝ) := by
    rw [MeasureTheory.ae_eq_univ]
    have hset : ({x : ℝ | (0 : ℝ) < |x|})ᶜ = {(0 : ℝ)} := by
      ext x; simp [abs_pos]
    rw [hset]; simp
  rw [← MeasureTheory.setIntegral_univ, ← MeasureTheory.setIntegral_congr_set hae,
      setIntegral_abs_gt_one_add_rpow ha le_rfl]
  simp [Real.one_rpow, div_eq_mul_inv]

/-! ## 2. Fourier Inversion and Möbius Divisor-Sum Factorization -/

private lemma fourier_inversion_smooth {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) {A : ℝ} (hA : 0 < A)
    (hdecay : ∀ ξ : ℝ,
      ‖∫ t : ℝ, (g t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))‖ ≤ A / (1 + |ξ|) ^ 3) :
    ∀ t : ℝ, (g t : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ ξ : ℝ, (∫ s : ℝ, (g s : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))) *
          Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) := by
  let f : ℝ → ℂ := fun t => (g t : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp hg_cont
  have hf_supp : HasCompactSupport f := hg_supp.comp_left Complex.ofReal_zero
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
  -- Relate FourierTransform.fourier f w to g_hat (-2π w)!
  have hF_eq : ∀ w : ℝ, FourierTransform.fourier f w =
      ∫ s : ℝ, (g s : ℂ) * Complex.exp (Complex.I * ((-2 * Real.pi * w : ℝ) : ℂ) * (s : ℂ)) := by
    intro w
    rw [Real.fourier_eq]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [f, Circle.smul_def, smul_eq_mul, RCLike.inner_apply, conj_trivial, Real.fourierChar_apply]
    rw [mul_comm]
    congr 2
    push_cast; ring
  have hF_int : Integrable (FourierTransform.fourier f) volume := by
    have hF_cont : Continuous (FourierTransform.fourier f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf_int
    have hdom_raw : Integrable (fun ξ : ℝ => A * (1 + |ξ|) ^ (-3 : ℝ)) volume :=
      (integrable_one_add_abs_rpow (by norm_num : (-3 : ℝ) < -1)).const_mul A
    have hdom : Integrable (fun w : ℝ => A * (1 + |-2 * Real.pi * w|) ^ (-3 : ℝ)) volume :=
      hdom_raw.comp_mul_left' (by positivity : (-2 * Real.pi : ℝ) ≠ 0)
    refine hdom.mono' hF_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    rw [hF_eq w]
    have h1 := hdecay (-2 * Real.pi * w)
    have heq : A / (1 + |-2 * Real.pi * w|) ^ 3 = A * (1 + |-2 * Real.pi * w|) ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast, div_eq_mul_inv]
    rwa [heq] at h1
  have hinv := hf_cont.fourierInv_fourier_eq hf_int hF_int
  intro t
  have ht := congr_fun hinv t
  dsimp only [f] at ht
  rw [← ht, Real.fourierInv_eq]
  have hsub : ∫ v : ℝ, Real.fourierChar (inner ℝ v t) • FourierTransform.fourier f v =
      ∫ v : ℝ, (∫ s : ℝ, (g s : ℂ) * Complex.exp (Complex.I * ((-2 * Real.pi * v : ℝ) : ℂ) * (s : ℂ))) *
        Complex.exp (-Complex.I * ((-2 * Real.pi * v : ℝ) : ℂ) * (t : ℂ)) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    rw [hF_eq v]
    simp only [Circle.smul_def, smul_eq_mul, RCLike.inner_apply, conj_trivial, Real.fourierChar_apply]
    rw [mul_comm]
    congr 2
    push_cast; ring
  rw [hsub]
  let H : ℝ → ℂ := fun ξ =>
    (∫ s : ℝ, (g s : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))) *
      Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left H (-2 * Real.pi)
  have hnorm : |(-2 * Real.pi)⁻¹| = 1 / (2 * Real.pi) := by
    rw [abs_inv, show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * Real.pi), one_div]
  rw [hnorm, Complex.real_smul] at hcomp
  exact hcomp

private lemma divisor_moebius_cexp_prod {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (ξ : ℝ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) *
        Complex.exp (-Complex.I * (ξ : ℂ) * ((Real.log (d : ℝ) / Real.log (N : ℝ)) : ℂ)) =
      ∏ p ∈ n.primeFactors,
        (1 - Complex.exp (-Complex.I * (ξ : ℂ) * ((Real.log (p : ℝ) / Real.log (N : ℝ)) : ℂ))) := by
  let h : ℕ → ℂ := fun d =>
    Complex.exp (-Complex.I * (ξ : ℂ) * ((Real.log (d : ℝ) / Real.log (N : ℝ)) : ℂ))
  let F : ℕ → ℂ := fun m => ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) * h d
  change F n = ∏ p ∈ n.primeFactors, (1 - h p)
  have hh1 : h 1 = 1 := by simp [h]
  have hh_mul : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → h (a * b) = h a * h b := by
    intro a b ha hb
    simp only [h, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hF_mul : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → F (a * b) = F a * F b := by
    intro a b ha hb hcop
    have hdiv_eq : (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun xy => xy.1 * xy.2) := by
      ext k
      simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨hk_dvd, hab0⟩
        set d := Nat.gcd k a
        have hd_k : d ∣ k := Nat.gcd_dvd_left k a
        have hd_a : d ∣ a := Nat.gcd_dvd_right k a
        have hd0 : d ≠ 0 := fun h0 => ha (Nat.eq_zero_of_zero_dvd (h0 ▸ hd_a))
        set e := k / d
        have hde : d * e = k := Nat.mul_div_cancel' hd_k
        have he_b : e ∣ b := by
          have hcop_ed : Nat.Coprime e (a / d) := by
            rw [Nat.coprime_iff_gcd_eq_one]
            have hmul := Nat.gcd_mul_left d e (a / d)
            rw [hde, Nat.mul_div_cancel' hd_a] at hmul
            have h1 : d * 1 = d * Nat.gcd e (a / d) := by rw [mul_one, ← hmul]
            exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) h1).symm
          have hdvd_prod : e ∣ (a / d) * b := by
            have h1 : d * e ∣ d * ((a / d) * b) := by
              rw [← mul_assoc, Nat.mul_div_cancel' hd_a, hde]; exact hk_dvd
            exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hd0)).mp h1
          exact hcop_ed.dvd_of_dvd_mul_left hdvd_prod
        exact ⟨d, e, ⟨⟨hd_a, ha⟩, ⟨he_b, hb⟩⟩, hde⟩
      · rintro ⟨d, e, ⟨⟨hd_a, _⟩, ⟨he_b, _⟩⟩, rfl⟩
        exact ⟨mul_dvd_mul hd_a he_b, mul_ne_zero ha hb⟩
    have hinj : Set.InjOn (fun xy : ℕ × ℕ => xy.1 * xy.2) ↑(a.divisors ×ˢ b.divisors) := by
      rintro ⟨d₁, e₁⟩ h1 ⟨d₂, e₂⟩ h2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h1 h2
      have hc12 : Nat.Coprime d₁ e₂ := hcop.coprime_dvd_left h1.1.1 |>.coprime_dvd_right h2.2.1
      have hc21 : Nat.Coprime d₂ e₁ := hcop.coprime_dvd_left h2.1.1 |>.coprime_dvd_right h1.2.1
      have hd12 : d₁ ∣ d₂ := hc12.dvd_of_dvd_mul_right ⟨e₁, by linarith⟩
      have hd21 : d₂ ∣ d₁ := hc21.dvd_of_dvd_mul_right ⟨e₂, by linarith⟩
      have hd_eq : d₁ = d₂ := Nat.dvd_antisymm hd12 hd21
      subst hd_eq
      have hd1_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos h1.1.1 (Nat.pos_of_ne_zero ha)
      have he_eq : e₁ = e₂ := Nat.eq_of_mul_eq_mul_left hd1_pos heq
      rw [he_eq]
    dsimp only [F]
    rw [hdiv_eq, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
    have hd_a := (Nat.mem_divisors.mp hd).1
    have he_b := (Nat.mem_divisors.mp he).1
    have hd0 : d ≠ 0 := fun h0 => ha (Nat.eq_zero_of_zero_dvd (h0 ▸ hd_a))
    have he0 : e ≠ 0 := fun h0 => hb (Nat.eq_zero_of_zero_dvd (h0 ▸ he_b))
    have hcop_de : Nat.Coprime d e := (hcop.coprime_dvd_left hd_a).coprime_dvd_right he_b
    have hmu : ArithmeticFunction.moebius (d * e) =
        ArithmeticFunction.moebius d * ArithmeticFunction.moebius e :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_de
    rw [hmu, Int.cast_mul, hh_mul hd0 he0]
    ring
  have hF_pp : ∀ {p k : ℕ}, Nat.Prime p → 1 ≤ k → F (p ^ k) = 1 - h p := by
    intro p k hp hk
    dsimp only [F]
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : ((ArithmeticFunction.moebius (p ^ 0) : ℤ) : ℂ) * h (p ^ 0) = 1 := by
      simp [hh1]
    have h1 : ((ArithmeticFunction.moebius (p ^ 1) : ℤ) : ℂ) * h (p ^ 1) = -h p := by
      simp [ArithmeticFunction.moebius_apply_prime hp]
    have hrest : ∑ j ∈ Finset.range m,
        ((ArithmeticFunction.moebius (p ^ (j + 1 + 1)) : ℤ) : ℂ) * h (p ^ (j + 1 + 1)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnsq : ¬ Squarefree (p ^ (j + 1 + 1)) := by
        intro hsq
        have hdvd : p * p ∣ p ^ (j + 1 + 1) := by
          rw [← pow_two]; exact Nat.pow_dvd_pow p (by omega)
        exact hp.not_isUnit (hsq p hdvd)
      have hmu0 : ArithmeticFunction.moebius (p ^ (j + 1 + 1)) = 0 :=
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
      simp [hmu0]
    rw [hrest, h1, h0]; ring
  have hn0 : n ≠ 0 := by omega
  have hfac : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
    have h1 := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h1
    exact h1.symm
  have hprod_F : ∀ S : Finset ℕ, S ⊆ n.primeFactors →
      F (∏ p ∈ S, p ^ (n.factorization p)) = ∏ p ∈ S, (1 - h p) := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro _; simp [F, hh1]
    | cons q s hqs ih =>
      intro hsub
      have hq_mem : q ∈ n.primeFactors := hsub (Finset.mem_cons_self q s)
      have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
      have hq_k : 1 ≤ n.factorization q :=
        Nat.Prime.factorization_pos_of_dvd hq_pr hn0 (Nat.dvd_of_mem_primeFactors hq_mem)
      have hs_sub : s ⊆ n.primeFactors := fun p hp => hsub (Finset.mem_cons_of_mem hp)
      have hq0 : q ^ (n.factorization q) ≠ 0 := pow_ne_zero _ hq_pr.ne_zero
      have hs0 : ∏ p ∈ s, p ^ (n.factorization p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs_sub hp)).ne_zero
      have hcop : Nat.Coprime (q ^ (n.factorization q)) (∏ p ∈ s, p ^ (n.factorization p)) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hp_pr := Nat.prime_of_mem_primeFactors (hs_sub hp)
        have hne : q ≠ p := fun heq => hqs (heq ▸ hp)
        exact ((Nat.coprime_primes hq_pr hp_pr).mpr hne).pow _ _
      rw [Finset.prod_cons, Finset.prod_cons, hF_mul hq0 hs0 hcop, hF_pp hq_pr hq_k, ih hs_sub]
  conv_lhs => rw [hfac]
  exact hprod_F n.primeFactors subset_rfl

/-! ## 3. Pointwise Marked Weight Bound on Divisor Sums -/

private lemma markedWeight_le_all (N : ℕ) (hN : 2 ≤ N) {ρ : ℝ} (hρ0 : 0 < ρ) (ξ : ℝ) (p : ℕ) :
    markedWeight N ρ ξ p ≤ 11 / 5 := by
  by_cases hp0 : p = 0
  · subst hp0; unfold markedWeight; split_ifs <;> simp <;> norm_num
  · exact markedWeight_le N hN hρ0 ξ (by omega)

private lemma sin_prod_le_markedWeight {N n K : ℕ} {ρ : ℝ} (hN : 2 ≤ N) (hn : 2 ≤ n)
    (hρ0 : 0 < ρ) (hK : K ≤ n.primeFactors.card) (hmin : (n.minFac : ℝ) ≤ (N : ℝ) ^ ρ) (ξ : ℝ) :
    ∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|) ≤
      min 1 (Real.sqrt (|ξ| * ρ)) * (10 / 11 : ℝ) ^ K * radProd (markedWeight N ρ ξ) n := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hpt : ∀ p ∈ n.primeFactors,
      2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))| ≤
        (10 / 11 : ℝ) * markedWeight N ρ ξ p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
    unfold markedWeight
    split_ifs with h
    · obtain ⟨hξρ, hpN⟩ := h
      have hlogp : Real.log (p : ℝ) ≤ ρ * Real.log (N : ℝ) := by
        have h1 := Real.log_le_log (by exact_mod_cast hpr.pos) hpN
        rwa [Real.log_rpow hNpos] at h1
      have hratio : Real.log (p : ℝ) / Real.log (N : ℝ) ≤ ρ := (div_le_iff₀ hlogN_pos).mpr hlogp
      have hprod_le1 : |ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hratio (abs_nonneg _)).trans hξρ
      have hprod_nn : 0 ≤ |ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ)) := by positivity
      have hsin : 2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))| ≤
          |ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ)) := by
        have h1 := two_abs_sin_half_le_abs (ξ * Real.log (p : ℝ) / Real.log (N : ℝ))
        have harg : ξ * Real.log (p : ℝ) / Real.log (N : ℝ) / 2 =
            ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)) := by ring
        rw [harg, abs_div, abs_mul, abs_of_nonneg hlogp_nn, abs_of_pos hlogN_pos] at h1
        linarith [show |ξ| * Real.log (p : ℝ) / Real.log (N : ℝ) = |ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ)) by ring]
      have hsq_le : |ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ)) ≤
          Real.sqrt (|ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ))) := by
        have h1 : Real.sqrt (|ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ))) ≤ 1 :=
          (Real.sqrt_le_sqrt hprod_le1).trans (by simp)
        calc |ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ))
            = Real.sqrt (|ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ))) *
              Real.sqrt (|ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ))) := (Real.mul_self_sqrt hprod_nn).symm
          _ ≤ 1 * Real.sqrt (|ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ))) :=
              mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ = Real.sqrt (|ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ))) := one_mul _
      calc 2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|
          ≤ Real.sqrt (|ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ))) := hsin.trans hsq_le
        _ = (10 / 11 : ℝ) * ((11 / 10 : ℝ) * Real.sqrt (|ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ)))) := by ring
    · ring_nf; rfl
  have hpowK : (10 / 11 : ℝ) ^ n.primeFactors.card ≤ (10 / 11 : ℝ) ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
  have hprod_le : ∀ (S : Finset ℕ) (f₁ f₂ : ℕ → ℝ),
      (∀ p ∈ S, 0 ≤ f₁ p) → (∀ p ∈ S, f₁ p ≤ f₂ p) → ∏ p ∈ S, f₁ p ≤ ∏ p ∈ S, f₂ p := by
    intro S f₁ f₂ h0 hle
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul (hle a (Finset.mem_cons_self a s))
        (ih (fun p hp => h0 p (Finset.mem_cons_of_mem hp)) (fun p hp => hle p (Finset.mem_cons_of_mem hp)))
        (Finset.prod_nonneg fun p hp => h0 p (Finset.mem_cons_of_mem hp))
        ((h0 a (Finset.mem_cons_self a s)).trans (hle a (Finset.mem_cons_self a s)))
  by_cases hξρ : |ξ| * ρ ≤ 1
  · -- Save an extra √(|ξ| ρ) at q = n.minFac!
    set q := n.minFac
    have hq_pr : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, Nat.minFac_dvd n, by omega⟩
    have hq_bd : 2 * |Real.sin (ξ * Real.log (q : ℝ) / (2 * Real.log (N : ℝ)))| ≤
        Real.sqrt (|ξ| * ρ) * ((10 / 11 : ℝ) * markedWeight N ρ ξ q) := by
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq_pr.one_lt.le)
      have hlogq : Real.log (q : ℝ) ≤ ρ * Real.log (N : ℝ) := by
        have h1 := Real.log_le_log (by exact_mod_cast hq_pr.pos) hmin
        rwa [Real.log_rpow hNpos] at h1
      have hratio : Real.log (q : ℝ) / Real.log (N : ℝ) ≤ ρ := (div_le_iff₀ hlogN_pos).mpr hlogq
      have hprod_nn : 0 ≤ |ξ| * (Real.log (q : ℝ) / Real.log (N : ℝ)) := by positivity
      have hsin : 2 * |Real.sin (ξ * Real.log (q : ℝ) / (2 * Real.log (N : ℝ)))| ≤
          |ξ| * (Real.log (q : ℝ) / Real.log (N : ℝ)) := by
        have h1 := two_abs_sin_half_le_abs (ξ * Real.log (q : ℝ) / Real.log (N : ℝ))
        have harg : ξ * Real.log (q : ℝ) / Real.log (N : ℝ) / 2 =
            ξ * Real.log (q : ℝ) / (2 * Real.log (N : ℝ)) := by ring
        rw [harg, abs_div, abs_mul, abs_of_nonneg hlogq_nn, abs_of_pos hlogN_pos] at h1
        linarith [show |ξ| * Real.log (q : ℝ) / Real.log (N : ℝ) = |ξ| * (Real.log (q : ℝ) / Real.log (N : ℝ)) by ring]
      have hmw : markedWeight N ρ ξ q =
          (11 / 10 : ℝ) * Real.sqrt (|ξ| * (Real.log (q : ℝ) / Real.log (N : ℝ))) := by
        unfold markedWeight; rw [if_pos ⟨hξρ, hmin⟩]
      rw [hmw]
      calc 2 * |Real.sin (ξ * Real.log (q : ℝ) / (2 * Real.log (N : ℝ)))|
          ≤ |ξ| * (Real.log (q : ℝ) / Real.log (N : ℝ)) := hsin
        _ = Real.sqrt (|ξ| * (Real.log (q : ℝ) / Real.log (N : ℝ))) *
            Real.sqrt (|ξ| * (Real.log (q : ℝ) / Real.log (N : ℝ))) := (Real.mul_self_sqrt hprod_nn).symm
        _ ≤ Real.sqrt (|ξ| * ρ) * Real.sqrt (|ξ| * (Real.log (q : ℝ) / Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hratio (abs_nonneg _))) (Real.sqrt_nonneg _)
        _ = Real.sqrt (|ξ| * ρ) *
            ((10 / 11 : ℝ) * ((11 / 10 : ℝ) * Real.sqrt (|ξ| * (Real.log (q : ℝ) / Real.log (N : ℝ))))) := by ring
    have hmin_eq : min 1 (Real.sqrt (|ξ| * ρ)) = Real.sqrt (|ξ| * ρ) :=
      min_eq_right ((Real.sqrt_le_sqrt hξρ).trans (by simp))
    rw [hmin_eq, ← Finset.mul_prod_erase n.primeFactors _ hq_mem]
    have herase : ∏ p ∈ n.primeFactors.erase q,
          (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|) ≤
        ∏ p ∈ n.primeFactors.erase q, ((10 / 11 : ℝ) * markedWeight N ρ ξ p) :=
      hprod_le _ _ _ (fun _ _ => by positivity) (fun p hp => hpt p (Finset.mem_of_mem_erase hp))
    have hprod_tot : ∏ p ∈ n.primeFactors, ((10 / 11 : ℝ) * markedWeight N ρ ξ p) =
        (10 / 11 : ℝ) ^ n.primeFactors.card * radProd (markedWeight N ρ ξ) n := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]; rfl
    calc (2 * |Real.sin (ξ * Real.log (q : ℝ) / (2 * Real.log (N : ℝ)))|) *
          ∏ p ∈ n.primeFactors.erase q, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)
        ≤ (Real.sqrt (|ξ| * ρ) * ((10 / 11 : ℝ) * markedWeight N ρ ξ q)) *
          ∏ p ∈ n.primeFactors.erase q, ((10 / 11 : ℝ) * markedWeight N ρ ξ p) :=
          mul_le_mul hq_bd herase (Finset.prod_nonneg fun _ _ => by positivity)
            (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (markedWeight_nonneg _ _ _ _)))
      _ = Real.sqrt (|ξ| * ρ) * ∏ p ∈ n.primeFactors, ((10 / 11 : ℝ) * markedWeight N ρ ξ p) := by
          rw [mul_assoc, Finset.mul_prod_erase n.primeFactors (fun p => (10 / 11 : ℝ) * markedWeight N ρ ξ p) hq_mem]
      _ = Real.sqrt (|ξ| * ρ) * ((10 / 11 : ℝ) ^ n.primeFactors.card * radProd (markedWeight N ρ ξ) n) := by
          rw [hprod_tot]
      _ ≤ Real.sqrt (|ξ| * ρ) * ((10 / 11 : ℝ) ^ K * radProd (markedWeight N ρ ξ) n) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpowK (radProd_nonneg (markedWeight_nonneg N ρ ξ) n))
            (Real.sqrt_nonneg _)
      _ = _ := by ring
  · push Not at hξρ
    have hmin_eq : min 1 (Real.sqrt (|ξ| * ρ)) = 1 :=
      min_eq_left ((by simp : (1 : ℝ) = Real.sqrt 1).trans_le (Real.sqrt_le_sqrt hξρ.le))
    rw [hmin_eq, one_mul]
    calc ∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)
        ≤ ∏ p ∈ n.primeFactors, ((10 / 11 : ℝ) * markedWeight N ρ ξ p) :=
          hprod_le _ _ _ (fun _ _ => by positivity) hpt
      _ = (10 / 11 : ℝ) ^ n.primeFactors.card * radProd (markedWeight N ρ ξ) n := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]; rfl
      _ ≤ (10 / 11 : ℝ) ^ K * radProd (markedWeight N ρ ξ) n :=
          mul_le_mul_of_nonneg_right hpowK (radProd_nonneg (markedWeight_nonneg N ρ ξ) n)

/-! ## 3b. Self-Contained Finset Helpers and Pointwise Divisor-Sum Integral Bound -/

private lemma prod_le_prod_nonneg {S : Finset ℕ} {f₁ f₂ : ℕ → ℝ}
    (h0 : ∀ p ∈ S, 0 ≤ f₁ p) (hle : ∀ p ∈ S, f₁ p ≤ f₂ p) :
    ∏ p ∈ S, f₁ p ≤ ∏ p ∈ S, f₂ p := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact mul_le_mul (hle a (Finset.mem_cons_self a s))
      (ih (fun p hp => h0 p (Finset.mem_cons_of_mem hp)) (fun p hp => hle p (Finset.mem_cons_of_mem hp)))
      (Finset.prod_nonneg fun p hp => h0 p (Finset.mem_cons_of_mem hp))
      ((h0 a (Finset.mem_cons_self a s)).trans (hle a (Finset.mem_cons_self a s)))

private lemma continuous_finset_prod_aux {α : Type*} [TopologicalSpace α] {S : Finset ℕ}
    {f : ℕ → α → ℝ} (hf : ∀ p ∈ S, Continuous (f p)) :
    Continuous (fun x => ∏ p ∈ S, f p x) := by
  induction S using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s has ih =>
    have hEq : (fun x => ∏ p ∈ Finset.cons a s has, f p x) =
        fun x => f a x * ∏ p ∈ s, f p x := by
      ext x; rw [Finset.prod_cons]
    rw [hEq]
    exact (hf a (Finset.mem_cons_self a s)).mul (ih fun p hp => hf p (Finset.mem_cons_of_mem hp))

private lemma norm_finset_prod_aux {S : Finset ℕ} (f : ℕ → ℂ) :
    ‖∏ p ∈ S, f p‖ = ∏ p ∈ S, ‖f p‖ := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s has ih => rw [Finset.prod_cons, Finset.prod_cons, norm_mul, ih]

private lemma integrable_finset_sum_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ℕ) {f : ℕ → ℝ → E} (hf : ∀ i ∈ S, Integrable (f i) volume) :
    Integrable (fun x => ∑ i ∈ S, f i x) volume := by
  induction S using Finset.cons_induction with
  | empty => simpa using (integrable_zero ℝ E volume)
  | cons a s has ih =>
    have hEq : (fun x => ∑ i ∈ Finset.cons a s has, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_cons]
    rw [hEq]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ℕ) {f : ℕ → ℝ → E} (hf : ∀ i ∈ S, Integrable (f i) volume) :
    ∫ x, (∑ i ∈ S, f i x) = ∑ i ∈ S, ∫ x, f i x := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    have hEq : (fun x => ∑ i ∈ Finset.cons a s has, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_cons]
    rw [hEq, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s))
      (integrable_finset_sum_aux s fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

private lemma sin_prod_integrable (N n : ℕ) :
    Integrable (fun ξ : ℝ =>
      (1 / (1 + |ξ|) ^ 3) *
        ∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|))
      volume := by
  have hcont : Continuous (fun ξ : ℝ =>
      (1 / (1 + |ξ|) ^ 3) *
        ∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) := by
    refine (continuous_const.div ((continuous_const.add continuous_abs).pow 3)
      (fun x => pow_ne_zero 3 (by linarith [abs_nonneg x] : (1 : ℝ) + |x| ≠ 0))).mul ?_
    exact continuous_finset_prod_aux fun p _ =>
      continuous_const.mul (continuous_abs.comp (Real.continuous_sin.comp
        ((continuous_id.mul continuous_const).div_const _)))
  have hdom : Integrable (fun ξ : ℝ => (2 : ℝ) ^ n.primeFactors.card * (1 + |ξ|) ^ (-3 : ℝ)) volume :=
    (integrable_one_add_abs_rpow (by norm_num : (-3 : ℝ) < -1)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  have hΦ_nn : 0 ≤ ∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|) :=
    Finset.prod_nonneg fun _ _ => by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hΦ_nn)]
  have hΦ_ub : ∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|) ≤
      (2 : ℝ) ^ n.primeFactors.card := by
    calc ∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)
        ≤ ∏ _p ∈ n.primeFactors, (2 : ℝ) :=
          prod_le_prod_nonneg (fun _ _ => by positivity) fun p _ => by
            linarith [Real.abs_sin_le_one (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))]
      _ = (2 : ℝ) ^ n.primeFactors.card := Finset.prod_const _
  have heq : 1 / (1 + |ξ|) ^ 3 = (1 + |ξ|) ^ (-3 : ℝ) := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, one_div]
  rw [heq, mul_comm]
  exact mul_le_mul_of_nonneg_right hΦ_ub (by positivity)

private lemma divisor_abs_le_sin_integral {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) {A : ℝ} (hA : 0 < A)
    (hdecay : ∀ ξ : ℝ,
      ‖∫ t : ℝ, (g t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))‖ ≤ A / (1 + |ξ|) ^ 3)
    {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    |∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * g (Real.log d / Real.log N)| ≤
      (A / (2 * Real.pi)) * ∫ ξ : ℝ, (1 / (1 + |ξ|) ^ 3) *
        ∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|) := by
  have hinv := fourier_inversion_smooth hg_cont hg_supp hA hdecay
  let gh : ℝ → ℂ := fun ξ => ∫ s : ℝ, (g s : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))
  have hgh_cont : Continuous gh := by
    have h1 : ∀ ξ : ℝ, gh ξ = FourierTransform.fourier (fun s : ℝ => (g s : ℂ)) (-ξ / (2 * Real.pi)) := by
      intro ξ
      rw [Real.fourier_eq]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      simp only [Circle.smul_def, smul_eq_mul, RCLike.inner_apply, conj_trivial, Real.fourierChar_apply]
      rw [mul_comm]; congr 2; push_cast
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      field_simp [hpi]
    have hf_int : Integrable (fun s : ℝ => (g s : ℂ)) volume :=
      (Complex.continuous_ofReal.comp hg_cont).integrable_of_hasCompactSupport
        (hg_supp.comp_left Complex.ofReal_zero)
    have hFc : Continuous (FourierTransform.fourier (fun s : ℝ => (g s : ℂ))) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf_int
    have hcomp : Continuous (fun ξ : ℝ => FourierTransform.fourier (fun s : ℝ => (g s : ℂ)) (-ξ / (2 * Real.pi))) :=
      hFc.comp (continuous_neg.div_const _)
    exact hcomp.congr fun ξ => (h1 ξ).symm
  have hdom_d : ∀ d ∈ n.divisors, Integrable
      (fun ξ : ℝ => (ArithmeticFunction.moebius d : ℂ) *
        (gh ξ * Complex.exp (-Complex.I * (ξ : ℂ) * ((Real.log (d : ℝ) / Real.log (N : ℝ)) : ℂ))))
      volume := by
    intro d _
    have hint_dom : Integrable
        (fun ξ : ℝ => (|(ArithmeticFunction.moebius d : ℝ)| * A) * (1 + |ξ|) ^ (-3 : ℝ))
        volume :=
      (integrable_one_add_abs_rpow (by norm_num : (-3 : ℝ) < -1)).const_mul _
    refine hint_dom.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
    · exact (continuous_const.mul (hgh_cont.mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))).aestronglyMeasurable
    · rw [norm_mul, norm_mul]
      have hexp1 : ‖Complex.exp (-Complex.I * (ξ : ℂ) * ((Real.log (d : ℝ) / Real.log (N : ℝ)) : ℂ))‖ = 1 := by
        rw [show -Complex.I * (ξ : ℂ) * ((Real.log (d : ℝ) / Real.log (N : ℝ)) : ℂ) =
          (((-(ξ * (Real.log (d : ℝ) / Real.log (N : ℝ)))) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp1, mul_one, Complex.norm_intCast]
      have h1 := hdecay ξ
      have heq : A / (1 + |ξ|) ^ 3 = A * (1 + |ξ|) ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast, div_eq_mul_inv]
      rw [heq] at h1
      calc |(ArithmeticFunction.moebius d : ℝ)| * ‖gh ξ‖
          ≤ |(ArithmeticFunction.moebius d : ℝ)| * (A * (1 + |ξ|) ^ (-3 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = (|(ArithmeticFunction.moebius d : ℝ)| * A) * (1 + |ξ|) ^ (-3 : ℝ) := by ring
  have hD_eq : ((∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * g (Real.log d / Real.log N) : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ ξ : ℝ, gh ξ * (∏ p ∈ n.primeFactors,
          (1 - Complex.exp (-Complex.I * (ξ : ℂ) * ((Real.log (p : ℝ) / Real.log (N : ℝ)) : ℂ)))) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
    have h1 : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) * (g (Real.log d / Real.log N) : ℂ) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∑ d ∈ n.divisors, ∫ ξ : ℝ, (ArithmeticFunction.moebius d : ℂ) *
            (gh ξ * Complex.exp (-Complex.I * (ξ : ℂ) * ((Real.log (d : ℝ) / Real.log (N : ℝ)) : ℂ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hinv (Real.log d / Real.log N), MeasureTheory.integral_const_mul]
      dsimp only [gh]
      simp only [Complex.ofReal_div]
      ring
    rw [h1, ← integral_finset_sum_aux n.divisors hdom_d]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [← divisor_moebius_cexp_prod hN hn ξ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hnorm_eq : |∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * g (Real.log d / Real.log N)| =
      ‖((∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * g (Real.log d / Real.log N) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hD_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  have hΦ_int := sin_prod_integrable N n
  have hint_le : ‖∫ ξ : ℝ, gh ξ * (∏ p ∈ n.primeFactors,
          (1 - Complex.exp (-Complex.I * (ξ : ℂ) * ((Real.log (p : ℝ) / Real.log (N : ℝ)) : ℂ))))‖ ≤
      A * ∫ ξ : ℝ, (1 / (1 + |ξ|) ^ 3) *
        ∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|) := by
    rw [← MeasureTheory.integral_const_mul]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hΦ_int.const_mul A) (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [norm_mul, norm_finset_prod_aux]
    have hprod_eq : ∏ p ∈ n.primeFactors,
          ‖(1 : ℂ) - Complex.exp (-Complex.I * (ξ : ℂ) * ((Real.log (p : ℝ) / Real.log (N : ℝ)) : ℂ))‖ =
        ∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      have h1 := norm_one_sub_cexp_neg_I (ξ * (Real.log (p : ℝ) / Real.log (N : ℝ)))
      have harg : -Complex.I * (ξ : ℂ) * ((Real.log (p : ℝ) / Real.log (N : ℝ)) : ℂ) =
          -Complex.I * (((ξ * (Real.log (p : ℝ) / Real.log (N : ℝ))) : ℝ) : ℂ) := by push_cast; ring
      have harg2 : ξ * (Real.log (p : ℝ) / Real.log (N : ℝ)) / 2 =
          ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)) := by ring
      rw [harg, h1, harg2]
    rw [hprod_eq]
    have hΦ_nn : 0 ≤ ∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|) :=
      Finset.prod_nonneg fun _ _ => by positivity
    calc ‖gh ξ‖ * (∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|))
        ≤ (A / (1 + |ξ|) ^ 3) * (∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) :=
          mul_le_mul_of_nonneg_right (hdecay ξ) hΦ_nn
      _ = A * ((1 / (1 + |ξ|) ^ 3) * ∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) := by ring
  calc (1 / (2 * Real.pi)) * ‖∫ ξ : ℝ, gh ξ * (∏ p ∈ n.primeFactors,
          (1 - Complex.exp (-Complex.I * (ξ : ℂ) * ((Real.log (p : ℝ) / Real.log (N : ℝ)) : ℂ))))‖
      ≤ (1 / (2 * Real.pi)) * (A * ∫ ξ : ℝ, (1 / (1 + |ξ|) ^ 3) *
          ∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (A / (2 * Real.pi)) * ∫ ξ : ℝ, (1 / (1 + |ξ|) ^ 3) *
          ∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|) := by ring

private lemma regimeC_integral_bound {N K : ℕ} {ρ C_C M₀ U0 : ℝ}
    (hN16 : 16 ≤ N) (hlogN_pos : 0 < Real.log (N : ℝ)) (hU0_nn : 0 ≤ U0)
    (hM₀1 : 1 ≤ M₀) (hM₀_inv : 1 / M₀ ≤ Real.sqrt ρ * (10 / 11 : ℝ) ^ K)
    (E : Finset ℕ) (hE_sub : E ⊆ Finset.Ico 2 N)
    (hregC : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (2 : ℝ) / (p : ℝ) ≤
      2 * Real.log (Real.log (N : ℝ)) + C_C)
    (hhenC : ∑ n ∈ Finset.Ico 2 N, ArithmeticFunction.vonMangoldt (N - n) * radProd (fun _ => (2 : ℝ)) n ≤
      U0 * Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (2 : ℝ) / (p : ℝ)))
    (F : ℝ → ℝ) (hF_def : ∀ ξ, F ξ = (1 / (1 + |ξ|) ^ 3) * ∑ n ∈ E, ArithmeticFunction.vonMangoldt (N - n) *
      ∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|))
    (hF_int : Integrable F volume) :
    ∫ ξ in {ξ : ℝ | M₀ * Real.log (N : ℝ) < |ξ|}, F ξ ≤
      Real.exp C_C * Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0 := by
  set T_B : ℝ := M₀ * Real.log (N : ℝ)
  let S_C : Set ℝ := {ξ : ℝ | T_B < |ξ|}
  have hmC : MeasurableSet S_C := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hdomC : Integrable (fun ξ : ℝ => (Real.exp C_C * (Real.log (N : ℝ)) ^ 2 * U0) * (1 + |ξ|) ^ (-3 : ℝ)) volume :=
    (integrable_one_add_abs_rpow (by norm_num : (-3 : ℝ) < -1)).const_mul _
  have hexpC : Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (2 : ℝ) / (p : ℝ)) ≤
      Real.exp C_C * (Real.log (N : ℝ)) ^ 2 := by
    calc Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (2 : ℝ) / (p : ℝ))
        ≤ Real.exp (2 * Real.log (Real.log (N : ℝ)) + C_C) := Real.exp_le_exp.mpr hregC
      _ = Real.exp (2 * Real.log (Real.log (N : ℝ))) * Real.exp C_C := Real.exp_add _ _
      _ = Real.exp C_C * (Real.log (N : ℝ)) ^ 2 := by
          rw [mul_comm (Real.exp _), mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log hlogN_pos,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hleC : ∫ ξ in S_C, F ξ ≤
      ∫ ξ in S_C, (Real.exp C_C * (Real.log (N : ℝ)) ^ 2 * U0) * (1 + |ξ|) ^ (-3 : ℝ) := by
    refine setIntegral_mono_on hF_int.integrableOn hdomC.integrableOn hmC fun ξ _ => ?_
    have hsum_le : ∑ n ∈ E, ArithmeticFunction.vonMangoldt (N - n) *
          (∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) ≤
        U0 * (Real.exp C_C * (Real.log (N : ℝ)) ^ 2) := by
      have h1 : ∑ n ∈ E, ArithmeticFunction.vonMangoldt (N - n) *
            (∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) ≤
          ∑ n ∈ Finset.Ico 2 N, ArithmeticFunction.vonMangoldt (N - n) *
            radProd (fun _ => (2 : ℝ)) n := by
        calc _ ≤ ∑ n ∈ E, ArithmeticFunction.vonMangoldt (N - n) * radProd (fun _ => (2 : ℝ)) n := by
              refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
              exact prod_le_prod_nonneg (fun _ _ => by positivity) fun p _ => by
                linarith [Real.abs_sin_le_one (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))]
          _ ≤ ∑ n ∈ Finset.Ico 2 N, ArithmeticFunction.vonMangoldt (N - n) * radProd (fun _ => (2 : ℝ)) n :=
              Finset.sum_le_sum_of_subset_of_nonneg hE_sub fun n _ _ =>
                mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (radProd_nonneg (fun _ => by norm_num) n)
      exact h1.trans (hhenC.trans (mul_le_mul_of_nonneg_left hexpC hU0_nn))
    have heq3 : 1 / (1 + |ξ|) ^ 3 = (1 + |ξ|) ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast, one_div]
    rw [hF_def ξ]
    calc (1 / (1 + |ξ|) ^ 3) * _ ≤ (1 / (1 + |ξ|) ^ 3) * (U0 * (Real.exp C_C * (Real.log (N : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (Real.exp C_C * (Real.log (N : ℝ)) ^ 2 * U0) * (1 + |ξ|) ^ (-3 : ℝ) := by rw [heq3]; ring
  have hTB_pos : 0 < T_B := by positivity
  have htailC : ∫ ξ in S_C, (1 + |ξ|) ^ (-3 : ℝ) ≤ 1 / (M₀ ^ 2 * (Real.log (N : ℝ)) ^ 2) := by
    dsimp only [S_C]
    rw [setIntegral_abs_gt_one_add_rpow (by norm_num) hTB_pos.le]
    have heq : 2 * ((1 + T_B) ^ ((-3 : ℝ) + 1) / -((-3 : ℝ) + 1)) = 1 / (1 + T_B) ^ 2 := by
      rw [show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
      ring
    rw [heq]
    calc 1 / (1 + T_B) ^ 2 ≤ 1 / T_B ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hTB_pos)
            (pow_le_pow_left₀ hTB_pos.le (by linarith) 2)
      _ = 1 / (M₀ ^ 2 * (Real.log (N : ℝ)) ^ 2) := by dsimp only [T_B]; ring
  have hM0_sq : 1 / M₀ ^ 2 ≤ Real.sqrt ρ * (10 / 11 : ℝ) ^ K := by
    have h1 : 1 / M₀ ^ 2 ≤ 1 / M₀ :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith only [hM₀1])
    exact h1.trans hM₀_inv
  calc ∫ ξ in S_C, F ξ
      ≤ (Real.exp C_C * (Real.log (N : ℝ)) ^ 2 * U0) * ∫ ξ in S_C, (1 + |ξ|) ^ (-3 : ℝ) := by
        rw [← integral_const_mul]; exact hleC
    _ ≤ (Real.exp C_C * (Real.log (N : ℝ)) ^ 2 * U0) * (1 / (M₀ ^ 2 * (Real.log (N : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left htailC (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hU0_nn)
    _ = (Real.exp C_C * U0) * (1 / M₀ ^ 2) := by
        field_simp [hlogN_pos.ne']
    _ ≤ (Real.exp C_C * U0) * (Real.sqrt ρ * (10 / 11 : ℝ) ^ K) :=
        mul_le_mul_of_nonneg_left hM0_sq (mul_nonneg (Real.exp_pos _).le hU0_nn)
    _ = Real.exp C_C * Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0 := by ring

end

end AlpogeAquilaSmoothTail

/-! ## 4. Main Theorem Assembly -/

theorem Conjectures.Goldbach.AlpogeAquilaSmoothProfileMarkedSmallFactorTail : (by
  classical
  exact
    let S₀ := fun N : ℕ =>
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let D := fun (g : ℝ → ℝ) (N n : ℕ) =>
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        g (Real.log d / Real.log N)
    ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g →
      (∃ A : ℝ, 0 < A ∧ ∀ ξ : ℝ,
        ‖∫ t : ℝ, (g t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))‖ ≤
          A / (1 + |ξ|)^3) →
      ∃ C : ℝ, 0 < C ∧ ∀ (ρ : ℝ) (K : ℕ), 0 < ρ → ρ ≤ 1 →
        ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
          (∑ n ∈ (Finset.Ico 2 N).filter (fun n =>
              K ≤ n.primeFactors.card ∧ (n.minFac : ℝ) ≤ (N : ℝ)^ρ),
            ArithmeticFunction.vonMangoldt (N-n) * |D g N n|) ≤
            C * Real.sqrt ρ * (10/11 : ℝ)^K * S₀ N * (N : ℝ) / Real.log N) := by
  classical
  dsimp only
  intro g hg_cont hg_supp ⟨A, hA_pos, hdecay⟩
  obtain ⟨C_A, hC_A_pos, hregA⟩ := AlpogeAquilaSmoothTail.regimeA_prime_sum_bound
  obtain ⟨C_C, hC_C_pos, hregC⟩ := AlpogeAquilaSmoothTail.regimeC_prime_sum_bound
  obtain ⟨C_H, N_H, hC_H_pos, hN_H16, hhenriot⟩ := AlpogeAquilaSmoothTail.shifted_prime_radProd_upper
  set C : ℝ := (A / (2 * Real.pi)) * (60 * Real.exp C_A + 1 + Real.exp C_C) * C_H
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  intro ρ K hρ0 hρ1
  set M₀ : ℝ := max 1 (1 / (Real.sqrt ρ * (10 / 11 : ℝ) ^ K))
  have hM₀1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_inv : 1 / M₀ ≤ Real.sqrt ρ * (10 / 11 : ℝ) ^ K := by
    have h1 : 1 / (Real.sqrt ρ * (10 / 11 : ℝ) ^ K) ≤ M₀ := le_max_right _ _
    have hpos : 0 < Real.sqrt ρ * (10 / 11 : ℝ) ^ K := by positivity
    rw [div_le_iff₀ (by positivity : 0 < M₀)]
    rw [div_le_iff₀ hpos] at h1
    linarith
  obtain ⟨C_B, N_B, hC_B_pos, hN_B16, hregB⟩ := AlpogeAquilaSmoothTail.regimeB_prime_sum_bound (M₀ := M₀) hM₀1
  -- Eventual N threshold for Regime B decay and 0 < T_A ≤ T_B:
  have hevB : ∀ᶠ N : ℕ in Filter.atTop,
      Real.exp 10 ≤ Real.log (N : ℝ) ∧
      100 * Real.exp C_B * (Real.log (Real.log (N : ℝ))) ^ 2 / (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) ≤
        Real.sqrt ρ := by
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsub : ∀ᶠ u : ℝ in Filter.atTop,
        Real.exp 10 ≤ u ∧ 100 * Real.exp C_B * (Real.log u) ^ 2 / u ^ (1 / 2 : ℝ) ≤ Real.sqrt ρ := by
      have hlo := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)
      have h1 := (hlo.bound (by norm_num : (0 : ℝ) < 1)).mono fun u hu => hu
      have h2 : ∀ᶠ u : ℝ in Filter.atTop,
          100 * Real.exp C_B / Real.sqrt ρ ≤ u ^ (1 / 4 : ℝ) :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop _
      filter_upwards [h1, h2, Filter.eventually_ge_atTop (Real.exp 10)] with u hu h2u hu10
      have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 10) hu10
      have hlogu_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith [Real.add_one_le_exp (10 : ℝ)])
      rw [Real.norm_of_nonneg hlogu_nn, Real.norm_of_nonneg (by positivity), one_mul] at hu
      refine ⟨hu10, ?_⟩
      rw [div_le_iff₀ (by positivity : 0 < u ^ (1 / 2 : ℝ))]
      have hsq : (Real.log u) ^ 2 ≤ u ^ (1 / 4 : ℝ) := by
        calc (Real.log u) ^ 2 ≤ (u ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ hlogu_nn hu 2
          _ = u ^ (1 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
      have hmul := (div_le_iff₀ (Real.sqrt_pos.mpr hρ0)).mp h2u
      calc 100 * Real.exp C_B * (Real.log u) ^ 2
          ≤ (u ^ (1 / 4 : ℝ) * Real.sqrt ρ) * u ^ (1 / 4 : ℝ) :=
            mul_le_mul hmul hsq (sq_nonneg _) (by positivity)
        _ = Real.sqrt ρ * (u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ)) := by ring
        _ = Real.sqrt ρ * u ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hu_pos]; norm_num
    exact hlog.eventually hsub
  rw [Filter.eventually_atTop] at hevB
  obtain ⟨N_ev, hN_ev⟩ := hevB
  refine ⟨max (max N_H N_B) (max N_ev 16), by omega, ?_⟩
  intro N hN hNeven
  have hN_H : N_H ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_B : N_B ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_ev' : N_ev ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN16 : 16 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨hlogN_e10, hregB_small⟩ := hN_ev N hN_ev'
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (Real.exp_pos 10) hlogN_e10
  have hllN_ge10 : 10 ≤ Real.log (Real.log (N : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos 10) hlogN_e10
    rwa [Real.log_exp] at h
  -- Note S₀ N = AlpogeAquilaHingeAux.oddEuler N
  have hS0_eq : (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
      AlpogeAquilaHingeAux.oddEuler N := by
    unfold AlpogeAquilaHingeAux.oddEuler
    refine Finset.prod_congr (by ext p; simp) fun _ _ => rfl
  rw [hS0_eq]
  set E : Finset ℕ := (Finset.Ico 2 N).filter (fun n =>
    K ≤ n.primeFactors.card ∧ (n.minFac : ℝ) ≤ (N : ℝ) ^ ρ)
  let Φ : ℕ → ℝ → ℝ := fun n ξ =>
    ∏ p ∈ n.primeFactors, (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)
  -- 1. Pointwise integral bound for |D g N n| for each n ∈ E:
  have hD_bd : ∀ n ∈ E,
      |∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * g (Real.log d / Real.log N)| ≤
        (A / (2 * Real.pi)) * ∫ ξ : ℝ, (1 / (1 + |ξ|) ^ 3) * Φ n ξ := fun n hn =>
    AlpogeAquilaSmoothTail.divisor_abs_le_sin_integral hg_cont hg_supp hA_pos hdecay
      (by omega : 2 ≤ N) (by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1; omega)
  -- 2. Swap finite sum over n ∈ E and integral over ξ ∈ ℝ:
  let F : ℝ → ℝ := fun ξ =>
    (1 / (1 + |ξ|) ^ 3) * ∑ n ∈ E, ArithmeticFunction.vonMangoldt (N - n) * Φ n ξ
  have hF_term_int : ∀ n ∈ E, MeasureTheory.Integrable
      (fun ξ : ℝ => ArithmeticFunction.vonMangoldt (N - n) * ((1 / (1 + |ξ|) ^ 3) * Φ n ξ))
      MeasureTheory.volume := fun n _ =>
    (AlpogeAquilaSmoothTail.sin_prod_integrable N n).const_mul _
  have hF_int : MeasureTheory.Integrable F MeasureTheory.volume := by
    have heq : F = fun ξ => ∑ n ∈ E, ArithmeticFunction.vonMangoldt (N - n) * ((1 / (1 + |ξ|) ^ 3) * Φ n ξ) := by
      ext ξ; dsimp only [F]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    rw [heq]; exact AlpogeAquilaSmoothTail.integrable_finset_sum_aux E hF_term_int
  have hF_nn : ∀ ξ : ℝ, 0 ≤ F ξ := fun ξ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Finset.prod_nonneg fun _ _ => by positivity))
  have hswap : ∑ n ∈ E, ArithmeticFunction.vonMangoldt (N - n) *
        |∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * g (Real.log d / Real.log N)| ≤
      (A / (2 * Real.pi)) * ∫ ξ : ℝ, F ξ := by
    calc ∑ n ∈ E, ArithmeticFunction.vonMangoldt (N - n) *
          |∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * g (Real.log d / Real.log N)|
        ≤ ∑ n ∈ E, ArithmeticFunction.vonMangoldt (N - n) *
            ((A / (2 * Real.pi)) * ∫ ξ : ℝ, (1 / (1 + |ξ|) ^ 3) * Φ n ξ) :=
          Finset.sum_le_sum fun n hn =>
            mul_le_mul_of_nonneg_left (hD_bd n hn) ArithmeticFunction.vonMangoldt_nonneg
      _ = (A / (2 * Real.pi)) * ∑ n ∈ E, ∫ ξ : ℝ,
            ArithmeticFunction.vonMangoldt (N - n) * ((1 / (1 + |ξ|) ^ 3) * Φ n ξ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [MeasureTheory.integral_const_mul]; ring
      _ = (A / (2 * Real.pi)) * ∫ ξ : ℝ, F ξ := by
          rw [← AlpogeAquilaSmoothTail.integral_finset_sum_aux E hF_term_int]
          congr 1
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only [F]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by ring
  -- 3. Split ∫ F ξ into Regimes A, B, C!
  set T_A : ℝ := Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))
  set T_B : ℝ := M₀ * Real.log (N : ℝ)
  have hTA_pos : 0 < T_A := by positivity
  have hTA_le_TB : T_A ≤ T_B := by
    dsimp only [T_A, T_B]
    have h1 : Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ))) ≤ Real.log (N : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hllN_ge10, hlogN_pos]
    nlinarith only [h1, hM₀1, hlogN_pos]
  let S_A : Set ℝ := {ξ : ℝ | |ξ| ≤ T_A}
  let S_B : Set ℝ := {ξ : ℝ | T_A < |ξ| ∧ |ξ| ≤ T_B}
  let S_C : Set ℝ := {ξ : ℝ | T_B < |ξ|}
  have hmA : MeasurableSet S_A := isClosed_le continuous_abs continuous_const |>.measurableSet
  have hmB : MeasurableSet S_B :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.inter
      (isClosed_le continuous_abs continuous_const).measurableSet
  have hmC : MeasurableSet S_C := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hsplit_int : ∫ ξ : ℝ, F ξ = (∫ ξ in S_A, F ξ) + (∫ ξ in S_B, F ξ) + (∫ ξ in S_C, F ξ) := by
    have huniv : (Set.univ : Set ℝ) = (S_A ∪ S_B) ∪ S_C := by
      ext ξ; simp only [Set.mem_univ, Set.mem_union, Set.mem_setOf_eq, S_A, S_B, S_C, true_iff]
      by_cases h1 : |ξ| ≤ T_A
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : |ξ| ≤ T_B
        · exact Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩)
        · exact Or.inr (lt_of_not_ge h2)
    have hd1 : Disjoint S_A S_B := by
      rw [Set.disjoint_left]; intro ξ h1 h2; exact not_lt_of_ge h1 h2.1
    have hd2 : Disjoint (S_A ∪ S_B) S_C := by
      rw [Set.disjoint_left]; intro ξ h1 h2
      have hC : T_B < |ξ| := h2
      rcases h1 with hA | hB
      · have hA' : |ξ| ≤ T_A := hA; linarith
      · have hB' : |ξ| ≤ T_B := hB.2; linarith
    rw [← MeasureTheory.setIntegral_univ, huniv,
        MeasureTheory.setIntegral_union hd2 hmC hF_int.integrableOn hF_int.integrableOn,
        MeasureTheory.setIntegral_union hd1 hmB hF_int.integrableOn hF_int.integrableOn]
  -- Helper: pointwise Henriot bound using markedWeight!
  set U0 : ℝ := C_H * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / Real.log (N : ℝ)
  have hU0_nn : 0 ≤ U0 := div_nonneg (mul_nonneg (mul_nonneg hC_H_pos.le
    (AlpogeAquilaHingeAux.oddEuler_pos N).le) hNpos.le) hlogN_pos.le
  have hF_marked : ∀ ξ : ℝ,
      F ξ ≤ (1 / (1 + |ξ|) ^ 3) * min 1 (Real.sqrt (|ξ| * ρ)) * (10 / 11 : ℝ) ^ K *
        (U0 * Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            AlpogeAquilaSmoothTail.markedWeight N ρ ξ p / (p : ℝ))) := by
    intro ξ
    have hE_le : ∑ n ∈ E, ArithmeticFunction.vonMangoldt (N - n) * Φ n ξ ≤
        min 1 (Real.sqrt (|ξ| * ρ)) * (10 / 11 : ℝ) ^ K *
          ∑ n ∈ Finset.Ico 2 N, ArithmeticFunction.vonMangoldt (N - n) *
            AlpogeAquilaSmoothTail.radProd (AlpogeAquilaSmoothTail.markedWeight N ρ ξ) n := by
      calc ∑ n ∈ E, ArithmeticFunction.vonMangoldt (N - n) * Φ n ξ
          ≤ ∑ n ∈ E, ArithmeticFunction.vonMangoldt (N - n) *
              (min 1 (Real.sqrt (|ξ| * ρ)) * (10 / 11 : ℝ) ^ K *
                AlpogeAquilaSmoothTail.radProd (AlpogeAquilaSmoothTail.markedWeight N ρ ξ) n) := by
            refine Finset.sum_le_sum fun n hn => ?_
            obtain ⟨hnI, hK', hmin'⟩ := Finset.mem_filter.mp hn
            exact mul_le_mul_of_nonneg_left
              (AlpogeAquilaSmoothTail.sin_prod_le_markedWeight (by omega) (Finset.mem_Ico.mp hnI).1 hρ0 hK' hmin' ξ)
              ArithmeticFunction.vonMangoldt_nonneg
        _ = min 1 (Real.sqrt (|ξ| * ρ)) * (10 / 11 : ℝ) ^ K *
              ∑ n ∈ E, ArithmeticFunction.vonMangoldt (N - n) *
                AlpogeAquilaSmoothTail.radProd (AlpogeAquilaSmoothTail.markedWeight N ρ ξ) n := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        _ ≤ min 1 (Real.sqrt (|ξ| * ρ)) * (10 / 11 : ℝ) ^ K *
              ∑ n ∈ Finset.Ico 2 N, ArithmeticFunction.vonMangoldt (N - n) *
                AlpogeAquilaSmoothTail.radProd (AlpogeAquilaSmoothTail.markedWeight N ρ ξ) n := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ =>
                mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
                  (AlpogeAquilaSmoothTail.radProd_nonneg (AlpogeAquilaSmoothTail.markedWeight_nonneg N ρ ξ) n))
              (mul_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) (by positivity))
    have hhen := hhenriot N hN_H hNeven (AlpogeAquilaSmoothTail.markedWeight N ρ ξ)
      (AlpogeAquilaSmoothTail.markedWeight_nonneg N ρ ξ)
      (AlpogeAquilaSmoothTail.markedWeight_le_all N (by omega) hρ0 ξ)
    dsimp only [F]
    calc (1 / (1 + |ξ|) ^ 3) * ∑ n ∈ E, ArithmeticFunction.vonMangoldt (N - n) * Φ n ξ
        ≤ (1 / (1 + |ξ|) ^ 3) * (min 1 (Real.sqrt (|ξ| * ρ)) * (10 / 11 : ℝ) ^ K *
            (U0 * Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
                AlpogeAquilaSmoothTail.markedWeight N ρ ξ p / (p : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hE_le.trans (mul_le_mul_of_nonneg_left hhen
            (mul_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) (by positivity)))) (by positivity)
      _ = _ := by ring
  -- Regime A bound:
  have hIntA : ∫ ξ in S_A, F ξ ≤
      60 * Real.exp C_A * Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0 := by
    have hdomA : MeasureTheory.Integrable
        (fun ξ : ℝ => (Real.exp C_A * Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0) * (1 + |ξ|) ^ (-31 / 30 : ℝ))
        MeasureTheory.volume :=
      (AlpogeAquilaSmoothTail.integrable_one_add_abs_rpow (by norm_num : (-31 / 30 : ℝ) < -1)).const_mul _
    have hleA : ∫ ξ in S_A, F ξ ≤
        ∫ ξ in S_A, (Real.exp C_A * Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0) * (1 + |ξ|) ^ (-31 / 30 : ℝ) := by
      refine MeasureTheory.setIntegral_mono_on hF_int.integrableOn hdomA.integrableOn hmA fun ξ hξ => ?_
      have hps := hregA N ρ ξ hN16 hρ0 hρ1 hξ
      have hexp : Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            AlpogeAquilaSmoothTail.markedWeight N ρ ξ p / (p : ℝ)) ≤
          Real.exp C_A * (1 + |ξ|) ^ (22 / 15 : ℝ) := by
        calc Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
              AlpogeAquilaSmoothTail.markedWeight N ρ ξ p / (p : ℝ))
            ≤ Real.exp ((22 / 15 : ℝ) * Real.log (1 + |ξ|) + C_A) := Real.exp_le_exp.mpr hps
          _ = Real.exp ((22 / 15 : ℝ) * Real.log (1 + |ξ|)) * Real.exp C_A := Real.exp_add _ _
          _ = Real.exp C_A * (1 + |ξ|) ^ (22 / 15 : ℝ) := by
              rw [Real.rpow_def_of_pos (by positivity : 0 < 1 + |ξ|), mul_comm (Real.log (1 + |ξ|)), mul_comm]
      have hmin_bd : min 1 (Real.sqrt (|ξ| * ρ)) ≤ Real.sqrt ρ * (1 + |ξ|) ^ (1 / 2 : ℝ) := by
        calc min 1 (Real.sqrt (|ξ| * ρ)) ≤ Real.sqrt (|ξ| * ρ) := min_le_right _ _
          _ = Real.sqrt ρ * Real.sqrt |ξ| := by rw [Real.sqrt_mul (abs_nonneg _), mul_comm]
          _ ≤ Real.sqrt ρ * Real.sqrt (1 + |ξ|) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
          _ = Real.sqrt ρ * (1 + |ξ|) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow (1 + |ξ|)]
      have hpow_comb : (1 / (1 + |ξ|) ^ 3) * (1 + |ξ|) ^ (1 / 2 : ℝ) * (1 + |ξ|) ^ (22 / 15 : ℝ) =
          (1 + |ξ|) ^ (-31 / 30 : ℝ) := by
        have hpos : (0 : ℝ) < 1 + |ξ| := by positivity
        rw [show (1 : ℝ) / (1 + |ξ|) ^ 3 = (1 + |ξ|) ^ (-3 : ℝ) by
              rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
                Real.rpow_natCast, one_div],
            ← Real.rpow_add hpos, ← Real.rpow_add hpos]
        norm_num
      have h1 := hF_marked ξ
      calc F ξ ≤ (1 / (1 + |ξ|) ^ 3) * (Real.sqrt ρ * (1 + |ξ|) ^ (1 / 2 : ℝ)) * (10 / 11 : ℝ) ^ K *
            (U0 * (Real.exp C_A * (1 + |ξ|) ^ (22 / 15 : ℝ))) := by
            refine h1.trans ?_
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmin_bd (by positivity)) (by positivity))
              (mul_le_mul_of_nonneg_left hexp hU0_nn)
              (mul_nonneg hU0_nn (Real.exp_pos _).le)
              (by positivity)
        _ = (Real.exp C_A * Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0) *
            ((1 / (1 + |ξ|) ^ 3) * (1 + |ξ|) ^ (1 / 2 : ℝ) * (1 + |ξ|) ^ (22 / 15 : ℝ)) := by ring
        _ = (Real.exp C_A * Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0) * (1 + |ξ|) ^ (-31 / 30 : ℝ) := by
            rw [hpow_comb]
    have hsub_univ : ∫ ξ in S_A, (Real.exp C_A * Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0) * (1 + |ξ|) ^ (-31 / 30 : ℝ) ≤
        ∫ ξ : ℝ, (Real.exp C_A * Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0) * (1 + |ξ|) ^ (-31 / 30 : ℝ) := by
      conv_rhs => rw [← MeasureTheory.setIntegral_univ]
      exact MeasureTheory.setIntegral_mono_set hdomA.integrableOn
        (Filter.Eventually.of_forall fun ξ =>
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (by positivity)) hU0_nn)
            (Real.rpow_nonneg (by positivity) _))
        (Filter.Eventually.of_forall fun _ _ => Set.mem_univ _)
    calc ∫ ξ in S_A, F ξ
        ≤ ∫ ξ : ℝ, (Real.exp C_A * Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0) * (1 + |ξ|) ^ (-31 / 30 : ℝ) :=
          hleA.trans hsub_univ
      _ = (Real.exp C_A * Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0) * ∫ ξ : ℝ, (1 + |ξ|) ^ (-31 / 30 : ℝ) :=
          MeasureTheory.integral_const_mul _ _
      _ = (Real.exp C_A * Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0) * (2 / (-((-31 / 30 : ℝ) + 1))) := by
          rw [AlpogeAquilaSmoothTail.integral_univ_one_add_abs_rpow (by norm_num)]
      _ = 60 * Real.exp C_A * Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0 := by norm_num; ring
  -- Regime B bound:
  have hIntB : ∫ ξ in S_B, F ξ ≤ Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0 := by
    have hdomB : MeasureTheory.Integrable
        (fun ξ : ℝ => (Real.exp C_B * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * (10 / 11 : ℝ) ^ K * U0) *
          (1 + |ξ|) ^ (-3 : ℝ))
        MeasureTheory.volume :=
      (AlpogeAquilaSmoothTail.integrable_one_add_abs_rpow (by norm_num : (-3 : ℝ) < -1)).const_mul _
    have hleB : ∫ ξ in S_B, F ξ ≤
        ∫ ξ in S_B, (Real.exp C_B * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * (10 / 11 : ℝ) ^ K * U0) *
          (1 + |ξ|) ^ (-3 : ℝ) := by
      refine MeasureTheory.setIntegral_mono_on hF_int.integrableOn hdomB.integrableOn hmB fun ξ hξ => ?_
      have hps := hregB N ρ ξ hN_B hρ0 hρ1 hξ.1.le hξ.2
      have hexp : Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            AlpogeAquilaSmoothTail.markedWeight N ρ ξ p / (p : ℝ)) ≤
          Real.exp C_B * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) := by
        calc Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
              AlpogeAquilaSmoothTail.markedWeight N ρ ξ p / (p : ℝ))
            ≤ Real.exp ((3 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) + C_B) := Real.exp_le_exp.mpr hps
          _ = Real.exp ((3 / 2 : ℝ) * Real.log (Real.log (N : ℝ))) * Real.exp C_B := Real.exp_add _ _
          _ = Real.exp C_B * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) := by
              rw [Real.rpow_def_of_pos hlogN_pos, mul_comm (Real.log (Real.log (N : ℝ))), mul_comm]
      have h1 := hF_marked ξ
      have hmin1 : min 1 (Real.sqrt (|ξ| * ρ)) ≤ 1 := min_le_left _ _
      have heq3 : 1 / (1 + |ξ|) ^ 3 = (1 + |ξ|) ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast, one_div]
      calc F ξ ≤ (1 / (1 + |ξ|) ^ 3) * 1 * (10 / 11 : ℝ) ^ K *
            (U0 * (Real.exp C_B * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ))) := by
            refine h1.trans ?_
            exact mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmin1 (by positivity)) (by positivity))
              (mul_le_mul_of_nonneg_left hexp hU0_nn) (mul_nonneg hU0_nn (Real.exp_pos _).le) (by positivity)
        _ = (Real.exp C_B * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * (10 / 11 : ℝ) ^ K * U0) *
            (1 + |ξ|) ^ (-3 : ℝ) := by rw [heq3]; ring
    have hsubB : S_B ⊆ {ξ : ℝ | T_A < |ξ|} := fun _ hξ => hξ.1
    have htailB : ∫ ξ in {ξ : ℝ | T_A < |ξ|}, (1 + |ξ|) ^ (-3 : ℝ) ≤
        100 * (Real.log (Real.log (N : ℝ))) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
      rw [AlpogeAquilaSmoothTail.setIntegral_abs_gt_one_add_rpow (by norm_num) hTA_pos.le]
      have heq : 2 * ((1 + T_A) ^ ((-3 : ℝ) + 1) / -((-3 : ℝ) + 1)) = 1 / (1 + T_A) ^ 2 := by
        rw [show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast]
        ring
      rw [heq]
      calc 1 / (1 + T_A) ^ 2 ≤ 1 / T_A ^ 2 :=
            one_div_le_one_div_of_le (sq_pos_of_pos hTA_pos)
              (pow_le_pow_left₀ hTA_pos.le (by linarith) 2)
        _ = 100 * (Real.log (Real.log (N : ℝ))) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
            dsimp only [T_A]; field_simp [hlogN_pos.ne']; ring
    calc ∫ ξ in S_B, F ξ
        ≤ ∫ ξ in {ξ : ℝ | T_A < |ξ|},
            (Real.exp C_B * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * (10 / 11 : ℝ) ^ K * U0) *
              (1 + |ξ|) ^ (-3 : ℝ) :=
          hleB.trans (MeasureTheory.setIntegral_mono_set hdomB.integrableOn
            (Filter.Eventually.of_forall fun _ =>
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) (by positivity)) hU0_nn)
                (Real.rpow_nonneg (by positivity) _))
            (Filter.Eventually.of_forall hsubB))
      _ = (Real.exp C_B * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * (10 / 11 : ℝ) ^ K * U0) *
            ∫ ξ in {ξ : ℝ | T_A < |ξ|}, (1 + |ξ|) ^ (-3 : ℝ) :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (Real.exp C_B * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * (10 / 11 : ℝ) ^ K * U0) *
            (100 * (Real.log (Real.log (N : ℝ))) ^ 2 / (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left htailB
            (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) (by positivity)) hU0_nn)
      _ = (100 * Real.exp C_B * (Real.log (Real.log (N : ℝ))) ^ 2 / (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) *
            ((10 / 11 : ℝ) ^ K * U0) := by
          have hpow : (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) / (Real.log (N : ℝ)) ^ 2 =
              1 / (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [div_eq_div_iff (by positivity) (by positivity), one_mul,
                ← Real.rpow_add hlogN_pos]
            norm_num
          calc (Real.exp C_B * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * (10 / 11 : ℝ) ^ K * U0) *
                (100 * (Real.log (Real.log (N : ℝ))) ^ 2 / (Real.log (N : ℝ)) ^ 2)
              = (100 * Real.exp C_B * (Real.log (Real.log (N : ℝ))) ^ 2) *
                  ((Real.log (N : ℝ)) ^ (3 / 2 : ℝ) / (Real.log (N : ℝ)) ^ 2) *
                  ((10 / 11 : ℝ) ^ K * U0) := by ring
            _ = (100 * Real.exp C_B * (Real.log (Real.log (N : ℝ))) ^ 2) *
                  (1 / (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) *
                  ((10 / 11 : ℝ) ^ K * U0) := by rw [hpow]
            _ = _ := by ring
      _ ≤ Real.sqrt ρ * ((10 / 11 : ℝ) ^ K * U0) :=
          mul_le_mul_of_nonneg_right hregB_small (mul_nonneg (by positivity) hU0_nn)
      _ = Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0 := by ring
  -- Regime C bound:
  have hIntC : ∫ ξ in S_C, F ξ ≤ Real.exp C_C * Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0 :=
    AlpogeAquilaSmoothTail.regimeC_integral_bound hN16 hlogN_pos hU0_nn hM₀1 hM₀_inv E
      (Finset.filter_subset _ _) (hregC N hN16)
      (hhenriot N hN_H hNeven (fun _ => (2 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num))
      F (fun _ => rfl) hF_int
  -- 4. Combine Regimes A + B + C!
  have hIntTot : ∫ ξ : ℝ, F ξ ≤
      (60 * Real.exp C_A + 1 + Real.exp C_C) * Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0 := by
    rw [hsplit_int]
    linarith only [hIntA, hIntB, hIntC]
  calc ∑ n ∈ E, ArithmeticFunction.vonMangoldt (N - n) *
        |∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * g (Real.log d / Real.log N)|
      ≤ (A / (2 * Real.pi)) * ∫ ξ : ℝ, F ξ := hswap
    _ ≤ (A / (2 * Real.pi)) * ((60 * Real.exp C_A + 1 + Real.exp C_C) * Real.sqrt ρ * (10 / 11 : ℝ) ^ K * U0) :=
        mul_le_mul_of_nonneg_left hIntTot (by positivity)
    _ = C * Real.sqrt ρ * (10 / 11 : ℝ) ^ K * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / Real.log (N : ℝ) := by
        dsimp only [C, U0]; ring
