import Mathlib

namespace KcBeyondPbClt.PoissonClt

open Real Filter Finset Topology MeasureTheory
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Definitions aligned with the frozen `beyond-pb-clt` statement -/

/-- Standard normal cumulative distribution function `Φ(u)` aligned verbatim with `PhiU`. -/
def normalCdf (u : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) *
    MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Iic u))
      (fun t : ℝ => Real.exp (-(t ^ 2) / 2))

/-- Poisson point probability `e^{-λ} λ^i / i!`. -/
def poissonProb (lam : ℝ) (i : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ i / (Nat.factorial i : ℝ)

/-- Poisson cumulative probability `∑_{0 ≤ i < r} e^{-λ} λ^i / i!`. -/
def poissonCdf (lam : ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range r, poissonProb lam i

/-! ### 2. Standard Gaussian density and `normalCdf` properties -/

lemma integrable_stdGaussian :
    MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) MeasureTheory.volume := by
  have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have heq : (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) =
      (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) := by
    ext t; congr 1; ring
  rwa [heq] at h

private lemma integral_stdGaussian_univ :
    (∫ t : ℝ, Real.exp (-(t ^ 2) / 2)) = Real.sqrt (2 * Real.pi) := by
  have h := integral_gaussian (1 / 2 : ℝ)
  have heq : (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) =
      (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) := by
    ext t; congr 1; ring
  rw [heq] at h
  rw [h]
  congr 1; ring

private lemma integral_stdGaussian_Ioi_zero :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2) / 2)) = Real.sqrt (2 * Real.pi) / 2 := by
  have h := integral_gaussian_Ioi (1 / 2 : ℝ)
  have heq : (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) =
      (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) := by
    ext t; congr 1; ring
  rw [heq] at h
  rw [h]
  congr 1; congr 1; ring

lemma normalCdf_nonneg (u : ℝ) : 0 ≤ normalCdf u := by
  unfold normalCdf
  refine mul_nonneg (by positivity) ?_
  exact MeasureTheory.integral_nonneg fun t => (Real.exp_pos _).le

lemma normalCdf_le_one (u : ℝ) : normalCdf u ≤ 1 := by
  unfold normalCdf
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hle : (∫ t in Set.Iic u, Real.exp (-(t ^ 2) / 2)) ≤ ∫ t : ℝ, Real.exp (-(t ^ 2) / 2) :=
    MeasureTheory.setIntegral_le_integral integrable_stdGaussian
      (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)
  rw [integral_stdGaussian_univ] at hle
  calc (1 / Real.sqrt (2 * Real.pi)) * (∫ t in Set.Iic u, Real.exp (-(t ^ 2) / 2))
      ≤ (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := one_div_mul_cancel hsq.ne'

lemma normalCdf_zero : normalCdf 0 = 1 / 2 := by
  unfold normalCdf
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = Set.univ := Set.Iic_union_Ioi
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi (0 : ℝ)) := Set.Iic_disjoint_Ioi le_rfl
  have hsum := MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    integrable_stdGaussian.integrableOn integrable_stdGaussian.integrableOn
  rw [hunion, MeasureTheory.setIntegral_univ, integral_stdGaussian_univ,
    integral_stdGaussian_Ioi_zero] at hsum
  have hIic : (∫ t in Set.Iic (0 : ℝ), Real.exp (-(t ^ 2) / 2)) = Real.sqrt (2 * Real.pi) / 2 := by
    linarith
  rw [hIic]
  field_simp [hsq.ne']

lemma normalCdf_sub {a b : ℝ} (hab : a ≤ b) :
    normalCdf b - normalCdf a =
      (1 / Real.sqrt (2 * Real.pi)) * ∫ t in a..b, Real.exp (-(t ^ 2) / 2) := by
  unfold normalCdf
  have hunion : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := Set.Iic_union_Ioc_eq_Iic hab
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := by
    rw [Set.disjoint_left]; intro t ht1 ht2
    exact not_lt.mpr (Set.mem_Iic.mp ht1) (Set.mem_Ioc.mp ht2).1
  have hsum := MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
    integrable_stdGaussian.integrableOn integrable_stdGaussian.integrableOn
  rw [hunion] at hsum
  rw [intervalIntegral.integral_of_le hab, hsum]
  ring

lemma normalCdf_mono {u v : ℝ} (huv : u ≤ v) : normalCdf u ≤ normalCdf v := by
  have hsub := normalCdf_sub huv
  have hnn : 0 ≤ ∫ t in u..v, Real.exp (-(t ^ 2) / 2) :=
    intervalIntegral.integral_nonneg huv fun t _ => (Real.exp_pos _).le
  have hdiff : 0 ≤ normalCdf v - normalCdf u := by
    rw [hsub]; exact mul_nonneg (by positivity) hnn
  linarith

lemma normalCdf_pos (u : ℝ) : 0 < normalCdf u := by
  have hsub := normalCdf_sub (show u - 1 ≤ u by linarith)
  have hlb : Real.exp (-((max |u| |u - 1|) ^ 2) / 2) ≤
      ∫ t in (u - 1)..u, Real.exp (-(t ^ 2) / 2) := by
    have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) := by fun_prop
    have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) MeasureTheory.volume (u - 1) u :=
      hcont.intervalIntegrable (u - 1) u
    have h1 := intervalIntegral.integral_mono_on (show u - 1 ≤ u by linarith)
      ((continuous_const (y := Real.exp (-((max |u| |u - 1|) ^ 2) / 2))).intervalIntegrable (u - 1) u)
      hint (fun t ht => ?_)
    · simpa using h1
    · have ht_abs : |t| ≤ max |u| |u - 1| := by
        rw [abs_le]
        have h1' : -max |u| |u - 1| ≤ u - 1 := by
          have := neg_abs_le (u - 1)
          have := le_max_right |u| |u - 1|
          linarith
        have h2' : u ≤ max |u| |u - 1| := (le_abs_self u).trans (le_max_left _ _)
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsq : t ^ 2 ≤ (max |u| |u - 1|) ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
      exact Real.exp_le_exp.mpr (by linarith)
  have hdiff_pos : 0 < normalCdf u - normalCdf (u - 1) := by
    rw [hsub]
    exact mul_pos (by positivity) (lt_of_lt_of_le (Real.exp_pos _) hlb)
  linarith [normalCdf_nonneg (u - 1)]

lemma normalCdf_sub_le_div_sqrt_two_pi {a b : ℝ} (hab : a ≤ b) :
    normalCdf b - normalCdf a ≤ (b - a) / Real.sqrt (2 * Real.pi) := by
  rw [normalCdf_sub hab]
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) := by fun_prop
  have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) MeasureTheory.volume a b :=
    hcont.intervalIntegrable a b
  have hle : (∫ t in a..b, Real.exp (-(t ^ 2) / 2)) ≤ ∫ _t in a..b, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hab hint (continuous_const.intervalIntegrable a b) fun t _ => by
      have : -(t ^ 2) / 2 ≤ 0 := by nlinarith [sq_nonneg t]
      exact Real.exp_le_one_iff.mpr this
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
  calc (1 / Real.sqrt (2 * Real.pi)) * (∫ t in a..b, Real.exp (-(t ^ 2) / 2))
      ≤ (1 / Real.sqrt (2 * Real.pi)) * (b - a) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (b - a) / Real.sqrt (2 * Real.pi) := by ring

lemma normalCdf_tail_le {B : ℝ} (hB : 0 < B) :
    normalCdf (-B) ≤ Real.exp (-(B ^ 2) / 2) / (B * Real.sqrt (2 * Real.pi)) := by
  unfold normalCdf
  have hderiv : ∀ t ∈ Set.Iic (-B),
      HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) ((-t) * Real.exp (-(t ^ 2) / 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-t) t := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      simpa [mul_comm, div_eq_mul_inv] using (hsq.neg.div_const 2)
    simpa [mul_comm] using h1.exp
  have htend : Filter.Tendsto (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) Filter.atBot (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => -(x ^ 2) / 2) Filter.atBot Filter.atBot := by
      rw [Filter.tendsto_atBot]
      intro M
      refine Filter.eventually_atBot.mpr ⟨min (-1) (-(|M| + 1) * 2), fun x hx => ?_⟩
      have hx1 : x ≤ -1 := hx.trans (min_le_left _ _)
      have hx2 : x ≤ -(|M| + 1) * 2 := hx.trans (min_le_right _ _)
      have h1' : 2 * |M| + 2 ≤ -x := by linarith
      have hsq : -x ≤ x ^ 2 := by nlinarith
      have h3' : -(x ^ 2) / 2 ≤ -|M| - 1 := by linarith only [h1', hsq]
      have hM : -|M| ≤ M := neg_abs_le M
      linarith only [h3', hM]
    exact Real.tendsto_exp_atBot.comp h1
  have hint_f' : MeasureTheory.IntegrableOn (fun t : ℝ => (-t) * Real.exp (-(t ^ 2) / 2))
      (Set.Iic (-B)) MeasureTheory.volume := by
    have hcont : Continuous (fun t : ℝ => (-t) * Real.exp (-(t ^ 2) / 2)) := by fun_prop
    have hdom := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 4
    refine (hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)).integrableOn
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have h1 : |t| ≤ 4 * Real.exp ((t ^ 2) / 4) := by
      have hsq : |t| ≤ 1 + t ^ 2 / 4 := by
        have : 0 ≤ (|t| - 2) ^ 2 := sq_nonneg _
        have hsq_abs : |t| ^ 2 = t ^ 2 := sq_abs t
        nlinarith
      have hexp := Real.add_one_le_exp (t ^ 2 / 4)
      nlinarith
    have h2 : Real.exp ((t ^ 2) / 4) * Real.exp (-(t ^ 2) / 2) = Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |t| * Real.exp (-(t ^ 2) / 2)
        ≤ (4 * Real.exp ((t ^ 2) / 4)) * Real.exp (-(t ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 4 * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by rw [mul_assoc, h2]
  have heval := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint_f' htend
  rw [sub_zero, neg_sq] at heval
  have hpoint : (∫ t in Set.Iic (-B), Real.exp (-(t ^ 2) / 2)) ≤
      ∫ t in Set.Iic (-B), (1 / B) * ((-t) * Real.exp (-(t ^ 2) / 2)) := by
    refine MeasureTheory.setIntegral_mono_on integrable_stdGaussian.integrableOn
      (hint_f'.const_mul (1 / B)) measurableSet_Iic fun t ht => ?_
    have htB : B ≤ -t := by linarith [Set.mem_Iic.mp ht]
    have h1 : (1 : ℝ) ≤ (1 / B) * (-t) := by
      rw [one_div_mul_eq_div, one_le_div hB]; exact htB
    calc Real.exp (-(t ^ 2) / 2) = 1 * Real.exp (-(t ^ 2) / 2) := (one_mul _).symm
      _ ≤ ((1 / B) * (-t)) * Real.exp (-(t ^ 2) / 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (1 / B) * ((-t) * Real.exp (-(t ^ 2) / 2)) := by ring
  rw [MeasureTheory.integral_const_mul, heval] at hpoint
  calc (1 / Real.sqrt (2 * Real.pi)) * (∫ t in Set.Iic (-B), Real.exp (-(t ^ 2) / 2))
      ≤ (1 / Real.sqrt (2 * Real.pi)) * ((1 / B) * Real.exp (-(B ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_left hpoint (by positivity)
    _ = Real.exp (-(B ^ 2) / 2) / (B * Real.sqrt (2 * Real.pi)) := by ring

/-! ### 3. Poisson probabilities, moments, and Chebyshev tail bounds -/

lemma poissonProb_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (i : ℕ) : 0 ≤ poissonProb lam i := by
  unfold poissonProb; positivity

private lemma hasSum_pow_div_factorial (lam : ℝ) :
    HasSum (fun i : ℕ => lam ^ i / (Nat.factorial i : ℝ)) (Real.exp lam) := by
  have hsum := (Real.summable_pow_div_factorial lam).hasSum
  have heq : (∑' i : ℕ, lam ^ i / (Nat.factorial i : ℝ)) = Real.exp lam := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    refine tsum_congr fun i => ?_
    rw [smul_eq_mul, inv_mul_eq_div]
  rwa [heq] at hsum

lemma hasSum_poissonProb (lam : ℝ) : HasSum (poissonProb lam) 1 := by
  have h := (hasSum_pow_div_factorial lam).mul_left (Real.exp (-lam))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  refine h.congr_fun fun i => ?_
  unfold poissonProb; ring

lemma summable_poissonProb (lam : ℝ) : Summable (poissonProb lam) :=
  (hasSum_poissonProb lam).summable

lemma tsum_poissonProb (lam : ℝ) : ∑' i : ℕ, poissonProb lam i = 1 :=
  (hasSum_poissonProb lam).tsum_eq

lemma sum_poissonProb_le_one {lam : ℝ} (hlam : 0 ≤ lam) (S : Finset ℕ) :
    (∑ i ∈ S, poissonProb lam i) ≤ 1 := by
  calc (∑ i ∈ S, poissonProb lam i)
      ≤ ∑' i : ℕ, poissonProb lam i :=
        (summable_poissonProb lam).sum_le_tsum S fun i _ => poissonProb_nonneg hlam i
    _ = 1 := tsum_poissonProb lam

lemma poissonCdf_le_one {lam : ℝ} (hlam : 0 ≤ lam) (r : ℕ) : poissonCdf lam r ≤ 1 :=
  sum_poissonProb_le_one hlam (Finset.range r)

private lemma hasSum_poisson_first_moment (lam : ℝ) :
    HasSum (fun i : ℕ => (i : ℝ) * poissonProb lam i) lam := by
  have hshift : HasSum (fun k : ℕ => lam * poissonProb lam k) lam := by
    simpa [mul_one] using (hasSum_poissonProb lam).mul_left lam
  have h0 : (0 : ℕ) * poissonProb lam 0 = 0 := by simp
  rw [← hasSum_nat_add_iff' 1]
  have hcongr : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * poissonProb lam (k + 1)) =
      (fun k : ℕ => lam * poissonProb lam k) := by
    ext k
    unfold poissonProb
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hf : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    field_simp [hk, hf]
  rw [hcongr]
  simpa using hshift

private lemma hasSum_poisson_second_falling (lam : ℝ) :
    HasSum (fun i : ℕ => (i : ℝ) * ((i : ℝ) - 1) * poissonProb lam i) (lam ^ 2) := by
  have hshift : HasSum (fun k : ℕ => lam ^ 2 * poissonProb lam k) (lam ^ 2) := by
    simpa [mul_one] using (hasSum_poissonProb lam).mul_left (lam ^ 2)
  rw [← hasSum_nat_add_iff' 2]
  have hcongr : (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * poissonProb lam (k + 2)) =
      (fun k : ℕ => lam ^ 2 * poissonProb lam k) := by
    ext k
    unfold poissonProb
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
    have hf : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    field_simp [hk1, hk2, hf]; ring
  rw [hcongr]
  have h01 : (∑ i ∈ Finset.range 2, (i : ℝ) * ((i : ℝ) - 1) * poissonProb lam i) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  rw [h01, sub_zero]
  exact hshift

lemma hasSum_poisson_sq_dev (lam : ℝ) :
    HasSum (fun i : ℕ => ((i : ℝ) - lam) ^ 2 * poissonProb lam i) lam := by
  have h2 := hasSum_poisson_second_falling lam
  have h1 := (hasSum_poisson_first_moment lam).mul_left (1 - 2 * lam)
  have h0 := (hasSum_poissonProb lam).mul_left (lam ^ 2)
  have hcomb := (h2.add h1).add h0
  have heq_val : lam ^ 2 + (1 - 2 * lam) * lam + lam ^ 2 * 1 = lam := by ring
  rw [heq_val] at hcomb
  refine hcomb.congr_fun fun i => ?_
  ring

lemma tsum_poisson_sq_dev (lam : ℝ) :
    ∑' i : ℕ, ((i : ℝ) - lam) ^ 2 * poissonProb lam i = lam :=
  (hasSum_poisson_sq_dev lam).tsum_eq

lemma poisson_chebyshev_finset {lam : ℝ} (hlam : 0 < lam) {A : ℝ} (hA : 0 < A)
    (S : Finset ℕ) (hS : ∀ i ∈ S, A * Real.sqrt lam ≤ |(i : ℝ) - lam|) :
    (∑ i ∈ S, poissonProb lam i) ≤ 1 / A ^ 2 := by
  have hA2lam : 0 < A ^ 2 * lam := by positivity
  have hmarkov : (A ^ 2 * lam) * (∑ i ∈ S, poissonProb lam i) ≤
      ∑ i ∈ S, ((i : ℝ) - lam) ^ 2 * poissonProb lam i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := hS i hi
    have hsq : A ^ 2 * lam ≤ ((i : ℝ) - lam) ^ 2 := by
      have h2 : (A * Real.sqrt lam) ^ 2 ≤ |(i : ℝ) - lam| ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, Real.sq_sqrt hlam.le, sq_abs] at h2
      exact h2
    exact mul_le_mul_of_nonneg_right hsq (poissonProb_nonneg hlam.le i)
  have htsum : (∑ i ∈ S, ((i : ℝ) - lam) ^ 2 * poissonProb lam i) ≤ lam := by
    calc (∑ i ∈ S, ((i : ℝ) - lam) ^ 2 * poissonProb lam i)
        ≤ ∑' i : ℕ, ((i : ℝ) - lam) ^ 2 * poissonProb lam i :=
          (hasSum_poisson_sq_dev lam).summable.sum_le_tsum S fun i _ =>
            mul_nonneg (sq_nonneg _) (poissonProb_nonneg hlam.le i)
      _ = lam := tsum_poisson_sq_dev lam
  rw [le_div_iff₀ (sq_pos_of_pos hA)]
  have hle := hmarkov.trans htsum
  nlinarith only [hle, hlam]

lemma poisson_chebyshev_tsum {lam : ℝ} (hlam : 0 < lam) {A : ℝ} (hA : 0 < A) :
    (∑' i : ℕ, if A * Real.sqrt lam ≤ |(i : ℝ) - lam| then poissonProb lam i else 0) ≤
      1 / A ^ 2 := by
  have hsumm : Summable (fun i : ℕ => if A * Real.sqrt lam ≤ |(i : ℝ) - lam| then poissonProb lam i else 0) :=
    Summable.of_nonneg_of_le
      (fun i => by split_ifs; exact poissonProb_nonneg hlam.le i; exact le_rfl)
      (fun i => by split_ifs; exact le_rfl; exact poissonProb_nonneg hlam.le i)
      (summable_poissonProb lam)
  refine hsumm.tsum_le_of_sum_range_le fun N => ?_
  rw [← Finset.sum_filter]
  exact poisson_chebyshev_finset hlam hA _ fun i hi => (Finset.mem_filter.mp hi).2

lemma poisson_slice_tail_bound {lam P : ℝ} (hlam : 0 < lam) (hP : 0 < P) {A : ℝ} (hA : 0 < A)
    (r : ℕ) :
    (∑ h ∈ (Finset.range (r + 1)).filter (fun h => A * Real.sqrt (P * lam) ≤ |((r - h : ℕ) : ℝ) - P * lam|),
        (P ^ h)⁻¹ * lam ^ (r - h) / (Nat.factorial (r - h) : ℝ)) ≤
      Real.exp (P * lam) / (P ^ r * A ^ 2) := by
  let S_i : Finset ℕ := (Finset.range (r + 1)).filter (fun i => A * Real.sqrt (P * lam) ≤ |(i : ℝ) - P * lam|)
  have hbij : (∑ h ∈ (Finset.range (r + 1)).filter (fun h => A * Real.sqrt (P * lam) ≤ |((r - h : ℕ) : ℝ) - P * lam|),
        (P ^ h)⁻¹ * lam ^ (r - h) / (Nat.factorial (r - h) : ℝ)) =
      (Real.exp (P * lam) / P ^ r) * (∑ i ∈ S_i, poissonProb (P * lam) i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun h _ => r - h) ?_ ?_ ?_ ?_
    · intro h hh
      have hh' := Finset.mem_filter.mp hh
      have hr : h ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh'.1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hh'.2⟩
    · intro h1 hh1 h2 hh2 heq
      have h1le : h1 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hh1).1)
      have h2le : h2 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hh2).1)
      omega
    · intro i hi
      have hi' := Finset.mem_filter.mp hi
      have ile : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi'.1)
      refine ⟨r - i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      have hsub : r - (r - i) = i := by omega
      rw [hsub]; exact hi'.2
    · intro h hh
      have hle : h ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hh).1)
      unfold poissonProb
      have hPr : P ^ r = P ^ h * P ^ (r - h) := by rw [← pow_add, Nat.add_sub_of_le hle]
      have hexp : Real.exp (P * lam) * Real.exp (-(P * lam)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [mul_pow, hPr]
      have hPh_ne : P ^ h ≠ 0 := pow_ne_zero h hP.ne'
      have hPrh_ne : P ^ (r - h) ≠ 0 := pow_ne_zero (r - h) hP.ne'
      have hfac_ne : (Nat.factorial (r - h) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r - h)
      calc (P ^ h)⁻¹ * lam ^ (r - h) / (Nat.factorial (r - h) : ℝ)
          = (Real.exp (P * lam) * Real.exp (-(P * lam))) *
              ((P ^ h)⁻¹ * lam ^ (r - h) / (Nat.factorial (r - h) : ℝ)) := by rw [hexp, one_mul]
        _ = Real.exp (P * lam) / (P ^ h * P ^ (r - h)) *
              (Real.exp (-(P * lam)) * (P ^ (r - h) * lam ^ (r - h)) / (Nat.factorial (r - h) : ℝ)) := by
            field_simp [hPh_ne, hPrh_ne, hfac_ne]
  rw [hbij]
  have hcheb := poisson_chebyshev_finset (mul_pos hP hlam) hA S_i fun i hi => (Finset.mem_filter.mp hi).2
  calc (Real.exp (P * lam) / P ^ r) * (∑ i ∈ S_i, poissonProb (P * lam) i)
      ≤ (Real.exp (P * lam) / P ^ r) * (1 / A ^ 2) :=
        mul_le_mul_of_nonneg_left hcheb (by positivity)
    _ = Real.exp (P * lam) / (P ^ r * A ^ 2) := by ring

/-! ### 4. Elementary logarithm Taylor bound and Stirling local limit theorem -/

private lemma abs_log_one_add_sub_quad_le {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    |Real.log (1 + δ) - (δ - δ ^ 2 / 2)| ≤ |δ| ^ 3 := by
  have h1p : ∀ s : ℝ, |s| ≤ 1 / 2 → 1 / 2 ≤ 1 + s := fun s hs => by linarith [(abs_le.mp hs).1]
  let f : ℝ → ℝ := fun s => Real.log (1 + s) - (s - s ^ 2 / 2)
  have hderiv : ∀ s : ℝ, |s| ≤ 1 / 2 → HasDerivAt f (s ^ 2 / (1 + s)) s := fun s hs => by
    have hpos : 0 < 1 + s := by linarith [h1p s hs]
    have hl : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + s)) s := by
      simpa using ((hasDerivAt_id s).const_add (1 : ℝ)).log hpos.ne'
    have hpoly : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - s) s := by
      have hid : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      have hsub : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - 2 * s / 2) s := hid.sub (hsq.div_const 2)
      convert hsub using 1
      ring
    have hsub := hl.sub hpoly
    convert hsub using 1
    field_simp [hpos.ne']; ring
  have hf0 : f 0 = 0 := by dsimp only [f]; simp
  by_cases h0 : 0 ≤ δ
  · have hpos : ∀ s ∈ Set.Icc (0 : ℝ) δ, |s| ≤ 1 / 2 := fun s hs => by
      rw [abs_of_nonneg hs.1]; exact hs.2.trans (by rwa [abs_of_nonneg h0] at hδ)
    have hlo : 0 ≤ f δ := by
      have hmono : MonotoneOn f (Set.Icc 0 δ) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
          (fun s hs => (hderiv s (hpos s hs)).continuousAt.continuousWithinAt)
          (fun s hs => (hderiv s (hpos s (interior_subset hs))).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hderiv s (hpos s (interior_subset hs))).deriv]
            have h1 := h1p s (hpos s (interior_subset hs))
            exact div_nonneg (sq_nonneg s) (by linarith))
      rw [← hf0]; exact hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
    have hhi : f δ ≤ δ ^ 3 := by
      let g : ℝ → ℝ := fun s => s ^ 3 - f s
      have hgderiv : ∀ s ∈ Set.Icc (0 : ℝ) δ, HasDerivAt g (3 * s ^ 2 - s ^ 2 / (1 + s)) s := fun s hs => by
        have hcb : HasDerivAt (fun x : ℝ => x ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
        exact hcb.sub (hderiv s (hpos s hs))
      have hmono : MonotoneOn g (Set.Icc 0 δ) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
          (fun s hs => (hgderiv s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hgderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hgderiv s (interior_subset hs)).deriv]
            have h1 := h1p s (hpos s (interior_subset hs))
            have hdiv : s ^ 2 / (1 + s) ≤ 2 * s ^ 2 := by
              rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg s]
            nlinarith [sq_nonneg s])
      have hg0 : g 0 = 0 := by dsimp only [g]; rw [hf0]; ring
      have hge := hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
      rw [hg0] at hge; dsimp only [g] at hge; linarith
    rw [abs_of_nonneg h0, abs_of_nonneg hlo]; exact hhi
  · have hlt : δ ≤ 0 := le_of_not_ge h0
    have hneg : ∀ s ∈ Set.Icc δ (0 : ℝ), |s| ≤ 1 / 2 := fun s hs => by
      rw [abs_of_nonpos hs.2]
      have hδ' : -δ ≤ 1 / 2 := by rwa [abs_of_nonpos hlt] at hδ
      linarith [hs.1]
    have hhi : f δ ≤ 0 := by
      have hmono : MonotoneOn f (Set.Icc δ 0) :=
        monotoneOn_of_deriv_nonneg (convex_Icc δ 0)
          (fun s hs => (hderiv s (hneg s hs)).continuousAt.continuousWithinAt)
          (fun s hs => (hderiv s (hneg s (interior_subset hs))).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hderiv s (hneg s (interior_subset hs))).deriv]
            have h1 := h1p s (hneg s (interior_subset hs))
            exact div_nonneg (sq_nonneg s) (by linarith))
      rw [← hf0]; exact hmono ⟨le_rfl, hlt⟩ ⟨hlt, le_rfl⟩ hlt
    have hlo : -(-δ) ^ 3 ≤ f δ := by
      let g : ℝ → ℝ := fun s => s ^ 3 - f s
      have hgderiv : ∀ s ∈ Set.Icc δ (0 : ℝ), HasDerivAt g (3 * s ^ 2 - s ^ 2 / (1 + s)) s := fun s hs => by
        have hcb : HasDerivAt (fun x : ℝ => x ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
        exact hcb.sub (hderiv s (hneg s hs))
      have hmono : MonotoneOn g (Set.Icc δ 0) :=
        monotoneOn_of_deriv_nonneg (convex_Icc δ 0)
          (fun s hs => (hgderiv s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hgderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hgderiv s (interior_subset hs)).deriv]
            have h1 := h1p s (hneg s (interior_subset hs))
            have hdiv : s ^ 2 / (1 + s) ≤ 2 * s ^ 2 := by
              rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg s]
            nlinarith [sq_nonneg s])
      have hg0 : g 0 = 0 := by dsimp only [g]; rw [hf0]; ring
      have hle := hmono ⟨le_rfl, hlt⟩ ⟨hlt, le_rfl⟩ hlt
      rw [hg0] at hle; dsimp only [g] at hle
      have hcube : -(-δ) ^ 3 = δ ^ 3 := by ring
      linarith
    rw [abs_of_nonpos hlt, abs_of_nonpos hhi]; linarith

private lemma abs_exp_sub_one_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  have hx1 : -1 / 2 ≤ x := by linarith [(abs_le.mp hx).1]
  have hx2 : x ≤ 1 / 2 := (abs_le.mp hx).2
  rw [abs_le]
  constructor
  · have h1 := Real.add_one_le_exp x
    have h2 : -|x| ≤ x := neg_abs_le x
    linarith [abs_nonneg x]
  · have h1 := Real.add_one_le_exp (-x)
    have hpos : 0 < Real.exp x := Real.exp_pos x
    have hprod : Real.exp x * (1 - x) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left h1 hpos.le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
      linarith
    have hden : 1 / 2 ≤ 1 - x := by linarith
    by_cases h0 : 0 ≤ x
    · have hge0 : 0 ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
      have hle : Real.exp x - 1 ≤ 2 * x := by
        have : (Real.exp x - 1) * (1 - x) ≤ x := by nlinarith
        nlinarith [hden, hge0]
      rwa [abs_of_nonneg h0]
    · have hlt : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (le_of_not_ge h0)
      linarith [abs_nonneg x]

set_option maxHeartbeats 600000 in
lemma poisson_local_limit {B : ℝ} (hB : 0 < B) {η : ℝ} (hη : 0 < η) :
    ∃ lam0 : ℝ, 1 ≤ lam0 ∧ ∀ lam : ℝ, lam0 ≤ lam → ∀ i : ℕ,
      |(i : ℝ) - lam| ≤ B * Real.sqrt lam →
      |poissonProb lam i -
          (1 / Real.sqrt (2 * Real.pi * lam)) *
            Real.exp (-((((i : ℝ) - lam) / Real.sqrt lam) ^ 2) / 2)| ≤
        η * ((1 / Real.sqrt (2 * Real.pi * lam)) *
          Real.exp (-((((i : ℝ) - lam) / Real.sqrt lam) ^ 2) / 2)) := by
  let ε₁ : ℝ := min (η / 6) (1 / 4)
  have hε₁_pos : 0 < ε₁ := lt_min (by linarith) (by norm_num)
  have hε₁_le14 : ε₁ ≤ 1 / 4 := min_le_right _ _
  have hε₁_leη : ε₁ ≤ η / 6 := min_le_left _ _
  -- Stirling convergence: |stirlingSeq i - √π| ≤ ε₁ * √π for i ≥ N0
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hstir_ev := Stirling.tendsto_stirlingSeq_sqrt_pi.eventually
    (Metric.ball_mem_nhds (Real.sqrt Real.pi) (mul_pos hε₁_pos hpi_pos))
  rcases Filter.eventually_atTop.mp hstir_ev with ⟨N0, hN0⟩
  let lam0 : ℝ := max (max (max 16 ((2 * (N0 : ℝ) + 4) ^ 2)) ((4 * B) ^ 2))
    ((8 * (2 * B ^ 3 + B) / ε₁) ^ 2)
  have hlam0_ge1 : 1 ≤ lam0 := by
    have : (16 : ℝ) ≤ lam0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    linarith
  refine ⟨lam0, hlam0_ge1, fun lam hlam i hi => ?_⟩
  have hlam16 : 16 ≤ lam := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hlam
  have hlamN0 : (2 * (N0 : ℝ) + 4) ^ 2 ≤ lam :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hlam
  have hlamB : (4 * B) ^ 2 ≤ lam := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlam
  have hlamE : (8 * (2 * B ^ 3 + B) / ε₁) ^ 2 ≤ lam := le_trans (le_max_right _ _) hlam
  have hlam_pos : 0 < lam := by linarith
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hsq_ge4B : 4 * B ≤ Real.sqrt lam := by
    rw [Real.le_sqrt (by positivity) hlam_pos.le]; exact hlamB
  have hsq_geE : 8 * (2 * B ^ 3 + B) / ε₁ ≤ Real.sqrt lam := by
    rw [Real.le_sqrt (by positivity) hlam_pos.le]; exact hlamE
  have hsq_geN0 : 2 * (N0 : ℝ) + 4 ≤ Real.sqrt lam := by
    rw [Real.le_sqrt (by positivity) hlam_pos.le]; exact hlamN0
  -- Relative deviation δ = (i - lam) / lam
  let t : ℝ := ((i : ℝ) - lam) / Real.sqrt lam
  let δ : ℝ := ((i : ℝ) - lam) / lam
  have ht_abs : |t| ≤ B := by
    dsimp only [t]; rw [abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]; exact hi
  have hδ_eq : δ = t / Real.sqrt lam := by
    dsimp only [δ, t]; rw [div_div, Real.mul_self_sqrt hlam_pos.le]
  have hδ_abs : |δ| ≤ B / Real.sqrt lam := by
    rw [hδ_eq, abs_div, abs_of_pos hsq_pos]
    exact div_le_div_of_nonneg_right ht_abs hsq_pos.le
  have hδ_le14 : |δ| ≤ 1 / 4 := by
    calc |δ| ≤ B / Real.sqrt lam := hδ_abs
      _ ≤ B / (4 * B) := div_le_div_of_nonneg_left hB.le (by positivity) hsq_ge4B
      _ = 1 / 4 := by field_simp [hB.ne']
  have h1pδ : (i : ℝ) / lam = 1 + δ := by dsimp only [δ]; field_simp [hlam_pos.ne']; ring
  have h1pδ_lo : 3 / 4 ≤ 1 + δ := by linarith [(abs_le.mp hδ_le14).1]
  have h1pδ_pos : 0 < 1 + δ := by linarith
  have hi_pos : (0 : ℝ) < (i : ℝ) := by
    have : (i : ℝ) = lam * (1 + δ) := by rw [← h1pδ]; field_simp [hlam_pos.ne']
    rw [this]; exact mul_pos hlam_pos h1pδ_pos
  have hi_ge_N0 : N0 ≤ i := by
    have h1' : (1 / 2 : ℝ) * lam ≤ (i : ℝ) := by
      have : (i : ℝ) = lam * (1 + δ) := by rw [← h1pδ]; field_simp [hlam_pos.ne']
      rw [this]; nlinarith [h1pδ_lo, hlam_pos]
    have h2' : Real.sqrt lam ≤ lam := by
      have hsq4 : 4 ≤ Real.sqrt lam := by linarith [hsq_geN0, Nat.cast_nonneg (α := ℝ) N0]
      nlinarith [Real.mul_self_sqrt hlam_pos.le]
    have h3' : (N0 : ℝ) ≤ (i : ℝ) := by linarith [h1', h2', hsq_geN0]
    exact_mod_cast h3'
  -- Exact rewrite of poissonProb via Stirling.stirlingSeq i
  have hstir_close : |Stirling.stirlingSeq i - Real.sqrt Real.pi| ≤ ε₁ * Real.sqrt Real.pi := by
    have h := hN0 i hi_ge_N0
    rw [Real.dist_eq] at h
    exact h.le
  have hstir_pos : 0 < Stirling.stirlingSeq i := by
    have hlow := (abs_le.mp hstir_close).1
    nlinarith [hpi_pos, hε₁_le14]
  have hfac_eq : (Nat.factorial i : ℝ) =
      Stirling.stirlingSeq i * (Real.sqrt (2 * (i : ℝ)) * ((i : ℝ) / Real.exp 1) ^ i) := by
    unfold Stirling.stirlingSeq
    have hden_ne : Real.sqrt (2 * (i : ℝ)) * ((i : ℝ) / Real.exp 1) ^ i ≠ 0 := by positivity
    exact (div_mul_cancel₀ _ hden_ne).symm
  -- Rewrite poissonProb lam i = (√π / stirlingSeq i) * (1 / √(2π lam)) * exp(-t^2/2) * exp(R)
  let R : ℝ := lam * (δ - (1 + δ) * Real.log (1 + δ)) + t ^ 2 / 2 - (1 / 2 : ℝ) * Real.log (1 + δ)
  have hprob_eq : poissonProb lam i =
      (Real.sqrt Real.pi / Stirling.stirlingSeq i) * Real.exp R *
        ((1 / Real.sqrt (2 * Real.pi * lam)) * Real.exp (-(t ^ 2) / 2)) := by
    unfold poissonProb
    rw [hfac_eq]
    have hpow_ratio : lam ^ i / ((i : ℝ) / Real.exp 1) ^ i = Real.exp ((i : ℝ) - (i : ℝ) * Real.log (1 + δ)) := by
      have h1 : lam / ((i : ℝ) / Real.exp 1) = Real.exp 1 / (1 + δ) := by
        rw [← h1pδ]; field_simp [hi_pos.ne', hlam_pos.ne']
      rw [← div_pow, h1, div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_sub, Real.exp_nat_mul,
        Real.exp_log h1pδ_pos]
    have hsq_ratio : Real.sqrt (2 * Real.pi * lam) / (Real.sqrt Real.pi * Real.sqrt (2 * (i : ℝ))) =
        Real.exp (-(1 / 2 : ℝ) * Real.log (1 + δ)) := by
      have h1 : Real.sqrt (2 * Real.pi * lam) = Real.sqrt Real.pi * Real.sqrt (2 * lam) := by
        rw [show 2 * Real.pi * lam = Real.pi * (2 * lam) by ring, Real.sqrt_mul Real.pi_pos.le]
      rw [h1, mul_div_mul_left _ _ hpi_pos.ne', ← Real.sqrt_div (by positivity : 0 ≤ 2 * lam)]
      have h2 : 2 * lam / (2 * (i : ℝ)) = (1 + δ)⁻¹ := by
        rw [← h1pδ]; field_simp [hi_pos.ne', hlam_pos.ne']
      rw [h2, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (inv_pos.mpr h1pδ_pos), Real.log_inv]
      congr 1; ring
    have hexp_comb : Real.exp (-lam) * Real.exp ((i : ℝ) - (i : ℝ) * Real.log (1 + δ)) *
        Real.exp (-(1 / 2 : ℝ) * Real.log (1 + δ)) = Real.exp R * Real.exp (-(t ^ 2) / 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hi_eq : (i : ℝ) = lam * (1 + δ) := by rw [← h1pδ]; field_simp [hlam_pos.ne']
      dsimp only [R]; rw [hi_eq]; ring
    have hden_ne : Real.sqrt (2 * Real.pi * lam) ≠ 0 := by positivity
    have hsq2i_ne : Real.sqrt (2 * (i : ℝ)) ≠ 0 := by positivity
    calc Real.exp (-lam) * lam ^ i / (Stirling.stirlingSeq i * (Real.sqrt (2 * (i : ℝ)) * ((i : ℝ) / Real.exp 1) ^ i))
        = (Real.sqrt Real.pi / Stirling.stirlingSeq i) * (1 / Real.sqrt (2 * Real.pi * lam)) *
            (Real.exp (-lam) * (lam ^ i / ((i : ℝ) / Real.exp 1) ^ i) *
              (Real.sqrt (2 * Real.pi * lam) / (Real.sqrt Real.pi * Real.sqrt (2 * (i : ℝ))))) := by
            field_simp [hstir_pos.ne', hpi_pos.ne', hden_ne, hsq2i_ne, (pow_pos (div_pos hi_pos (Real.exp_pos 1)) i).ne']
      _ = (Real.sqrt Real.pi / Stirling.stirlingSeq i) * (1 / Real.sqrt (2 * Real.pi * lam)) *
            (Real.exp R * Real.exp (-(t ^ 2) / 2)) := by
            rw [hpow_ratio, hsq_ratio, hexp_comb]
      _ = (Real.sqrt Real.pi / Stirling.stirlingSeq i) * Real.exp R *
            ((1 / Real.sqrt (2 * Real.pi * lam)) * Real.exp (-(t ^ 2) / 2)) := by ring
  -- Bound |R| ≤ ε₁ / 4
  have hR_abs : |R| ≤ ε₁ / 4 := by
    have htay := abs_log_one_add_sub_quad_le (hδ_le14.trans (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
    let r_log : ℝ := Real.log (1 + δ) - (δ - δ ^ 2 / 2)
    have hlog_eq : Real.log (1 + δ) = δ - δ ^ 2 / 2 + r_log := by dsimp only [r_log]; ring
    have hlam_δ2 : lam * δ ^ 2 = t ^ 2 := by
      rw [hδ_eq, div_pow, Real.sq_sqrt hlam_pos.le]; field_simp [hlam_pos.ne']
    have hR1 : lam * (δ - (1 + δ) * Real.log (1 + δ)) + t ^ 2 / 2 =
        lam * (δ ^ 3 / 2 - (1 + δ) * r_log) := by
      rw [hlog_eq, ← hlam_δ2]; ring
    have hR1_abs : |lam * (δ - (1 + δ) * Real.log (1 + δ)) + t ^ 2 / 2| ≤ 2 * lam * |δ| ^ 3 := by
      rw [hR1, abs_mul, abs_of_pos hlam_pos]
      have h1 : |δ ^ 3 / 2 - (1 + δ) * r_log| ≤ |δ ^ 3 / 2| + |(1 + δ) * r_log| := abs_sub _ _
      have h2 : |δ ^ 3 / 2| = |δ| ^ 3 / 2 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h3 : |(1 + δ) * r_log| ≤ (5 / 4 : ℝ) * |δ| ^ 3 := by
        rw [abs_mul, abs_of_pos h1pδ_pos]
        have h1p_hi : 1 + δ ≤ 5 / 4 := by linarith [(abs_le.mp hδ_le14).2]
        exact mul_le_mul h1p_hi htay (abs_nonneg _) (by norm_num)
      have hsum : |δ ^ 3 / 2 - (1 + δ) * r_log| ≤ 2 * |δ| ^ 3 := by
        have hnn : 0 ≤ |δ| ^ 3 := by positivity
        linarith only [h1, h2, h3, hnn]
      nlinarith only [hsum, hlam_pos]
    have hlam_δ3 : lam * |δ| ^ 3 ≤ B ^ 3 / Real.sqrt lam := by
      have h1 : |δ| ^ 3 ≤ (B / Real.sqrt lam) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hδ_abs 3
      calc lam * |δ| ^ 3 ≤ lam * (B / Real.sqrt lam) ^ 3 := mul_le_mul_of_nonneg_left h1 hlam_pos.le
        _ = B ^ 3 / Real.sqrt lam := by
            rw [div_pow, show (Real.sqrt lam) ^ 3 = (Real.sqrt lam) ^ 2 * Real.sqrt lam by ring,
              Real.sq_sqrt hlam_pos.le]
            field_simp [hlam_pos.ne', hsq_pos.ne']
    have hlog_lin : |Real.log (1 + δ)| ≤ 2 * |δ| := by
      have h1 : |Real.log (1 + δ)| ≤ |δ - δ ^ 2 / 2| + |r_log| := by
        rw [hlog_eq]; exact abs_add_le _ _
      have h2a : |δ ^ 2 / 2| = |δ| ^ 2 / 2 := by
        rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 : |δ - δ ^ 2 / 2| ≤ |δ| + |δ| ^ 2 / 2 := by
        linarith only [abs_sub δ (δ ^ 2 / 2), h2a]
      have hsq : |δ| ^ 2 ≤ |δ| := by nlinarith only [abs_nonneg δ, hδ_le14]
      have hcb : |δ| ^ 3 ≤ |δ| / 4 := by
        have : |δ| ^ 2 ≤ 1 / 4 := by nlinarith only [abs_nonneg δ, hδ_le14]
        nlinarith only [abs_nonneg δ, this]
      have hr_bd : |r_log| ≤ |δ| ^ 3 := htay
      linarith only [h1, h2, hr_bd, hsq, hcb, abs_nonneg δ]
    have hR2_abs : |(1 / 2 : ℝ) * Real.log (1 + δ)| ≤ B / Real.sqrt lam := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith only [hlog_lin, hδ_abs]
    have hR_tri : |R| ≤ |lam * (δ - (1 + δ) * Real.log (1 + δ)) + t ^ 2 / 2| + |(1 / 2 : ℝ) * Real.log (1 + δ)| :=
      abs_sub _ _
    have hR_bd : |R| ≤ (2 * B ^ 3 + B) / Real.sqrt lam := by
      have h1 : 2 * lam * |δ| ^ 3 ≤ 2 * B ^ 3 / Real.sqrt lam := by
        calc 2 * lam * |δ| ^ 3 = 2 * (lam * |δ| ^ 3) := by ring
          _ ≤ 2 * (B ^ 3 / Real.sqrt lam) := by linarith only [hlam_δ3]
          _ = 2 * B ^ 3 / Real.sqrt lam := by ring
      have h2 : 2 * B ^ 3 / Real.sqrt lam + B / Real.sqrt lam = (2 * B ^ 3 + B) / Real.sqrt lam := by ring
      linarith only [hR_tri, hR1_abs, hR2_abs, h1, h2]
    have hfinal : (2 * B ^ 3 + B) / Real.sqrt lam ≤ ε₁ / 4 := by
      have h1 := (div_le_iff₀ hε₁_pos).mp hsq_geE
      rw [mul_comm] at h1
      rw [div_le_iff₀ hsq_pos]
      have hnn : 0 ≤ ε₁ * Real.sqrt lam := by positivity
      linarith only [h1, hnn]
    exact hR_bd.trans hfinal
  -- Combine factor bounds |(√π / stirlingSeq i) * exp R - 1| ≤ η
  have hexpR_close : |Real.exp R - 1| ≤ ε₁ / 2 := by
    have h1 := abs_exp_sub_one_le (hR_abs.trans (by linarith only [hε₁_le14]))
    linarith only [h1, hR_abs]
  have hstir_ratio : |Real.sqrt Real.pi / Stirling.stirlingSeq i - 1| ≤ 2 * ε₁ := by
    have hlow : (3 / 4 : ℝ) * Real.sqrt Real.pi ≤ Stirling.stirlingSeq i := by
      nlinarith only [(abs_le.mp hstir_close).1, hε₁_le14, hpi_pos]
    have heq : Real.sqrt Real.pi / Stirling.stirlingSeq i - 1 =
        (Real.sqrt Real.pi - Stirling.stirlingSeq i) / Stirling.stirlingSeq i := by
      field_simp [hstir_pos.ne']
    rw [heq, abs_div, abs_of_pos hstir_pos, abs_sub_comm, div_le_iff₀ hstir_pos]
    nlinarith only [hstir_close, hlow, hε₁_pos, hpi_pos]
  have hprod_close : |(Real.sqrt Real.pi / Stirling.stirlingSeq i) * Real.exp R - 1| ≤ η := by
    have hsplit : (Real.sqrt Real.pi / Stirling.stirlingSeq i) * Real.exp R - 1 =
        (Real.sqrt Real.pi / Stirling.stirlingSeq i - 1) * Real.exp R + (Real.exp R - 1) := by ring
    rw [hsplit]
    have htri := abs_add_le ((Real.sqrt Real.pi / Stirling.stirlingSeq i - 1) * Real.exp R) (Real.exp R - 1)
    rw [abs_mul, abs_of_pos (Real.exp_pos R)] at htri
    have hexp_le2 : Real.exp R ≤ 2 := by linarith [(abs_le.mp hexpR_close).2, hε₁_le14]
    have hm : |Real.sqrt Real.pi / Stirling.stirlingSeq i - 1| * Real.exp R ≤ (2 * ε₁) * 2 :=
      mul_le_mul hstir_ratio hexp_le2 (Real.exp_pos R).le (by positivity)
    linarith only [htri, hm, hexpR_close, hε₁_leη, hε₁_pos]
  set G : ℝ := (1 / Real.sqrt (2 * Real.pi * lam)) * Real.exp (-(t ^ 2) / 2)
  have hG_pos : 0 < G := by positivity
  rw [hprob_eq, show (Real.sqrt Real.pi / Stirling.stirlingSeq i) * Real.exp R * G - G =
      ((Real.sqrt Real.pi / Stirling.stirlingSeq i) * Real.exp R - 1) * G by ring,
    abs_mul, abs_of_pos hG_pos]
  exact mul_le_mul_of_nonneg_right hprod_close hG_pos.le

/-! ### 5. Riemann sum approximation and uniform Poisson CLT -/

private lemma abs_gaussian_sub_le (x y : ℝ) :
    |Real.exp (-(x ^ 2) / 2) - Real.exp (-(y ^ 2) / 2)| ≤ |x - y| := by
  let g : ℝ → ℝ := fun t => Real.exp (-(t ^ 2) / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g ((-t) * Real.exp (-(t ^ 2) / 2)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      simpa [mul_comm, div_eq_mul_inv] using (hsq.neg.div_const 2)
    simpa [mul_comm] using h1.exp
  have hbound : ∀ t : ℝ, ‖(-t) * Real.exp (-(t ^ 2) / 2)‖ ≤ 1 := fun t => by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have h1 : |t| ≤ Real.exp ((t ^ 2) / 2) := by
      have hsq : |t| ≤ 1 + t ^ 2 / 2 := by
        have : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg _
        have hsq_abs : |t| ^ 2 = t ^ 2 := sq_abs t
        nlinarith
      exact hsq.trans (by linarith [Real.add_one_le_exp (t ^ 2 / 2)])
    calc |t| * Real.exp (-(t ^ 2) / 2)
        ≤ Real.exp ((t ^ 2) / 2) * Real.exp (-(t ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show (t ^ 2) / 2 + -(t ^ 2) / 2 = 0 by ring, Real.exp_zero]
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hderiv t).hasDerivWithinAt) (fun t _ => hbound t) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using hlip

theorem poisson_clt_uniform {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam0 : ℝ, 1 ≤ lam0 ∧ ∀ lam : ℝ, lam0 ≤ lam → ∀ r : ℕ,
      |(r : ℝ) - lam| ≤ M * Real.sqrt lam →
      |poissonCdf lam r - normalCdf (((r : ℝ) - lam) / Real.sqrt lam)| ≤ ε := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, le_rfl, fun lam hlam r _ => ?_⟩
    have hlam0 : 0 ≤ lam := by linarith
    have h1 : 0 ≤ poissonCdf lam r := Finset.sum_nonneg fun i _ => poissonProb_nonneg hlam0 i
    have h2 : poissonCdf lam r ≤ 1 := poissonCdf_le_one hlam0 r
    have h3 : 0 ≤ normalCdf (((r : ℝ) - lam) / Real.sqrt lam) := normalCdf_nonneg _
    have h4 : normalCdf (((r : ℝ) - lam) / Real.sqrt lam) ≤ 1 := normalCdf_le_one _
    rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4, hε1]
  have hε_le1 : ε ≤ 1 := le_of_not_ge hε1
  let B : ℝ := max (M + 2) (Real.sqrt (8 / ε) + 2)
  have hB_geM : M + 2 ≤ B := le_max_left _ _
  have hB_geE : Real.sqrt (8 / ε) + 2 ≤ B := le_max_right _ _
  have hB_pos : 0 < B := by positivity
  have hB_inv2 : 1 / B ^ 2 ≤ ε / 8 := by
    have hsq : 8 / ε ≤ B ^ 2 := by
      have h1 : Real.sqrt (8 / ε) ≤ B := by linarith
      have h2 : (Real.sqrt (8 / ε)) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    rw [div_le_iff₀ (sq_pos_of_pos hB_pos)]
    have h1 := (div_le_iff₀ hε).mp hsq
    nlinarith only [h1]
  have hη_pos : (0 : ℝ) < ε / 16 := by linarith
  rcases poisson_local_limit hB_pos hη_pos with ⟨lam_loc, hlam_loc1, hloc⟩
  let lam0 : ℝ := max (max lam_loc ((2 * B) ^ 2)) ((16 * (B + M + 2) / ε) ^ 2)
  have hlam0_ge1 : 1 ≤ lam0 := le_trans hlam_loc1 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨lam0, hlam0_ge1, fun lam hlam r hr => ?_⟩
  have hlam_loc' : lam_loc ≤ lam := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlam
  have hlam_2B : (2 * B) ^ 2 ≤ lam := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlam
  have hlam_E : (16 * (B + M + 2) / ε) ^ 2 ≤ lam := le_trans (le_max_right _ _) hlam
  have hlam_pos : 0 < lam := by linarith [hlam0_ge1, hlam]
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hsq_ge2B : 2 * B ≤ Real.sqrt lam := by
    rw [Real.le_sqrt (by positivity) hlam_pos.le]; exact hlam_2B
  have hsq_geE : 16 * (B + M + 2) / ε ≤ Real.sqrt lam := by
    rw [Real.le_sqrt (by positivity) hlam_pos.le]; exact hlam_E
  have hsq_ge1 : 1 ≤ Real.sqrt lam := by linarith [hsq_ge2B, hB_geM, hM]
  -- Left truncation index i0 = ceil(lam - B * sqrt lam)
  let i0 : ℕ := Nat.ceil (lam - B * Real.sqrt lam)
  have hi0_lb_pos : 0 ≤ lam - B * Real.sqrt lam := by
    have : B * Real.sqrt lam ≤ (1 / 2 : ℝ) * lam := by
      have h1 := mul_le_mul_of_nonneg_right hsq_ge2B hsq_pos.le
      rw [Real.mul_self_sqrt hlam_pos.le] at h1
      linarith
    linarith
  have hi0_ge : lam - B * Real.sqrt lam ≤ (i0 : ℝ) := Nat.le_ceil _
  have hi0_lt : (i0 : ℝ) < lam - B * Real.sqrt lam + 1 := Nat.ceil_lt_add_one hi0_lb_pos
  have hi0_le_r : i0 ≤ r := by
    have hr_lo : lam - M * Real.sqrt lam ≤ (r : ℝ) := by linarith [(abs_le.mp hr).1]
    have hlt : (i0 : ℝ) ≤ (r : ℝ) := by nlinarith only [hi0_lt, hr_lo, hB_geM, hsq_ge1]
    exact_mod_cast hlt
  -- Split poissonCdf lam r into tail (range i0) and window (Ico i0 r)
  have hsplit_range : Finset.range r = Finset.range i0 ∪ Finset.Ico i0 r := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj_range : Disjoint (Finset.range i0) (Finset.Ico i0 r) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hcdf_split : poissonCdf lam r =
      (∑ i ∈ Finset.range i0, poissonProb lam i) + (∑ i ∈ Finset.Ico i0 r, poissonProb lam i) := by
    unfold poissonCdf; rw [hsplit_range, Finset.sum_union hdisj_range]
  -- 1. Left Poisson tail bound ≤ ε / 8
  have htail_pois : (∑ i ∈ Finset.range i0, poissonProb lam i) ≤ ε / 8 := by
    have hcheb := poisson_chebyshev_finset hlam_pos hB_pos (Finset.range i0) fun i hi => by
      have hilt : (i : ℝ) + 1 ≤ (i0 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      have hle : (i : ℝ) ≤ lam - B * Real.sqrt lam := by linarith only [hilt, hi0_lt]
      have hBsq_pos : 0 < B * Real.sqrt lam := mul_pos hB_pos hsq_pos
      rw [abs_of_nonpos (by linarith only [hle, hBsq_pos])]
      linarith only [hle]
    exact hcheb.trans hB_inv2
  -- 2. Riemann sum R on Ico i0 r
  let tOf : ℕ → ℝ := fun i => ((i : ℝ) - lam) / Real.sqrt lam
  let gTerm : ℕ → ℝ := fun i =>
    (1 / Real.sqrt (2 * Real.pi * lam)) * Real.exp (-(tOf i ^ 2) / 2)
  let R : ℝ := ∑ i ∈ Finset.Ico i0 r, gTerm i
  -- Local limit comparison on window Ico i0 r
  have hwin_loc : |(∑ i ∈ Finset.Ico i0 r, poissonProb lam i) - R| ≤ (ε / 16) * R := by
    dsimp only [R]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    calc |∑ i ∈ Finset.Ico i0 r, (poissonProb lam i - gTerm i)|
        ≤ ∑ i ∈ Finset.Ico i0 r, |poissonProb lam i - gTerm i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ico i0 r, (ε / 16) * gTerm i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_Ico.mp hi
          have hi_ge' : (i0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi'.1
          have hi_le' : (i : ℝ) ≤ (r : ℝ) := by exact_mod_cast hi'.2.le
          have hwin_i : |(i : ℝ) - lam| ≤ B * Real.sqrt lam := by
            rw [abs_le]
            constructor
            · linarith only [hi0_ge, hi_ge']
            · have hr_hi : (r : ℝ) - lam ≤ M * Real.sqrt lam := (abs_le.mp hr).2
              nlinarith only [hi_le', hr_hi, hB_geM, hsq_pos]
          exact hloc lam hlam_loc' i hwin_i
  -- 3. Riemann sum vs normalCdf(tOf r) - normalCdf(tOf i0)
  have hriem_diff : |R - (normalCdf (tOf r) - normalCdf (tOf i0))| ≤ ε / 8 := by
    have htele : normalCdf (tOf r) - normalCdf (tOf i0) =
        ∑ i ∈ Finset.Ico i0 r, (normalCdf (tOf (i + 1)) - normalCdf (tOf i)) := by
      have h := Finset.sum_Ico_sub (fun i => normalCdf (tOf i)) hi0_le_r
      exact h.symm
    rw [htele]; dsimp only [R]; rw [← Finset.sum_sub_distrib]
    have hstep_bd : ∀ i ∈ Finset.Ico i0 r,
        |gTerm i - (normalCdf (tOf (i + 1)) - normalCdf (tOf i))| ≤ 1 / (Real.sqrt (2 * Real.pi) * lam) := by
      intro i _
      have hinc : tOf (i + 1) - tOf i = 1 / Real.sqrt lam := by
        dsimp only [tOf]; push_cast; field_simp [hsq_pos.ne']; ring
      have hle_t : tOf i ≤ tOf (i + 1) := by
        have hpos_inc : 0 < 1 / Real.sqrt lam := by positivity
        linarith only [hinc, hpos_inc]
      rw [normalCdf_sub hle_t]
      have hg_eq : gTerm i =
          (1 / Real.sqrt (2 * Real.pi)) * (∫ _t in tOf i..tOf (i + 1), Real.exp (-(tOf i ^ 2) / 2)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hinc]
        dsimp only [gTerm]
        rw [show Real.sqrt (2 * Real.pi * lam) = Real.sqrt (2 * Real.pi) * Real.sqrt lam by
          exact Real.sqrt_mul (by positivity) lam]
        field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne', hsq_pos.ne']
      rw [hg_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt (2 * Real.pi))]
      have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) := by fun_prop
      rw [← intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _)]
      have hint_bd : |∫ t in tOf i..tOf (i + 1), (Real.exp (-(tOf i ^ 2) / 2) - Real.exp (-(t ^ 2) / 2))| ≤
          (1 / Real.sqrt lam) * (tOf (i + 1) - tOf i) := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / Real.sqrt lam) (a := tOf i) (b := tOf (i + 1))
          (f := fun t => Real.exp (-(tOf i ^ 2) / 2) - Real.exp (-(t ^ 2) / 2)) fun t ht => by
            rw [Set.uIoc_of_le hle_t] at ht
            rw [Real.norm_eq_abs]
            have hlip := abs_gaussian_sub_le (tOf i) t
            have hdist : |tOf i - t| ≤ 1 / Real.sqrt lam := by
              rw [abs_of_nonpos (by linarith [ht.1])]; linarith [ht.2, hinc]
            exact hlip.trans hdist
        simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_t)] using h1
      rw [hinc] at hint_bd
      have hsq_inv : (1 / Real.sqrt lam) * (1 / Real.sqrt lam) = 1 / lam := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hlam_pos.le]
      rw [hsq_inv] at hint_bd
      calc (1 / Real.sqrt (2 * Real.pi)) * |∫ t in tOf i..tOf (i + 1), (Real.exp (-(tOf i ^ 2) / 2) - Real.exp (-(t ^ 2) / 2))|
          ≤ (1 / Real.sqrt (2 * Real.pi)) * (1 / lam) := mul_le_mul_of_nonneg_left hint_bd (by positivity)
        _ = 1 / (Real.sqrt (2 * Real.pi) * lam) := by ring
    have hcard_le : ((Finset.Ico i0 r).card : ℝ) ≤ (B + M) * Real.sqrt lam := by
      rw [Nat.card_Ico, Nat.cast_sub hi0_le_r]
      have hr_hi : (r : ℝ) ≤ lam + M * Real.sqrt lam := by linarith [(abs_le.mp hr).2]
      linarith only [hr_hi, hi0_ge]
    calc |∑ i ∈ Finset.Ico i0 r, (gTerm i - (normalCdf (tOf (i + 1)) - normalCdf (tOf i)))|
        ≤ ∑ i ∈ Finset.Ico i0 r, |gTerm i - (normalCdf (tOf (i + 1)) - normalCdf (tOf i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.Ico i0 r, (1 / (Real.sqrt (2 * Real.pi) * lam)) := Finset.sum_le_sum hstep_bd
      _ = ((Finset.Ico i0 r).card : ℝ) * (1 / (Real.sqrt (2 * Real.pi) * lam)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((B + M) * Real.sqrt lam) * (1 / (Real.sqrt (2 * Real.pi) * lam)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ (B + M) / Real.sqrt lam := by
          have h2pi_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
            rw [Real.le_sqrt zero_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
          have hsimp : ((B + M) * Real.sqrt lam) * (1 / (Real.sqrt (2 * Real.pi) * lam)) =
              ((B + M) / Real.sqrt lam) / Real.sqrt (2 * Real.pi) := by
            have hne1 : Real.sqrt lam ≠ 0 := hsq_pos.ne'
            have hne2 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hne1, hne2, hlam_pos.ne']
            rw [Real.sq_sqrt hlam_pos.le]
          rw [hsimp]; exact div_le_self (by positivity) h2pi_ge1
      _ ≤ ε / 8 := by
          have h1 := (div_le_iff₀ hε).mp hsq_geE
          rw [div_le_iff₀ hsq_pos]
          have hprod_nn : 0 ≤ ε * Real.sqrt lam := by positivity
          linarith only [h1, hprod_nn, hB_pos, hM]
  -- 4. Gaussian left tail normalCdf (tOf i0) ≤ ε / 4
  have htail_gauss : normalCdf (tOf i0) ≤ ε / 4 := by
    have hti0_le : tOf i0 ≤ -B + 1 / Real.sqrt lam := by
      dsimp only [tOf]
      rw [div_le_iff₀ hsq_pos]
      have h1 : (-B + 1 / Real.sqrt lam) * Real.sqrt lam = -B * Real.sqrt lam + 1 := by
        field_simp [hsq_pos.ne']
      rw [h1]; linarith only [hi0_lt]
    have h1 : normalCdf (tOf i0) ≤ normalCdf (-B + 1 / Real.sqrt lam) := normalCdf_mono hti0_le
    have h2 : normalCdf (-B + 1 / Real.sqrt lam) - normalCdf (-B) ≤ (1 / Real.sqrt lam) / Real.sqrt (2 * Real.pi) := by
      have hinv_nn : 0 ≤ 1 / Real.sqrt lam := by positivity
      have := normalCdf_sub_le_div_sqrt_two_pi (show -B ≤ -B + 1 / Real.sqrt lam by linarith only [hinv_nn])
      simpa using this
    have h3 : normalCdf (-B) ≤ 1 / B ^ 2 := by
      have ht := normalCdf_tail_le hB_pos
      have hexp_le : Real.exp (-(B ^ 2) / 2) ≤ 2 / B := by
        have h1' : B / 2 ≤ Real.exp (B ^ 2 / 2) := by
          have hB2 : B ≤ B ^ 2 := by nlinarith [hB_geM, hM]
          have := Real.add_one_le_exp (B ^ 2 / 2)
          linarith
        rw [show -(B ^ 2) / 2 = -(B ^ 2 / 2) by ring, Real.exp_neg, ← one_div,
          div_le_div_iff₀ (Real.exp_pos _) hB_pos]
        have h2' : 1 * B ≤ 2 * Real.exp (B ^ 2 / 2) := by linarith
        exact h2'
      have h2pi : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [Real.pi_gt_three]
      calc normalCdf (-B)
          ≤ Real.exp (-(B ^ 2) / 2) / (B * Real.sqrt (2 * Real.pi)) := ht
        _ ≤ (2 / B) / (B * 2) := by
            refine div_le_div₀ (by positivity) hexp_le (by positivity) ?_
            exact mul_le_mul_of_nonneg_left h2pi hB_pos.le
        _ = 1 / B ^ 2 := by field_simp [hB_pos.ne']
    have h4 : (1 / Real.sqrt lam) / Real.sqrt (2 * Real.pi) ≤ ε / 8 := by
      have h2pi_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt zero_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
      have hdiv1 : (1 / Real.sqrt lam) / Real.sqrt (2 * Real.pi) ≤ 1 / Real.sqrt lam :=
        div_le_self (by positivity) h2pi_ge1
      have hdiv2 : 1 / Real.sqrt lam ≤ ε / 8 := by
        have h' := (div_le_iff₀ hε).mp hsq_geE
        rw [div_le_iff₀ hsq_pos]
        nlinarith only [h', hε, hB_geM, hM]
      exact hdiv1.trans hdiv2
    linarith only [h1, h2, h3, h4, hB_inv2]
  -- 5. Combine all four estimates
  have hR_le2 : R ≤ 2 := by
    have h1 := (abs_le.mp hriem_diff).2
    have h2 := normalCdf_le_one (tOf r)
    have h3 := normalCdf_nonneg (tOf i0)
    linarith only [h1, h2, h3, hε_le1]
  have htri1 := abs_add_le
    ((∑ i ∈ Finset.Ico i0 r, poissonProb lam i) - R)
    (R - (normalCdf (tOf r) - normalCdf (tOf i0)))
  rw [sub_add_sub_cancel] at htri1
  have hcdf_eq : poissonCdf lam r - normalCdf (tOf r) =
      (∑ i ∈ Finset.range i0, poissonProb lam i) +
      ((∑ i ∈ Finset.Ico i0 r, poissonProb lam i) - (normalCdf (tOf r) - normalCdf (tOf i0))) -
      normalCdf (tOf i0) := by
    rw [hcdf_split]; ring
  rw [show ((r : ℝ) - lam) / Real.sqrt lam = tOf r from rfl, hcdf_eq]
  have htri2 := abs_sub
    ((∑ i ∈ Finset.range i0, poissonProb lam i) +
      ((∑ i ∈ Finset.Ico i0 r, poissonProb lam i) - (normalCdf (tOf r) - normalCdf (tOf i0))))
    (normalCdf (tOf i0))
  have htri3 := abs_add_le
    (∑ i ∈ Finset.range i0, poissonProb lam i)
    ((∑ i ∈ Finset.Ico i0 r, poissonProb lam i) - (normalCdf (tOf r) - normalCdf (tOf i0)))
  have htail_nn : 0 ≤ ∑ i ∈ Finset.range i0, poissonProb lam i :=
    Finset.sum_nonneg fun i _ => poissonProb_nonneg hlam_pos.le i
  rw [abs_of_nonneg (normalCdf_nonneg _)] at htri2
  rw [abs_of_nonneg htail_nn] at htri3
  nlinarith only [htri1, htri2, htri3, htail_pois, hwin_loc, hriem_diff, htail_gauss, hR_le2, hε]

theorem poisson_clt_uniform_closed {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam0 : ℝ, 1 ≤ lam0 ∧ ∀ lam : ℝ, lam0 ≤ lam → ∀ r : ℕ,
      |(r : ℝ) - lam| ≤ M * Real.sqrt lam →
      |(∑ i ∈ Finset.range (r + 1), poissonProb lam i) -
          normalCdf (((r : ℝ) - lam) / Real.sqrt lam)| ≤ ε := by
  rcases poisson_clt_uniform hM (show 0 < ε / 2 by linarith) with ⟨lam1, hlam1, hclt⟩
  rcases poisson_local_limit hM zero_lt_one with ⟨lam2, hlam2, hloc⟩
  let lam0 : ℝ := max (max lam1 lam2) ((4 / ε) ^ 2)
  refine ⟨lam0, le_trans hlam1 (le_trans (le_max_left _ _) (le_max_left _ _)), fun lam hlam r hr => ?_⟩
  have hlam1' : lam1 ≤ lam := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlam
  have hlam2' : lam2 ≤ lam := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlam
  have hlamE : (4 / ε) ^ 2 ≤ lam := le_trans (le_max_right _ _) hlam
  have hlam_pos : 0 < lam := by linarith [hlam1, hlam1']
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hsq_ge : 4 / ε ≤ Real.sqrt lam := by
    rw [Real.le_sqrt (by positivity) hlam_pos.le]; exact hlamE
  have hpt : poissonProb lam r ≤ ε / 2 := by
    have hl := hloc lam hlam2' r hr
    have hhi := (abs_le.mp hl).2
    have hexp_le1 : Real.exp (-((((r : ℝ) - lam) / Real.sqrt lam) ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (((r : ℝ) - lam) / Real.sqrt lam)])
    have h2pi_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    have hG_le : (1 / Real.sqrt (2 * Real.pi * lam)) *
        Real.exp (-((((r : ℝ) - lam) / Real.sqrt lam) ^ 2) / 2) ≤ 1 / Real.sqrt lam := by
      rw [Real.sqrt_mul (by positivity) lam]
      calc (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt lam)) *
              Real.exp (-((((r : ℝ) - lam) / Real.sqrt lam) ^ 2) / 2)
          ≤ (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt lam)) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
        _ = (1 / Real.sqrt lam) / Real.sqrt (2 * Real.pi) := by ring
        _ ≤ 1 / Real.sqrt lam := div_le_self (by positivity) h2pi_ge1
    have h2div : 2 / Real.sqrt lam ≤ ε / 2 := by
      have h1 := (div_le_iff₀ hε).mp hsq_ge
      rw [div_le_iff₀ hsq_pos]; nlinarith only [h1]
    have hG2 : 2 * ((1 / Real.sqrt (2 * Real.pi * lam)) *
        Real.exp (-((((r : ℝ) - lam) / Real.sqrt lam) ^ 2) / 2)) ≤ 2 / Real.sqrt lam := by
      have heq2 : 2 * (1 / Real.sqrt lam) = 2 / Real.sqrt lam := by ring
      linarith only [hG_le, heq2]
    linarith only [hhi, hG2, h2div]
  rw [Finset.sum_range_succ]
  have h1 := hclt lam hlam1' r hr
  have htri := abs_add_le (poissonCdf lam r - normalCdf (((r : ℝ) - lam) / Real.sqrt lam)) (poissonProb lam r)
  have heq : (poissonCdf lam r - normalCdf (((r : ℝ) - lam) / Real.sqrt lam)) + poissonProb lam r =
      poissonCdf lam r + poissonProb lam r - normalCdf (((r : ℝ) - lam) / Real.sqrt lam) := by ring
  rw [heq, abs_of_nonneg (poissonProb_nonneg hlam_pos.le r)] at htri
  unfold poissonCdf at htri h1
  linarith only [htri, h1, hpt]

end

end KcBeyondPbClt.PoissonClt
