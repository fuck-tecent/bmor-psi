import Mathlib
import Main
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta

namespace KCR

open Finset

/-! ## Products of primes taken from pairwise disjoint ranges -/

theorem pi_injective {k : ℕ} (Pf : Fin k → Finset ℕ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Pf i) (Pf j)) (f : Fin k → ℕ)
    (hf : ∀ i, f i ∈ Pf i) : Function.Injective f := by
  intro i j hij
  by_contra hne
  have h1 := hf i
  have h2 := hf j
  rw [hij] at h1
  exact Finset.disjoint_left.mp (hdisj i j hne) h1 h2

theorem primeFactors_prod_fin {k : ℕ} (f : Fin k → ℕ) (hinj : Function.Injective f)
    (hp : ∀ i, (f i).Prime) : (∏ i, f i).primeFactors = Finset.univ.image f := by
  have h1 : ∏ i, f i = ∏ p ∈ Finset.univ.image f, p := by
    rw [Finset.prod_image (fun a _ b _ h => hinj h)]
  rw [h1, Nat.primeFactors_prod]
  intro p hpm
  rw [Finset.mem_image] at hpm
  obtain ⟨i, -, rfl⟩ := hpm
  exact hp i

theorem sum_image_prod {k : ℕ} (Pf : Fin k → Finset ℕ) (hprime : ∀ i, ∀ p ∈ Pf i, p.Prime)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Pf i) (Pf j)) (g : ℕ → ℝ) :
    ∑ a ∈ (Fintype.piFinset Pf).image (fun f => ∏ i, f i),
        (1 / ((a : ℕ) : ℝ)) * ∏ p ∈ a.primeFactors, g p
      = ∏ i, ∑ p ∈ Pf i, (1 / (p : ℝ)) * g p := by
  have hmem : ∀ f ∈ Fintype.piFinset Pf, ∀ i, f i ∈ Pf i :=
    fun f hf => Fintype.mem_piFinset.mp hf
  have hinj : ∀ f ∈ Fintype.piFinset Pf, Function.Injective f :=
    fun f hf => pi_injective Pf hdisj f (hmem f hf)
  have hpf : ∀ f ∈ Fintype.piFinset Pf, (∏ i, f i).primeFactors = Finset.univ.image f :=
    fun f hf => primeFactors_prod_fin f (hinj f hf) (fun i => hprime i _ (hmem f hf i))
  have hprodinj : ∀ f ∈ Fintype.piFinset Pf, ∀ f' ∈ Fintype.piFinset Pf,
      ∏ i, f i = ∏ i, f' i → f = f' := by
    intro f hf f' hf' heq
    have himg : Finset.univ.image f = Finset.univ.image f' := by
      rw [← hpf f hf, ← hpf f' hf', heq]
    funext i
    have hmi : f i ∈ Finset.univ.image f' := by
      rw [← himg]
      exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    rw [Finset.mem_image] at hmi
    obtain ⟨j, -, hj⟩ := hmi
    by_cases hij : i = j
    · subst hij
      exact hj.symm
    · exfalso
      have h1 := hmem f hf i
      have h2 := hmem f' hf' j
      rw [hj] at h2
      exact Finset.disjoint_left.mp (hdisj i j hij) h1 h2
  rw [Finset.sum_image (fun f hf f' hf' h => hprodinj f hf f' hf' h), Finset.prod_univ_sum]
  refine Finset.sum_congr rfl (fun f hf => ?_)
  rw [hpf f hf, Finset.prod_image (fun a _ b _ h => hinj f hf h), Nat.cast_prod, one_div,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [one_div]

/-! ## A product of nearly equal factors -/

theorem prod_close_finset {ι : Type} (s : Finset ι) (σ : ι → ℝ) (c e : ℝ) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) (h : ∀ i ∈ s, |σ i - c| ≤ e) :
    |∏ i ∈ s, σ i - c ^ s.card| ≤ (s.card : ℝ) * 2 ^ s.card * e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have iha := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hσa := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have e1 : σ a * ∏ i ∈ s, σ i - c ^ (s.card + 1)
        = σ a * (∏ i ∈ s, σ i - c ^ s.card) + (σ a - c) * c ^ s.card := by ring
    rw [e1]
    have hσabs : |σ a| ≤ 2 := by
      have h' := abs_le.mp hσa
      rw [abs_le]
      constructor <;> linarith
    have hcn : |c ^ s.card| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hc0 _)]
      exact pow_le_one₀ hc0 hc1
    have h2n : (1 : ℝ) ≤ 2 ^ s.card := one_le_pow₀ (by norm_num)
    have h3 : e ≤ 2 ^ s.card * e := le_mul_of_one_le_left he0 h2n
    have t1 : |σ a * (∏ i ∈ s, σ i - c ^ s.card)| ≤ 2 * ((s.card : ℝ) * 2 ^ s.card * e) := by
      rw [abs_mul]
      exact mul_le_mul hσabs iha (abs_nonneg _) (by norm_num)
    have t2 : |(σ a - c) * c ^ s.card| ≤ e * 1 := by
      rw [abs_mul]
      exact mul_le_mul hσa hcn (abs_nonneg _) he0
    have t3 := abs_add_le (σ a * (∏ i ∈ s, σ i - c ^ s.card)) ((σ a - c) * c ^ s.card)
    have t4 : 2 * ((s.card : ℝ) * 2 ^ s.card * e) + e * 1
        ≤ ((s.card + 1 : ℕ) : ℝ) * 2 ^ (s.card + 1) * e := by
      push_cast
      rw [pow_succ]
      nlinarith [h3]
    linarith

theorem prod_close {k : ℕ} (σ : Fin k → ℝ) (c e : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (h : ∀ i, |σ i - c| ≤ e) :
    |∏ i, σ i - c ^ k| ≤ (k : ℝ) * 2 ^ k * e := by
  have := prod_close_finset (Finset.univ : Finset (Fin k)) σ c e hc0 hc1 he0 he1
    (fun i _ => h i)
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem pow_card_le_prod_real {ι : Type} (s : Finset ι) (f : ι → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, b ≤ f i) : b ^ s.card ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))) (pow_nonneg hb _)
      (hb.trans (h a (Finset.mem_insert_self a s)))


/-! ## Prime sums between `y` and `y ^ 2` under the Riemann hypothesis -/

theorem theta_bound (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) (t : ℝ)
    (ht : 100 ≤ t) :
    |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t|
      ≤ 22 * t ^ ((3 : ℝ) / 4) := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have hψ : |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) - t|
      ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) :=
    Conjectures.Goldbach.RhSchoenfeldPsi hRH t (by linarith)
  have hsub : 0 ≤ (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n)
        - (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) ∧
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n)
        - (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ))
        ≤ Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t :=
    Conjectures.Goldbach.ExplicitPsiSubTheta t (by linarith)
  have hu1 : 1 ≤ t ^ ((1 : ℝ) / 8) := Real.one_le_rpow ht1 (by norm_num)
  have hlog : Real.log t ≤ 8 * t ^ ((1 : ℝ) / 8) := by
    have h := Real.log_le_rpow_div ht0 (show (0 : ℝ) < 1 / 8 by norm_num)
    have e : t ^ ((1 : ℝ) / 8) / (1 / 8) = 8 * t ^ ((1 : ℝ) / 8) := by ring
    rw [e] at h
    exact h
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hsqrt : Real.sqrt t = (t ^ ((1 : ℝ) / 8)) ^ 4 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0]
    norm_num
  have h34 : t ^ ((3 : ℝ) / 4) = (t ^ ((1 : ℝ) / 8)) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]
    norm_num
  have h13 : t ^ (1 / 3 : ℝ) ≤ (t ^ ((1 : ℝ) / 8)) ^ 4 := by
    rw [← hsqrt, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have h13pos : 0 ≤ t ^ (1 / 3 : ℝ) := Real.rpow_nonneg ht0 _
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  rw [h34]
  rw [hsqrt] at hψ hsub
  generalize t ^ ((1 : ℝ) / 8) = u at *
  have hu0 : (0 : ℝ) ≤ u := by linarith
  have hu4 : (0 : ℝ) ≤ u ^ 4 := pow_nonneg hu0 4
  have hu46 : u ^ 4 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have hu56 : u ^ 5 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have hu6 : (0 : ℝ) ≤ u ^ 6 := pow_nonneg hu0 6
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have term1 : u ^ 4 * (Real.log t) ^ 2 / (8 * Real.pi) ≤ 3 * u ^ 6 := by
    rw [div_le_iff₀ (by positivity)]
    have hl2 : (Real.log t) ^ 2 ≤ (8 * u) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
    have h1 : u ^ 4 * (Real.log t) ^ 2 ≤ u ^ 4 * (8 * u) ^ 2 := mul_le_mul_of_nonneg_left hl2 hu4
    have h2 : u ^ 4 * (8 * u) ^ 2 = 64 * u ^ 6 := by ring
    nlinarith
  have term2 : Real.log 4 * u ^ 4 ≤ 3 * u ^ 6 := by
    have h1 : Real.log 4 * u ^ 4 ≤ 3 * u ^ 4 := mul_le_mul_of_nonneg_right hlog4 hu4
    linarith
  have term3 : 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤ 16 * u ^ 6 := by
    have h1 : t ^ (1 / 3 : ℝ) * Real.log t ≤ u ^ 4 * (8 * u) :=
      mul_le_mul h13 hlog hlog0 hu4
    have h2 : u ^ 4 * (8 * u) = 8 * u ^ 5 := by ring
    linarith
  have hψ' := abs_le.mp hψ
  rw [abs_le]
  constructor <;> linarith [hsub.1, hsub.2]

theorem mertens_diff (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) (y : ℝ)
    (hy : 100 ≤ y) :
    |(∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log 2|
      ≤ 220 * y ^ (-(1 / 4) : ℝ) := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hyz : y ≤ y ^ 2 := by nlinarith
  have hz0 : (0 : ℝ) < y ^ 2 := by positivity
  have hlogy : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    have := Real.exp_one_lt_d9
    linarith
  have hlogz : Real.log (y ^ 2) = 2 * Real.log y := by
    rw [Real.log_pow]
    norm_num
  have hll : Real.log (Real.log (y ^ 2)) - Real.log (Real.log y) = Real.log 2 := by
    rw [hlogz, Real.log_mul (by norm_num) (by linarith)]
    ring
  have hE : ContinuousOn (fun t : ℝ => 22 * t ^ ((3 : ℝ) / 4)) (Set.Icc y (y ^ 2)) :=
    (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).continuousOn
  have hbr := Conjectures.Goldbach.MertensAbelBridge y (y ^ 2) (fun t : ℝ => 22 * t ^ ((3 : ℝ) / 4))
    (by linarith) hyz hE (fun t ht => theta_bound hRH t (by linarith [ht.1]))
  rw [hll] at hbr
  have hsplit : ∀ t : ℝ, 0 < t → t ^ ((3 : ℝ) / 4) = t * t ^ (-(1 / 4) : ℝ) := by
    intro t ht
    have h := Real.rpow_add ht 1 (-(1 / 4) : ℝ)
    rw [Real.rpow_one] at h
    rw [← h]
    norm_num
  have hanti : ∀ t : ℝ, y ≤ t → t ^ (-(1 / 4) : ℝ) ≤ y ^ (-(1 / 4) : ℝ) := by
    intro t ht
    rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ t), Real.rpow_neg hy0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hy0 _) (Real.rpow_le_rpow hy0.le ht (by norm_num))
  have hpt : ∀ t : ℝ, y ≤ t →
      (22 * t ^ ((3 : ℝ) / 4)) / (t * Real.log t) ≤ 22 * y ^ (-(1 / 4) : ℝ) := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hlt : 1 ≤ Real.log t := hlogy.trans (Real.log_le_log hy0 ht)
    have hq : 0 ≤ t ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg ht0.le _
    rw [hsplit t ht0, div_le_iff₀ (by positivity)]
    have h1 := hanti t ht
    have h2 : 22 * (t * t ^ (-(1 / 4) : ℝ)) ≤ 22 * (t * t ^ (-(1 / 4) : ℝ)) * Real.log t := by
      have : 0 ≤ 22 * (t * t ^ (-(1 / 4) : ℝ)) := by positivity
      nlinarith
    have h3 : 22 * (t * t ^ (-(1 / 4) : ℝ)) * Real.log t
        ≤ 22 * y ^ (-(1 / 4) : ℝ) * (t * Real.log t) := by
      have : 0 ≤ t * Real.log t := by positivity
      nlinarith
    linarith
  have hint : ∫ t in y..y ^ 2, (22 * t ^ ((3 : ℝ) / 4)) * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
      ≤ 176 * y ^ (-(1 / 4) : ℝ) := by
    have hnz : (0 : ℝ) ∉ Set.uIcc y (y ^ 2) := by
      rw [Set.uIcc_of_le hyz]
      intro h
      linarith [h.1]
    have hg : IntervalIntegrable (fun t : ℝ => 44 * t ^ (-(5 / 4) : ℝ)) MeasureTheory.volume y (y ^ 2) :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr hnz)).const_mul 44
    have hf : IntervalIntegrable
        (fun t : ℝ => (22 * t ^ ((3 : ℝ) / 4)) * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
        MeasureTheory.volume y (y ^ 2) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hyz]
      have hlogc : ContinuousOn Real.log (Set.Icc y (y ^ 2)) :=
        Real.continuousOn_log.mono (fun t ht => by
          have : 0 < t := by linarith [ht.1]
          exact this.ne')
      have hnum : ContinuousOn (fun t : ℝ => (22 * t ^ ((3 : ℝ) / 4)) * (Real.log t + 1))
          (Set.Icc y (y ^ 2)) := hE.mul (hlogc.add continuousOn_const)
      have hden : ContinuousOn (fun t : ℝ => t ^ 2 * (Real.log t) ^ 2) (Set.Icc y (y ^ 2)) :=
        (continuous_pow 2).continuousOn.mul (hlogc.pow 2)
      refine hnum.div hden (fun t ht => ?_)
      have ht0 : 0 < t := by linarith [ht.1]
      have hlt : 1 ≤ Real.log t := hlogy.trans (Real.log_le_log hy0 ht.1)
      have : 0 < t ^ 2 * (Real.log t) ^ 2 := by positivity
      exact this.ne'
    have hmono := intervalIntegral.integral_mono_on hyz hf hg (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have hlt : 1 ≤ Real.log t := hlogy.trans (Real.log_le_log hy0 ht.1)
      have hq : 0 ≤ t ^ (-(5 / 4) : ℝ) := Real.rpow_nonneg ht0.le _
      have h34 : t ^ ((3 : ℝ) / 4) = t ^ 2 * t ^ (-(5 / 4) : ℝ) := by
        have h := Real.rpow_add ht0 2 (-(5 / 4) : ℝ)
        rw [Real.rpow_two] at h
        rw [← h]
        norm_num
      rw [h34, div_le_iff₀ (by positivity)]
      have hl : Real.log t + 1 ≤ 2 * (Real.log t) ^ 2 := by nlinarith
      have hc : 0 ≤ 22 * (t ^ 2 * t ^ (-(5 / 4) : ℝ)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hl hc])
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, hnz⟩)]
    have e1 : (-(5 / 4) : ℝ) + 1 = -(1 / 4) := by norm_num
    rw [e1]
    have hz4 : 0 ≤ (y ^ 2) ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hz0.le _
    have hy4 : 0 ≤ y ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hy0.le _
    have e2 : 44 * (((y ^ 2) ^ (-(1 / 4) : ℝ) - y ^ (-(1 / 4) : ℝ)) / (-(1 / 4)))
        = 176 * (y ^ (-(1 / 4) : ℝ) - (y ^ 2) ^ (-(1 / 4) : ℝ)) := by ring
    rw [e2]
    linarith
  have h1 := hpt (y ^ 2) hyz
  have h2 := hpt y (le_refl y)
  calc |(∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log 2|
      ≤ (22 * (y ^ 2) ^ ((3 : ℝ) / 4)) / (y ^ 2 * Real.log (y ^ 2))
        + (22 * y ^ ((3 : ℝ) / 4)) / (y * Real.log y)
        + ∫ t in y..y ^ 2, (22 * t ^ ((3 : ℝ) / 4)) * (Real.log t + 1)
            / (t ^ 2 * (Real.log t) ^ 2) := hbr
    _ ≤ 22 * y ^ (-(1 / 4) : ℝ) + 22 * y ^ (-(1 / 4) : ℝ) + 176 * y ^ (-(1 / 4) : ℝ) := by
        linarith
    _ = 220 * y ^ (-(1 / 4) : ℝ) := by ring


/-! ## One range of primes -/

theorem sigma_bound (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) (N : ℕ)
    (hN : N ≠ 0) (As y : ℝ) (hAs : 1 ≤ As) (hy : 100 ≤ y)
    (hrad : ((N.primeFactors.prod id : ℕ) : ℝ) ≤ y ^ As) (Pf : Finset ℕ)
    (hmem : ∀ p : ℕ, p ∈ Pf ↔ Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y ^ 2 ∧ ¬ p ∣ N) :
    |(∑ p ∈ Pf, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) - Real.log 2|
      ≤ (662 + As) * y ^ (-(1 / 4) : ℝ) := by
  classical
  have hy0 : (0 : ℝ) < y := by linarith
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hy1' : (1 : ℝ) < y := by linarith
  have hQ : ∀ p : ℕ, p ∈ (Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime
      ↔ Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y ^ 2 := by
    intro p
    rw [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt hy0.le, Nat.le_floor_iff (by positivity)]
    tauto
  have hPf : Pf = ((Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ N) := by
    ext p
    rw [hmem, Finset.mem_filter, hQ]
    tauto
  have hU := mertens_diff hRH y hy
  have hq1 : y ^ (-(1 / 4) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num)
  have hq0 : 0 ≤ y ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hy0.le _
  have hinvq : 1 / y ≤ y ^ (-(1 / 4) : ℝ) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime) (fun p => p ∣ N) (fun p : ℕ => (1 : ℝ) / (p : ℝ))
  rw [← hPf] at hsplit
  have hpbig : ∀ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime, y < (p : ℝ) :=
    fun p hp => ((hQ p).mp hp).2.1
  -- the primes of the range that divide N
  have hTcard : ((((Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime).filter (fun p => p ∣ N)).card : ℝ)
      ≤ As := by
    have hsub : ((Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime).filter (fun p => p ∣ N)
        ⊆ N.primeFactors := by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact Nat.mem_primeFactors.mpr ⟨((hQ p).mp hp.1).1, hp.2, hN⟩
    have h1 := pow_card_le_prod_real
      (((Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime).filter (fun p => p ∣ N))
      (fun p : ℕ => (p : ℝ)) y hy0.le
      (fun p hp => (hpbig p (Finset.mem_filter.mp hp).1).le)
    have h2 : ∏ p ∈ ((Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime).filter (fun p => p ∣ N), p
        ≤ ∏ p ∈ N.primeFactors, p :=
      Finset.prod_le_prod_of_subset_of_one_le' hsub
        (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
    have h3 : (∏ p ∈ ((Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime).filter (fun p => p ∣ N),
        (p : ℝ)) ≤ ((N.primeFactors.prod id : ℕ) : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast h2
    have h4 := (h1.trans h3).trans hrad
    rw [← Real.rpow_natCast] at h4
    exact (Real.rpow_le_rpow_left_iff hy1').mp h4
  have hT : ∑ p ∈ ((Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime).filter (fun p => p ∣ N),
      (1 : ℝ) / (p : ℝ) ≤ As * (1 / y) := by
    have h1 := Finset.sum_le_card_nsmul
      (((Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime).filter (fun p => p ∣ N))
      (fun p : ℕ => (1 : ℝ) / (p : ℝ)) (1 / y)
      (fun p hp => one_div_le_one_div_of_le hy0 (hpbig p (Finset.mem_filter.mp hp).1).le)
    rw [nsmul_eq_mul] at h1
    have h2 : (0 : ℝ) ≤ 1 / y := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_right hTcard h2)
  have hT0 : 0 ≤ ∑ p ∈ ((Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime).filter (fun p => p ∣ N),
      (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg (fun p _ => by positivity)
  have hPf0 : 0 ≤ ∑ p ∈ Pf, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg (fun p _ => by positivity)
  -- termwise comparison on the range
  have hterm : ∀ p ∈ Pf, (1 : ℝ) / (p : ℝ) ≤ (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) ∧
      (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ (1 + 2 / y) * (1 / (p : ℝ)) := by
    intro p hp
    have hpy : y < (p : ℝ) := ((hmem p).mp hp).2.1
    have hp2 : 0 < (p : ℝ) - 2 := by linarith
    have hp0 : 0 < (p : ℝ) := by linarith
    have hfp : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
    have hr1 : 1 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      rw [le_div_iff₀ hp2]
      linarith
    have hr2 : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 1 + 2 / y := by
      rw [div_le_iff₀ hp2]
      have h1 : 2 / y * ((p : ℝ) - 2) ≥ 1 := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hy0]
        linarith
      nlinarith
    constructor
    · have := mul_le_mul_of_nonneg_left hr1 hfp
      linarith
    · have := mul_le_mul_of_nonneg_left hr2 hfp
      linarith
  have hlow : ∑ p ∈ Pf, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ Pf, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
    Finset.sum_le_sum (fun p hp => (hterm p hp).1)
  have hup : ∑ p ∈ Pf, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))
      ≤ (1 + 2 / y) * ∑ p ∈ Pf, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p hp => (hterm p hp).2)
  have hlog2a : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hU' := abs_le.mp hU
  have h2y : 2 / y ≤ 2 * y ^ (-(1 / 4) : ℝ) := by
    have e : 2 / y = 2 * (1 / y) := by ring
    rw [e]
    linarith
  have h2y0 : 0 ≤ 2 / y := by positivity
  have hAsq : As * (1 / y) ≤ As * y ^ (-(1 / 4) : ℝ) :=
    mul_le_mul_of_nonneg_left hinvq (by linarith)
  have hSle : ∑ p ∈ Pf, (1 : ℝ) / (p : ℝ) ≤ 221 := by linarith
  have hmul : 2 / y * ∑ p ∈ Pf, (1 : ℝ) / (p : ℝ) ≤ 2 * y ^ (-(1 / 4) : ℝ) * 221 :=
    mul_le_mul h2y hSle hPf0 (by positivity)
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-! ## All ranges together -/

theorem exp_gap {i j : ℕ} (h : i < j) :
    2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * 2 ≤ (7 : ℝ) ^ ((j : ℕ) : ℝ) * 2 := by
  rw [Real.rpow_natCast, Real.rpow_natCast]
  have h1 : (7 : ℝ) ^ (i + 1) ≤ (7 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) h
  have h2 : (0 : ℝ) < (7 : ℝ) ^ i := by positivity
  rw [pow_succ] at h1
  linarith

theorem core_abstract (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) (k N : ℕ)
    (hN : N ≠ 0) (As L : ℝ) (hAs : 1 ≤ As) (hL : 100 ≤ L)
    (hrad : ((N.primeFactors.prod id : ℕ) : ℝ) ≤ L ^ As)
    (he : (662 + As) * L ^ (-(1 / 2) : ℝ) ≤ 1) (Pf : Fin k → Finset ℕ)
    (hmem : ∀ (i : Fin k) (p : ℕ), p ∈ Pf i ↔ Nat.Prime p ∧
      L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * 2) < (p : ℝ) ∧
      (p : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * 2) ∧ ¬ p ∣ N) :
    |(∑ a ∈ (Fintype.piFinset Pf).image (fun f => ∏ i, f i),
        (1 / ((a : ℕ) : ℝ)) * ∏ p ∈ a.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2)))
        - (Real.log 2) ^ k|
      ≤ (k : ℝ) * 2 ^ k * ((662 + As) * L ^ (-(1 / 2) : ℝ)) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hexp1 : ∀ i : ℕ, (1 : ℝ) ≤ (7 : ℝ) ^ ((i : ℕ) : ℝ) :=
    fun i => Real.one_le_rpow (by norm_num) (Nat.cast_nonneg i)
  have hprime : ∀ i, ∀ p ∈ Pf i, p.Prime := fun i p hp => ((hmem i p).mp hp).1
  have hdisj : ∀ i j, i ≠ j → Disjoint (Pf i) (Pf j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hi := (hmem i p).mp hpi
    have hj := (hmem j p).mp hpj
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ (j : ℕ)) with hlt | hlt
    · have hgap := Real.rpow_le_rpow_of_exponent_le hL1 (exp_gap hlt)
      linarith [hi.2.2.1, hj.2.1]
    · have hgap := Real.rpow_le_rpow_of_exponent_le hL1 (exp_gap hlt)
      linarith [hj.2.2.1, hi.2.1]
  rw [sum_image_prod Pf hprime hdisj]
  have hlog2a : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlog2b : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have he0 : 0 ≤ (662 + As) * L ^ (-(1 / 2) : ℝ) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hL0.le _)
  refine prod_close _ (Real.log 2) _ hlog2b hlog2a he0 he (fun i => ?_)
  -- the i-th range
  have hε : (2 : ℝ) ≤ (7 : ℝ) ^ ((i : ℕ) : ℝ) * 2 := by linarith [hexp1 i]
  have hy : (100 : ℝ) ≤ L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * 2) := by
    have h1 : L ^ (2 : ℝ) ≤ L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * 2) :=
      Real.rpow_le_rpow_of_exponent_le hL1 hε
    rw [Real.rpow_two] at h1
    nlinarith
  have hz : L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * 2) = (L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * 2)) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  have hLy : L ≤ L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * 2) := by
    have h1 : L ^ (1 : ℝ) ≤ L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * 2) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    rwa [Real.rpow_one] at h1
  have hrad' : ((N.primeFactors.prod id : ℕ) : ℝ) ≤ (L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * 2)) ^ As :=
    hrad.trans (Real.rpow_le_rpow hL0.le hLy (by linarith))
  have hs := sigma_bound hRH N hN As (L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * 2)) hAs hy hrad' (Pf i)
    (fun p => by rw [hmem i p, hz])
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  rw [← Real.rpow_mul hL0.le]
  exact Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith)

theorem tprod_nonneg_of_nonneg (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) : 0 ≤ ∏' n, f n := by
  by_cases h : Multipliable f
  · exact ge_of_tendsto' h.hasProd (fun s => Finset.prod_nonneg (fun i _ => hf i))
  · rw [tprod_eq_one_of_not_multipliable h]
    norm_num

theorem rpow_neg_half_le (L : ℝ) (hL : 100 ≤ L) :
    L ^ (-(1 / 2) : ℝ) ≤ Real.exp (-1 * Real.sqrt (Real.log L)) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hlog4 : 4 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]
    have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h2 := Real.exp_one_lt_d9
    have h3 : Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le h2.le 4
    rw [h1]
    have h4 : (2.7182818286 : ℝ) ^ 4 ≤ 100 := by norm_num
    linarith
  have hs2 : 2 ≤ Real.sqrt (Real.log L) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hlog4
  have hsq : Real.sqrt (Real.log L) ^ 2 = Real.log L := Real.sq_sqrt (by linarith)
  rw [Real.rpow_def_of_pos hL0, Real.exp_le_exp]
  nlinarith


theorem rh_form (rh : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs h1 hz
  have hre : s.re = 1 / 2 := by
    refine rh s hz ?_ h1
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    norm_num [Complex.mul_re] at hre
    linarith [show (0 : ℝ) ≤ n by positivity]
  linarith

theorem final_bound (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) (k N : ℕ)
    (hk : 8 ≤ k) (As : ℝ) (hAs : 1 ≤ As)
    (hN : ⌈Real.exp ((662 + As) ^ 2)⌉₊ + 3 ≤ N)
    (hrad : ((N.primeFactors.prod id : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ As)
    (Pf : Fin k → Finset ℕ)
    (hmem : ∀ (i : Fin k) (p : ℕ), p ∈ Pf i ↔ Nat.Prime p ∧
      (Real.log (N : ℝ)) ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * 2) < (p : ℝ) ∧
      (p : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * 2) ∧ ¬ p ∣ N)
    (SN : ℝ) (hS : 0 ≤ SN) :
    |SN * (∑ a ∈ (Fintype.piFinset Pf).image (fun f => ∏ i, f i),
        (1 / ((a : ℕ) : ℝ)) * ∏ p ∈ a.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2)))
        - (Real.log 2) ^ k * SN|
      ≤ ((k : ℝ) * 2 ^ k * (662 + As) / (Real.log 2) ^ k)
        * Real.exp (-1 * Real.sqrt (Real.log (Real.log (N : ℝ))))
        * ((Real.log 2) ^ k * SN) := by
  have hT0 : (0 : ℝ) ≤ 662 + As := by linarith
  have hN0 : N ≠ 0 := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hexpN : Real.exp ((662 + As) ^ 2) ≤ (N : ℝ) := by
    have h1 : Real.exp ((662 + As) ^ 2) ≤ (⌈Real.exp ((662 + As) ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp ((662 + As) ^ 2)⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : ⌈Real.exp ((662 + As) ^ 2)⌉₊ ≤ N)
    linarith
  have hLT : (662 + As) ^ 2 ≤ Real.log (N : ℝ) := (Real.le_log_iff_exp_le hNpos).mpr hexpN
  have hL100 : (100 : ℝ) ≤ Real.log (N : ℝ) := by nlinarith
  have hL0 : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  have hsqrt : 662 + As ≤ Real.sqrt (Real.log (N : ℝ)) := by
    have h := Real.sqrt_le_sqrt hLT
    rwa [Real.sqrt_sq hT0] at h
  have hsqrt0 : 0 < Real.sqrt (Real.log (N : ℝ)) := by linarith
  have he : (662 + As) * (Real.log (N : ℝ)) ^ (-(1 / 2) : ℝ) ≤ 1 := by
    rw [Real.rpow_neg hL0.le, ← Real.sqrt_eq_rpow, mul_inv_le_iff₀ hsqrt0]
    linarith
  have hcore := core_abstract hRH k N hN0 As (Real.log (N : ℝ)) hAs hL100 hrad he Pf hmem
  have hhalf := rpow_neg_half_le (Real.log (N : ℝ)) hL100
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hck : (Real.log 2) ^ k ≠ 0 := (pow_pos hlog2 k).ne'
  have hk0 : (0 : ℝ) ≤ (k : ℝ) * 2 ^ k := by positivity
  rw [show SN * (∑ a ∈ (Fintype.piFinset Pf).image (fun f => ∏ i, f i),
        (1 / ((a : ℕ) : ℝ)) * ∏ p ∈ a.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2)))
        - (Real.log 2) ^ k * SN
      = SN * ((∑ a ∈ (Fintype.piFinset Pf).image (fun f => ∏ i, f i),
        (1 / ((a : ℕ) : ℝ)) * ∏ p ∈ a.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2)))
        - (Real.log 2) ^ k) by ring, abs_mul, abs_of_nonneg hS]
  have h1 : (k : ℝ) * 2 ^ k * ((662 + As) * (Real.log (N : ℝ)) ^ (-(1 / 2) : ℝ))
      ≤ (k : ℝ) * 2 ^ k * ((662 + As)
        * Real.exp (-1 * Real.sqrt (Real.log (Real.log (N : ℝ))))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhalf hT0) hk0
  have h2 := mul_le_mul_of_nonneg_left (hcore.trans h1) hS
  refine h2.trans (le_of_eq ?_)
  field_simp

end KCR

theorem Conjectures.Goldbach.KcRadicalMainTermIdentity : (by
  classical
  exact
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let S : ℕ → ℝ := fun N => 2 * C₀ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let P : ℕ → ℝ → ℕ → Finset ℕ := fun N B i =>
      (Finset.Icc 1 ⌈(Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ (i : ℝ) * B)⌉₊).filter (fun p =>
        Nat.Prime p ∧ (Real.log (N : ℝ)) ^ ((7 : ℝ) ^ (i : ℝ) * B) < (p : ℝ) ∧
          (p : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ (i : ℝ) * B) ∧ ¬ p ∣ N)
    let A : ℕ → ℝ → ℕ → Finset ℕ := fun k B N =>
      (Fintype.piFinset (fun i : Fin k => P N B i.val)).image (fun f => ∏ i : Fin k, f i)
    let m : ℕ → ℝ → ℕ → ℝ := fun k B N =>
      S N * ∑ a ∈ A k B N, (1 / (a : ℝ)) * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)
    ∀ k : ℕ, 8 ≤ k → ∀ D : ℝ, 0 ≤ D → ∀ γ : ℝ, 0 < γ → ∃ B : ℝ, 2 ≤ B ∧ ∃ c : ℝ, 0 < c ∧
      ∀ As : ℝ, 1 ≤ As → ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
        rad N ≤ (Real.log (N : ℝ)) ^ As →
        |m k B N - (Real.log 2) ^ k * S N| ≤
          K * Real.exp (-c * Real.sqrt (Real.log (Real.log (N : ℝ)))) * ((Real.log 2) ^ k * S N)) := by
  classical
  intro rad C₀ S P A m k hk D hD γ hγ
  have hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 :=
    KCR.rh_form riemannHypothesis
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2, le_refl 2, 1, one_pos, ?_⟩
  intro As hAs
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine ⟨(k : ℝ) * 2 ^ k * (662 + As) / (Real.log 2) ^ k,
    div_pos (mul_pos (mul_pos hk0 (by positivity)) (by linarith)) (pow_pos hlog2 k),
    ⌈Real.exp ((662 + As) ^ 2)⌉₊ + 3, by omega, ?_⟩
  intro N hN hEven hrad
  have hC : 0 ≤ C₀ := by
    refine KCR.tprod_nonneg_of_nonneg _ (fun p => ?_)
    split_ifs with h
    · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h.2
      have h1 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have h2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    · norm_num
  have hprod : 0 ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have h2 : 2 < p := (Finset.mem_filter.mp hp).2
    have hp' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h2
    exact div_nonneg (by linarith) (by linarith)
  have hS : 0 ≤ S N := mul_nonneg (mul_nonneg (by norm_num) hC) hprod
  have hmem : ∀ (i : Fin k) (p : ℕ), p ∈ P N 2 i.val ↔ Nat.Prime p ∧
      (Real.log (N : ℝ)) ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * 2) < (p : ℝ) ∧
      (p : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * 2) ∧ ¬ p ∣ N := by
    intro i p
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      exact ⟨⟨h.1.one_le, Nat.cast_le.mp (h.2.2.1.trans (Nat.le_ceil _))⟩, h⟩
  exact KCR.final_bound hRH k N hk As hAs hN hrad (fun i : Fin k => P N 2 i.val) hmem (S N) hS
