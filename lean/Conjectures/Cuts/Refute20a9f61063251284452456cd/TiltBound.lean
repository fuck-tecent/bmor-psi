import Conjectures.Cuts.Refute20a9f61063251284452456cd.TiltDefs
import Conjectures.Cuts.Refute20a9f61063251284452456cd.PrimeBound

noncomputable section
namespace Shift20
open Finset Real MeasureTheory

private lemma tilt_local (h : ℝ) {p : ℕ} (hp : p.Prime) :
    let x := (1 + 2 * cos (h * log p)) / (p:ℝ)
    0 < 1 + x ∧ x - 18 * (1 / (p:ℝ)^2) ≤ log (1+x) ∧ log (1+x) ≤ x := by
  intro x
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hx : -1 / 2 ≤ x := by
    apply (le_div_iff₀ hp0).mpr
    linarith [neg_one_le_cos (h * log p)]
  have hy : 0 < 1 + x := by linarith
  refine ⟨hy,?_,by linarith [log_le_sub_one_of_pos hy]⟩
  have hsq : x^2 ≤ 9 * (1 / (p:ℝ)^2) := by
    unfold x
    rw [div_pow, mul_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hl := neg_one_le_cos (h * log p)
    have hr := cos_le_one (h * log p)
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 2 + cos (h * log p) by linarith)]
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [log_inv] at hl
  have hi : (1 + x)⁻¹ ≤ 1 - x + 2*x^2 := by
    rw [← one_div, div_le_iff₀ hy]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + 2*x by linarith)]
  linarith

private lemma tilt_pos (P : ℕ) (h : ℝ) : 0 < tiltFactor P h := by
  exact prod_pos (fun p hp => (tilt_local h (mem_filter.mp hp).2).1)

private lemma tilt_cont (P : ℕ) : Continuous (tiltFactor P) := by
  unfold tiltFactor
  fun_prop

private def tiltError : ℝ := 18 * ∑' n : ℕ, 1 / (n:ℝ)^2

private lemma tilt_log (P : ℕ) (h : ℝ) :
    S P 0 + 2 * S P h - tiltError ≤ log (tiltFactor P h) ∧
    log (tiltFactor P h) ≤ S P 0 + 2 * S P h := by
  have he : S P 0 + 2 * S P h =
      ∑ p ∈ Dir.primes P, (1 + 2*cos (h * log p)) / (p:ℝ) := by
    rw [S,S,Nat.floor_natCast,mul_sum,← sum_add_distrib]
    refine sum_congr rfl (fun p _ => ?_)
    rw [zero_mul,cos_zero]
    ring
  rw [he,tiltFactor,Real.log_prod (fun p hp => (tilt_local h (mem_filter.mp hp).2).1.ne')]
  constructor
  · calc
      _ ≤ ∑ p ∈ Dir.primes P, ((1 + 2*cos (h * log p)) / (p:ℝ) - 18 * (1 / (p:ℝ)^2)) := by
        rw [sum_sub_distrib,← mul_sum,tiltError]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Summable.sum_le_tsum _
          (fun _ _ => by positivity) (Real.summable_one_div_nat_pow.mpr (by decide))) (by norm_num)) _
      _ ≤ _ := sum_le_sum fun p hp => (tilt_local h (Dir.mem_primes.mp hp).1).2.1
  · exact sum_le_sum fun p hp => (tilt_local h (Dir.mem_primes.mp hp).1).2.2

private lemma tilt_estimates :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ P : ℕ, (2:ℝ) ≤ P →
      (∀ h : ℝ, |h| * log P ≤ 1 → c * (log P)^3 ≤ tiltFactor P h) ∧
      (∀ h : ℝ, 1/20 ≤ |h| → |h| ≤ 7 → tiltFactor P h ≤ K * log P) := by
  obtain ⟨C,hC,h⟩ := prime_bound
  refine ⟨exp (-(3*C+tiltError)),exp (3*C+2*log 21),exp_pos _,exp_pos _,fun P hP => ?_⟩
  obtain ⟨h₀,h₁,h₂⟩ := h P hP
  have hL := log_pos (show (1:ℝ) < P by linarith)
  rw [abs_le] at h₀
  constructor
  · intro t ht
    apply (log_le_log_iff (by positivity) (tilt_pos _ _)).mp
    rw [log_mul (by positivity) (by positivity),log_exp,log_pow]
    norm_num
    linarith [(tilt_log P t).1,h₁ t ht]
  · intro t ht ht'
    have hlt : 1 + 1 / |t| ≤ 21 := by
      linarith [one_div_le_one_div_of_le (by norm_num) ht]
    apply (log_le_log_iff (tilt_pos _ _) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_exp]
    linarith [(tilt_log P t).2,h₂ t (by linarith) (by linarith),Real.log_le_log (by positivity) hlt]

private lemma tilt_inner {P : ℕ} {b c : ℝ} (hb : 20 < b)
    (hi : ∀ h : ℝ, |h| * b ≤ 1 → c * b^3 ≤ tiltFactor P h) :
    2 * c * b^2 ≤ ∫ h in Set.Icc (-(1/20:ℝ)) (1/20), tiltFactor P h := by
  have hb' : 0 < b := by linarith
  have hsub : Set.Icc (-(1 / b)) (1/b) ⊆ Set.Icc (-(1/20:ℝ)) (1/20) := by
    have hv := one_div_le_one_div_of_le (by norm_num) hb.le
    exact Set.Icc_subset_Icc (neg_le_neg hv) hv
  calc
    _ = ∫ _h in Set.Icc (-(1 / b)) (1/b), c*b^3 := by
      rw [setIntegral_const, Real.volume_real_Icc,smul_eq_mul,
        max_eq_left (by linarith [show 0 < 1 / b by positivity])]
      field_simp
      ring
    _ ≤ ∫ h in Set.Icc (-(1 / b)) (1/b), tiltFactor P h := by
      apply setIntegral_mono_on continuous_const.integrableOn_Icc (tilt_cont P).integrableOn_Icc measurableSet_Icc
      intro t ht
      exact hi t ((le_div_iff₀ hb').mp (abs_le.mpr ht))
    _ ≤ _ := setIntegral_mono_set (tilt_cont P).integrableOn_Icc
      (Filter.Eventually.of_forall fun t => (tilt_pos P t).le)
      (Filter.Eventually.of_forall hsub)

private lemma tilt_outer {P : ℕ} {k : ℝ} (hk : 0 < k)
    (ho : ∀ h : ℝ, 1/20 ≤ |h| → |h| ≤ 7 → tiltFactor P h ≤ k) :
    (∫ h in Set.Icc (-7:ℝ) 7, tiltFactor P h) -
      (∫ h in Set.Icc (-(1/20:ℝ)) (1/20), tiltFactor P h) ≤ 14 * k := by
  have hsub : Set.Icc (-(1/20:ℝ)) (1/20) ⊆ Set.Icc (-7:ℝ) 7 :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hint : IntegrableOn (fun _ : ℝ => k) (Set.Icc (-7:ℝ) 7) := continuous_const.integrableOn_Icc
  rw [← setIntegral_sdiff measurableSet_Icc (tilt_cont P).integrableOn_Icc hsub]
  calc
    _ ≤ ∫ _h in Set.Icc (-7:ℝ) 7 \ Set.Icc (-(1/20:ℝ)) (1/20), k := by
      refine setIntegral_mono_on ((tilt_cont P).integrableOn_Icc.mono_set Set.sdiff_subset)
        (hint.mono_set Set.sdiff_subset) (measurableSet_Icc.diff measurableSet_Icc) ?_
      intro t ht
      exact ho t (le_of_not_ge (fun h => ht.2 (abs_le.mp h))) (abs_le.mpr ht.1)
    _ ≤ ∫ _h in Set.Icc (-7:ℝ) 7, k := setIntegral_mono_set hint
        (Filter.Eventually.of_forall fun _ => hk.le) (Filter.Eventually.of_forall Set.sdiff_subset)
    _ = _ := by rw [setIntegral_const, Real.volume_real_Icc,smul_eq_mul]; norm_num

theorem tilt_gap : TiltGap := by
  obtain ⟨c,K,hc,hK,he⟩ := tilt_estimates
  obtain ⟨P,hP⟩ := exists_nat_gt (exp (20 + 14000 * K / c) + 2)
  have hp : (2:ℝ) < P := by linarith [exp_pos (20 + 14000 * K / c)]
  have hL : 20 + 14000 * K / c < log P := (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith)
  have hL' : 20 < log P := by linarith [show 0 < 14000 * K / c by positivity]
  have hl := log_pos (show (1:ℝ) < P by linarith)
  obtain ⟨h₁,h₂⟩ := he P hp.le
  refine ⟨P,sub_pos.mpr ?_⟩
  refine (mul_le_mul_of_nonneg_left (tilt_outer (by positivity) h₂) (by norm_num : (0:ℝ) ≤ 1000)).trans_lt ?_
  refine lt_of_lt_of_le ?_ (tilt_inner hL' h₁)
  have h := (div_lt_iff₀ hc).mp (show 14000 * K / c < log P by linarith)
  linarith [mul_lt_mul_of_pos_right h hl,show 0 < c * (log P)^2 by positivity]

end Shift20
