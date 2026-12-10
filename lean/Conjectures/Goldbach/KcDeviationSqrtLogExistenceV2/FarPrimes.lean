import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.FarSaving

namespace KcSqrtLogFar

open Finset Real KcSqrtLogWeyl OAI.Problem337.Vaughan
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable def primeLogSum (N : ℕ) (w : ℕ → ℂ) : ℂ :=
  ∑ n ∈ (Ioc 0 N).filter Nat.Prime, ((log n : ℝ) : ℂ)*w n

private theorem higher_power_loss {N : ℕ} (hN : 1 ≤ N) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ‖primeLogSum N w - weightedSum (Ioc 0 N) w ArithmeticFunction.vonMangoldt‖ ≤ 2*sqrt N*log N := by
  rw [norm_sub_rev, primeLogSum, weightedSum, sum_filter, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ‖(ArithmeticFunction.vonMangoldt n : ℂ)*w n - (if n.Prime then (log n : ℂ)*w n else 0)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc 0 N, (if ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0) := by
      apply sum_le_sum
      intro n _
      by_cases hp : n.Prime
      · simp only [hp, ite_true, not_true_eq_false, ite_false, ArithmeticFunction.vonMangoldt_apply_prime,
          sub_self, norm_zero, le_refl]
      · simp only [hp, ite_false, not_false_eq_true, ite_true, sub_zero, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg)]
        exact (mul_le_mul_of_nonneg_left (hw n) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (mul_one _)
    _ = Chebyshev.psi N-Chebyshev.theta N := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hN)

theorem prime_log_bound_of_blocks {N U V : ℕ} (hN : 1 ≤ N) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1)
    {A B : ℝ} (hB : 0 ≤ B)
    (hI : ‖weightedSum (Ioc 0 N) w (shortPart U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log)‖ ≤ A)
    (hI' : ‖weightedSum (Ioc 0 N) w (typeICoefficient U V * ζ)‖ ≤ A)
    (hII : ∀ j < Nat.log 2 N + 1, ‖typeIIBlock N U V j w‖ ≤ B) :
    ‖primeLogSum N w‖ ≤ 2*sqrt N*log N + (V : ℝ)*log V + 2*A + (1+log N/log 2)*B := by
  have hshort := norm_short_vonMangoldt_sum_le N V w (fun n _ => hw n)
  have hblocks := norm_typeII_le_dyadic_log_budget N U V w B hB hII
  have hv := weighted_identity (Ioc 0 N) w U V
  have hsum : ‖weightedSum (Ioc 0 N) w ArithmeticFunction.vonMangoldt‖ ≤ (V : ℝ)*log V + 2*A + (1+log N/log 2)*B := by
    rw [hv]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) hblocks).trans
    linarith [norm_add_le (weightedSum (Ioc 0 N) w (shortPart V ArithmeticFunction.vonMangoldt))
      (weightedSum (Ioc 0 N) w (shortPart U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log))]
  have hz : (primeLogSum N w - weightedSum (Ioc 0 N) w ArithmeticFunction.vonMangoldt) + weightedSum (Ioc 0 N) w ArithmeticFunction.vonMangoldt =
      primeLogSum N w := sub_add_cancel _ _
  have ht := (norm_add_le _ _).trans (add_le_add (higher_power_loss hN w hw) hsum)
  rw [hz] at ht
  linarith

private theorem translate_Ioc {u k : ℕ} (g : ℕ → ℂ) :
    ∑ n ∈ Ioc u (u+k), g n = ∑ i ∈ range k, g (u+1+i) := by
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
  simp only [show u+k+1-(u+1)=k by omega]

private theorem log_difference {u k : ℕ} (w : ℕ → ℂ) :
    ∑ i ∈ range k, (if (u+1+i).Prime then ((log (u+1+i : ℕ) : ℝ) : ℂ)*w (u+1+i) else 0) =
      primeLogSum (u+k) w - primeLogSum u w := by
  let f := fun n : ℕ => if n.Prime then ((log n : ℝ) : ℂ)*w n else 0
  change ∑ i ∈ range k, f (u+1+i) = _
  rw [← translate_Ioc, primeLogSum, primeLogSum, sum_filter, sum_filter]
  exact eq_sub_of_add_eq' (sum_Ioc_consecutive f (Nat.zero_le u) (Nat.le_add_right _ _))

theorem remove_log {u v : ℕ} (hu : 2 ≤ u) (huv : u ≤ v) {E : ℝ} (hE : 0 ≤ E)
    (w : ℕ → ℂ) (hp : ∀ t ∈ Icc u v, ‖primeLogSum t w‖ ≤ E) :
    ‖∑ n ∈ (Ioc u v).filter Nat.Prime, w n‖ ≤ 2*E/log u := by
  have hlog : 0 < log (u : ℝ) := log_pos (by exact_mod_cast (show 1 < u by omega))
  by_cases heq : u = v
  · subst v
    simp only [Ioc_self, filter_empty, sum_empty, norm_zero]
    positivity
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show u+1 ≤ v by omega)
  have hv : v = u+(k+1) := by omega
  let f := fun i : ℕ => if (u+1+i).Prime then
    ((log (u+1+i : ℕ) : ℝ) : ℂ)*w (u+1+i) else 0
  let b := fun i : ℕ => (log (u+1+i : ℕ))⁻¹
  have bl (i : ℕ) : log (u : ℝ) ≤ log (u+1+i : ℕ) := log_le_log (by positivity) (by exact_mod_cast (show u ≤ u+1+i by omega))
  have hb (i : ℕ) : 0 < b i := inv_pos.mpr (hlog.trans_le (bl i))
  have hbmono (i : ℕ) : b (i+1) ≤ b i := inv_anti₀ (hlog.trans_le (bl i))
    (log_le_log (by positivity) (by exact_mod_cast (show u+1+i ≤ u+1+(i+1) by omega)))
  have hpre (l : ℕ) (hl : l ≤ k+1) : ‖∑ j ∈ range l, f j‖ ≤ 2*E := by
    rw [show ∑ j ∈ range l, f j = _ from log_difference w]
    have hl₁ := hp (u+l) (mem_Icc.mpr ⟨by omega,by omega⟩)
    have hl₂ := hp u (mem_Icc.mpr ⟨le_rfl,huv⟩)
    exact (norm_sub_le _ _).trans (by linarith)
  have hab := OAI.Problem337.ThreePrimeAnalysis.weighted_sum_norm_le_initial_sum_bound
    f (fun i => (b i : ℂ)) k (2*E) hpre
  have hdiff : ∀ j, ‖(b (j+1) : ℂ) - (b j : ℂ)‖ = b j-b (j+1) := by
    intro j
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hbmono j)), neg_sub]
  simp_rw [hdiff] at hab
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hb k),
    sum_range_sub' b, add_sub_cancel] at hab
  have hident : ∑ i ∈ range (k+1), (b i : ℂ)*f i =
      ∑ n ∈ (Ioc u v).filter Nat.Prime, w n := by
    rw [sum_filter, hv, translate_Ioc]
    apply sum_congr rfl
    intro i _
    dsimp only [b,f]
    split_ifs with H
    · rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hlog.trans_le (bl i)).ne',
        Complex.ofReal_one, one_mul]
    · exact mul_zero _
  rw [hident] at hab
  exact hab.trans (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hlog (bl 0)) (by positivity))

open Filter
open scoped Topology

theorem far_initial (d : ℕ) (hd : 2 ≤ d) (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ β σ : ℝ, 0 < β ∧ β ≤ 1/8 ∧ 0 < σ ∧ σ ≤ 1/8 ∧
      ∀ᶠ N : ℕ in atTop, ∀ (θ B : ℝ), 0 ≤ B →
        offBoxes θ ((N : ℝ)^κ) (2*(N : ℝ)^(κ-d)) →
        let U := ⌊(N : ℝ)^β⌋₊
        let w := fun n : ℕ => phase (θ*(n : ℝ)^d)
        (∀ j < Nat.log 2 N + 1, ‖typeIIBlock N U U j w‖ ≤ B) →
        ‖primeLogSum N w‖ ≤ (N : ℝ)^(1-σ) + (1+log N/log 2)*B := by
  obtain ⟨γ,δ,hγ,hδ,hI⟩ := typeI_power_saving d hd κ hκ hκ1
  let β := min (γ/2) (1/8)
  let σ := min (δ/2) (1/8)
  have hβ : 0 < β := lt_min (by positivity) (by norm_num)
  have hσ : 0 < σ := lt_min (by positivity) (by norm_num)
  have hβ8 : β ≤ 1/8 := min_le_right _ _
  have hσ8 : σ ≤ 1/8 := min_le_right _ _
  have hβγ : 2*β ≤ γ := by linarith [show β ≤ γ/2 from min_le_left _ _]
  have hσδ : 2*σ ≤ δ := by linarith [show σ ≤ δ/2 from min_le_left _ _]
  have hout :=
    ((tendsto_rpow_atTop hσ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 5
  have hlo := ((isLittleO_log_rpow_atTop (r := (1/8 : ℝ)) (by norm_num)).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (c := 1) (by norm_num)
  refine ⟨β,σ,hβ,hβ8,hσ,hσ8,?_⟩
  filter_upwards [hI,eventually_ge_atTop 1,hout,hlo] with N hI' hN h5 hlog
  let x : ℝ := N
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  change ‖log x‖ ≤ 1*‖x^(1/8 : ℝ)‖ at hlog
  rw [one_mul,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hx),Real.norm_eq_abs,
    abs_of_nonneg (rpow_nonneg hx0.le _)] at hlog
  let U := ⌊x^β⌋₊
  have hUpos : 1 ≤ U := Nat.le_floor (one_le_rpow hx hβ.le)
  have hlu : 0 < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hU : (U : ℝ) ≤ x^β := Nat.floor_le (rpow_nonneg hx0.le _)
  have hUV : ((U*U : ℕ) : ℝ) ≤ x^γ := by
    rw [Nat.cast_mul]
    calc _ ≤ x^β*x^β := mul_le_mul hU hU hlu.le (by positivity)
         _ ≤ _ := by rw [← rpow_add hx0]; exact rpow_le_rpow_of_exponent_le hx (by linarith)
  have hsmall : (U : ℝ) ≤ x^(1/8 : ℝ) := hU.trans (rpow_le_rpow_of_exponent_le hx hβ8)
  have hlogU : log (U : ℝ) ≤ log x :=
    log_le_log hlu (hsmall.trans ((rpow_le_rpow_of_exponent_le hx (by norm_num : (1/8 : ℝ) ≤ 1)).trans_eq (rpow_one x)))
  have hR : sqrt x*log x ≤ x^(1-2*σ) := by
    rw [sqrt_eq_rpow]
    calc _ ≤ x^(1/2 : ℝ)*x^(1/8 : ℝ) := mul_le_mul_of_nonneg_left hlog (by positivity)
         _ ≤ _ := by rw [← rpow_add hx0]; exact rpow_le_rpow_of_exponent_le hx (by linarith)
  have hcut : (U : ℝ)*log U ≤ x^(1-2*σ) := by
    calc _ ≤ x^(1/8 : ℝ)*x^(1/8 : ℝ) :=
              mul_le_mul hsmall (hlogU.trans hlog) (log_nonneg (by exact_mod_cast hUpos)) (by positivity)
         _ ≤ _ := by rw [← rpow_add hx0]; exact rpow_le_rpow_of_exponent_le hx (by linarith)
  intro θ B hB hfar
  dsimp only
  intro hblocks
  obtain ⟨hI₁,hI₂⟩ := hI' U U θ (hU.trans (rpow_le_rpow_of_exponent_le hx (by linarith))) hUV hfar
  have Hp := prime_log_bound_of_blocks hN _ (fun n => (norm_phase _).le) hB hI₁ hI₂ hblocks
  have hpow := rpow_le_rpow_of_exponent_le hx (by linarith : 1-δ ≤ 1-2*σ)
  have hadd : 5*x^(1-2*σ) ≤ x^(1-σ) := by
    calc _ ≤ x^σ*x^(1-2*σ) := mul_le_mul_of_nonneg_right h5 (by positivity)
         _ = _ := by rw [← rpow_add hx0]; congr 1; ring
  apply Hp.trans
  change 2*sqrt x*log x + (U : ℝ)*log U + 2*x^(1-δ) + _ ≤ x^(1-σ) + _
  linarith only [hR,hcut,hpow,hadd]

end KcSqrtLogFar
