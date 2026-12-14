import Conjectures.Goldbach.Ogp05Divisor.DvMid
import Conjectures.Goldbach.Ogp05Divisor.DvMajor
import Conjectures.Goldbach.Ogp05Divisor.DvPVal
import Conjectures.Goldbach.Ogp05Divisor.AdPMert

open Finset Real Filter GaussianChen GaussDisk Dv05Aux
open scoped Classical
noncomputable section
namespace Dv05

open Dv05Aux.Sieve

def rho (k : ℕ) : ℝ := meanRes (modulus k) (mod_ne k) (mask k)

lemma mask_abs (k : ℕ) (z : G) : |mask k z| ≤ 1 := by
  unfold mask
  split <;> norm_num

lemma rho_norm (k : ℕ) : ‖(rho k:ℂ)‖ ≤ 1 := norm_mean (mod_ne k) (mask_abs k)

lemma mid_prime {X k : ℕ} (p : G) (hp : p ∈ mid X k) : IsPrimaryPrime p :=
  (mem_gPrimaryPrimes.mp (mem_sdiff.mp hp).1).1

lemma mid_coprime {X k : ℕ} (p : G) (hp : p ∈ mid X k) : IsCoprime (modulus k) p := by
  unfold modulus
  refine IsCoprime.prod_left fun q hq => IsCoprime.pow_left ?_
  have hpr := (mem_gPrimaryPrimes.mp hq).1
  exact hpr.2.coprime_iff_not_dvd.mpr
    (primaryPrime_not_dvd_of_ne hpr (mid_prime p hp)
      (fun e => (mem_sdiff.mp hp).2 (e ▸ hq)))

lemma osc_prod (X k : ℕ) (t : ℝ) (z : G) :
    (∏ p ∈ mid X k, coeff (phase t - 1) (phase (-t) - 1) p z) = osc X k t z := by
  have h (p : G) (hp : p ∈ mid X k) :
      coeff (phase t - 1) (phase (-t) - 1) p z =
        (if p ∣ z + 1 then phase t else 1) * (if p ∣ z then phase (-t) else 1) := by
    by_cases a : p ∣ z
    · simp [coeff, a, disjoint_dvd (mid_prime p hp) a]
    by_cases c : p ∣ z + 1 <;> simp [coeff, a, c]
  rw [prod_congr rfl h, prod_mul_distrib,
    ← prod_filter (fun p => p ∣ z+1) (fun _ => phase t),
    ← prod_filter (fun p => p ∣ z) (fun _ => phase (-t)),
    prod_const,prod_const,osc,phase,phase,phase,← Complex.exp_nat_mul,← Complex.exp_nat_mul,
    ← Complex.exp_add]
  apply congrArg Complex.exp
  unfold midCount
  push_cast
  ring

lemma pred_norm (X k : ℕ) (t : ℝ) : ‖predictor X k t‖ ≤ 1 := by
  have h (u : ℝ) : ‖1 + (phase u - 1)‖ ≤ 1 := by simp [norm_phase]
  rw [predictor,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp =>
    mean_le (h t) (h (-t)) (mid_prime p hp)

lemma residue_estimate {X k : ℕ} {t : ℝ} (ht : |t| ≤ 1/200)
    (a : G) :
      ‖(∑ z ∈ coset X (modulus k) a, osc X k t z) -
        (↑(π * X / N (modulus k)):ℂ) * predictor X k t‖ ≤
      major X (mid X k) (modulus k) ⌈V X⌉₊ := by
    have hn := mod_ne k
    have h (u : ℝ) : ‖1 + (phase u - 1)‖ ≤ 1 := by simp [norm_phase]
    have h' := estimate (h t) (h (-t)) (shift_phase t ht)
      (shift_phase (-t) (by rwa [abs_neg])) (Nat.cast_nonneg X)
      (mid_prime (X:=X) (k:=k)) hn (mid_coprime (X:=X) (k:=k)) a ⌈V X⌉₊
    unfold error at h'
    simp_rw [osc_prod] at h'
    change _ ≤ _ at h'
    exact h'

lemma budget_ge (X k : ℕ) : edge X ≤ N (modulus k) * major X (mid X k) (modulus k) ⌈V X⌉₊ := by
    have hn := mod_ne k
    have hedge : 0 ≤ edge X := by unfold edge; positivity
    refine le_trans (le_mul_of_one_le_left hedge (N_ge hn)) ?_
    apply mul_le_mul_of_nonneg_left _ (N_nn _)
    rw [major]
    have hn' := N_pos hn
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact le_mul_of_one_le_right hedge (one_le_pow₀ (by simp))

set_option maxHeartbeats 600000 in
theorem approx_weight : ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ 2*V X →
    ∀ t : ℝ, |t| ≤ 1/200 →
    ‖weighted X k t - (rho k:ℂ) * predictor X k t‖ ≤ 1080 / V X := by
  obtain ⟨_,_,hm⟩ := mertens
  filter_upwards [mod_small,p_y_event,hm,p_v_lim.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 10000] with X hq hy hmer hv hx k hk hk' t ht
  have hn := mod_ne k
  have hs : mid X k ⊆ P X := sdiff_subset
  have hf (z : G) : ‖(mask k z:ℂ) * osc X k t z‖ ≤ 1 := by
    rw [norm_mul,osc,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mask_abs _ _
  have hc := (norm_mul_le_of_le (rho_norm k) (pred_norm X k t)).trans_eq (one_mul _)
  have hall := combine (X:=(X:ℝ)) hn (mask_abs k) (mask_period k)
    (osc X k t) (predictor X k t) (residue_estimate (X:=X) (k:=k) ht)
  have hall' := Dv05.normalize (f:=fun z => (mask k z:ℂ) * osc X k t z)
    (c:=(rho k:ℂ) * predictor X k t) hx hv hf hc hall
    (budget hy.1 hv hy.2.2.1 hmer.2 hs hn (hq k hk hk')) (budget_ge X k)
  exact hall'

end Dv05
