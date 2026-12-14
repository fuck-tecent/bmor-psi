import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.ModelSwap
import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.APPrime
import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.ArcCalc
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612

/-!
Uniform control of the prime weight minus the truncated Ramanujan model.
Use Dirichlet approximation at scale t^512. On arcs of denominator
at most t^16 the main terms cancel. Beyond that cutoff the totient
bound absorbs the remaining main term.
-/
namespace HLi

open Finset Filter
open scoped Classical
noncomputable section

private def primeC (m : ℕ) : ℂ := (wt m : ℂ)

private theorem wave_diff (N R : ℕ) (α : ℝ) :
    wave N (fun m => wt m - model R m) α =
      Goldbach.expSum primeC N α - Goldbach.expSum (Goldbach.model R) N α := by
  unfold wave Goldbach.expSum
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  have hm : model R m = Goldbach.modelR R m := model_swap R m
  have he : phase (α * (m : ℝ)) = Goldbach.e (m * α) := by
    unfold phase Goldbach.e
    push_cast
    congr 1
    ring
  simp only [he, hm, Complex.ofReal_sub, sub_mul, primeC, Goldbach.model]

private theorem prime_power_error {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    ‖Goldbach.expSum primeC N α - Goldbach.expSum Goldbach.vM N α‖ ≤
      2 * Real.sqrt (N : ℝ) * Real.log N := by
  rw [norm_sub_rev]
  unfold Goldbach.expSum
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) (wt_diff_sum_le hN))
  intro m _
  rw [← sub_mul, norm_mul, Goldbach.Exc.norm_e, mul_one]
  unfold Goldbach.vM primeC
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private theorem omitted_main {t q : ℕ} (ht : 0 < t) (hq : 0 < q) (β : ℝ) :
    ‖Goldbach.muOverPhi q * Goldbach.expSum (fun _ => 1) (t^1024) β -
      (if q ≤ t^16 then Goldbach.muOverPhi q else 0) *
        Goldbach.expSum (fun _ => 1) (t^1024) β‖ ≤ 2 * (t:ℝ)^1012 := by
  by_cases hc : q ≤ t^16
  · rw [ite_eq_left hc, sub_self, norm_zero]
    positivity
  rw [ite_eq_right hc, zero_mul, sub_zero, norm_mul]
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast ht
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hlow : (t:ℝ)^12 ≤ 2 * (q.totient : ℝ) := by
    refine le_trans ?_ (Goldbach.totientLowerBound q hq)
    have hl : (t:ℝ)^16 ≤ q := by exact_mod_cast (le_of_not_ge hc)
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hl (by norm_num : (0:ℝ) ≤ 3/4))
    rw [← Real.rpow_natCast (t:ℝ) 16, ← Real.rpow_mul ht0.le, ← Real.rpow_natCast (t:ℝ) 12]
    norm_num
  refine (mul_le_mul (Goldbach.Exc.norm_muOverPhi_le q)
    (Goldbach.Exc.norm_expSum_one_le (t^1024) β) (norm_nonneg _) (by positivity)).trans ?_
  rw [Nat.cast_pow, one_div, inv_mul_eq_div]
  apply (div_le_iff₀ hφ).mpr
  calc
    (t:ℝ)^1024 = (t:ℝ)^12 * (t:ℝ)^1012 := pow_add (t:ℝ) 12 1012
    _ ≤ (2 * (q.totient:ℝ)) * (t:ℝ)^1012 :=
      mul_le_mul_of_nonneg_right hlow (by positivity)
    _ = _ := by ring

private theorem combine_errors {A V B M L : ℂ} {a v m b : ℝ}
    (ha : ‖A - V‖ ≤ a) (hv : ‖V - M‖ ≤ v) (hm : ‖M - L‖ ≤ m)
    (hb : ‖B - L‖ ≤ b) : ‖A - B‖ ≤ a + v + m + b := by
  refine (Goldbach.Exc.norm_sub_le_two A B L).trans (add_le_add ?_ hb)
  refine (Goldbach.Exc.norm_sub_le_two A L M).trans (add_le_add ?_ ?_)
  · refine (Goldbach.Exc.norm_sub_le_two A M V).trans (add_le_add ha ?_)
    rwa [norm_sub_rev]
  · rwa [norm_sub_rev]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem wave_eventually (H : DirichletLZerosOnLine) :
    ∀ᶠ t : ℕ in atTop, ∀ α : ℝ,
      ‖wave (t^1024) (fun m => wt m - model (t^16) m) α‖ ≤ (t:ℝ)^1018 := by
  obtain ⟨K, hK, hv⟩ := Goldbach.majorArcSqrtBound_log_sq H
  obtain ⟨C, hC, hm⟩ := Goldbach.modelMajorArcBoundSharp
  have htend : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 10000, htend.eventually (eventually_ge_atTop K),
    htend.eventually (eventually_ge_atTop C)] with t ht hKt hCt α
  have ht0 : 0 < t := by omega
  have htR : (10000:ℝ) ≤ t := by exact_mod_cast ht
  have hR : 1 ≤ t^16 := one_le_pow₀ ht0
  have hpow : ∀ j : ℕ, j ≠ 0 → 2 ≤ t^j := fun _ hj =>
    (show 2 ≤ t by omega).trans (Nat.le_self_pow hj t)
  have hN : 2 ≤ t^1024 := hpow 1024 (by decide)
  have hN' : 1 ≤ t^1024 := le_trans (by decide : 1 ≤ 2) hN
  obtain ⟨q,a,β,k,hq,hq',ha,hβ,rfl⟩ :=
    Goldbach.Exc.exists_approx α (show 0 < t^512 from pow_pos ht0 _)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqR' : (q:ℝ) ≤ (t:ℝ)^512 := by exact_mod_cast hq'
  rw [Nat.cast_pow] at hβ
  obtain ⟨hb1,hb2⟩ := arc_conditions htR hqR hβ
  have hv' := hv q a (t^1024) β hq ha hN hb1
  have hb2' : |β| ≤ 1 / (2 * (q:ℝ) * (↑(t^16:ℕ):ℝ)) := by
    rwa [Nat.cast_pow]
  have hm' := hm (t^16) q a (t^1024) β (Goldbach.weightBound (t^16)) hR hq ha hN'
    (Goldbach.ps_model_weights_of (t^16) hR).1 hb2'
  rw [wave_diff, Goldbach.Exc.expSum_add_int, Goldbach.Exc.expSum_add_int]
  refine (combine_errors (prime_power_error hN' _) hv' (omitted_main ht0 hq β) hm').trans ?_
  simp only [Goldbach.weightBound, Nat.cast_pow]
  exact arc_budget htR hqR hqR' (abs_nonneg _) hβ hK hKt hC hCt

end
end HLi
