import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitSlice

/-! Uniform decay on the two frequency lattices. Support and summable tail arguments
adapt PortWangSieveSbbSameBandPairLowerPremise.ProfileFourier and
FixedEvenShortBilinearThreePrimeModuli.TriPoisson (Goldbach-Proofs, Apache-2.0). -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open MeasureTheory
variable {f : ℝ → ℂ} {A P : ℝ} {k : ℕ}

private theorem supp_iteratedDeriv (hs : Supported f) (n : ℕ) :
    Function.support (iteratedDeriv n f) ⊆ Set.Icc (0:ℝ) 4 := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; exact fun x hx => ⟨(hs x hx).1.le,(hs x hx).2⟩
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact support_deriv_subset.trans (closure_minimal ih isClosed_Icc)

private theorem integrable_iteratedDeriv (hf : Reg k A P f) (hs : Supported f) (n : ℕ) :
    Integrable (iteratedDeriv n f) :=
  (hf.smooth.continuous_iteratedDeriv n (by simp)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (supp_iteratedDeriv hs n))

private theorem integral_norm_iteratedDeriv_le (hf : Reg k A P f) (hs : Supported f)
    {n : ℕ} (hn : n ≤ k) :
    (∫ v : ℝ, ‖iteratedDeriv n f v‖) ≤ 4 * (A*P^n) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by
    have h0 : iteratedDeriv n f v = 0 := by
      by_contra h
      exact hv (supp_iteratedDeriv hs n h)
    simp [h0]]
  refine (setIntegral_mono_on (integrable_iteratedDeriv hf hs n).norm.integrableOn
    (integrableOn_const (hs := by simp [Real.volume_Icc])) measurableSet_Icc
    fun v _ => hf.bound v n hn).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul]
  simp only [Measure.real, Real.volume_Icc]
  norm_num

theorem decay (hf : Reg k A P f) (hs : Supported f) (u : ℝ) :
    |u|^k * ‖𝓕 f u‖ ≤ 8 * A * P^k := by
  have h := Real.one_add_pow_mul_norm_fourier_le (n:=k) (hf.smooth.of_le (by simp))
    (fun j _ => integrable_iteratedDeriv hf hs j) u
  have hz : (∫ x, ‖f x‖) ≤ 4 * A := by
    simpa using integral_norm_iteratedDeriv_le hf hs (Nat.zero_le _)
  have ha := integral_norm_iteratedDeriv_le hf hs le_rfl
  have hp := hf.scale
  have hA := hf.base
  have hpi : ((2*Real.pi)^k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (one_le_pow₀ (by linarith [Real.pi_gt_three]))
  have h0 : A ≤ A * P^k := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp)
  refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
    (h.trans ?_)
  calc
    _ ≤ 4*A + 1*(4*(A*P^k)) := by gcongr
    _ ≤ _ := by linarith
theorem poisson_tail (I : Finset ℤ) (g : ℤ → ℂ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ m ∉ I, ‖g m‖ ≤ a * (1 / (m:ℝ)^2)) :
    ‖(∑' m : ℤ, g m) - ∑ m ∈ I, g m‖ ≤ a * ∑' m : ℤ, 1 / (m:ℝ)^2 := by
  let body (m : ℤ) := if m ∈ I then g m else 0
  let tail (m : ℤ) := if m ∈ I then 0 else g m
  have hbody : ∀ m ∉ I, body m = 0 := fun m hm => by simp [body, hm]
  have heq (m : ℤ) : g m = body m + tail m := by
    by_cases hm : m ∈ I <;> simp [body, tail, hm]
  have htail (m : ℤ) : ‖tail m‖ ≤ a * (1 / (m:ℝ)^2) := by
    by_cases hm : m ∈ I
    · simp only [tail, ite_eq_left hm, norm_zero]
      positivity
    · simp only [tail, ite_eq_right hm]
      exact h m hm
  have hs := (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2:ℕ))).mul_left a
  have ht : Summable tail := Summable.of_norm_bounded hs htail
  have hb : (∑' m : ℤ, body m) = ∑ m ∈ I, g m := by
    rw [tsum_eq_sum hbody]
    exact sum_congr rfl fun m hm => ite_eq_left hm
  rw [tsum_congr heq, (summable_of_ne_finset_zero hbody).tsum_add ht, hb, add_sub_cancel_left, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm ht.norm).trans (ht.norm.tsum_le_tsum htail hs)


end TDAP.Complete
end
