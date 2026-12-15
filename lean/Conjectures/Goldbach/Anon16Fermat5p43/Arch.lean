import Conjectures.Goldbach.Anon16Fermat5p29.Part2Detect

noncomputable section
namespace Fermat543.Bounds
open NumberField InfinitePlace Complex Fermat529.HalfPlane
open scoped Real Classical
variable {K : Type} [Field K] [NumberField K]

theorem psi_shift {x : ℝ} (hx : 0 < x) :
    deriv (Real.log ∘ Real.Gamma) x + x⁻¹ ≤ Real.log (x+1) := by
  have h : deriv (Real.log ∘ Real.Gamma) x + x⁻¹ =
      deriv (Real.log ∘ Real.Gamma) (x+1) := by
    apply Complex.ofReal_injective
    rw [ofReal_add, ofReal_inv, ← gamma_real hx, ← gamma_real (by linarith : 0 < x+1),
      ofReal_add,ofReal_one]
    exact (Complex.digamma_apply_add_one x (fun n h => by
      have := congrArg re h
      simp at this
      linarith [(Nat.cast_nonneg (α:=ℝ) n)])).symm
  rw [h]
  exact psi_le (by linarith)

lemma log_est {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a - Real.log b ≤ 2.719 * a / b - 2 := by
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.exp 1 * a / b)
  rw [Real.log_div (by positivity) hb.ne',Real.log_mul (by positivity) ha.ne',Real.log_exp] at he
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 2.719) ha.le) hb.le
  linarith

lemma arch43 (hd : Module.finrank ℚ K = 43) :
    commonArch K (11/10) ≤ Real.log |(discr K:ℝ)| / 2 - 41.9 := by
  have ht (w : InfinitePlace K) : archTerm w (11/10) ≤ -(w.mult : ℝ) := by
    unfold archTerm
    split
    · next h =>
      rw [h.mult_eq_one, Nat.cast_one]
      have hc : 2.719 * ((11/10/2:ℝ)+1) / π ≤ 1.4 :=
        (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d20])
      linarith [psi_shift (by norm_num : (0:ℝ) < 11/10/2),
        log_est (by norm_num : 0 < (11/10/2:ℝ)+1) Real.pi_pos]
    · next h =>
      rw [(not_isReal_iff_isComplex.mp h).mult_eq_two,Nat.cast_ofNat]
      have hc : 2.719 * ((11/10:ℝ)+1) / (2*π) ≤ 10/11 :=
        (div_le_iff₀ (by positivity : 0 < 2*π)).mpr (by linarith [Real.pi_gt_d20])
      linarith [psi_shift (by norm_num : (0:ℝ) < 11/10),
        log_est (by norm_num : 0 < (11/10:ℝ)+1) (by positivity : 0 < 2*π)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => ht v)
  rw [Finset.sum_neg_distrib,← Nat.cast_sum, sum_mult_eq,hd] at hs
  unfold commonArch
  linarith

end Fermat543.Bounds
end
