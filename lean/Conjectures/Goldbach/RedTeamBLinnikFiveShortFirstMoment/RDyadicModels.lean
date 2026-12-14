import New.Main
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RArcSteps
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RDyadicCore

/-! Extracted and adapted from #2753 Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.DyadicModels, Apache-2.0. -/

/- LongGridStep -/
section

/-!
The two elementary lower bounds for the geometric sum are adapted from
LinnikK3GrhOutsideL2Mass.DyadicWindow by kronos-00,
commit 09cbd2520500f71cdb405e82a8133da1037483d6. A single stepped estimate below
works simultaneously around all rational points with a given denominator.
-/

namespace GBLin.LongArc
open Finset MeasureTheory LinnikK3Outside.SteppedVariance
open scoped Interval

noncomputable section

private lemma pow_sub_one_le (t : ℝ) (j : ℕ) :
    ‖phase t ^ j - 1‖ ≤ (j : ℝ) * ‖phase t - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, show phase t ^ j * phase t - 1 =
      phase t ^ j * (phase t - 1) + (phase t ^ j - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_phase, one_pow, one_mul, Nat.cast_succ]
    linarith

private lemma half_le_norm_B (H : ℕ) (t : ℝ) (ht : (H : ℝ) * ‖phase t - 1‖ ≤ 1 / 2) :
    (H : ℝ) / 2 ≤ ‖B H t‖ := by
  have hsum : ‖B H t - (H : ℂ)‖ ≤ (H : ℝ) / 2 := by
    unfold B
    rw [show (H : ℂ) = ∑ j ∈ range H, (1 : ℂ) by simp, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range H, (1 / 2 : ℝ) := by
        refine sum_le_sum fun j hj => (pow_sub_one_le t j).trans ?_
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hj).le) (norm_nonneg _)).trans ht
      _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
  have hh : ‖(H : ℂ)‖ ≤ ‖B H t‖ + ‖B H t - (H : ℂ)‖ := by
    convert norm_sub_le (B H t) (B H t - (H : ℂ)) using 1
    ring_nf
  simp at hh
  linarith

private lemma phase_err (x : ℝ) : ‖phase x - 1‖ ≤ 8 * ‖(x : AddCircle (1:ℝ))‖ := by
  have he : phase (round x : ℝ) = 1 := by
    unfold phase
    convert Complex.exp_int_mul_two_pi_mul_I (round x) using 2
    push_cast
    ring
  have hh : phase x = phase (x - (round x : ℝ)) := by
    rw [← mul_one (phase (x - (round x : ℝ))), ← he, ← phase_add, sub_add_cancel]
  rw [hh, UnitAddCircle.norm_eq]
  unfold phase
  rw [mul_comm _ Complex.I]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x - (round x : ℝ)))).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

theorem step_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N q J : ℕ, 0 < q → 0 < J → q * J ≤ N →
      ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ioc (0:ℝ) 1 →
      (∀ t ∈ A, ‖(((q:ℝ)*t:ℝ) : AddCircle (1:ℝ))‖ ≤ 1/(16*(J:ℝ))) →
      (∫ t in A, ‖E N q t‖^2) ≤ C * (N:ℝ) * logScale N ^ 5 / J := by
  obtain ⟨C, hC, hv⟩ := stepped_variance (New.zeros_on_line New.grh)
  refine ⟨4 * C, by positivity, ?_⟩
  intro N q J hq hJ hqJ A hm ha h
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have hb (t : ℝ) (ht : t ∈ A) : (J:ℝ) / 2 ≤ ‖B J (-(q:ℝ) * t)‖ := by
    rw [neg_mul, norm_B_neg]
    apply half_le_norm_B
    refine (mul_le_mul_of_nonneg_left ((phase_err _).trans
      (mul_le_mul_of_nonneg_left (h t ht) (by norm_num))) hj.le).trans_eq ?_
    field_simp
    ring
  let f (t : ℝ) := ‖E N q t * B J (-(q:ℝ) * t)‖^2
  have he : Continuous (E N q) := continuous_sharpSum _ _
  have hf : Continuous f := by
    unfold f
    have := continuous_B J
    fun_prop
  have hi : IntegrableOn f (Set.Ioc (0:ℝ) 1) := hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi' : IntegrableOn (fun t => ((J:ℝ) / 2)^2 * ‖E N q t‖^2) A :=
    (continuous_const.mul (he.norm.pow 2)).integrableOn_Icc.mono_set
      (ha.trans Set.Ioc_subset_Icc_self)
  have hvar := hv N q J hq hJ hqJ
  rw [intervalIntegral.integral_of_le zero_le_one] at hvar
  apply (mul_le_mul_iff_right₀ (show 0 < ((J:ℝ) / 2)^2 by positivity)).mp
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ t in A, f t := by
      apply setIntegral_mono_on hi' (hi.mono_set ha) hm
      intro t ht
      dsimp only [f]
      rw [norm_mul, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hb t ht) 2)
        (sq_nonneg _)
    _ ≤ ∫ t in Set.Ioc (0:ℝ) 1, f t :=
      setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ ha)
    _ ≤ _ := hvar.trans_eq (by field_simp; ring)

end
end GBLin.LongArc

end

/- LongGeomDefs -/
section

/-! Periodic poles and the common squared tail majorant. The reduction of
integer numerators in pole_le_tails_int follows LaplacePower.center_lift
in Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMeanSquarePower. -/

namespace GBLin.LongArc
open Filter Finset MeasureTheory GoldbachLiLiuCanonicalPrefix LinnikK3Outside.SteppedVariance
open scoped Classical

noncomputable section

def pole (N q : ℕ) (u : ℝ) : ℂ :=
  principalBase q * sharpSum N (fun _ => 1) u

def tails (N : ℕ) (t : ℝ) : ℝ :=
  ∑ q ∈ Q N, ∑ a ∈ openNumerators q, ‖pole N q (t - (a:ℝ)/q)‖ ^ 2

theorem pole_continuous (N q : ℕ) : Continuous (pole N q) :=
  continuous_const.mul (continuous_sharpSum _ _)

theorem tails_continuous (N : ℕ) : Continuous (tails N) := by
  unfold tails
  exact continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun a _ =>
    (((pole_continuous N q).comp (continuous_id.sub continuous_const)).norm.pow 2)

theorem pole_le_tails {N q a : ℕ} (hq : q ∈ Q N) (ha : a ∈ openNumerators q) (t : ℝ) :
    ‖pole N q (t - (a:ℝ)/q)‖ ^ 2 ≤ tails N t := by
  unfold tails
  refine le_trans ?_ (single_le_sum (f := fun j => ∑ i ∈ openNumerators j,
    ‖pole N j (t - (i:ℝ)/j)‖ ^ 2) (fun j _ => sum_nonneg (fun _ _ => sq_nonneg _)) hq)
  exact single_le_sum (f := fun i : ℕ => ‖pole N q (t - (i:ℝ)/q)‖ ^ 2) (fun _ _ => sq_nonneg _) ha

theorem sharp_periodic (N : ℕ) (f : ℕ → ℝ) : Function.Periodic (sharpSum N f) 1 := by
  intro t
  apply sum_congr rfl
  intro n _
  have h : phase (n:ℝ) = 1 := by
    unfold phase
    push_cast
    rw [show 2 * (Real.pi:ℂ) * (n:ℂ) * Complex.I = n * (2 * (Real.pi:ℂ) * Complex.I) by ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [mul_add, mul_one, phase_add, h, mul_one]

theorem pole_periodic (N q : ℕ) : Function.Periodic (pole N q) 1 := by
  intro t
  rw [pole, pole, sharp_periodic N (fun _ => 1) t]

theorem Q_pos {N q : ℕ} (hq : q ∈ Q N) : 0 < q :=
  (mem_Icc.mp (mem_filter.mp hq).1).1

theorem Q_le {N q : ℕ} (hq : q ∈ Q N) : q ≤ cap N :=
  (mem_Icc.mp (mem_filter.mp hq).1).2

theorem pole_le_tails_int (N : ℕ) {q : ℕ} (hq : q ∈ Q N) {a : ℤ}
    (ha : a.natAbs.Coprime q) (t : ℝ) :
    ‖pole N q (t - (a:ℝ)/q)‖ ^ 2 ≤ tails N t := by
  let r := a % (q:ℤ)
  have hqz : (0:ℤ) < q := by exact_mod_cast Q_pos hq
  have hqr : (0:ℝ) < q := by exact_mod_cast Q_pos hq
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hqz.ne'
  have hr : (r.natAbs:ℤ) = r := Int.natAbs_of_nonneg hr0
  have hlt : r.natAbs < q := by
    exact_mod_cast hr.trans_lt (show r < q from Int.emod_lt_of_pos _ hqz)
  have hcop : r.natAbs.Coprime q := (Int.gcd_emod a (q:ℤ)).trans ha
  have he : (r.natAbs:ℝ) = (r:ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) hr
  have hsum : (r:ℝ)+(q:ℝ)*((a/(q:ℤ):ℤ):ℝ) = a := by
    exact_mod_cast Int.emod_add_mul_ediv a (q:ℤ)
  have heq : t - (a:ℝ)/q = (t - (r.natAbs:ℝ)/q) + (-(a/(q:ℤ)) : ℤ) • (1:ℝ) := by
    rw [zsmul_eq_mul, mul_one, Int.cast_neg, he]
    field_simp
    linarith
  rw [heq, (pole_periodic N q).zsmul]
  exact pole_le_tails hq (mem_filter.mpr ⟨mem_range.mpr hlt,hcop⟩) t

end
end GBLin.LongArc

end

namespace GBLin.LongArc
open MeasureTheory
open scoped Interval

theorem shift_unit {f : ℝ → ℝ} (hp : Function.Periodic f 1) (c : ℝ) :
    (∫ t in Set.Ioc (0:ℝ) 1, f t) =
      ∫ u in Set.Icc (-(1/2:ℝ)) (1/2), f (u+c) := by
  have h := hp.intervalIntegral_add_eq 0 (-(1/2:ℝ)+c)
  rw [zero_add, show -(1/2:ℝ)+c+1 = 1/2+c by ring,
    ← intervalIntegral.integral_comp_add_right, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)] at h
  rw [integral_Icc_eq_integral_Ioc]
  exact h

end GBLin.LongArc
