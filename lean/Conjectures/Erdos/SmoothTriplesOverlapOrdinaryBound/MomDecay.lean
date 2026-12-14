import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomBasic
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomBounds
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomFourier
import Conjectures.Erdos.SmoothTriplesDilationPairDecayWeakShortWindow

noncomputable section
namespace OrdinaryPairInput
open Finset Filter Topology
open scoped Classical

private lemma prefix_shift (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) (N h : ℕ) :
    |(∑ n ∈ Icc 1 N, f (n+h)) - ∑ n ∈ Icc 1 N, f n| ≤ 2 * (h:ℝ) := by
  let g := fun n : ℕ => f (1+n)
  have hb (k : ℕ) : |∑ n ∈ range h, g (k+n)| ≤ (h:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ range h, (1:ℝ) := sum_le_sum fun n _ => by
        rw [abs_of_nonneg (hf _).1]
        exact (hf _).2
      _ = _ := by simp
  have he : (∑ n ∈ Icc 1 N, f (n+h)) - ∑ n ∈ Icc 1 N, f n =
      (∑ n ∈ range h, g (N+n)) - ∑ n ∈ range h, g (0+n) := by
    rw [show Icc 1 N = Ico 1 (N+1) by ext; simp, sum_Ico_eq_sum_range,
      sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    have e := sum_range_add g h N
    rw [Nat.add_comm h N, sum_range_add g N h] at e
    simp only [g, Nat.add_assoc, Nat.add_comm h, zero_add] at e ⊢
    linarith
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (hb N) (hb 0)).trans (two_mul _).symm.le)

private lemma boundary (h : ℕ) (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Tendsto (fun X => center X t * (avg X (fun n => F X s (n+h)) - center X s))
      atTop (𝓝 0) := by
  have lim : Tendsto (fun X : ℝ => 2 * (h:ℝ) / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (center_range X t ht hx).1]
  refine (mul_le_of_le_one_left (abs_nonneg _) (center_range X t ht hx).2).trans ?_
  unfold center avg
  rw [← sub_div, abs_div, abs_of_pos hx]
  exact div_le_div_of_nonneg_right (prefix_shift _ (F_range X s hs) _ h) hx.le

private theorem centered (h : ℕ) (hh : 0 < h) (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Tendsto (fun X => avg X (fun n => (F X t n - center X t) * F X s (n+h)))
      atTop (𝓝 0) := by
  obtain ⟨B,hB,hfreq⟩ := fourier t ht
  obtain ⟨A,δ,hA,hδ,hd⟩ :=
    Conjectures.Erdos.SmoothTriplesDilationPairDecayWeakShortWindow
  obtain ⟨C,hC,hbound⟩ := hd h hh B hB
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have htend : Tendsto (fun L : ℝ => C * L ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul C
  obtain ⟨L, hF, hdil, hL, hsmall⟩ := (hfreq.and (hbound.and ((eventually_ge_atTop (200:ℝ)).and
    (htend.eventually (gt_mem_nhds hε))))).exists
  filter_upwards [eventually_ge_atTop (Real.exp (L^A))] with X hX
  have hx : 0 < X := (Real.exp_pos _).trans_le hX
  have hL1 : 1 ≤ L := by linarith
  have hX' := (Real.exp_le_exp.mpr (pow_le_pow_right₀ hL1 hA)).trans hX
  have hu := hdil X hX (seqC X t) (fun n => (F X s n : ℂ)) (by
    intro n
    rw [seqC, Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨h1,h2⟩ := F_range X t ht n
    obtain ⟨h3,h4⟩ := center_range X t ht hx
    constructor <;> linarith) (by
    intro n
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (F_range X s hs n).1]
    exact (F_range X s hs n).2) (by
    intro k hk hk' m n hmp hnp
    have hk1 : Real.log (k : ℝ) ≤ Real.sqrt (Real.log X) := by
      refine (Real.log_le_iff_le_exp (by positivity : 0 < (k:ℝ))).mpr hk' |>.trans ?_
      apply Real.le_sqrt_of_sq_le
      have hp : L^4 ≤ L^A := pow_le_pow_right₀ hL1 (by omega)
      refine le_trans ?_ (hp.trans ((Real.le_log_iff_exp_le hx).mpr hX))
      rw [show L^4 = (L^2)^2 by ring]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    unfold seqC
    rw [F_small X t k m hk hk1 hmp, F_small X s k n hk hk1 hnp]) (by
    intro Y D hy hy' hd₁ hd₂ α
    have H := hF X Y hX' hy hy' D hd₁ hd₂ α
    dsimp only at H
    have hy0 : 0 < Y := by linarith
    simp only [mul_assoc (2*Real.pi) α]
    exact H.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (-9/100:ℝ) ≤ -2/25))
      (by positivity)))
  rw [dist_zero_right, avg, norm_div, Real.norm_eq_abs X, abs_of_pos hx, div_lt_iff₀ hx,
    ← Complex.norm_real]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  exact hu.trans_lt (by rw [mul_right_comm]; exact mul_lt_mul_of_pos_right hsmall hx)

theorem decay (h : ℕ) (hh : 0 < h) (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Tendsto (fun X => avg X (fun n => F X t n * F X s (n+h)) - center X t * center X s)
      atTop (𝓝 0) := by
  have H := (centered h hh t s ht hs).add (boundary h t s ht hs)
  rw [zero_add] at H
  refine H.congr' (Eventually.of_forall fun X => ?_)
  simp only [avg, sub_mul, sum_sub_distrib, ← mul_sum]
  ring

end OrdinaryPairInput
