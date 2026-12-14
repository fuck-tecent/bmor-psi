import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.TailBasic
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.TailGap
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.TailFourier
import Conjectures.Erdos.SmoothTriplesDilationPairDecayWeakShortWindow

noncomputable section
namespace OrdinaryTailInput
open Filter Topology
open scoped Classical

private lemma dev_bound (a : ℝ) (ha : 25/28 ≤ a) (ha' : a < 1) (X : ℝ) (n : ℕ) :
    ‖dev X a n‖ ≤ 1 := by
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) (by linarith : 1/2 ≤ a)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at hh
  unfold dev tail
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  split <;> constructor <;> linarith [Real.log_two_lt_d9, Real.log_neg (by linarith : 0 < a) ha']

private lemma range_bound {X L a : ℝ} {A : ℕ} (hA : 10000 ≤ A) (hL : 200 ≤ L)
    (hx : Real.exp (L ^ A) ≤ X) (ha : 25/28 ≤ a) : Real.exp (102 * L) ≤ X ^ a := by
  have hL1 : 1 ≤ L := by linarith
  have hpow : L^2 ≤ L^A := pow_le_pow_right₀ hL1 (by omega)
  have hl : 102 * L ≤ L^A * a := by
    refine le_trans ?_ (mul_le_mul hpow ha (by norm_num) (by positivity))
    nlinarith
  rw [Real.rpow_def_of_pos ((Real.exp_pos _).trans_le hx)]
  exact Real.exp_le_exp.mpr
    (hl.trans (mul_le_mul_of_nonneg_right (Real.le_log_iff_exp_le
      ((Real.exp_pos _).trans_le hx) |>.mpr hx) (by linarith)))

private theorem decay_aux (a : ℝ) (ha : 25/28 ≤ a) (ha' : a < 1)
    (g : ℝ → ℕ → ℂ) (hg : ∀ X n, ‖g X n‖ ≤ 1)
    (hm : ∀ (X : ℝ) (k n : ℕ), 1 ≤ X → 0 < k → (k:ℝ) ≤ X ^ (25/28 : ℝ) →
      0 < n → g X (k*n) = g X n) :
    Tendsto (fun X : ℝ => (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, dev X a n * g X (n+1)) / (X:ℂ))
      atTop (𝓝 0) := by
  obtain ⟨B,hB,hfreq⟩ := fourier a ha ha'
  obtain ⟨A,δ,hA,hδ,hd⟩ :=
    Conjectures.Erdos.SmoothTriplesDilationPairDecayWeakShortWindow
  obtain ⟨C,hC,hbound⟩ := hd 1 (by norm_num) B hB
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto (fun L : ℝ => C * L ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul C
  obtain ⟨L, hF, hdil, hL, hsmall⟩ := (hfreq.and (hbound.and ((eventually_ge_atTop (200:ℝ)).and
    (ht.eventually (gt_mem_nhds hε))))).exists
  filter_upwards [eventually_ge_atTop (Real.exp (L^A))] with X hX
  have hx : 0 < X := (Real.exp_pos _).trans_le hX
  have hL1 : 1 ≤ L := by linarith
  have hX' := (Real.exp_le_exp.mpr (pow_le_pow_right₀ hL1 hA)).trans hX
  have hs := hdil X hX (dev X a) (g X) (dev_bound a ha ha' X) (hg X) (by
    intro k hk hk' m n hmp hnp
    rw [hm X k n ((Real.one_le_exp (by positivity)).trans hX) hk (hk'.trans (range_bound hA hL hX le_rfl)) hnp]
    unfold dev
    rw [tail_mul X a k m hk (hk'.trans (range_bound hA hL hX ha)) hmp]) (by
    intro Y D hy hy' hd₁ hd₂ α
    have H := hF X Y hX' hy hy' D hd₁ hd₂ α
    dsimp only at H
    refine le_trans ?_ (H.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (-9/100:ℝ) ≤ -2/25))
      (by have : 0 < Y := by linarith
          positivity)))
    refine Finset.sum_le_sum fun v _ => ?_
    apply le_of_eq
    rw [← norm_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← neg_mul, mul_assoc (2*Real.pi) α]
    unfold dev tail
    split <;> push_cast <;> ring)
  rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
    div_lt_iff₀ hx]
  apply hs.trans_lt
  rw [mul_right_comm]
  exact mul_lt_mul_of_pos_right hsmall hx

theorem decay (a b : ℝ) (ha : 25/28 ≤ a) (ha' : a < 1) (hb : 25/28 ≤ b) (hb' : b < 1) :
    Tendsto (fun X : ℝ => (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, dev X a n * (tail X b (n+1) : ℂ)) / (X:ℂ))
      atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ => (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, dev X b n) / (X:ℂ)) atTop (𝓝 0) := by
  constructor
  · refine decay_aux a ha ha' (fun X n => (tail X b n : ℂ)) ?_ ?_
    · intro X n
      unfold tail
      split <;> simp
    · intro X k n hx hk hk' hn
      rw [tail_mul X b k n hk (hk'.trans (Real.rpow_le_rpow_of_exponent_le hx hb)) hn]
  · simpa using decay_aux b hb hb' (fun _ _ => 1)
      (by simp) (by simp)

end OrdinaryTailInput
