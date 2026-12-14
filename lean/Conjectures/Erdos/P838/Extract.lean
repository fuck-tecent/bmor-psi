import Conjectures.Erdos.P838.Iterate

noncomputable section
open Finset Filter
open scoped Classical Topology
namespace Erdos838
namespace Contract

lemma cost_small (K : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, K * lnN (factor K (levels n)) ≤ δ * lnN n := by
  let c := (K : ℝ) * (2*K + 1) * 2
  let A := (K : ℝ) * ((2*K+1) * Real.log 274 + lnN 3)
  have hp : 0 ≤ c := by unfold c; positivity
  have hh : Tendsto (fun n : ℕ => Real.log (lnN n) / lnN n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp lnN_atTop
  have hh' : Tendsto (fun n : ℕ => A / lnN n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop lnN_atTop
  have ht : Tendsto (fun n : ℕ => c * (Real.log (lnN n) / lnN n) + A / lnN n) atTop (𝓝 0) := by
    simpa using (hh.const_mul c).add hh'
  filter_upwards [ht.eventually (gt_mem_nhds hd), lnN_atTop.eventually (eventually_ge_atTop 1)]
    with n h hn
  rw [←mul_div_assoc,←add_div] at h
  have h' := (div_lt_iff₀ (by linarith : 0 < lnN n)).mp h
  refine (mul_le_mul_of_nonneg_left (log_factor hn K) (Nat.cast_nonneg K)).trans ?_
  unfold c A at h'
  linarith

lemma ratio_bound {u v δ ε : ℝ} (hu : u ≤ 68) (_hv : 0 ≤ v)
    (hd : 0 < δ) (hd' : δ ≤ 1/8) (he : 200 * δ ≤ ε)
    (h : v * (1-δ)^2 ≤ u + 8*δ) :
    v ≤ u + ε := by
  have h1 : u + 8*δ ≤ (u+ε) * (1-δ)^2 := by
    have h2 : u * (2*δ - δ^2) ≤ 68 * (2*δ - δ^2) :=
      mul_le_mul_of_nonneg_right hu (by nlinarith)
    have h3 : 200 * δ * (1-δ)^2 ≤ ε * (1-δ)^2 :=
      mul_le_mul_of_nonneg_right he (sq_nonneg _)
    have h4 : 200 * δ * (1-δ)^2 ≥ 153 * δ := by
      have hh := mul_le_mul_of_nonneg_right (show (1-δ)^2 ≥ (7/8 : ℝ)^2 by nlinarith) hd.le
      linarith
    have h5 := mul_le_mul_of_nonneg_right (show δ ≤ 1/8 from hd') hd.le
    nlinarith
  exact (mul_le_mul_iff_of_pos_right (pow_pos (by linarith : 0 < 1-δ) 2)).mp (h.trans h1)

lemma score_bound {W : Finset Pt} {n : ℕ} {δ ε : ℝ} (hn : 2 ≤ n)
    (hd : 0 < δ) (hd' : δ ≤ 1/8) (he : 200 * δ ≤ ε)
    (h1 : (1-δ) * lnN n ≤ lnN W.card)
    (h2 : lnN (prodCount W) ≤ lnN (f n) + 8 * (δ * lnN n ^ 2)) :
    chainScore W ≤ normalized n + ε := by
  have h0 : 0 < lnN W.card :=
    (mul_pos (by linarith : 0 < 1-δ) (lnN_pos hn)).trans_le h1
  have hp : 0 ≤ chainScore W := div_nonneg (lnN_nonneg _) (sq_nonneg _)
  apply ratio_bound (upper hn) hp hd (by linarith) he
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos (by linarith : 0 < 1-δ) (lnN_pos hn)).le h1 2) hp
  rw [mul_pow] at h
  have hv : chainScore W * lnN W.card ^ 2 = lnN (prodCount W) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h0.ne')
  have hu : normalized n * lnN n ^ 2 = lnN (f n) :=
    div_mul_cancel₀ _ (pow_ne_zero _ (lnN_pos hn).ne')
  apply (mul_le_mul_iff_of_pos_right (pow_pos (lnN_pos hn) 2)).mp
  linarith

theorem extraction (hsplice : Splice) : Extraction := by
  intro ε hε N
  let δ := min (1/8 : ℝ) (ε/200)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd' : δ ≤ 1/8 := min_le_left _ _
  have he : 200*δ ≤ ε := by linarith [show δ ≤ ε/200 from min_le_right _ _]
  let K := ⌈136/δ⌉₊
  have hk : 136 ≤ (K : ℝ) * δ := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  filter_upwards [cost_small K hd, eventually_ge_atTop 2,
    lnN_atTop.eventually (eventually_ge_atTop 1),
    lnN_atTop.eventually (eventually_ge_atTop (3/δ)),
    lnN_atTop.eventually (eventually_gt_atTop (2*lnN N))] with n hcost hn h1 h2 h3
  obtain ⟨P,hc,hR,heq⟩ := f_witness n
  have ht : lnN (prodCount P) ≤ 136 * lnN n ^ 2 := by
    have hu := (div_le_iff₀ (pow_pos (lnN_pos hn) 2)).mp (upper hn)
    have hp := prod_le_convex_sq hR
    rw [heq] at hp
    linarith
  have h4 := (div_le_iff₀ hd).mp h2
  have h5 : 1 + 2*lnN n ≤ δ * lnN n ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h4 (lnN_nonneg n)]
  have h6 : (K : ℝ) * lnN (factor K (levels n)) < lnN n := by
    nlinarith [mul_le_mul_of_nonneg_right hd' (lnN_nonneg n)]
  have h7 : lnN (prodCount P) ≤ δ * lnN n ^ 2 * K := by
    linarith [mul_le_mul_of_nonneg_right hk (sq_nonneg (lnN n))]
  have h8 : 2 * lnN (prodCount P) ≤ levels n := by
    exact (show 2 * lnN (prodCount P) ≤ 272 * lnN n ^ 2 by linarith).trans (Nat.le_ceil _)
  obtain ⟨W,hw,_,hz,hv⟩ := extraction_finite hsplice hR
    (by positivity : 0 < δ * lnN n ^ 2) h7 h8 (by rwa [hc]) (by rwa [hc])
  rw [hc] at hz
  rw [heq] at hv
  have hw1 : (1-δ) * lnN n ≤ lnN W.card := by linarith
  have hw2 : lnN N < lnN W.card := by
    nlinarith [mul_le_mul_of_nonneg_right hd' (lnN_nonneg n)]
  have hw3 : N ≤ W.card := le_of_not_gt fun h => hw2.not_ge (lnN_mono h.le)
  exact ⟨W,hR.mono hw,hw3,score_bound hn hd hd' he hw1 hv⟩

end Contract
end Erdos838
